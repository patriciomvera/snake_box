import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit333356
namespace Cert333356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert333356
namespace Q7.Orbit333356
open Cert333356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s36020 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 9076843034835289964626) (lf 90117)) (node (lf 855780697969049742) (lf 9298276015816687157320) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793849541) (lf 1157560359734657128) (lf 121509793849541) (lf 121509793849541)) (node (lf 61579698176040) (lf 8560172033800502018062) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 114910844559501) (lf 8043555121041219354652) (lf 114910844559501) (lf 114910844559501)) (node (lf 30239992635415) (lf 15570575464) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 127553684439066) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 8781532967083465801750) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025421) (lf 9371927861033094037534) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 1157554856136638478) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901705) (lf 135255768875116) (lf 8120901705) (lf 8120901705)) (node (lf 139654890217690) (lf 9002758795676143108132) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 11745435815) (lf 8855355985369596788782) (lf 11745435815) (lf 11745435815)) (node (lf 9445588753034933305504) (lf 1062939682818326564) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 9002920912068589207564) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 8781713119864653971494) (lf 3375389) (lf 3375389)))) (node (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 11879702673) (lf 9298239990318203011150) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898083468) (lf 78074720927756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68177238007884) (lf 9002956941965119864846) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 47832447000599) (lf 9150422815860589019164) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 725162012774154252) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610181) (lf 137449960325156) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664330421) (lf 6125057707475405668378) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 52228882915343) (lf 8855364989270316662824) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107357) (lf 909815645481811990) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978075) (lf 9002650696090946486284) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513900345131196) (lf 9002893903664964468772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828759099802173604) (lf 8855364995867386429492) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5772001352) (lf 1044926381672955942) (lf 5772001352) (lf 5772001352)) (node (lf 14967070879) (lf 7453160223793056235534) (lf 14967070879) (lf 14967070879)) (node (lf 3506479) (lf 8707809056576439468082) (lf 3506479) (lf 3506479)))) (node (node (node (lf 94568470151309) (lf 9372080975723843518480) (lf 94568470151309) (lf 94568470151309)) (node (lf 102266796671155) (lf 9298276037806919712880) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405666967695) (lf 84671925010446) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 6051225692985136201750) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253401) (lf 8043537107742221467678) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 1157552656979132428) (lf 12416639145) (lf 12416639145)) (node (lf 16443416773) (lf 130853829984306) (lf 16443416773) (lf 16443416773)) (node (lf 139654621749462) (lf 7748434236359582302234) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 8191210140627843104910) (lf 9297996777246626889772) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 801725399423000602) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 6125057699778824273932) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310388927) (lf 9076843009546522525732) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3020201997) (lf 7527172404258653405242) (lf 3020201997) (lf 3020201997)) (node (lf 127557846040777) (lf 1157562555134066738) (lf 127557846040777) (lf 127557846040777)) (node (lf 1827037) (lf 9076491716680959082510) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 9002956971651933814852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13892722831) (lf 6715326497336932417564) (lf 13892722831) (lf 13892722831)) (node (lf 12148170917) (lf 10335821850) (lf 12148170917) (lf 12148170917)) (node (lf 7583965261) (lf 97866601611286) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 6567788570245471715350) (lf 1974385) (lf 1974385))) (node (node (lf 50031738740763) (lf 8043618172535514284062) (lf 50031738740763) (lf 50031738740763)) (node (lf 8254906427) (lf 801729253887852558) (lf 8254906427) (lf 8254906427)) (node (lf 122609976631447) (lf 134153975529546) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456473) (lf 8781695098869074690074) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 28590255439909) (lf 9372026947921477763116) (lf 28590255439909) (lf 28590255439909)) (node (lf 96718788214909369626001440) (lf 1157560354500165658) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224362949183415074970) (lf 8707610877302113878028) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3482023) (lf 9002812839971183280166) (lf 3482023) (lf 3482023))) (node (node (lf 1062952877965025420) (lf 9372026955618059157562) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14631420107) (lf 1157552661139882058) (lf 14631420107) (lf 14631420107)) (node (lf 2007273) (lf 7748380186566983991310) (lf 2007273) (lf 2007273)) (node (lf 3440993) (lf 8560235117180634153034) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 4630814725) (lf 3391869) (lf 8781713156148537688168) (lf 4630814725)) (node (lf 3288719405) (lf 9298086866831360507980) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849485) (lf 1157559260491448428) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712016041) (lf 9076680867865308987406) (lf 16712016041) (lf 16712016041))) (node (node (lf 12147990681) (lf 6862999529118679597084) (lf 12147990681) (lf 12147990681)) (node (lf 65424633159703) (lf 17248911468) (lf 65424633159703) (lf 65424633159703)) (node (lf 6040485971) (lf 135250265948186) (lf 6040485971) (lf 6040485971)) (node (lf 68727329169461) (lf 8560199059796312801302) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020239958028) (lf 9150359772062875484200) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094124085) (lf 1107974028549603342) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 135256305746036) (lf 14564384969) (lf 14564384969)) (node (lf 139654822838458) (lf 7453286336677250744356) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1384489) (lf 9150548926545760272430) (lf 1384489) (lf 1384489)) (node (lf 46734143692805) (lf 1157559255659610148) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376087639) (lf 8781596011980690964492) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 8560172053591711318066) (lf 3490077) (lf 3490077)))) (node (node (node (lf 15944059559941) (lf 6346391609265000529936) (lf 15944059559941) (lf 15944059559941)) (node (lf 16174686381) (lf 9298122900026426048596) (lf 16174686381) (lf 16174686381)) (node (lf 44535523139599) (lf 91268860657676) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980517101) (lf 9003056021156922195982) (lf 16980517101) (lf 16980517101))) (node (node (lf 47282624118807) (lf 8043699236229295472668) (lf 47282624118807) (lf 47282624118807)) (node (lf 9076653869361651826838) (lf 738678858970333196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307530437) (lf 115459861659686) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511223) (lf 8707601877799440515098) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86441664369572614550798358) (lf 9150548923247225389096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091061) (lf 1157552657650221078) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195803) (lf 6124994649384040972300) (lf 67626341195803) (lf 67626341195803)) (node (lf 2089087) (lf 8560199067492894195748) (lf 2089087) (lf 2089087))) (node (node (lf 1044936280432255142) (lf 8043618185729653817398) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 704590) (lf 1157559255793827878) (lf 704590) (lf 704590)) (node (lf 17114587343) (lf 8781325797102559870990) (lf 17114587343) (lf 17114587343)) (node (lf 3359031) (lf 9003056040948131495986) (lf 3359031) (lf 3359031)))) (node (node (node (lf 918828892453732493) (lf 6862900447727854010392) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 88520082333708) (lf 1482805) (lf 1482805)) (node (lf 131406606491791) (lf 107761669537806) (lf 131406606491791) (lf 131406606491791)) (node (lf 69276749652014) (lf 9224065673668950442006) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 1261056277933719577) (lf 6862972508620426952734) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12416622745) (lf 1157559254048997388) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254355) (lf 111063828348996) (lf 65426915254355) (lf 65426915254355)) (node (lf 139654554370230) (lf 7748515301152875118618) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 270365) (lf 7896125292435443646508) (lf 270365) (lf 270365)) (node (lf 12819292335) (lf 1157532866709061658) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066907) (lf 7748371178268217606156) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105473) (lf 9076861023945032040484) (lf 2105473) (lf 2105473))) (node (node (lf 59926403915789) (lf 9298059835337991585850) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435877294091) (lf 1157540566109143108) (lf 43435877294091) (lf 43435877294091)) (node (lf 1826977) (lf 7231862345302922264590) (lf 1826977) (lf 1826977)) (node (lf 3457357) (lf 8781695121958818873412) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13892837519) (lf 7600770212876601507868) (lf 13892837519) (lf 13892837519)) (node (lf 16443187381) (lf 11945787425) (lf 16443187381) (lf 16443187381)) (node (lf 7583965201) (lf 127553416003606) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991730552880) (lf 8560036930209727168534) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 405355854179819530) (lf 9371783745845017919518) (lf 405355854179819530) (lf 405355854179819530)) (node (lf 67623924949019) (lf 882794047180668942) (lf 67623924949019) (lf 67623924949019)) (node (lf 999917878962176150) (lf 129756465823826) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9445854496202495295672) (lf 9076861018447473901594) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 99517413531813) (lf 6863008546213539004462) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564833) (lf 747687708901818404) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 7453286323483111211020) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 8560172046994641551398) (lf 3375377) (lf 3375377))) (node (node (lf 3288719399) (lf 9298077857433082495048) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 1107996566926999585) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941701) (lf 9002758783581515202574) (lf 1941701) (lf 1941701)) (node (lf 3539297) (lf 9224317903835385970762) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1368215) (lf 3506557) (lf 9076897090125446414440) (lf 1368215)) (node (lf 3288703017) (lf 9150666036628746534988) (lf 3288703017) (lf 3288703017)) (node (lf 121509793800333) (lf 1157559260625666158) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789159081) (lf 8707773007988211138574) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12080873624) (lf 9371765730346996776988) (lf 12080873624) (lf 12080873624)) (node (lf 135802102669491) (lf 17248977012) (lf 135802102669491) (lf 135802102669491)) (node (lf 14363033811) (lf 107763145932836) (lf 14363033811) (lf 14363033811)) (node (lf 68177573347380) (lf 9076707893861119770646) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 12684861581) (lf 7600959370658021179432) (lf 12684861581) (lf 12684861581)) (node (lf 4094074925) (lf 725164212468531222) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 6051171644292049518604) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366109) (lf 8781451909986754379812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 57728185999399) (lf 9372062977818008420398) (lf 57728185999399) (lf 57728185999399)) (node (lf 46184320770052) (lf 801731996492808225) (lf 46184320770052) (lf 46184320770052)) (node (lf 8523604055) (lf 9224416948942327840780) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 9076680887656518287410) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42334217707533) (lf 6862963493724590800912) (lf 42334217707533) (lf 42334217707533)) (node (lf 8855234388183685070992) (lf 9372026969911710318676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 61029271330891) (lf 115458116829196) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104396091565) (lf 9003074035555431710734) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12282175639) (lf 8043744272225569259548) (lf 12282175639) (lf 12282175639)) (node (lf 8120639543) (lf 882782497342234636) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206611) (lf 134151559610406) (lf 134705007206611) (lf 134705007206611)) (node (lf 69277286588470) (lf 7231871359099246788634) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 105014032031895) (lf 8855220876281263800364) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341791) (lf 1157555956185153558) (lf 4228341791) (lf 4228341791)) (node (lf 67626072629275) (lf 8707538819708075819020) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634747966) (lf 9224281854147646013476) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3959791627) (lf 9371846809433940754486) (lf 3959791627) (lf 3959791627)) (node (lf 7047028805) (lf 1044932977064558625) (lf 7047028805) (lf 7047028805)) (node (lf 778329) (lf 6567734522651896659982) (lf 778329) (lf 778329)) (node (lf 3506491) (lf 8560199085085080240196) (lf 3506491) (lf 3506491)))) (node (node (node (lf 43433863553039) (lf 8043618169236979400728) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325255864357) (lf 137449759055994) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125297806) (lf 129751902421006) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735727) (lf 7453223278585886048278) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 972878685320454294) (lf 6863008537417445982238) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622809) (lf 1157509776159227918) (lf 16711622809) (lf 16711622809)) (node (lf 5839151127) (lf 130855037943876) (lf 5839151127) (lf 5839151127)) (node (lf 66528440393785) (lf 9076680874462378754074) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319069) (lf 8855364991469339918380) (lf 1319069) (lf 1319069)) (node (lf 17114325167) (lf 945840592800858138) (lf 17114325167) (lf 17114325167)) (node (lf 138003407855819) (lf 9002749775282748817420) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056881) (lf 9076897052742051069988) (lf 1056881) (lf 1056881))) (node (node (lf 130304007577741) (lf 8855364999165921312826) (lf 130304007577741) (lf 130304007577741)) (node (lf 42886054371338) (lf 1071964470836232225) (lf 42886054371338) (lf 42886054371338)) (node (lf 1810593) (lf 8707601871202370748430) (lf 1810593) (lf 1810593)) (node (lf 3391829) (lf 8781713136357328388164) (lf 3391829) (lf 3391829)))) (node (node (node (lf 26939175854093) (lf 8855148809891132719132) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 13154656324) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 135249997512726) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107185) (lf 9224119716864478986262) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073885339) (lf 9298077834343338311710) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001394393267) (lf 909805198712061966) (lf 138001394393267) (lf 138001394393267)) (node (lf 1108007568553951382) (lf 137453047332946) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727731871803) (lf 9224470999834437779482) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 98967590600869) (lf 8043618181331607306286) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548449) (lf 1157522971775352868) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 7748515293456293724172) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 8781559997477323096102) (lf 3490065) (lf 3490065))) (node (node (lf 7449468967) (lf 7896161336625625464904) (lf 7449468967) (lf 7449468967)) (node (lf 59929625468997) (lf 1157554860700041298) (lf 59929625468997) (lf 59929625468997)) (node (lf 1613989) (lf 7748434229762512535566) (lf 1613989) (lf 1613989)) (node (lf 3457393) (lf 9076843030437243453514) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 5033271307) (lf 3408255) (lf 9076897092324469669996) (lf 5033271307)) (node (lf 7583703081) (lf 9372062994310682837068) (lf 7583703081) (lf 7583703081)) (node (lf 8117504253868195217548) (lf 1157560360539963508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 9224281842053018107918) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 116560313417880) (lf 7822257242551085383708) (lf 116560313417880) (lf 116560313417880)) (node (lf 100617327796375) (lf 639588115115261964) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972369477) (lf 129753378816036) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114357) (lf 8707908120375079010326) (lf 16712114357) (lf 16712114357))) (node (node (lf 17044242358287) (lf 9371846801737359360040) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107757) (lf 1157516373765963798) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 7748272099076415275020) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672121417788) (lf 7453367401470543560740) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 97318121824421) (lf 8043618184630142189620) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295834821) (lf 1157536166049300518) (lf 14295834821) (lf 14295834821)) (node (lf 8523603999) (lf 9076870017950147264524) (lf 8523603999) (lf 8523603999)) (node (lf 3506473) (lf 8707773027779420438578) (lf 3506473) (lf 3506473)))) (node (node (node (lf 95118293082253) (lf 9298077826646756917264) (lf 95118293082253) (lf 95118293082253)) (node (lf 3892740147) (lf 9372062999808240975958) (lf 3892740147) (lf 3892740147)) (node (lf 7449731087) (lf 134149814779916) (lf 7449731087) (lf 7449731087)) (node (lf 15906480301) (lf 9076870019049658892302) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429708439) (lf 9371927859933582409756) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 909815644810723340) (lf 3825541145) (lf 3825541145)) (node (lf 16443416787) (lf 111062620389426) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672215) (lf 8781397861293667696666) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 122608365592731) (lf 7527109346167288709164) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341879) (lf 1125988427595989014) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439179) (lf 8559982881516640485388) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578889967) (lf 9076743930354720194596) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3892674570) (lf 9298239977124063477814) (lf 3892674570) (lf 3892674570)) (node (lf 1044953874766045380) (lf 1157554858552557618) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1056857) (lf 8559982882616152113166) (lf 1056857) (lf 1056857)) (node (lf 3440961) (lf 9076707919149887209540) (lf 3440961) (lf 3440961)))) (node (node (node (lf 351306060776202250) (lf 6198817663272125448220) (lf 351306060776202250) (lf 351306060776202250)) (node (lf 101716973740197) (lf 9529729038) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465225) (lf 137448483930126) (lf 5436465225) (lf 5436465225)) (node (lf 139654084812974) (lf 8781388851895389683734) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 50029859676187) (lf 7527109338470707314718) (lf 50029859676187) (lf 50029859676187)) (node (lf 8254890043) (lf 1157515273717448718) (lf 8254890043) (lf 8254890043)) (node (lf 103367511432038939215151126) (lf 115462277578826) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 8781596019677272358938) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29140078370853) (lf 9150548925446248644652) (lf 29140078370853) (lf 29140078370853)) (node (lf 1056831) (lf 1062938033081122842) (lf 1056831) (lf 1056831)) (node (lf 9224371956933029675210) (lf 7231871351402665394188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 7748434242956652068902) (lf 2105585) (lf 2105585))) (node (node (lf 130304812884109) (lf 8855419042361449857082) (lf 130304812884109) (lf 130304812884109)) (node (lf 119860593524939) (lf 1157559257807093828) (lf 119860593524939) (lf 119860593524939)) (node (lf 2105553) (lf 9224110705267177717774) (lf 2105553) (lf 2105553)) (node (lf 3359067) (lf 9076870048736472842308) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10035389090458612408332) (lf 6862945485923151052828) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 65424767508519) (lf 14093533217) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948553) (lf 97866870046746) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014928) (lf 8560090973405255712790) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 981886983952629915) (lf 8043744273325080887326) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001528610971) (lf 1157540562485264398) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401625) (lf 135255500439656) (lf 5973401625) (lf 5973401625)) (node (lf 68177976049722) (lf 7748380198661611896868) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 3087335463) (lf 7600959373956556062766) (lf 3087335463) (lf 3087335463)) (node (lf 2105529) (lf 909817293339967524) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 9002893890470824935436) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 9076743931454231822374) (lf 3424537) (lf 3424537))) (node (node (lf 131403519221927) (lf 8855401035659521736776) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 1157562557281550418) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642281) (lf 9002812826777043746830) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375481) (lf 9076897073632771997770) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 81924) (lf 3506553) (lf 9076861049233799479378) (lf 81924)) (node (lf 1071961176731410598) (lf 9372062992111659581512) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 130305886871749) (lf 1126027460996972648) (lf 130305886871749) (lf 130305886871749)) (node (lf 65977744687144) (lf 8707745986390446866446) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 7674638256168252850316) (lf 9297933718055750565916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633258023) (lf 15570313320) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 129752707727386) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 9002893895968383074326) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 51129237069837) (lf 9372026940224896368670) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126004373065261210) (lf 1157555955648282638) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 137454792163436) (lf 5973286937) (lf 5973286937)) (node (lf 139654890217658) (lf 9076545771971115532324) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 12282306727) (lf 9298086850338686091310) (lf 12282306727) (lf 12282306727)) (node (lf 1613893) (lf 1157554857613033508) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 9076707888363561631756) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 9003074048749571244070) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033385995) (lf 5829873768000938803216) (lf 5033385995) (lf 5033385995)) (node (lf 16174686383) (lf 9372026966613175435342) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 82472767504396) (lf 1695823) (lf 1695823)) (node (lf 68177238007852) (lf 9076743918260092289038) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 47832447049751) (lf 9297996768450533867548) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 1157507577001721868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045637) (lf 97867675353126) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982617780) (lf 6567779565245240213530) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 52231030431771) (lf 9150512894450206359592) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091067) (lf 1157536164975558678) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905995) (lf 9076437672385918910476) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445872513900345000124) (lf 9076680879959936892964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8560118009301034123428) (lf 9372026952319524274228) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5772001352) (lf 1157554857747251238) (lf 5772001352) (lf 5772001352)) (node (lf 14967038159) (lf 7748308128972945932302) (lf 14967038159) (lf 14967038159)) (node (lf 3375413) (lf 9002956961756329164850) (lf 3375413) (lf 3375413)))) (node (node (node (lf 112160656195725) (lf 5829873772398985314328) (lf 112160656195725) (lf 112160656195725)) (node (lf 12215287987) (lf 9372063014101892137072) (lf 12215287987) (lf 12215287987)) (node (lf 131406606491851) (lf 90169483231246) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826572574767) (lf 7231817313704694988822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261038684137005078) (lf 6862963501421172195358) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12416639129) (lf 1157554856002420748) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 134152364916786) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139654621749430) (lf 8560090975604278968346) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 8191210140627843072142) (lf 7527172396562072010796) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 801725404724740122) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139035) (lf 6567779557548658819084) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445881521099733975230) (lf 9224416962136467374116) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7315234853) (lf 8043681238323460374586) (lf 7315234853) (lf 7315234853)) (node (lf 1044953874766045380) (lf 909834887673495620) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1827033) (lf 9224065669270903930894) (lf 1827033) (lf 1827033)) (node (lf 3457353) (lf 9076743947946906239044) (lf 3457353) (lf 3457353)))) (node (node (node (lf 113810124972175) (lf 6862900449926877265948) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702322573477) (lf 11007172644) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448785) (lf 107762206408726) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946281) (lf 7231871356900223533078) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50031738707979) (lf 8855274911780210950174) (lf 50031738707979) (lf 50031738707979)) (node (lf 67624193450011) (lf 801718807654973454) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116164759) (lf 135253487173706) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456441) (lf 9003056027753991962650) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 24191940468740) (lf 9298276000423524368428) (lf 24191940468740) (lf 24191940468740)) (node (lf 1564861) (lf 1125988427864424474) (lf 1564861) (lf 1564861)) (node (lf 9224371956382669815962) (lf 9002758782482003574796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490053) (lf 9076599816266155704358) (lf 3490053) (lf 3490053))) (node (node (lf 1062952877763625100) (lf 9298276008120105762874) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 1157554860163170378) (lf 1679437) (lf 1679437)) (node (lf 1908933) (lf 8560036925811680657422) (lf 1908933) (lf 1908933)) (node (lf 3473761) (lf 8707809069770579001418) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1170973288927690757) (lf 3416479) (lf 9003074085033454960744) (lf 1170973288927690757)) (node (lf 3288719401) (lf 9298113888429124780108) (lf 3288719401) (lf 3288719401)) (node (lf 130305886871693) (lf 1157560360003092588) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638012073) (lf 9224254820455253835790) (lf 15638012073) (lf 15638012073))) (node (node (lf 14295474329) (lf 8043591149838238384156) (lf 14295474329) (lf 14295474329)) (node (lf 93696104730989123407855638) (lf 15973228654) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6040502355) (lf 137449289236506) (lf 6040502355) (lf 6040502355)) (node (lf 68177774944340) (lf 8707773012386257649686) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 10537361549) (lf 8855220874082240544808) (lf 10537361549) (lf 10537361549)) (node (lf 4094124077) (lf 1157560353694859278) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 137455329034356) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 7748434241857140441124) (lf 2072701) (lf 2072701))) (node (node (lf 26940786663461) (lf 9371909855430677545006) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412128261) (lf 1157560355171254308) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376087631) (lf 8707908114877520871436) (lf 6376087631) (lf 6376087631)) (node (lf 3522845) (lf 8707746006181656166450) (lf 3522845) (lf 3522845)))) (node (node (node (lf 24740152582149) (lf 6862900443329807499280) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879653521) (lf 9298140914424935563348) (lf 11879653521) (lf 11879653521)) (node (lf 6375989323) (lf 97865930522636) (lf 6375989323) (lf 6375989323)) (node (lf 16175177933) (lf 9076842997451894620174) (lf 16175177933) (lf 16175177933))) (node (node (lf 10671562903) (lf 9371864809538799108124) (lf 10671562903) (lf 10671562903)) (node (lf 3825655861) (lf 1157515273583230988) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771155) (lf 127554489745446) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440148023) (lf 9076536759274302636058) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86441664369572614550798350) (lf 9298239969427482083368) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 1062938032812687382) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 7231799293808627335180) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243729007) (lf 8707773020082839044132) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1044936280432255140) (lf 8855274924974350483510) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1646665) (lf 1107976778603741222) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 9002686725987477143566) (lf 14966972575) (lf 14966972575)) (node (lf 3359035) (lf 8781713126461723738162) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171471) (lf 8043492068447412797464) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 88520216551438) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071978771065200842) (lf 111060204470286) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 61580100878382) (lf 6125057705276382412822) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 12416393367) (lf 8043564129339985739806) (lf 12416393367) (lf 12416393367)) (node (lf 16711622837) (lf 1157560353560641548) (lf 16711622837) (lf 16711622837)) (node (lf 7986683991) (lf 115461874925636) (lf 7986683991) (lf 7986683991)) (node (lf 2039929) (lf 8560172040397571784730) (lf 2039929) (lf 2039929))) (node (node (lf 270361) (lf 9150503889449974857772) (lf 270361) (lf 270361)) (node (lf 12819292319) (lf 1157536165243994138) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356811) (lf 8560027917512914272268) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 9224434976534976888868) (lf 1056895) (lf 1056895))) (node (node (lf 90673421238059478307602444) (lf 9371846811632964010042) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50032947060747) (lf 1157552660737228868) (lf 50032947060747) (lf 50032947060747)) (node (lf 1810649) (lf 7453223274187839537166) (lf 1810649) (lf 1810649)) (node (lf 3490125) (lf 9003056050843736145988) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13892968591) (lf 7822131141761518780444) (lf 13892968591) (lf 13892968591)) (node (lf 12685058213) (lf 11946696754) (lf 12685058213) (lf 12685058213)) (node (lf 14027448525) (lf 129752439291926) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279994892218925104) (lf 8707610882799672016918) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 405355854314037258) (lf 8043681222930297585694) (lf 405355854314037258) (lf 405355854314037258)) (node (lf 8254873627) (lf 1157532865903755278) (lf 8254873627) (lf 8254873627)) (node (lf 9076798002144061571222) (lf 130855977467986) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 9224434971037418749978) (lf 2056315) (lf 2056315))) (node (node (lf 11611218085) (lf 7896026214343152943150) (lf 11611218085) (lf 11611218085)) (node (lf 2105535) (lf 747687706754334756) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 8560090967907697573900) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 8707745999584586399782) (lf 3408145) (lf 3408145))) (node (node (lf 3288719375) (lf 8855365006862502707272) (lf 3288719375) (lf 3288719375)) (node (lf 59929625469003) (lf 1107996567665557578) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941669) (lf 9224119712466432475150) (lf 1941669) (lf 1941669)) (node (lf 3375473) (lf 8707908148962381332554) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 11141300366) (lf 3539325) (lf 9003083094431732973676) (lf 11141300366)) (node (lf 3288702993) (lf 9298239989218691383372) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 1157560360137310318) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835670185) (lf 8781559984283183562766) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14228357272) (lf 7379535384781250838556) (lf 14228357272) (lf 14228357272)) (node (lf 135802102669479) (lf 16510099574) (lf 135802102669479) (lf 135802102669479)) (node (lf 14631469267) (lf 111061680865316) (lf 14631469267) (lf 14631469267)) (node (lf 139104933028053) (lf 9224281846451064619030) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14832345229) (lf 7822320299542938452008) (lf 14832345229) (lf 14832345229)) (node (lf 4094074909) (lf 1157509776696098838) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 6567680478356856487948) (lf 14564368537) (lf 14564368537)) (node (lf 68727329366077) (lf 9002812838871671652388) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727649128485) (lf 9372080992216517935150) (lf 57727649128485) (lf 57727649128485)) (node (lf 46184589205508) (lf 1157522971909570598) (lf 46184589205508) (lf 46184589205508)) (node (lf 6376054815) (lf 8781713105571002810380) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 9224254840246463135794) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42334217674757) (lf 9371765723749927010320) (lf 42334217674757) (lf 42334217674757)) (node (lf 1466419) (lf 9298276022413756923988) (lf 1466419) (lf 1466419)) (node (lf 52232104534031) (lf 127552744914956) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057627309) (lf 9076861011850404134926) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14429659287) (lf 8855419025868775440412) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 882794047046451212) (lf 3825639465) (lf 3825639465)) (node (lf 14832804051) (lf 135251071254566) (lf 14832804051) (lf 14832804051)) (node (lf 567519531733008438) (lf 7748380193164053757978) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 122606218076311) (lf 9297942734051098345516) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341883) (lf 1098966829831716886) (lf 8523341883) (lf 8523341883)) (node (lf 104575551798932480008470554) (lf 6051225687487578062860) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 115457138711704186634616894) (lf 8560235096289913225252) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3959808011) (lf 9371864823832450269238) (lf 3959808011) (lf 3959808011)) (node (lf 7047094345) (lf 1044932980890206258) (lf 7047094345) (lf 7047094345)) (node (lf 778321) (lf 7231817309306648477710) (lf 778321) (lf 778321)) (node (lf 3522875) (lf 8707773037675025088580) (lf 3522875) (lf 3522875)))) (node (node (node (lf 43432789794827) (lf 9371864807339775852568) (lf 43432789794827) (lf 43432789794827)) (node (lf 64325524299813) (lf 9395511308) (lf 64325524299813) (lf 64325524299813)) (node (lf 1071978771065200782) (lf 130851414065166) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 132507191861423) (lf 7748371183765775745046) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1269787) (lf 8043600158137004769310) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 738668406630522894) (lf 1531963) (lf 1531963)) (node (lf 65426781003799) (lf 134153572876356) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440295513) (lf 9224254827052323602458) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319065) (lf 9298086849239174463532) (lf 1319065) (lf 1319065)) (node (lf 17114325151) (lf 1157540563290570778) (lf 17114325151) (lf 17114325151)) (node (lf 120410684874907) (lf 9076536751577721241612) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 9224471005331995918372) (lf 2105599) (lf 2105599))) (node (node (lf 103915460010125) (lf 9371873833230728282170) (lf 103915460010125) (lf 103915460010125)) (node (lf 49483124137994) (lf 1071964474259128388) (lf 49483124137994) (lf 49483124137994)) (node (lf 1777873) (lf 8781388847497343172622) (lf 1777873) (lf 1777873)) (node (lf 3424597) (lf 9003074065242245660740) (lf 3424597) (lf 3424597)))) (node (node (node (lf 44531361898509) (lf 9150296715071022415900) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772796967) (lf 17248583748) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432137) (lf 137449020801046) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074449) (lf 7231925400095752077334) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120409073901723) (lf 9371864810638310735902) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393243) (lf 1157536164438687758) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401685) (lf 129757942218856) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 6567788577942053109796) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1368103) (lf 8855274920576303972398) (lf 1368103) (lf 1368103)) (node (lf 2105533) (lf 882795697723179044) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 8560172032700990390284) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 8560235097389424853030) (lf 3522833) (lf 3522833))) (node (node (lf 7449468943) (lf 8855392028460266979400) (lf 7449468943) (lf 7449468943)) (node (lf 59928551661581) (lf 1157555960211685458) (lf 59928551661581) (lf 59928551661581)) (node (lf 1099008067021340836) (lf 8560090969007209201678) (lf 1099008067021340836) (lf 1099008067021340836)) (node (lf 3482023) (lf 9003074068540780544074) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1812062219) (lf 3441023) (lf 9224471044914414518380) (lf 1812062219)) (node (lf 7583703057) (lf 9372081008709192351820) (lf 7583703057) (lf 7583703057)) (node (lf 8707800064226900869260) (lf 1157562559563251828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930605) (lf 8560235084195285319694) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 7896044218846057807900) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 725157614727577612) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610195) (lf 130852890460196) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641074869) (lf 9224416954439885979670) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 34636696870935) (lf 8855355982071061905448) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107741) (lf 801729254424723478) (lf 8389107741) (lf 8389107741)) (node (lf 9150562459341049888920) (lf 8559928838321111941132) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852675792886373586534460) (lf 7748515306650433257508) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101716168335525) (lf 8855355988668131672116) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295867589) (lf 945847192018108454) (lf 14295867589) (lf 14295867589)) (node (lf 14967070935) (lf 9224470992137856385036) (lf 14967070935) (lf 14967070935)) (node (lf 3506477) (lf 9002920932959310135346) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112710479126669) (lf 9371864802941729341456) (lf 112710479126669) (lf 112710479126669)) (node (lf 3892756531) (lf 9298239996915272777818) (lf 3892756531) (lf 3892756531)) (node (lf 100949364644900102929465358) (lf 135249326424076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 9224443971639603740686) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782210711) (lf 9372026939125384740892) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639529) (lf 945844441829752844) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 115460666966066) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672183) (lf 9002758790178584969242) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7010483411371519295630) (lf 7896044227642150830124) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 738678859909857306) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 8707556834106585333772) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889951) (lf 9224317882944665042980) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3892690954) (lf 9372026953419035902006) (lf 3892690954) (lf 3892690954)) (node (lf 118761216090308) (lf 1157555958064201778) (lf 118761216090308) (lf 118761216090308)) (node (lf 729121) (lf 8707556835206096961550) (lf 729121) (lf 729121)) (node (lf 3473729) (lf 9224281871739832057924) (lf 3473729) (lf 3473729)))) (node (node (node (lf 351306061715726346) (lf 6346391615862070296604) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 12416622771) (lf 10805690382) (lf 12416622771) (lf 12416622771)) (node (lf 7583965263) (lf 84672461881366) (lf 7583965263) (lf 7583965263)) (node (lf 131957436039342) (lf 9002749780780306956310) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 50031738724379) (lf 7600896314765679738910) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232283) (lf 747675606019481614) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804250415315) (lf 127556905664586) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955257345633878072) (lf 9002956948562189631514) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 24741763391493) (lf 9298122878036193493036) (lf 24741763391493) (lf 24741763391493)) (node (lf 499769) (lf 1157554856941944858) (lf 499769) (lf 499769)) (node (lf 8191345281055680184474) (lf 7453232280287582666764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3391749) (lf 8560090982201348735014) (lf 3391749) (lf 3391749))) (node (node (lf 846773498580074636) (lf 9150566947541339553850) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119860593524939) (lf 1157560357318737988) (lf 119860593524939) (lf 119860593524939)) (node (lf 1712289) (lf 6567788565847425204238) (lf 1712289) (lf 1712289)) (node (lf 3539291) (lf 9224444001326417690692) (lf 3539291) (lf 3539291)))) (node (node (node (lf 97316511015053) (lf 8043537106642709839900) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508503) (lf 14093918290) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027399313) (lf 107762474844186) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464107209818288) (lf 8707664925995200561174) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 119859250954395) (lf 8855419026968287068190) (lf 119859250954395) (lf 119859250954395)) (node (lf 138001260109979) (lf 1044923633766301710) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973385289) (lf 137454523727976) (lf 5973385289) (lf 5973385289)) (node (lf 69277487677498) (lf 8560036937906308562980) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 3624206375) (lf 8855337970971087274030) (lf 3624206375) (lf 3624206375)) (node (lf 1450145) (lf 1157536165915082788) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 9076680866765797359628) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 8707908129171172032550) (lf 3473689) (lf 3473689))) (node (node (lf 131403519221903) (lf 9150548940839411433544) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 1157554862176436328) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 9224173755661961019406) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408249) (lf 9224471026222716846154) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 2483134469) (lf 3539321) (lf 9224435001823744327762) (lf 2483134469)) (node (lf 1071961176731410574) (lf 9372081006510169096264) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 112713566560397) (lf 1157562558757945448) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145129) (lf 8781532962685419290638) (lf 16175145129) (lf 16175145129))) (node (node (lf 936845490254913678) (lf 6862972507520915324956) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 65424633258007) (lf 17248878696) (lf 65424633258007) (lf 65424633258007)) (node (lf 49483795300435) (lf 130852219371546) (lf 49483795300435) (lf 49483795300435)) (node (lf 68727597867061) (lf 9224254824853300346902) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164998020239958042) (lf 9372062969021915398174) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1126003273486450842) (lf 1098966829294845966) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8120901657) (lf 135255903092846) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 9224119724561060380708) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12282355879) (lf 9371873826633658515502) (lf 12282355879) (lf 12282355879)) (node (lf 46734412161093) (lf 1071946878649925665) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 8560235083095773691916) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 9003083055948826001446) (lf 3440925) (lf 3440925)))) (node (node (node (lf 614411) (lf 6862891436130552741904) (lf 614411) (lf 614411)) (node (lf 11879686313) (lf 9372062995410194464846) (lf 11879686313) (lf 11879686313)) (node (lf 5436465227) (lf 84671790792716) (lf 5436465227) (lf 5436465227)) (node (lf 61579966644268) (lf 8707908115977032499214) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 47281013456919) (lf 9371783744745506291740) (lf 47281013456919) (lf 47281013456919)) (node (lf 9076653869361651925158) (lf 725164211797442572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262711230546) (lf 107763280150566) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023543) (lf 7231862351899992031258) (lf 2023543) (lf 2023543))) (node (node (lf 34636696838159) (lf 9298113868637915480104) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 1157540563022135318) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905947) (lf 9224011624975863758860) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445872513899808129212) (lf 9224254832549881741348) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1044931881915957412) (lf 9372062981116543303732) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 639048) (lf 1071947978161569825) (lf 639048) (lf 639048)) (node (lf 17114587351) (lf 8559964868217642598414) (lf 17114587351) (lf 17114587351)) (node (lf 3391797) (lf 8707908135768241799218) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112161729937549) (lf 6862891440528599253016) (lf 112161729937549) (lf 112161729937549)) (node (lf 12483723443) (lf 9372081028500401651824) (lf 12483723443) (lf 12483723443)) (node (lf 122609439694991) (lf 91268994875406) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856700463) (lf 8559982887014198624278) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10330573028833030774806) (lf 7527046288075924013086) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622839) (lf 1071945231396356108) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 135251876560946) (lf 1761367) (lf 1761367)) (node (lf 1144050661371592886) (lf 8707664928194223816730) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1318945) (lf 7896107278036934131756) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 1157522971104264218) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 7231862344203410636812) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099197104318) (lf 8781713118765142343716) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7315365933) (lf 8855337977568157040698) (lf 7315365933) (lf 7315365933)) (node (lf 1663051) (lf 1157536168062566468) (lf 1663051) (lf 1663051)) (node (lf 1827025) (lf 6125057700878335901710) (lf 1827025) (lf 1827025)) (node (lf 3490121) (lf 9224317900536851087428) (lf 3490121) (lf 3490121)))) (node (node (node (lf 113811198713999) (lf 7379409283991684235292) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443154611) (lf 11140382753) (lf 16443154611) (lf 16443154611)) (node (lf 7583965257) (lf 111060741341206) (lf 7583965257) (lf 7583965257)) (node (lf 62129722695729) (lf 7453232285785140805654) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 261225272941174794) (lf 9150422816960100646942) (lf 261225272941174794) (lf 261225272941174794)) (node (lf 3959840795) (lf 1157522970298957838) (lf 3959840795) (lf 3959840795)) (node (lf 135804653068439) (lf 137452510462026) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302812229816) (lf 9076843004048964386842) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 28589986979844) (lf 9372062976718496792620) (lf 28589986979844) (lf 28589986979844)) (node (lf 1564857) (lf 1157562553523453978) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 9076545758776975998988) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 9224173768856100552742) (lf 3514795) (lf 3514795))) (node (node (lf 8707709976289488437388) (lf 9372062984415078187066) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162635) (lf 1157555959674814538) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908901) (lf 8707610878401625505806) (lf 1908901) (lf 1908901)) (node (lf 3490145) (lf 9002956974950468698186) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1237135) (lf 3441021) (lf 9076861061328427384936) (lf 1237135)) (node (lf 3288719377) (lf 9371900864724097204300) (lf 3288719377) (lf 3288719377)) (node (lf 114912724033677) (lf 1126029660020228204) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803273) (lf 7748542316153569624078) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14295670937) (lf 6863008536317934354460) (lf 14295670937) (lf 14295670937)) (node (lf 101717107957927) (lf 17248927854) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410953392339) (lf 91270471270436) (lf 120410953392339) (lf 120410953392339)) (node (lf 68177774944308) (lf 8781559988681230073878) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 12684861595) (lf 9371765736944066543656) (lf 12684861595) (lf 12684861595)) (node (lf 4094124061) (lf 1125988427059118094) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 137455463252086) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 8560090981101837107236) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 57727112241189) (lf 9150666020136072118318) (lf 57727112241189) (lf 57727112241189)) (node (lf 46184589230149) (lf 1125990077601628196) (lf 46184589230149) (lf 46184589230149)) (node (lf 8523604059) (lf 9003056020057410568204) (lf 8523604059) (lf 8523604059)) (node (lf 3359007) (lf 8781532982476628590642) (lf 3359007) (lf 3359007)))) (node (node (node (lf 24740957921293) (lf 7526983229984559317008) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686377) (lf 9150666041026793046100) (lf 16174686377) (lf 16174686377)) (node (lf 7449731147) (lf 107761535320076) (lf 7449731147) (lf 7449731147)) (node (lf 16175177901) (lf 9224416950041839468558) (lf 16175177901) (lf 16175177901))) (node (node (lf 100615985504407) (lf 8043708243428550230044) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655849) (lf 747686058225090572) (lf 3825655849) (lf 3825655849)) (node (lf 14564368595) (lf 129753513033766) (lf 14564368595) (lf 14564368595)) (node (lf 69826975031351) (lf 9224110711864247484442) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572614550765582) (lf 9372026945722454507560) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341815) (lf 1157554856673509398) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 7453160222693544607756) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243663455) (lf 9002920925262728740900) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 3959808045) (lf 9150422830154240180278) (lf 3959808045) (lf 3959808045)) (node (lf 5436416069) (lf 1157560355305472038) (lf 5436416069) (lf 5436416069)) (node (lf 17114587295) (lf 6051225688587089690638) (lf 17114587295) (lf 17114587295)) (node (lf 3391803) (lf 9224434984231558283314) (lf 3391803) (lf 3391803)))) (node (node (node (lf 25840603766799) (lf 6862963498122637312024) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325524299827) (lf 141302814277665) (lf 64325524299827) (lf 64325524299827)) (node (lf 999913480378728590) (lf 115458251046926) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69276682272814) (lf 6567779563046216957974) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 14563877015) (lf 6862999530218191224862) (lf 14563877015) (lf 14563877015)) (node (lf 12416524441) (lf 1125988426924900364) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907539) (lf 127556503011396) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 8707745992987516633114) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270353) (lf 9298077842039919706156) (lf 270353) (lf 270353)) (node (lf 17114325175) (lf 945840589646340122) (lf 17114325175) (lf 17114325175)) (node (lf 122610245001371) (lf 8707601870102859120652) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056893) (lf 9003083054849314373668) (lf 1056893) (lf 1056893))) (node (node (lf 97318390243469) (lf 8043699252721969889338) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033081278475) (lf 1062957275004371012) (lf 50033081278475) (lf 50033081278475)) (node (lf 1810641) (lf 7748371179367729233934) (lf 1810641) (lf 1810641)) (node (lf 3539277) (lf 9076843027138708570180) (lf 3539277) (lf 3539277)))) (node (node (node (lf 927837191354318991) (lf 7895918118056491204636) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443154597) (lf 11946434610) (lf 16443154597) (lf 16443154597)) (node (lf 14027448521) (lf 130851950936086) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107241) (lf 8781397859094644441110) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 102815008792731) (lf 9150485867354883948574) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 909805195020738574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004270019068054) (lf 134154512400466) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69827377979483) (lf 9003083049351756234778) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12148088997) (lf 9150404811357684154414) (lf 12148088997) (lf 12148088997)) (node (lf 1548473) (lf 801730896981164065) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 8707664920497642422284) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 8781532975879558823974) (lf 3440913) (lf 3440913))) (node (node (lf 4228243495) (lf 9150512912042392404040) (lf 4228243495) (lf 4228243495)) (node (lf 59928551710733) (lf 1157562556744679498) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007237) (lf 7231925395697705566222) (lf 2007237) (lf 2007237)) (node (lf 3408241) (lf 8781695125257353756746) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1812045835) (lf 3359103) (lf 9076870070726705397868) (lf 1812045835)) (node (lf 7583703085) (lf 9372026965513663807564) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629901) (lf 1126030759531855982) (lf 130306960629901) (lf 130306960629901)) (node (lf 1117024664621220008) (lf 9002920913168100835342) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 14228553880) (lf 7527109337371195686940) (lf 14228553880) (lf 14228553880)) (node (lf 105015642841255) (lf 17248993398) (lf 105015642841255) (lf 105015642841255)) (node (lf 14631485651) (lf 115459727441956) (lf 14631485651) (lf 14631485651)) (node (lf 139104933028021) (lf 8560235088593331830806) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8117414157133615939724) (lf 7896107275837910876200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 738678859641421846) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 7231763265011608305676) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419772) (lf 9076599815166644076580) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10920940896786848227366) (lf 7896026217641687826484) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 117111747322053) (lf 882796790993436705) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 9076861010750892507148) (lf 8523604047) (lf 8523604047)) (node (lf 3424553) (lf 7748542335944778924082) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42334217805837) (lf 8043618164838932889616) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439284441139) (lf 9150666042126304673878) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556239) (lf 129751768203276) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484301) (lf 9224434964440348983310) (lf 16980484301) (lf 16980484301))) (node (node (lf 118209782161559) (lf 9150566931048665137180) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 1157532865769537548) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 137450094542886) (lf 134704470319301) (lf 134704470319301)) (node (lf 65978684325942) (lf 8560036932408750424090) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 105014032031887) (lf 9371729710346070769708) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309039) (lf 1157559254720086038) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357961242) (lf 6125012663782550487052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186097745982) (lf 8707809048879858073636) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3892690988) (lf 9371900852629469298742) (lf 3892690988) (lf 3892690988)) (node (lf 7047159881) (lf 1044932978742722610) (lf 7047159881) (lf 7047159881)) (node (lf 761945) (lf 7453178238191565750286) (lf 761945) (lf 761945)) (node (lf 3375425) (lf 8781560013969997512772) (lf 3375425) (lf 3375425)))) (node (node (node (lf 43433863667727) (lf 9372026936926361485336) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136882) (lf 10805673996) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1071978770998050958) (lf 134149948997646) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140203773255855) (lf 8560027923010472411158) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 17044376608779) (lf 9371765731446508404766) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094124083) (lf 738678859104550926) (lf 4094124083) (lf 4094124083)) (node (lf 6376054807) (lf 135253084520516) (lf 6376054807) (lf 6376054807)) (node (lf 66528440295481) (lf 8560235090792355086362) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1319057) (lf 9371873825534146887724) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 1044923634571608090) (lf 516153) (lf 516153)) (node (lf 138003407855771) (lf 9224110704167666089996) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 9224480012531250675748) (lf 2105597) (lf 2105597))) (node (node (lf 130304812884133) (lf 8043735281518988918842) (lf 130304812884133) (lf 130304812884133)) (node (lf 49483258355722) (lf 1157555959272161348) (lf 49483258355722) (lf 49483258355722)) (node (lf 2105561) (lf 9002749776382260445198) (lf 2105561) (lf 2105561)) (node (lf 3424599) (lf 9076861041537218084932) (lf 3424599) (lf 3424599)))) (node (node (node (lf 82209907429036952849072140) (lf 9297870667660967264284) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796951) (lf 13556596769) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948557) (lf 90170288537626) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074417) (lf 7453286328980669349910) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102265185861787) (lf 8043708244528061857822) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015911276699) (lf 945833992576573454) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401673) (lf 130857453863016) (lf 5973401673) (lf 5973401673)) (node (lf 69277555056730) (lf 7231871364596804927524) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 30239724216359) (lf 9297996778346138517550) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515697) (lf 1157532867380150308) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 8707745985290935238668) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 8707809049979369701414) (lf 3375385) (lf 3375385))) (node (node (lf 61026049777679) (lf 9150539933640156676168) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 1157559258746617938) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 8707664921597154050062) (lf 1908841) (lf 1908841)) (node (lf 3506545) (lf 9076861044835752968266) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 122891) (lf 3473791) (lf 9224480052113669275756) (lf 122891)) (node (lf 11879702701) (lf 8855392031758801862734) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 1126035157578367094) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 8707809036785230168078) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650343447) (lf 8043618171436002656284) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 639588121557712908) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327672045651) (lf 134151425392676) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549845) (lf 8781713111068560949270) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882915351) (lf 9298077839840896450600) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107381) (lf 1157522970835828758) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 8707502790911056789516) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 8707745998485074772004) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 128104447402149) (lf 9371864822732938641460) (lf 128104447402149) (lf 128104447402149)) (node (lf 116561924391109) (lf 1157540564095877158) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070927) (lf 6051207674188580175886) (lf 14967070927) (lf 14967070927)) (node (lf 3359023) (lf 9224281861844227407922) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112711552868493) (lf 9372026932528314974224) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816619602099) (lf 9372026973210245202010) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967755) (lf 137448349712396) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063399170220) (lf 9076897040647423164430) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14429905047) (lf 9372062967922403770396) (lf 14429905047) (lf 14429905047)) (node (lf 8120639513) (lf 1157540562351046668) (lf 8120639513) (lf 8120639513)) (node (lf 16443449557) (lf 127555295051826) (lf 16443449557) (lf 16443449557)) (node (lf 136905775308983) (lf 9224119719063502241818) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8191075032088930599054) (lf 8043618180232095678508) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 1157515274522755098) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439131) (lf 8781343810401557757964) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578824383) (lf 8781695104366632828964) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1417261) (lf 9372062982216054931510) (lf 1417261) (lf 1417261)) (node (lf 127557309112516) (lf 1157559256599134258) (lf 127557309112516) (lf 127557309112516)) (node (lf 1056849) (lf 8781343811501069385742) (lf 1056849) (lf 1056849)) (node (lf 3506497) (lf 8707809066472044118084) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10671497359) (lf 6420178592157042720796) (lf 10671497359) (lf 10671497359)) (node (lf 103915996995749) (lf 10335035418) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436465169) (lf 90170020102166) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788145326) (lf 9076536757075279380502) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 32437673615371) (lf 7822257243650597011486) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341811) (lf 747675612126429198) (lf 4228341811) (lf 4228341811)) (node (lf 119311441748119) (lf 129755928952906) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554793) (lf 9224317877447106904090) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29139809902597) (lf 9371909854331165917228) (lf 29139809902597) (lf 29139809902597)) (node (lf 499761) (lf 1157555956453589018) (lf 499761) (lf 499761)) (node (lf 9224371956933029675162) (lf 7748380185467472363532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 8707664934791293583398) (lf 3416479) (lf 3416479))) (node (node (lf 1062952877965025444) (lf 9298140900131284402234) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13826097355) (lf 1126007669787672644) (lf 13826097355) (lf 13826097355)) (node (lf 9445732885817342951584) (lf 7231871352502177021966) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375457) (lf 9224471022924181962820) (lf 3375457) (lf 3375457)))) (node (node (node (lf 114908697059469) (lf 6862963500321660567580) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638307680295) (lf 17248698450) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948497) (lf 111061009776666) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464106941382832) (lf 7453367393773962166294) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 119859250970779) (lf 9150566932148176764958) (lf 119859250970779) (lf 119859250970779)) (node (lf 855787295844221082) (lf 1157552657113350158) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901717) (lf 130857722298476) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 8707610890496253411364) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3624255527) (lf 9150485876150976970798) (lf 3624255527) (lf 3624255527)) (node (lf 2105521) (lf 1157540563961659428) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 9224254819355742208012) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 8781695105466144456742) (lf 3490073) (lf 3490073))) (node (node (lf 131404458746023) (lf 9298239987019668127816) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323595) (lf 1157555961688080488) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 7453367389375915655182) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424633) (lf 8707908153360427843666) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 4630618117) (lf 3375485) (lf 9076870056433054236754) (lf 4630618117)) (node (lf 8781505959783715618958) (lf 8855365009061525962828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629963) (lf 1157555961956515948) (lf 130306960629963) (lf 130306960629963)) (node (lf 16712016073) (lf 9002893891570336563214) (lf 16712016073) (lf 16712016073))) (node (node (lf 936845490254913676) (lf 8043564128240474112028) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 65425170161703) (lf 15839010924) (lf 65425170161703) (lf 65425170161703)) (node (lf 5772050515) (lf 134150754304026) (lf 5772050515) (lf 5772050515)) (node (lf 66528305913909) (lf 7748542320551616135190) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127663781805736280076) (lf 8855211866882985787432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126004372998078618) (lf 1157559254183215118) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564384981) (lf 137454926381166) (lf 14564384981) (lf 14564384981)) (node (lf 138555311210682) (lf 7231925407792333471780) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 100067236446375) (lf 8855392014166615818286) (lf 100067236446375) (lf 100067236446375)) (node (lf 42336097181701) (lf 1157555957124677668) (lf 42336097181701) (lf 42336097181701)) (node (lf 14832738461) (lf 8707809035685718540300) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 7453367409167124955186) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155085) (lf 8043483056850111528976) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 9372081009808703979598) (lf 11879686289) (lf 11879686289)) (node (lf 61028331806795) (lf 90169349013516) (lf 61028331806795) (lf 61028331806795)) (node (lf 68177036410924) (lf 8781695092272004923406) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 47282624069655) (lf 8043681221830785957916) (lf 47282624069655) (lf 47282624069655)) (node (lf 9076653869361651925142) (lf 1157509776025010188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262711230532) (lf 111061815083046) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827109511255) (lf 8560027925209495666714) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664234464075638292494) (lf 8855401018067335692328) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12685058205) (lf 1044923634303172630) (lf 12685058205) (lf 12685058205)) (node (lf 52232909840411) (lf 6051207673089068548108) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445872510601273245884) (lf 7748542328248197529636) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1044936279962468516) (lf 7896044233139708969014) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 704584) (lf 1098969576328445985) (lf 704584) (lf 704584)) (node (lf 14967038111) (lf 8707538820807587446798) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 8781695112063214223410) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112161730035853) (lf 8043483061248158040088) (lf 112161730035853) (lf 112161730035853)) (node (lf 12483739827) (lf 9372081032898448162936) (lf 12483739827) (lf 12483739827)) (node (lf 131405532717199) (lf 97866064740366) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 9076491721079005593622) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330573028833030774806) (lf 8043555122140730982430) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416622761) (lf 1157555955514064908) (lf 12416622761) (lf 12416622761)) (node (lf 5973401683) (lf 137450899849266) (lf 5973401683) (lf 5973401683)) (node (lf 136356019486902) (lf 7453367395972985421850) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 270367) (lf 7600977387255553949740) (lf 270367) (lf 270367)) (node (lf 17114325179) (lf 882794047985975322) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356819) (lf 7453223273088327909388) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881518900173848766) (lf 9003074047650059616292) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7315234829) (lf 9150485882748046737466) (lf 7315234829) (lf 7315234829)) (node (lf 50033081294923) (lf 945863684692525124) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105567) (lf 6567779558648170446862) (lf 2105567) (lf 2105567)) (node (lf 3391821) (lf 8707908145663846449220) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11745353871) (lf 7526983236581629083676) (lf 11745353871) (lf 11745353871)) (node (lf 12416622757) (lf 11141390374) (lf 12416622757) (lf 12416622757)) (node (lf 5436416017) (lf 115458787917846) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991998988336) (lf 7748380190965030502422) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 405340461017030666) (lf 9297996769550045495326) (lf 405340461017030666) (lf 405340461017030666)) (node (lf 8254873651) (lf 882783596853862414) (lf 8254873651) (lf 8254873651)) (node (lf 1108007568621101266) (lf 127557442535506) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302006923448) (lf 8781713113267584204826) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 28590255415300) (lf 9372080991117006307372) (lf 28590255415300) (lf 28590255415300)) (node (lf 1564849) (lf 747687700647411745) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 7231925394598193938444) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 7748515307749944885286) (lf 3547567) (lf 3547567))) (node (node (lf 1433647) (lf 8855355999663247949896) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 1157559258209747018) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007277) (lf 8781397854696597929998) (lf 2007277) (lf 2007277)) (node (lf 3514795) (lf 9076743951245441122378) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1368207) (lf 3473789) (lf 9224435013918372233320) (lf 1368207)) (node (lf 7583703087) (lf 8855401037858544992332) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323533) (lf 1157562559026380908) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803241) (lf 8560199055398266290190) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14295670941) (lf 8043600157037493141532) (lf 14295670941) (lf 14295670941)) (node (lf 101717107957911) (lf 16375881844) (lf 101717107957911) (lf 101717107957911)) (node (lf 119861130461395) (lf 97867541135396) (lf 119861130461395) (lf 119861130461395)) (node (lf 65978550091828) (lf 9002920917566147346454) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 121506572230797) (lf 8043618178033072422952) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107771) (lf 1157562552718147598) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 5682236762817187397644) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084797) (lf 8707664933691781955620) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727649128487) (lf 9298239972726016966702) (lf 57727649128487) (lf 57727649128487)) (node (lf 41786274258948) (lf 1157562554194542628) (lf 41786274258948) (lf 41786274258948)) (node (lf 6376087583) (lf 9076842996352382992396) (lf 6376087583) (lf 6376087583)) (node (lf 3408159) (lf 9002893911361545863218) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42333143965709) (lf 8043492064049366286352) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 9298239993616737894484) (lf 16174686353) (lf 16174686353)) (node (lf 5302214671) (lf 111060070252556) (lf 5302214671) (lf 5302214671)) (node (lf 139104396091597) (lf 8781713106670514438158) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118208171548823) (lf 8043735265026314502172) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 801729253753634828) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785989) (lf 130853024677926) (lf 121510330785989) (lf 121510330785989)) (node (lf 69277286588502) (lf 6567788572444494970906) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 87421577519247) (lf 7600842279266732589100) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 1071945232067444758) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694811) (lf 8559964867118130970636) (lf 67626072694811) (lf 67626072694811)) (node (lf 69826975227999) (lf 9076707901557701165092) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3154485259) (lf 9298059833138968330294) (lf 3154485259) (lf 3154485259)) (node (lf 5973286981) (lf 882803394304573490) (lf 5973286981) (lf 5973286981)) (node (lf 778333) (lf 6125012664882062114830) (lf 778333) (lf 778333)) (node (lf 3440955) (lf 7748542345840383574084) (lf 3440955) (lf 3440955)))) (node (node (node (lf 43432789811215) (lf 9371765728147973521432) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412517) (lf 141303619682337) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071971074416656526) (lf 127552879132686) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 140203907735759) (lf 7231862349700968775702) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14564139161) (lf 8043591150937750011934) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 1157507577135939598) (lf 16711622825) (lf 16711622825)) (node (lf 7986667603) (lf 129755526299716) (lf 7986667603) (lf 7986667603)) (node (lf 66528440393817) (lf 8781532969282489057306) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319071) (lf 9371864818334892130348) (lf 1319071) (lf 1319071)) (node (lf 12819226783) (lf 945844442769276954) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356763) (lf 8781388846397831544844) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056889) (lf 9224443983734231646244) (lf 1056889) (lf 1056889))) (node (node (lf 130304007577765) (lf 8043708259921224646714) (lf 130304007577765) (lf 130304007577765)) (node (lf 49483258363979) (lf 1157554859760517188) (lf 49483258363979) (lf 49483258363979)) (node (lf 2105565) (lf 8560027918612425900046) (lf 2105565) (lf 2105565)) (node (lf 3457359) (lf 9224416979728653418564) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187857) (lf 8043492070646436053020) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 13153894433) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948559) (lf 134150485868566) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107217) (lf 9002758787979561713686) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120407194837147) (lf 8043699237328807100446) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399648923) (lf 909815644944941070) (lf 103916399648923) (lf 103916399648923)) (node (lf 1108007568621101206) (lf 135254024044626) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 69827377979451) (lf 9076897047244492931098) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12148121765) (lf 7600896323561772761134) (lf 12148121765) (lf 12148121765)) (node (lf 1548465) (lf 801730902282879012) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 7453367388276404027404) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 9224254833649393369126) (lf 3457297) (lf 3457297))) (node (node (lf 3154436111) (lf 9371873840927309676616) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162629) (lf 1157552661676752978) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007205) (lf 7453286324582622838798) (lf 2007205) (lf 2007205)) (node (lf 3441009) (lf 9003056054142271029322) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 106507) (lf 3383707) (lf 9224444023316650246252) (lf 106507)) (node (lf 3288670225) (lf 9298276018015710412876) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132676) (lf 1157562559160598638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 9076707889463073259534) (lf 1941613) (lf 1941613))) (node (node (lf 14228553884) (lf 7600896313666168111132) (lf 14228553884) (lf 14228553884)) (node (lf 135802505322675) (lf 16778535034) (lf 135802505322675) (lf 135802505322675)) (node (lf 1744981) (lf 127554355527716) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 8781596017478249103382) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 9298059825442386935848) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 747680004065992726) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 7453124193896525578252) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 9224173767756588924964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10920940896786848227364) (lf 9371765743541136310324) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 13758963909) (lf 882796797234806822) (lf 13758963909) (lf 13758963909)) (node (lf 6375989279) (lf 9003083041655174840332) (lf 6375989279) (lf 6375989279)) (node (lf 3457321) (lf 8560199075189475590194) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2804103272981491433476) (lf 9150485859658302554128) (lf 2804103272981491433476) (lf 2804103272981491433476)) (node (lf 3624304691) (lf 9372026971011221946454) (lf 3624304691) (lf 3624304691)) (node (lf 6375989263) (lf 130851279847436) (lf 6375989263) (lf 6375989263)) (node (lf 16980484269) (lf 9003083042754686468110) (lf 16980484269) (lf 16980484269))) (node (node (lf 12282224791) (lf 9298140883638609985564) (lf 12282224791) (lf 12282224791)) (node (lf 8120639541) (lf 909804095509110796) (lf 8120639541) (lf 8120639541)) (node (lf 14295916741) (lf 107764085456946) (lf 14295916741) (lf 14295916741)) (node (lf 69277219209270) (lf 8707610884998695272474) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 122606218076303) (lf 9371765739143089799212) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309023) (lf 1157560354231730198) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357895706) (lf 7231817308207136849932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711701987074490430) (lf 9002956954059747770404) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3087368202) (lf 8855401025763917086774) (lf 3087368202) (lf 3087368202)) (node (lf 12101532535098593321028) (lf 1157552659529269298) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 761937) (lf 7748326143371455447054) (lf 761937) (lf 761937)) (node (lf 3408193) (lf 9002920942854914785348) (lf 3408193) (lf 3408193)))) (node (node (node (lf 207182076607324170) (lf 9372062965723380514840) (lf 207182076607324170) (lf 207182076607324170)) (node (lf 11363716799950966136868) (lf 17248124940) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465229) (lf 135249460641806) (lf 5436465229) (lf 5436465229)) (node (lf 139654084813006) (lf 8707601875600417259542) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 32437673631771) (lf 7379535385880762466334) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064487963) (lf 738668412871671822) (lf 33539064487963) (lf 33539064487963)) (node (lf 7986667543) (lf 137452107808836) (lf 7986667543) (lf 7986667543)) (node (lf 113643749955258445950812216) (lf 8707809043382299934746) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1351717) (lf 8855401020266358947884) (lf 1351717) (lf 1351717)) (node (lf 516145) (lf 1157552657918656538) (lf 516145) (lf 516145)) (node (lf 138003407790235) (lf 6567788564747913576460) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105593) (lf 7231925408891845099558) (lf 2105593) (lf 2105593))) (node (node (lf 130303739076749) (lf 8043744288718243676218) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410416455883) (lf 1098986072023400516) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777825) (lf 9076536752677232869390) (lf 1777825) (lf 1777825)) (node (lf 3539287) (lf 9224434994127162933316) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10035389090458612408334) (lf 9371657643955939688476) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 65424767508531) (lf 13557309514) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027432081) (lf 91269800181786) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 7748434234160559046678) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119857371906203) (lf 8043735266125826129950) (lf 119857371906203) (lf 119857371906203)) (node (lf 138001528610995) (lf 945844441963970574) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901719) (lf 134155988795496) (lf 8120901719) (lf 8120901719)) (node (lf 69277555056698) (lf 7453232293481722200100) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 29689901285415) (lf 9371783754641110941742) (lf 29689901285415) (lf 29689901285415)) (node (lf 1515681) (lf 909817289648668705) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 8781532961585907662860) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 8781596026274342125606) (lf 3408153) (lf 3408153))) (node (node (lf 91277957943850287122137102) (lf 9298113886230101524552) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 1157560358258262098) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 8781451897892126474254) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539313) (lf 9224434997425697816650) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 5033287691) (lf 3506559) (lf 5033287691) (lf 5033287691)) (node (lf 11879702697) (lf 9150666037728258162766) (lf 11879702697) (lf 11879702697)) (node (lf 8707854107422429315212) (lf 1157562559697469558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 8781596013080202592270) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836387863) (lf 8855274910680699322396) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 1157503178955145228) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135158341) (lf 135250937036836) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549813) (lf 9076897045045469675542) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636696870927) (lf 9371864816135868874792) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107373) (lf 882794047717539862) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278219) (lf 8781289767206029213708) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131228) (lf 8781532974780047196196) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 128104984289447) (lf 7822347327737772490804) (lf 128104984289447) (lf 128104984289447)) (node (lf 5839118409) (lf 1044926379994693665) (lf 5839118409) (lf 5839118409)) (node (lf 17114587355) (lf 7231799294908138962958) (lf 17114587355) (lf 17114587355)) (node (lf 3457327) (lf 8560235103986494619698) (lf 3457327) (lf 3457327)))) (node (node (node (lf 112711552966797) (lf 9372062961325334003728) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266796671155) (lf 9372063002007264231514) (lf 102266796671155) (lf 102266796671155)) (node (lf 114912858300559) (lf 82472901722126) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 9224470993237368012814) (lf 1957999) (lf 1957999))) (node (node (lf 963870386419859607) (lf 6862945487022662680606) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639157) (lf 1044923633632083980) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 129754318340146) (lf 14832804037) (lf 14832804037)) (node (lf 140204310192311) (lf 7231925402294775332890) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191210140627843104918) (lf 8855274919476792344620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 747682203089248282) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139083) (lf 9002704739286475030540) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204310388959) (lf 9003056033251550101540) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7315267629) (lf 9372080996614564446262) (lf 7315267629) (lf 7315267629)) (node (lf 127557845983428) (lf 1157560356110778418) (lf 127557845983428) (lf 127557845983428)) (node (lf 106390194915959185433296928) (lf 9002704740385986658318) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522881) (lf 8781596042767016542276) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11745239183) (lf 6641539521041959993372) (lf 11745239183) (lf 11745239183)) (node (lf 12685058227) (lf 10805788698) (lf 12685058227) (lf 12685058227)) (node (lf 5436448841) (lf 91269531746326) (lf 5436448841) (lf 5436448841)) (node (lf 139654017433774) (lf 9224110709665224228886) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 50029859659787) (lf 7896044219945569435678) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341787) (lf 801718802353233934) (lf 4228341787) (lf 4228341787)) (node (lf 135804653068499) (lf 130855440597066) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554777) (lf 8707908122574102265882) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 29140078338053) (lf 9298140892434703007788) (lf 29140078338053) (lf 29140078338053)) (node (lf 466993) (lf 1157559254988521498) (lf 466993) (lf 466993)) (node (lf 9224371956933029609626) (lf 8560036924712169029644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 8781451911086266007590) (lf 3449251) (lf 3449251))) (node (node (lf 1062946280693858444) (lf 9371927876426256826426) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14631403723) (lf 1157562556342026308) (lf 14631403723) (lf 14631403723)) (node (lf 1941737) (lf 7453232281387094294542) (lf 1941737) (lf 1941737)) (node (lf 3408225) (lf 9224480030123436720196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 114910844559503) (lf 7527046286976412385308) (lf 114910844559503) (lf 114910844559503)) (node (lf 65425170161715) (lf 15570108449) (lf 65425170161715) (lf 65425170161715)) (node (lf 8855378520966094717072) (lf 115459056353306) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818463007429755056) (lf 7748515298953851863062) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1286173) (lf 9298140884738121613342) (lf 1286173) (lf 1286173)) (node (lf 1126004373065261234) (lf 1062938032275816462) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973385241) (lf 134156257230956) (lf 5973385241) (lf 5973385241)) (node (lf 140204578660539) (lf 8781397866791225835556) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100617059377319) (lf 9371846805035894243374) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 1157552658589745188) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 8560199054298754662412) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 9003056034351061729318) (lf 3522841) (lf 3522841))) (node (node (lf 131404458745999) (lf 9372026963314640552008) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082829) (lf 1157559260223012968) (lf 114912724082829) (lf 114912724082829)) (node (lf 65978214719528) (lf 7748515294555805351950) (lf 65978214719528) (lf 65978214719528)) (node (lf 3449251) (lf 8781695129655400267858) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p36020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fec30d8619126e26cc8828421004e00f401f88331122041c15e82b7109e447e0468996a20b13044dac7530eb226ec3ab89bd121a26c42fb89b491ab178c2f68bfe820f1d543a989bf063615dc3ac89bb08d2086c0a68757137a1d241bf86db0ff61ff43ae875f0f061db43f0810700ea16fc06981210096438446a490d8ea61d5c4de8759137617642ea837d06f244142fa85f9121a0f0c2f881aaa23b01e488dc76d22331d7c3bc80c8a20b29343a9875913761d544df85d90b9e446c30d8619126e26cc88e91190842009c01e803f106622440a6821b0aee0c6c882876b0eba1e0c084511d8ea61d5c4de89b5936a1d544df8683150a17845485105804e00f4419814d2209446e5268a88a23329343a9875913761d544df839513661864544510588d201e2526c7530eae26f43aa89bf0e920de41b9836b0c2e44142f585df0bce1b0c5268c0117fe1b4434186850d9e26d44cb808f04de02344488247109e15dc18d80c90eee1d743c18809020a1c6406986eb0605445e0a580c8a22b086c234866aa2270c5438d5111863615dc36d871b221f1fec886c80b1011442e34184fd0ade1b6c3e5c4a50f961fea884c0090725441e28e84c5092944163a9875913761d5c4de85f7136217d4881c5d90baa0f02880c7670efd43fe0069084a1fb041487dc7830eba1ddc06450f98aee042287bc009071d2e0e56181c1170543d617d8246a1e7007c1e84ba997121d643a9837d06f2068c5d4818d125943c660381f1174543be17d80f4a1db1b0c60550eb850205f2874c37d06d600440068200a1cf1d4c2d485dca1cb183c37450e3844a05a40d04883a1c60c3c1858882a1c721f418c88a2a1ab11cc86a50b9a1720422860c5c70ea64302870c36b0b8e050286ec5bf21ba1cca86fc5bf0e6e437685a87dca1a705442bf90d286931e9412b421f8692087c0bf8200a1b705441908341070143661ca8096a1af08740f050d5872a0eea869c59d0bb919fe3ac84790cfd43460c081a0a19f2acc55a8380a19b1d6433f50cb8f6e0d82864c271046d431e331864aa18b0f5c22650b7a16e0d82861c1690355430632c8452a17f09141514781a16a1e0285ec7670fd142ee3af87fca17316fc3c1880b0fbd1f960a88587007e04523e5c80b0fa11e6e3b287e50b7d072e18c81ca87f3170c22641cb8ae6187c0e583f90f361f9c3e550b78f6a42d640b8814a1672dd45b98380a16317ac0f050af898209ba856c2f7052a091a855c6130dd142a65558aa90701429e5c68b8f070142960a990850baa0e02851c10904ae1e14850c7ff0f4d427e0b4909d864a09ba84dc5eb213317c420b413b829e04ea84bc3950785425639e8658a1270b0c048509186820bf2845c0912116025a847c6750cb542361308244a117144c842508984c20242843c1530a2e0342842c15301a1420e1a18302a103053c1a2813aa0ff0c6c83b507d84c2090a83dc7390d9141e640b87aa8e6f1d2c39b50778e9a15dc1b081090f6e41d64058782a0e71d44334907186c21fc43f987baa0df1d343a88622a0db12dc249506b800203aa834c5bf0fb2205c3ee506783de05e2832c7590eaa1d4c51386431441241e0b987590ea60df41b589070cae19640358200a0c70074822c1ef037540de2fe83a6a063108c1ea49878eb21d5c4c3502d8846407e26283a896af04640754b3d885e0f524c6c3ab0749261e2fd85fd1469242e26783a8920f1d543a989070e0124260048166920f1d543a9851d1212242c38182d3120e2d745f98bd50042261c6039061182217bc81b498797e62f542f38981a0c23042483c17305a6241c5a98021203e06ea483c17306d60df410182d30b9e171c2ad87590baa241c26189810bca17ac0f8902316be2d6c5a48b57093e198c4c34981930226348118b3c931b07c43ac8755036a06f40e0863d0816408c5534981a062408c8168b3d1267070c0da490785a617842f385ef20460dcc1be81dd06f205cc0d1875916b62cf44838b5692171d543a9870305a6178c485904517f9242e16985e920620b4c2f883730bd20df40ee817306d6080c4858b5d004240da485c5e306f20df40b985f103461d643ab866303e2263448589330bfa26041cb897a920f06340e18663120d418624f8488a06340c45ad505f899e122a82ec2e520a1416e0f881b6a0b30bf438150579832127c5ed49098eaa1d4c2a889090e0541560c6817aa0a70a0459b5051850608ea827c24f0471413625b8096a09706f40dc4b4b87c6263a4c8c6ad1321263e01283d292671d643aa898f126524261698b4b12114126011904787ce0f4a5a5c1f1204606ec0128b4aa08b408c5ab49098a3a1d643aa8be5004a24242f485eb0bbe2f545c38bfd001206340b183d3037a0f8c31e490997ca009428e87570ea6301c48486c1091a0f4c2ec85d507c60f9c5ea85e320870f041ce4909980e00940b9875706fa0de41b98c1307a60f9c5ea85f10bda178c0ee8b87034630445fe81c30d9a06344845041804640fe21683d4a07b091c81dc27102f940e6172823a931f1d643aa861d0c3e263a499c9330c3224c281bd023206b06e4819c1c3170d40c68118c06a05f071c0dc502d83e22d72815c025037540a601081baa04f1b0414e84e8a04b10b41d45023804240860f881baa03f2fcc0f88b9c8433119410c85fb0cd1) (ReplayFast.packedGroup 6 0x173c1bf837d06e6106408a80d306921d8404183e1144a20fc07780f1120a27942cb804f066216fc09587f18f1a1f723b0c7530eae1d6452187490bb2171c1bf836b07ae28fc3c5883f0436114c31f86670fe21d843f185bf0b12163c51c89050172050a1a4c00f133a177c1a4478b8bb20dfc1be878a88b71d4c3ab8759148617641bf837d08b611a45428a25107e102c3c5c061010514ce3bc87ff0fc1022652787570ea617a4539856f011222f418d853301151dbe3b0876e8a671d5c3a988bd0eb2290c3a485d90baa0df41bc837306d6269448283bb214a280c05984fb08ca28e42c990b9004e1e2c29949a58baa0de4561478b8bb2173c20c87570ea6045c5d680f707ae2892299c5d90b9e10641e287570ea626944828bad144a0f5c51f80d90b1e2d24082849f0f1614cc3edc7670fb52eb63ab87530bb217541be837906e60dac1dd90a5140602cc1cf8a38934b171c1bf836b015604fa045c5e7152102263ab8753011602244d286891521293e3ab87530292052c45e885701160224527868913491e3640b878c958702ac8424a858ea61d5c3ac8a430bb2171c22d8469144a20fc030844c94e717a456189bb024a1d4c2ec85d506fa0de42f585df077229cc3418bd917fe0e142fc81ab123129ce5428a72958726ec09287590eae1d4c2ec85d514861a0c2f48bd9070a27fc2ef83b8950b1d5c3a985d90baa0e0c1c283b9140526c606489b102112936174823a94371c0c6074a19965a2ee41bc836b054e302c142810692cf2fc42678c0a909f1d643aa8753109e259c5224a1585ce08e24dfc5fd125926ee2f685e1137604941be83790bce26fc506c5ef035526fe2ec85d507861d4c48f899d0c321f0c5fd89bd8bf22462045c7570eaa022c04486a293771d543a985d90baa0eec2f087c3140926d627486c092cf18744b3484f8eb21d4c42749b386fa0de41b9836b002242924cec7590eae17542ec83bb0c2a1d4c3e18a02929f17dc542491f8eb21d5c30a8753148624b44ff85fd150922465df90531759213e30c861f12c120ce2ec837f06fa0de444881a08f4b1a1418a82550db61e9440587fa8fdf042c2ae41258ea61d5450d8125109e1d6450a87ef0c3620cc4a7490d86f20dcc85747ef91e6009c3f7884f121a178460447738ece1dca479c37d024a1d4c427875514361d6450a837303ca253c30d8b828fdf04943f7884f10651fbe092884f0ea61d5c50c875514361d6450a837d06f2253c30d8bfb0bf206ac48f4125909e1d4c3ab8a190eaa286c3ac8a15024a247c2fc87ef129e186c2f28bfa8fdf05bc3f748ab86fa0dac429c203001e08123f7c7570ea628643ac8a15024a247c2fc87551436267434285ef0bca2ffa092c7ef0ea61d5c50c8755143604943428683133a28340b4883b811e011a092c7ef004e055c3ab875314321d5450d81251076214c45580470aee0c6c0b4899d056e052485148538fde213c3a9875514361d6450a80391365049642787530eaa286c3ac8a15024a05a44a7861b04da3022092c7590ea62854234821b029a1fbc01381570eae28643aa8a1b0e92267418a82b7024a214c12b87a50f4e1d743af876b0f6e1e1403a836111e643e445548f380961d5c3aa875306fe042c04590e10d4623cc08f8b5e824b1d5c3a98a190a0a0adc3aa8a1b062a1d6450a8469043605343f7802702ae1d242e3837f06d6095c3d2875d0ed61ddc3db8075018a0d84025809b024a050c47947ef909e0df41b981e10fde1d4c3ac8a15109e1d5450d89b3929e186c2f78c088fdf1d4c3ab8a190eb228544da85f9123e26ec41d884f0eaa286c3428683133a28340b4894f0fde26ca4ddc5d906fe0df404349b58bca0dcc427837d0ea61d6450a875514362fec30d81e1129d24de2fc8a84909f24dc2f587550eb2213c31e49b3811e22aa486c7570ea628643aa8a1b0d0a1a0c486899c93631e0c4058776926f1d5c3a98a190eaa286c4d88685126e26724d8c7550eb218f40eb87570ea6286450a837d06f2177c0d5891f0bf2179c5ff49978ec21fc249bc755004e1d4c3ab8a1914361a0c486ca0d011e02344558853029215dc18d81090a0a0af487d4891801e0212427c37d06e6076a419c37d06e607723f7c0ff037a186c016804915851f0e53983b1150914063f987c286930df41bc81a8820f1d643ab87550ea61d244df89bb137a24344d884650a0217dc083884f02960af41a48937042a186c33591190fdd0d263a98757137a29343aa89bf06fa0dcc1a48685132e05bc0ee43498ea61d5c4de8107109e0af48828759137624344d885f70a0211945268755137e1d242ec85cf18121b6c30c880113661d843e183b710660e0c2104107936a1d4c3ac89bb0eae26f448689b10bee14045268755137e1d241be8373223e4444046808b132e224418a82b70db6041c3fd81e50eba055c1a45111936a1d4c3ab89bd0eaa44444df511fa20a26d43a9875913761d5c4de8a4d0eaa26fc49b861b18124446342911ea20b17848824833804e1d4c3ac89bb0eae26f448689b10bee14042328749057a1b6c3fe875f020e052c3b68891007220cc10d8078820f009c3a9875913761d5c4de890d136217dc2808755137e1d2488881070c3220cc01e89b2a20b1a044da87530eb226ec3ab89bd121a26c42fb8501149a1d544df85d90b9e)) (q (ReplayFast.packedGroup 6 0xdf40388073810e20f2038c7530eae1d6452180b5146e13dc3ef878f0eaa29142bb814900721d2403883550562041c05689030b2616fc096807314ad01c63fd87530eb201c44d18757148602d451b84f706921edc3aa8a450636052401c874906e60dac1b089bd0dae1aac08380ad12060cc44f0823d05fa034c0938a5686931d643a9835f042e084c49689610ea61d5c3ac8a430e9226f41a486da816b1d4c3ac807113461fec3db8755148a0c6c0a480390eae290c3a485d906fe0df405780b51206041c158833706c226f40468087146220f427e821704261b6c4968961069317d41a440718f6e1e3c3bb87550ea61d64522831b029200e43ab8a430e9217641bf837d056e1ff442a83c30b6213dc51b89a5015e02d44818107066e0d84096804b010620f44ce87590ea617541bc835700e204b448180af2109049e3ef878f0eaa1d4c3ac8a450aee052401c875714861d242ec837f06fa1aac08380ad1206164c2df8127009601cc041883c87871d4c3ab875914860adc3aa8a450d0a1d243fd86db133a1d543a98759148a1d5c5218685049200e42ec85cf07862cd435189bb0982179c21043c38bea1d4c3ab87591486092407f80390bb20dfc1be8379010e20f401788f30786116c00881a8878717642ea90d90785267601c8a568ffb0adc0a4850501891f963ab875305361b0a3cbc7f30f2d1e960a589b08efb0d8406387b90ef31ffc3bc40658bb20dfc1be8065010911863dc836086331d643a985d921821972044c7590ea60df41bc85e521a2196201fc2170ea61d5c3ac8a43057a14140a587490bb217543bc87950ffa031c04d83c10bea065436c81730d4a118201cc7530eae1d6452189bf10aa0af428280270eaa29141b9803f06ba0c6c18c88bb12c2042c3f28039024a20f423183f4807f1d4c3ab8759148626fc42a82bd0a0a009c3aa8a45011216dc2bb85731176049401f803b12c220f410983f582964472151c7790ffe1db2044c7530eae1d6452189bf10aa0af4282874907ea022400787c70bea0a8c36c86db0d4a1a042308a3e85471d4c3ab8759148626fc42a82bd0a0a052c0138755148a1d242ea85c706fe0de41b587fb10061d743b287830efa1d8406288bb021604fc481809f013a28dc08384e905461204119910b0f4a2466518808f13451f1e2ec85d506fa0de40d483c1123d11863ac87530baa171c1bc836b09de0aa451b80a1020d02261fa87530eae1d6452189bf10aa14140a580270e9217642ea85cf0b8e0dfc1b5814312061f1c4ce89e5013e28dc22684e909de288c3528a250112246424684b7147a105c09283c708c22f8c57990b9109e013c45d8039107924664df87550ea61d645228757148628c4049868302162d7c08c8b0681131d4c3ab8759148626fc42a82bd0a0a052c0138755148a1d2430b8089123228c2512c5d90b9e26ec2f385ed082d27963a987570eb2290c4df8855057a14140a580270eaa29143a485cf0b8e2c8c0628a3f0eee1a043ae878310121d8438b88bb0dd6042c2af8b130a6228f24cec7530eb2171c1fa836b06fe050c4818757148626fc42a82bd0a0a052c3aa8a450e92293c20289e5146e027c56780c5147e1ddc3bc86810eba1d7c4ce87b91176042c01f803b1626258441e811f04260d824f2c7530eb2171c3ab8a43137e215415e85050e92175427484ef09021a944f2868109721b5c3e58a3093cb171c2ea87530eb226fc42a84ef0d4a13a43ab8a43057a14140a580270eaa29143a489e50926246606489190eee1a145124a4f8ea61d642e3836b06fe050c48189bf10aa26ec51f809f146e27941ef4a3f8ea61d5c3ac8a43137e215415e85050296009c3aa8a45166a031434186850eee28c4512c9a30eba023c3c18761117527963a987590b8e0dac1bf814312061d54522875714861754274848d0aa628c43418b5f160e046459a47c78ea61d642e3836b06fe050c4818755148a1d5c52185d90baa163c2cb8593147a288c51b84e9089a12342a983d7146226ec3418b5f02422c1a1fac7530eae1d6452189bf10aa0af4282814b004e1d5452287490bb217542e3837f06fa0de404d8011001a03143bb87790eba1d7c3c187c70fc21d8445d810b21c2240c4f285bf0b1e165c51e8a23089a0f5c1e2812507ea0e0c1dd89ff123e1f0c501c5e5034127963a987590bb20df41bf8085107a17542e3845d08ce118c51189ff024a113420283ba937f1d4c3ac87571486269405880b3020e1b1451b86ab152926f63aa87530eb229143ab8a430d061a14518808d13451ea640b87a8934b0df41bc837306d642924cec7490bb2173c3c188090ec21c6c01389658c2e108249bc4e909a228da48cc2bd0dae032440189058fce1df245ec3b117b6133c5e442158bbe17542ec85e907761d643ab87530f8627fc501821506fa0de42f581aa90af2f842168bfc907f003c101476186360422230c7590ea6118422b8a228adf1a14889408b8eca052c3be80c881130224341808a88b71d643a9845b0bee26fa22dc7590ea626f44ff434986fa0de48614215926e2462044c5e914e615bc24b87590eae1d4c5218a4f0112215c27f809308b61d84013840b007e00ec0858965107e08541a487570ea61d242ec85c706fe43842268905144a165c02785bf00ea1dbc3f1476188b61d5c3a987490bb2) (ReplayFast.packedGroup 6 0x191c32280288f172d741758c1680a3013c02888ca824b04943ac8755140e19044a3861b14111e264bc89ef0c8627aa3bfc11900b514de3a587750efe205c3e088150fb21fa439a8537084e16fa064c149057203223c1c59f0e8d1dc64b68991131111f6141817c877f11f41178084877b0ef42e983be8ecf11ac86246698ea219a2057c153015e050a350c6a10b061c8a3b2c75505961a543724761844e07823afc31b0e3110762e085c508391d7628485a308da17723a4c5bf0fe204b238dc74f09fa16fa2b7c1290a6a1f6c3c94109829a00bc2ba81088a67052418b802d021113de25c8492894f0af428280c58b7e14cc0624089894e02243ac87570eaa1d4c2ec85d506fa0de400783bb140a1f0c5018614894f178c25344c1829a0af4282911b00ed12965838afd0d9a2c2a22dc2bb032d0dfe20280428113129c3a987550bb20df41bf8085108212943ac87570b8e0dac30a808908a6116c0c0820688b71d543a98a270052264c322845a894f1d4c3aa80290eae291c252894f140902263ac875701121852252c5d90baa0f042f183ba88b71d543a98a270eb2264c32e805116050f0e3f387708693086c23480748563123407b425783862dfa10ac1c316f907260e18b70820b1f9c3c4403f807e22e445280e110ed00fe01f88e901b2277a06ac395084101ce03982eb05ca2f02043c7670f2501ce5b282e7168901c6838866a807f036c06b890080730bac0dc4029805200e42e780710bb2085401f402980522a42038c02913762a42014c7530eb200a445d8755148a1d5c52186830d0a2462014c7550ea61d64522831b0aee1d5c5218087146201c401488550a0a0352014c07100521d543a98759148a0c6c2bb814900721d5c52187490bb2173c1be8373137a02344d181050f0a1e243af87650f4e204412b871b02ae185c0f2834880e300a4038809b00721d643a985d90b9e171c1bf836b01a604fc48180d701b2278451e855b00e621544de8a25096e2b245ec8be708320fa40924087805201c404d87550ea61d64522831b0aee1d5c52187490b9e171c1bf836b0d0613f40e480d3027e240c06c8a3d0abe156c37584810e2e20343af808683931d4c3ab8759148613f43aa8a450d0600a418d8577029200e43a485d90b9e04143c287890ebe1d943e98811094e1c6c1c18419024a26ec1f98ac881ab052415e90fc80531d643a9802900e2035451e85530ea61d6404d85d50b8e24dc53e40d58a3a171c038809b06d60dfc01480ff01ee050c03483e0805301c404d87590ea6171c1bf836b027e240c0148a3d01b2035442a87530eae1d6452182bd0a0a1d54522831b0aee052487e40d58ea61d641b585c700e2026c1bf813f120603643aa8a45063615dc0a480390e9217642e780d4807f17b421040298eaa1d4c3ac8a45063615dc0a480390e9217642e78029007e215406ac9bd020a2d7c3c489bb0eca204438d85ed12c900fe01487530eb20dac2e3807101360dfc09f89030eaa29143ab8a430b9e027c04e8a37020e035401f8a31091a1c0c2ae403f857a141418d857702921d5c3aa874906f20dac24b868316be041435182650f0600fc15340d580e21d4c3ac836b0b8e026c1bf813f1206027c3ab8a430a0a00a428e8755148a0c6c2bb814900e628c434181050f0a1d7c24580878fa61292039c7530eb20dac2e3807101360dfc09f89030eaa29143ab8a430e9217542e78505057a027c04e8a37020e1234275855d0d4a1bac03986810d0a130c4d185f1047a2432039c31b0aee1c5c88786d6807f1d7435287fb0dad00a63a9875906d6171c038809b06fe04fc4818039005200fc09283dd0f1620f40178a56805301cc3ac875300e203542ec837d06fe00e4041883d02322a7c014800280e7003c2f287c6807f1d4c3ac836b0b8e01c404d837f027e240c06b89e101aa046401c85d906fa0de41b98073101a1d7c0e4800f010e42940d0883d10aa24b401f891e839300e454f8ad9000a000a039c7530eb20dac2e3807101360dfc09f890300721d545228757148617642e7837d06e601cc30b81e5084225842f682b113461a145c481c915910ac63a9875906f20dcc137823d020e027442a89bd1366178c5d488d480e701c43aa87530eb2291418d85770eae290c3a4837906e615bc38d89a30d0209bc11e89bd020e027442a40718ea61d6401c837d06e60ac403881db12c101c63aa87530eb229142bb814900e21d743c18761007217641bf837d005a01ca1a4c41d109e049212bc685056e095a158c0710eba1e0c3aa87530eb229142bb814900721d5c52185d906fe0df4043883d06921a144d18761005a25840b4891f00721d4c3ac85d906fa0dfc043883d0eaa29142bb814900e21d743c18761005e23cc1588a310baa179484b43498eb21d4c038875d056228c440487830eaa291418d85770e921c5c38d86170dd61d4c3ac85d906fa0dfc01c8087107a1d54522831b0aee05242e785c70ec2041401780d311e6108426084b70aba2fd42978a3c85631d4c3ac85d906fa0dfc01c8087107a20243e887830eaa291418d857702921d5c52187490b9e1a0c27e871b0c2e1d84253802f070610844794127863602d62bb80ad82920422038c7530eb205243ab8a430eee01c442a8505057a0312038c37d06f20dcc1b590a500721d4c3ac85d906fe))) (q (q (ReplayFast.packedGroup 6 0x197c28e90308fff092412247ab8a5a122a3cec79d0f560a147358025099e121c24584970a3a14b475b87ff05a6248c6f2880b885e0ea23ffc1b9047207041248d610f73042c04b479d804a070c0db87ab04ee09fc0e1802503720b4c11a82d502c2082c3dc84cf0916147429189ed0d5e41bc2fc86cd0da61e7431247f38a3a1efa29bc5950a6d15be0a3856e8293052485c44a78296129a3f4c14920ed0b360a4907e819313fc06440d1859a03423f3c93700511d7e3a6875e8fc71d5c87247e18eae42aa36dc74f0db51b663a786d88e671d2c39947358e961cd2398c74b0e611b5e3a786d68e2b1d3438a4079829a01e203ac14d00e919ae3a8866a8187052c06140c78296031a38bc74d0e2d1c663a687188ccf1d4433347638fce1d8a3e2c7e70f891e463f387908f9f1fcc3e747c98fe61f223cfc7f30f3d1f563ff87d48017202c00547ad90161eb22dfc7e90b7d1f7e3f185be8fbb1f842df47bd8fbe16fa3ddc7dd0b7d0d863de83608eb71eec1b0400b8eb6002a3b1c763001528963ac87530cad04a60a381288257051c0954077829a01da096c147025902be2d380ae8ecf16743b347838ea61e0a350c7550d410d260a6834894471d4488a49d18a1e435240bc2c721c52056163909e8f831e3c832408582aa0212041c155010504560a881148287053c0a1413f829e04fa33ec7590cf919ee3ac867a8cf31d6433c42198ea20862393c7550e4d1ba63ab86e88e8f1d4c3a346e78eae1b9a372c7570dc904f60a7813c8283053c0a047458ea61d123a1c7530e851c963aa87248e471d5439147218eaa1c8238fc7550e3d0efe0aa83be8f732e7c5d0819506c21ee43cac7ff0f291efe38587068f3b0fac3ce47b58cc2108c32d479d87ca0f9c3ce87b386c216fc85e87be8f3b2e542f68ba683d7009477d8ef91de63bf40f581bb036e0b4c17281c71d423504267848b0e371474214c10b01f507ae5b38b6b004a1eac13f827703d606fc0e283610f6a1efc40b87c1102a1e743f481f7099e121c24585650a461cd4357871b08520f941e841eb850a392c13b827f16ce2dac01281b905a60b541728ea10f6637140f583610f6a1efc40b87c1102a1fa440984cf090e122c2b285230e6a1abc366871b0e2e0f9431347b3899e257c49147ab8f4608ea264c4c9197211f43d5828320a206cc22a47ab85063c9c82887a385a6279236ac6b709161ca428e8708899327442648fa51e1e06340bc81ef1bea05ec144856d801a39ea264c02509923e7c78581c3036e41540f782891be2003473b44c9804a1b5426484cd838606da264c02516da2dbc0db81bb037e07140be828704f20d843da87bf102e1f043d587e905da14b42458489131e1334264856d07ca16fa36ac02503da07bc36a81c30372288c13c828902ea05843d18df3001a39e23d1c309099e122c291852d05da1ecc3d587c1102e20843d182550d9a17fc35787510e69288e82a8cbc8dab07bc0f681e91e1a371c267848b0daa0a2451146d596de2db435b86b50daa2812511c00d1c99281639480250a3a148c384873505a620540dc8817038a280e3da836093f70d843e087be93db1ca438449d1850627444f68c9493df06b40be49eda0a20b4c14189e493d7045c07e49e5a0be14743848729099e1ada4f0c10b012e03ec24b89d38a3a12224e8c02508ab05ec11b815d0005113e22a85c5089d1dfe00d877e937f007c59e49bd902e1e724dac4c509150a8636182a1136926de3ab87530d8609c44db499d8eae1d4c2ea85c7133926ee58584d7159d26de11d883d091526ce39586fa936306344d249ad8eaa1d4c38149a78e1a2ffa4bcc7550ea625e24d2c24f02c1268e3ac87570bb217541be837903420eec30a43998bb217541cc83b8933b409c36149938bb217541cb83b893230dac1bc82a50eae17542e3889109de041c4d386a71359262e138898985a6091a4c3c6cd0d6922e63ac88b9130e17f42fc89ea930f1d643ab8a1f0bf627b24c2c55307c1260e3aa87530aa21c02483c557120d23b64768c1292fb190c60948b98eb21d5c45c49798aae1c02493c927183d25b621183a892d730042678bee922b07bc0be484f8eae213c48a4965838606e2493c4cf17f123b62678bf2909f1d5c4938987109d20de476897d009a20da48ac92713f617e448a49618eb21d540148a3b0dde27624afc51d0915253e38686f8928f1d643a9878892630eac0c48614925f24c449749378eb21d5c51a86a9136d24c626784d71649249e3ac892691e700941ea489191e62c644488285172521063ac87570eaa2102493c927130e27e2497cbf709a22cda496c4d1075124ae2a984949253135c1d44923825e03f2490c6a90475247e0f8817c923308ec5dd49118f1e1d643a989d10c86274a486c52f0915240e268848a91e722441418289163922ee01287550ea626144c186ed07a922e649089230bee2442452c2e710ef0a0411d48558e5619323b8c7570ea61dc442a86a90d4e25aa42ac7530eae1dc408386ab1315213e2fb89289083290449585fd13f920f637986f1011120c6012851d07a920262168c068ffb0bac81447fb8e1a1b344f147b7804a1eda3f8c02103711f6e01281b88fb300941e847d39262190449747d192721f1e43e802f10611ede1f183d08f4f2b1c0e38c068f2724f4377895e8f1f) (ReplayFast.packedGroup 6 0xc4409483e719a1064e1888129004a1bac0c98eff16ce2dac77a83e7140a10c421383a307a6392c28f84d3090e126424f87dd0f3642ec408820b0cc6190435b86af04f61b6a105c6250c42071438b4193862204a459f81c30c2e00940c98ba51eda17d41f382b3041606da159c1c30fb5082e197800902ce058c1c7862506120acc105846520e50c4609486d50622133c5af8b9f804a2e1621683d096cb0af43d94b5f83e200940db861d16be192a188cb650dd6133c24582bb899e0ea42178dd30f562e1428f800d1cb20a24053817d0d6e1ad40bd848709fe07b415d831096cb120430b8025078a1bac0e181b703e2178c2648b4519e92cfe26790248dab133c81286170bc6064a219c1f3036d0e8e01283d1086a00346e2420f885a0e8a0a5c1c3004a2cfa094c6eb0c7e083c5b284330daa06fc0e284cf02520a240be81ef03da052a094c129172731740068c42825300940f7812920c51b562198025037206dc3da82d303de0f9c6e484cf001a1b547274a31899e28c25b2c20f0c2e0f1421984cf1dea1eac7508b65037a071c6a0810b0082011c23b84170b82150c2c080fb01ee024c17c805d0156050a5b2c3e70f691ec61448b9302f91e46144817c841f178c1074523804a06da219c4cf16c904a63d5852302fa10cc141828704f20bb43d887ad0f222064094873500ae1abc0a6874f2195052e05380a90d6e1ad43d5814b057a1664095874b172b1e441b04b9385122e460f38a848a47016c0be83d5066e0a0c144852305da04a43c887b08dab0a2436a47b5804a1ed23e7c7cf0fbd2dc6243800307120e9a5b2c02503860ea421187af16bf0f1c2454a73849e059a502c3e707a1086610c8717221a1fb212ac0091949083e31f84810c2e0f1437581930992083c0128b45099e1eac12a8a0504e243d4539800d1c812816267817b206e1ad212ac63f0dd60a2405480a7140a05f2107c4cf004a1eac10782551d4d083e0e181b905a6083c1234a058d6e1ad42458147067e0af40f4874b14092d2635a85fd02f52d160c681c320aa05840dc827104920b4c1204b3f962e2cde28e83d2966b070c0b34b2583de06da591c3b1074d2c7635a86af16331d2c19c89230e692c5e0dc862705a61efa589c42f07a12c0e178824495b70bcc56d4add88ee021256dc2f907012b3e28c809495930b4c0dc4ac7849205c252bc34b02851c6e38d800f0022293e6298c6d147f10bc49449e5899e202a3cfc24904711c6e01289e5147e003c00884cf0f5629cc52b81c7149e079c0c281bb21ea0b4c3cf871b1016371a38dc28509161c6c6934a4f947e133c54284cf0f56293c5394a858d6e1ca44b6865e94af28fc26787ab14e600940dc82d314ad29ce4058dac94af133c36a8a4f84e243d4647828518b9291613286b294871ca432f4a3f804a070c0db81e7099e003c51ec3a707520ec4211842f0cbe312439485ed0d5e1b3462a49e593ca133c00783a9085e373a4f2c9e5099e1eac00783a9085e36e24f2c1c3004a06dc0f381b905a6279426786d5197a09c487a49e585a6279451dc271046a061c0c48160946b06e40b387ff85a61ffa3dac1b707a218940f387b48f5f06dc31281e70cc2196a332c497073917fe12782368a6f0b241c042778532091a0f5c00502c5064e0c981eb1dfa133c13b43118a6e445a13bc48704ee17bc7c14277893e17c47b541eb8bfe09dc0f5427f893e121a13bc277099e1eac24385ef1d76127c2f88eb084ef034c267827704fe3d7c51a86b304e2098c35a86cd1f0909fe13b84cf04fe39b414286b50d9a17bc7c2427f804a28c41e8842f001a379a13bc4cf01a60094375827704fe19944c783d10a46147c21284870bde0c44366849b0d6a1abc138874b06721cd43d789238f36207a332c66509150c4612a8f6084ff009437584870916148c28f866507a20c44366849b0d6a1abc142827f0e961cd458b881f084a1e6a188c0250916147433283d1084617bc737828506211e7e16986d48ccb0f9c1e385f11252398a188c23b0d6e0b4c39487050cae1c2c330862084ef133c012827714620f44217800d1bb60c4487a86cd04e21ad2188cddb1bd2098c3594277899e009451883d10cca08ec11c81b9037609fc13b8311037e00342178add15b607dc369c79f0eb5199601283d10916147416982d505ba248c245851f0a461474217842515ba2b6c38387090daa1c2c39482770c421abc33286d30f6528de08580469463122c1e383a893db071c1f6862683d7064c24086eb03d628c44f68ea094630bec87a827113c917fe0c98efb0bfe3d6c13086b31d6a27b626787aa8d670bec12245ff899e17fc3d58eb48bff3dec0c98efb0d66009426784870916148c5d08b9f0dd608ec13f8277037208e40df81c50bfe27ec35788210e691ace0c98efb099e122c28e848705a61acc1428e691246202c6f147a38d1208e23cec3ed07a11ace16982370bfe27b435945ff8d0e17bc7bf41938f3a064c7ae84cf0f563adc12ac2fb21ea083e13886d483271e7401286eb03861e8c13881b7037241bc26787ab14621ebc0c9816109160ea41d383c70bf618920c9c33505560c2412a82ed0d9a41e45018193041e17fa51acf5f21ea3ae23d7cb9121ea2cfa12ac30905da1ebc850825494633d6c87a8eb48f47070c01287a30371289e1328244926f)) (q (ReplayFast.packedGroup 6 0x1d5c3a984c50d8225aa4d6c9ad12f20bf24aac5eb156a17a42ef893503ce1d643aa8b750c7a0f8c20590a9071e25548688ac096eb2ad42ef893506fa0dcc0ed897f084606f40f381b7003a01ac8628afc956b17a449a81e70eb21d542ec85d50b9e171c1be83730bd62ad431e81bd03b625fc0db801d00d62baa55ac5eb0bd22dd449a81e708162ad4868c1c120e5433e36686ae948f102c0ed49738eae1d543a9839302ce127c343868912e6291a854c37d06f20dcc1b58009000e42a2862c3b10749430e4558934a17b006c00150b9907a06ea85bd10d0f7942be295848aa1570f5c2ac496f97de127c5ff464192de1d643a9864112ed2fde004816292e72fdc3958bf88c8319044b950a385ce08ea850c49f072524d62ef893497330b9c0dc47d38eb21d4c3e949358bd224d2579c1f303e22bcc0078b98a13f265c40e507f8eda1de488b408b81160d82829cbe107622f1249ac5d50bb20ee482985c7126a112c83f87c3128d42565ef83b1180941fe8298bfd20fe17ac5c3507fa0a62f541d880090bce30441c88497093e2fcc83cca85092141963818c16926b414c3ac875506fa0dcc2f485df20ca17ac4bf81db0c7a0f8c83c837306fa076c2ea85d907721d643a9894712aa2b040e087d392a21f4c49a4ac186fa0de41b9836b16fe0ec4859495586fa0de41b9836b15820ec486749518f1e1d643a989510c86255283ccbd517fa2e1c83bc00920d125fe20583dc928f1d643a989470f1e25ec320897e83d707040f550658bd24192839c017036d41c6003906987620e3a832c4230f860e92829c7590ea6196281cc37d06f206aa81bc6550e8d05360a687df0fba1dbc3bc807706be445a813c115064e02527cfc585064204527c2c5790abd3e0e33186249eff10d40f98b1c95d72ba457585dc9ec315542494b1d804a2c727afc24505a6408a594c18902e12c9e5948b2707013aee0f881789d731c5c88690ca963b2c740db4e9587ce0e4c1e98e7b892e14742494e77851205ea737c497092139b62aa84949ccf02140224e53864a08741c04abd8e121c0c2be83e495772af455d838096a72d4c5a783809c9b07f484a4de78d9a180a5e8c49f0d212f061418236977f11d48664bad87da0f9c6b34ba987da0f9c6ac4ba784ba2c0a5d2c2290cf514d68348534972309c40bd4b458e2615a43d94b178a3a0e8a56bc4cf074d09e685b8734829703fc01b412995ae052c094802514ca009413c8ef903e205f40dd827105060b4c58b4b1d87a218743254b17848e3c2a56bc14b025200940e181b703e207cc5328b17001e004456b8da2962f3784006842d1252399a56bc42d12512b4e25b849094cb10b41ea851d092a09de2629024837f31dc1728ca28297052c13b81bf001e2e7c6214a4f850a40e2302c6050cb528f61f383929477079c0dd47b58e121c04191872687cb0ca43934219858a1b920a5c1bf038609dc01286eb0d4a003c008821902960f8c1f28b9f18910f9625b849309220e742a38a4e850f0f8c59b4277837e04a413b8279801e00446e68a3f1ca509de6758277038600943758219199509de0e18025037206dc16981e704f20a1c1f285e304ed0f96007801118ce135c51e42779f3e09dc1238e9504e22992143c24f147608da13cc5ed19d906fe1f28c9b004a2c745c88a05085e10945a283e707a614742c5842307ca2c5c0df81c50f6a0a2413c8287099614741f38495098a0e9c1d88ba115ae2b4c3d990730ad218823dac495098a1ed2265c3af09960e9a5c8c3e5168a324458e83e5193600942f685e3173e2e441448b929743003462e4b9182fa2e440f384c509ae125428e83d50846197c39486b11742003472a86cd1cb52e866e786cd1ba92e465c8817c968b0f940948c94963b0f946464a85898a0e9a3dac17d0d6e1ebe0f38a428adf163c2b744c98966124a1f2c0250dd6070c1f2821980120f9c1e986270c4a0e3c1c9816702c6159418a8689043112d621187ae87cb070c01284c907ca12d40db81e703de178c6248cd1001a2a1463144b589920f942f18ca487cb0f940e18025036e079c25a800d168a2c743da4b45a0aa2d14144828318c12c766348a858512299626b8a84896b070c0db81ef189e41545a28283188d0f96652802507ca0f4c1f5c51d20d90f961f283eb07c61bac5cf8cab14ca31140068c5f09ae24a41d3842b07560ed41ce8b1d096a1b346584b9f885e26fc5afd1070751132609484c9167f178c66544c9804a04a430b83c50dd632a42648b4519cd14061db85010fbd293e28484ee946314ec2a385dc8f6b31b467a871b85124152105cf6703de37fa094c025041628c4094800f1626310a36ac07b008114de085842901ee024c04b82f305f2053c29b451f804a000a24cc249046d10c617d8428884f0924351420b967e04a4105800f0022293c26781c3001e1ed41f3880b18910e8e1698428821f03dc0a8810f0bb90c463728614857714b41ea427b850a17fa105c1290bc61c6a0c9c497091104a615d83110326082c3758129173e09ea15dc1930dd604a4188820b04f6133c5af427b804a3c7c1f382bb07a5082e0c983110252009437581c3036e06e483781f103da07a4169820b07a6189c28e852d0e160c3c3828729099e1adc141827902ea0bb40b1907900122f44501420b838600940c981b703e2) (q (ReplayFast.packedGroup 6 0xc6428e807312f22fe4493848a8633147403987570ea61b04262810709162fe2083c7570ea61b0403985d50b8e13a418c89ac817b24d405e8c0f020e2cb43a987550e0224d4607890700222e8a05ec93500e62fc405e8bb9094a109c4db8c0a884f24d43ab87550e560224357848b090e1a0c41e84971812109c11c44a5926a1d5c3a984c50d82259a05ec073222624d40838b2d017a0c663ab8753053a1b0a05ec5c70baa01cc49a8107165a1bac605872b09ce24d4605863f06fa0dac35b8271001a081405e81f30ee1041e49a807317e21d5c3a985d50b8e026c252810716b6134c2758c0b06322ee44bc8c0f0e56022451c86b7090e09c4341824304ca302218cc9351816026c3aa875304660c6450c82d30e56286a269c935020e2d6c0398bf1094a1d5c3a986c312f209c460784d3136e2ee2269c63f126a1f945d190f102f90c6618c823a894b24d43ab8753098a134c3608c0a863324d43ab875304e20a14876410781a624d40398bf10eaa1d4c1b9836b020e303c3808703120e147417e8ba30fca302c269848a820f008406987530b9e171c1b9836b0dd614bc175855d0606277c4b08643037501ce32084230eae1d4c039901f0d8101ce03985c70bb2190431f810708a502f649a8b01161e2c2c39580290112198c3868afd0bc22c1a039c8e9128e260c49a87590eaa1d4c1be837306d60c0c0398659180e305c3c589110be217b40ee8b871822070c4d14073863219044748947130624d41be83732152255403981dd0f4e111c5ae878b134101ce32088e9128e260c2f88073088e305c5ae82eb122101ce2f285ef13060dac474894706e60c0c05e89350eae1d545808b0f00e62c1c252870d13c502f618c864111d2251c4c189350eae1d4c2ec85d506fa0dcc1b5804b060602f485487a703ba17c42f2816f077209140c286c30f8624823d3c5d906fa399a05ec04b0eb21764860407385a619044748947017a260c3ac85d906f20dac03989ab048e0aa40c290c08633271c28e88e9128e02f44c1837306d61fec02583030f4e0c6485487d100e6061412347d186fa0dcc49a81e10bb2012c04185cf022a24ec48c8b5b0fa22a9a49dc37d06e624d40f08b2d15461f460e387d09233006c5ab47a786fa0dcc49a81e106d60c0c2e3813f16622d743d381190f16230a3fdc8e9128e190405e8983126a17542e3837d06e60dac18181e112321fec2238ad116022c3c54f84ef05d626ec0e3893a8ff70dcc1b58303182e2d74609878b0ff524661be8373126a07844c1836b11d2251c18187590eaa1d4c4d589192152196460387a7127d24663ab87530d8609c44c188e9128e26ac3ac87e512aa196448c49558eae1d4c4aa49c791d20f7a4a3c55307bd23a632083d711d2124c4a380690bb2173c49a839b138b108408580f6928f176432083d7092a02f43ac87570ea617542e384ef21821b0c0c290a891d319044c187590bb223a44d58947009643040f389c1803a06ea4d5c7590ea601cc3f290a90cb21e2a4a3c8e913060dac1b98303126a1d541be8947180e305c48885f10bda10140ee8c110f4e268e3868940928f1d5c3a986c304e21904223831921521f9411d8ae492230dac1b98303122123a605e85c70c820f5c2ea84ef0929028646f88d101422122429c6ed11d119064c1837306d6261418180bd06d60dcc1be83790b9e2614320897d022a12dc85280928c8319044c2898300e6091c4c18985144a1e2c1be836b10a6268c3e18947030a080a4d1c7590eae17944d181830c29214e2ec85d5077519061b58a2506fa26ac42986409357261451289831223305c4888b5c8ff7268449a8c070eae1d542f785e518221fec5fe49a1926a301c5c381c30fe1244649a8c07004240d45ea8935180e1d542ec85d50bde179460883b921a2224638689c8817b260c1be837306d622445128985060602f4039800d040a2a34320c9110c8102f644880bc927f24fc4a08619127102f600680bc92fb10141ee489192fa138c4484991926a2a22490c07306e60dac17f89350eb21d5c3aa8753138a27244e589c7138218646058921177125f63ab87530d8222424b4c4b9092122463ac85d9020e004485490c0817b260c1b58373130a0c0c1238245126a17642e7837d017a0f74042849107361084047826103ba0102083c9830eb21d4c2ea85c706f20dcc1b5800f001a42a415484ef0cb212542a98303048e22440398991020e26ac4be8968873310b431f83c50bb2171c22586630bea24d434087590eae1d541be83731442287c3418685143a26841cc88b9218e05b40f381dd0be61f4c1cd861f140d1c4e38987b2a23310bc1d250f3885e43ca88ac4230749444e49a899d12cd27a63ac875513ce186c4f45111899e121a887c3e707190e8635383a0a2170a1435a50a7926a0df41bc837306d6303c0e190a697071a943994aab9706070c0e38aaaa20b0e7c24350fd87c60f4a043c0870b7d43ee211865ca1f305a40ee49f58eaa1d4c4fa50e5831a05e24fac70305a640aa489c7590eae27d448985f913e5430e0bf86c292ab0614361493592aa24d42ec85c721862894871c06b0899438613890d98492090a86ac0090721427e84f8666a1a30ec45fe50a98eb21d4c1be836b04060804223865696eb06f40da49ad86e60dac4d64ab5980a260c5f7896f090e) (ReplayFast.packedGroup 6 0x284c48e85f9142d01ce38182d3056501964f48942805301940e2802900e624d43aa87530baa173c1be837303ba17c42f785e502d6130c04480bd0e02041c28e821513022f5210ac7590ea617642ea85c70cb20ee42738215109e43a44974215956a2f2a044c029038a01941b9837d126a07742f885ef0bca05ac2e785d500e6130c10a87590ea6022432b8659084642a412b90e9125e0ea210ac9350bb217545e78c0917f6127c1dc83b1122502f62ec85d517be306c602849f0772425448940898eb21d5c3aa8bd518222ff424f870d145e28cc2fc892480cb071401480730eb21d5c3a980890cb20194360899d135a13145dd89b7182d019649a80290eb21d4c0448659180e01cc03281c50baa171c27388ed017a255c30c8949042a2e1c15085e30bc22f542528c1085431d5c4ac875912ae2ff44c985f7128908562ec85d50be217941dc8bd521a2251205ec935180e1d642ec85d50386186c5c385f10bca0ee45ea90d113f1022603281c500e624d43ac85d90baa173c8548257017a02244b384cf0386186c5c585f10bde17941dc84c320ae25ac45e89f2811300a449a87590ea608540448c06842b02f42e385d500e642a412b84e700ca07143ac85d90b9e071c0e1861b0c3e283c10a8acb171610142f785e507722f6c261905718020ec44f8421580ca02f430d85c70baa01cc854825709ce06143f340bd8b8e175403990a904ae139c0f3806500521d543a980bd11da25740da82d30dde419205ec0732152095c0f381c50eb21d4c32b8447042a133c05e42158ea61d64044c96d0cad019601480730eb21d4c03282150112196210ac75506e60dac10a899d135a2eec17f8c1705ce250210ac7550baa171c27388ed12b502263aa875900ca1d5c4b18089005201cc3a985d50b8e079c854825709ce256c47686a70cae111c05ec0bd1615019603987550bb217542e78065042a17c42f785e517960ee4261896f0f8627da10ac029126a1d643a981c90bc6178410a86592066301a10ac5cf0baa01cc26181c5126a1d542e390a9042a2f3c604849f04ae139c4b38a2884af1d5c3a985d50b8e0a8210ac1e70b9e175403984c3038a00a43ac87550ea60df41bc837306d6070c5c38b892166195c223849f15b228bc00e861d14160f5c3808a2b2172429a0e4c93504ae2fea032c9350eb21d4c2fa81c90632195c32c84232152109c5558215080a019402242158bea24d42ec85d5077208541d88ac103862f3a10ac089126a1d5c3aa8753140217e448b817f0d8608544d74427a15217d40e280730bb217542e785f10bde130c1dc84270bea1f0a213c0890eae1d543a98a0113ee0e842fc90572186245a18cc1c5005201cc49a87550bb217542e78c0703862e1c2f885ef17aa130c1dc8c1121a2127c4fb41c9805224d43ac87530632196460381c303922e1a18cd0a90392061418c4059803a016218cc7550eae1d645208089126a1d4c36189b9042b1aa42698c0a839317d43ac87550bb217542f883b90f8627f20e2c07300522fcc3a987590cae111c57c893517e219640f38423017a070c5be85f10bca2f248628bee817b00740db402980e602f40e283190052085438681c917e908560148319017a01cc213866317de179410a4427838a00a403986eb063206f405e85cf0b8e0df41bc837306d618841f181c715760f7c3f78046839317bc10a40298632071405e81c90cc600a431083e307be0f74211851d0c9606b437c4029838a02f40e4866300521cac18c870d084e30642f784d383862e2a213c66300521bb435741c9838a0c6405e84270bc217940e4870d03862e220e4c1c501121cac2e784270bc2175403985e30986179418c80bd0eb21d540e48c1917b62e2c24f8009145e18741c941c9884e17940e28319017a01cc3ab87530d8213144db899d0391109e0e280bd00e61d5c3a984d30d02109c3958c010d8213144db899d176d134e18c80bd17fe17bc12b4319838a02f43b8864109a6071403980bd0ee200a433180890e1a1e043a9875706321b0426285e1136e26745de478197de17845fa477180e629f418c81c5017a1dc435786ed0c4d1abe3a987570d5d1dc61f183df0a3a1d4c3ab83190d5f26d43604319838a02f418c86410e562a52320c0290c32022218cc7590eae0c6439580890e1a134c2f185e10bca2f645c4800917ee24c41c744d38052198c3ab8755084e17b42f78bcb16fe00240b383930492125c35144a580124282213c0290112198c4d343199f06300431385e10e1a30620e2c0bd00e61d543a981c50e020f7c25283e3183e0c645c790a7084d12963a987570d8213143aa81c50e0201cc05e83df07c6129485384d30bc61902269c7530eaa07143808073017a1d5c36084c507be0f8c25290a7171e134c2f086419f063012269cbdf00122fe48508c1a894b1d4c3aa870117f217c42f78bdf04fe306a213cf83180a178c2f08bdf183600244b941c5884e071218ccbf90eb21d5c2ea85cf0be217bc2f28bdf0986306c602849f0cc61b3451641c58632147405e80730eaa1d4c2e785c706fa0de41b9836b0aba1c0c48381c5173a2d4c1698073205207cc0078af8838b0b4c82f8b610042129460c81c50bc641845ed41c580423004331802901d603a424481b9067e166424e81c5038e1ccc3c080ac894b17bc4b28b8a884f))))) (q (q (q (ReplayFast.packedGroup 6 0x264c1eb815102aa010c0068993084617541d484d11349264e4c9815502a226ac1bf89a0935b1ce432b49ab802e29524d0ca7107ba0f8c4d3499382aa053c4c9806d03ce26840a88021002e2d5455f80f513020b4c5ba4993803a0f741f1815502a2258c1bf899313422bec4d3c00120d120fe0aa814f06f60da441f806c934b005c55049a389ce02fa4b1c01712c526861ee899d92de17942ef899b86e20dec0ee89809327175c2e485db0ba200745754991800242824c1c151029e0dc41b488aa92df176c2e885e30bbe10822eac96f029e05440108017130626040de8991169e03d416985d4932300842a98a5e93070ddc1b8837b06d22aec2a98aa4930305540a8804092f3009400e8aee92ef05540a8804292eb009400b8ab892e71c34313496f804a29da2eac37706e20dec1b48017003a154c55d8af70baa05540a7815100da0f5c021496b86ee0dec0d5496786361c5a4b1c01d1535258624b809892bb0bc438141e3860e0bbc15341df83be0dbc0f1495b86ea0db415f90b102e1256621c90c489e3086c234866885470af428280c7054601da276c4f10b8613b24abc04d067604b24aac2bd0dad16b62d681428283255c1239081068a0504270895492af0d2c05d814112ab168424a41d58a5e12220e7c1d5039e0c1a4a9c1cd03a60c1a4a8c71d0e05253622383dc929713442434949892e024a4a2c10b01e9250e2be872492831b8c30a493f873e122a49dc59f0dfe1d0a49ac6570447197c11190cc926742dc38b4931892a124c28384ee925f1c3437b441f84d61e9a20dc41f0b9a106a493c6c30d92249628586e8924316a43a2491d8b5240da48dc52b07a9245e26f8494922716742d1849492230ec41c849078aa21252476c2c50bce1ba2474c293060d02ee1a580bb0b4e050a46ac43507a9231e2d585ad0cbd22f60a88153211122ee2f784c29173007400148ab85fe03d2454c15102a6024a43fc5a70279215e283884f8b460e02420c7390d8120f614e86c50dfe091a419c3e70fb120261a285a101e604fa355c3a70d5605ea3fdc2c50fdf177c37447e78d7a08623f2c50b0dcd16ee2da85b90b761bbc1998eb88fc3138c2484685859e1f82155c32d0556432a15bc2b70d0a1b5a3e9c5a5069a1afc3a147d188060f723e1d0cd0f83178439347a7822202423c7c5190dd11e2e2a883de8f0319b432d47718b9a172c2e0800f09d21d743ac857f0b0a124a3aec57b0b02124a3acc0470086089c04247578b96044c2598755812e024c16490848ea710241ee40298052394a29bc0290a6d043e014810e8d5f00a4518464180522b6a30ec0290eb9182e01490d28bbb00a486d438180521772183c02907010c161828363060d17f60f8847c8bb3070c4d245d583ce06d22e7c51d222a0f822e3c3e309a7108c1ee44a58a3a253a213d08501210f2e08388fe877303644514397872e25d21ccc2e703750e5e4bb86ed12e10df60e3907286f3166419f90dc86e70cfc39a436b915223bc06b89cc8633155407b42b3927221fc06b88c48543216c46380db1185095e1e58002842b06e430f86f8841f0a0411b41c98386058a0c0c2e720c5041e4ee80d7116d019629888f280531d643a980650cb2195c01485d90b8e438a044c53107a5019603280890c16440a032c029126a01945f18be50112062408385f10bca2f8433190530c01041e044837d06f206ac49a802900ca2f8c5bd81c3011206242f18bf7178901960448029126a17642e785c706fa0dcc1b580650bc617842f28417132207740838833008a112c55587d30302080a083c37306fa24d40ee87570eaa30445c38bd507ce070c4a6894b00121a0c1c9406581120df41bc8a0d126a07242f88065020e2fea032c089039205b42ec80290b9e426c0b585f1126a2a441078c0717aa0f9c10a82570bee019212bc7570eaa285c30d894a841f2a4404481c90be2062449a8257179e0ec449a87570ea6180c3668c0b0d821314107425787322a4210ac7590eae1d545098a110d0a266a0e4d039011107162968488824b42ec3ee4089838a02240148a8d0eaa1d4c10a870305a604943c78933085a2dea092c08906e60df449a81dd005217642e3844b038a2a343ac87550b9e04944a98a210cc6187450484170bc60722092c08906e60df449a81dd005217642e3844b038a2a342e782570c3e049420b83970bc622e40e4425781120dcc1be893503ba00a42ec85c70896095c546421581120dcc1be893503ba00a42ec85c708960714546821516f6070c12bc8ab0fa50856546842d01120dcc1be893503ba00a42ec85c70896071454685cf042a25443e090a70c3e1c340928417072e22e446a4215838a2c7454641c5926a00a454685d90b8e2f8c2258809038a27d460788ab1175071649a81f321e2003c58040bd893e0e42044c0290be21794044893517f62f8c2ec85d50b8e112c1dc88091171022601485e50be22a3405e8be10cc602245f085d90baa0ee44204089805217c45e285d90b9e426c2f78be70bca2f8433180890eaa1d4c30f870d17da1c0c1698af3036902263ac87570112284448d86830bfa0e3205ec5e50be22a3405e810797960f9c01485e510ae1f6205ec5ef0be202f41f3839917b102f633185d90052173c84d85e50be21d643ab85d51422246c2fe83b913cd02263ac87570eaa) (ReplayFast.packedGroup 6 0xda435287470c7e05440aa88270436053c4378619110e06dc48e81c7115a013c1a4461992ae013473b81f68b27054414588b70ba20dc43848724872b17441b887c08517053c0a8886f06620e84187828b116a0af428287bf072913f608e80c6872b1d340a88155104e053c43780a10b9205142ed837b06d230341ca8743007e166427e85f5219a22cc10d866304f113f60a7815110de16643a68155104e051427e88b3043611a44fd87b3100a1c4436d44fd829e054443785990e9a055441381450bb60dec33d863f0e6a206c40f8821217627ec36d820d0e22221c3cd865308ba22b21cac74d02a2055441380a1029e05142ed86a5072a17d436c87f9100a42d44fd8213041a086c440888711662e94328863f0e6200fa1cac6a5014230343a6815102aa209c2eb814f028a176c2e8837b219a300c4598663043617dc2fc86190c3627ec453887b06d6220441088050e621b5c27e82b7007e1a04457888b102a0e542618529848e1afc24a428b8e160a2c16dc70505b5136634d88ae85b7028454b428b8e1617241b4828b0e0e1d0a145c30f0e9a053c0a8886f0662055441383a1014205142ed837b02a61a9435d86b9111e02fc04e82af16721ce433d88b304360b940a6ca030f520a2a050c5c906d21bac0a6874305b61aec35c80a105d6053c0a980bf0ba20dc4375872502aa05140a885db06f6238441a89dd113a21444eb89a90e9a15dc18d80a309f2164c157833716561c3459986dd219a276410d84690f65028637585c906d21d0c35287450ba20dc4392814f028a054c290852f0a520b8c1ac83b90e9a1c3c06c83970142237c27c87dd0faa1362387c14f02a2218c446889b013a0abc27c84d90fae440406342e3829e054438742db829a17441b886eb0e4a053c0a882db05c61c3e07080db0de221d2171c6eb0b920da43a186a50e8a05540a8884b05c61c3c1cb80d9104a11a422e889f0c9e225a387c3590a0a0af42e883710dd61c941dc874d0a5214840aa814502a2176c1bd81250f3617d440190cd0dae1c3c3d9884501b2209410d889e908b05540a7882b0436238a171c5d106e21bac39283b906b217241b487450c7e1d0c352884505c5212e0a7815111ca036445043b9829e05441dc484582aa05441cb80d90676209444284690ca2227a1cbc155029e20ac234845d11c6193c46d4359829e05440a9884501b22122171c35706aa0d642948521029e05140a885db06f61414092879b0bea200c3fa90cd0dae1c3433388e301b2227a16dc6eb0b920da40a687450c7e1d0c35285d106e21c940aa814f028a176c1bd8153072e43344fe82db11c220d44ee885113b627643a6831b057a141410d8469109644044fd811b018d0b6e0aa814f028a0b6c17183a101ae23f447f882f13ee23ea4fec155028a05440a9889d116e22d4413884711660b6c17189f78e9a0af4282821b08d227ec425c8050fee1b5c3868666872f1bac2e48369029a1d0c35287450ba20dc439285f505d60e5a3c9c8b501ae23f2279c0d70aee23fa1d0c14f02a2054c42580d7108d04963a782bd0a0a049436c43978c7e05540a7814502a2054c470883513ba227442889db0e9a15dc15e85050db22004401899709e2276432789cf0b2e11743cd414d8ba20dc4375872502aa053c0a885db06f6054c01f874b12ba0f94470883513ba227442885990aee27dc1d082130436085c106879313b2243c1cb8ba5219a183c308865313b6270c4e7850508ce013c0a643a182a222742e883710dd61c944ee85770636053c4708599067e054c4288155106a1d2c0a285db06f613cc1b089fb10421cdc35289fd13b243341d089db0c1a270c23385030f650e860a8889d0ba20dc4375872513ba15dc0a788e10b32054c4288155106a1d2c0a285050f36119c22e83a093fb05144fd87f702a621440aa88350bae0ddc23484f10f6617d428286e713b513ce0a788e10b320cfc0a9885102aa20d43a585d706ee051415c82af057a0ad448789a913b626644fc89d908d227f437389bb0d4a1af44ea873713ae13cc49149fd8bea184c33489c30fea140c3cd49f98bb60dec30790cc93ef17441b886eb0e4a053c0a8803f12ba0f9444e89dd063623842cc833f02aa20d43a585db06f618fc33d89d90c86086c234839702a621440aa8835029e23840a2837b06d2080c102804b025a26a40bf890f057227d603b876f0eb504b604e82af172a04b24aec14f02a21bcc37783ca87cb053c0a886ed07730ee447342418536090c14d873904821b0c83d82cb07ca257438082f713ee1a644fa49f78b360b2c2858187002207e42748307091a22a21f2c739053641ec4ae82f704821b0c28586950dd227d40c381f90bbe0c1c2e883e493eb0a6c39c86c320f6142c30486e892bb0a6c123424185e22574194824093e70afc15449f18a3a0f824f4cea9023237424f3c2ef0489278e00e8b2493bf166c274468383e6192a27ec4fd0d061b5a4e5c0ef138f15fc08a49bb85961a6c37449b98a26130a4dbc40307bd26d601080028577008c15d49af87be11ac1f049ab8e3a1c1a4d2c017205d268624b809692c7091415f824690af11ac3ae849510ae124a247c4ad09ba123a2eac2f7052e091a1ebc51d0baa0f5c4b18025001a240c59049938bb6174420b897692c725e41ebc15502a2264c1eb804312c6)) (q (ReplayFast.packedGroup 6 0x1a0439386e9077202d63af861b0542053c0a888630636047c01380b4823f0dc41bd85e503c9040e0a7815110c60dc42e8896711ce1c9c34a88cd056a445a064c5d106e2040c39280c90e11040e16d80c9819205540a8805101b220942c780a10bae0ddc0a781450bb60dec081889f0cf6433436d864f072a221444b806d023e0ee4106804d08ba2bfc586874d0e72178458486e5160a212c36786d10e25040e064815100a203641ac80a10bae0ddc0a781530206049419b884b0d76165444680bf013a2ce439c8592866f18fc0aa815101b22094442804d08d2086c3a8858f06b20514282811f0f361eec3d087f50f1a07dc33489570bf202740bd412580a2036406485c906d20492081c0c900a203642e48369020604963a386a5066e212c08f805106b2141415e815502a20364412846904361d44064858f028a0dc42e8837b024a1ecc3cd85f9100621e436b86810e4e0ee4441831521f2222219bc5c906d21d1c0aa815101b22094234821b0ea2163c1ac8377029e05141b885d106f6054c35d8595111a02fc44d809d055e2cac27c8b2f0cc62c9c36e872716662d141dc410382aa054406c882508d21d442c78359028a195444b804f023e040c42586bb0b2a223444d809d09f21d22081c5050205047e0a883710ba215a42b288a31132041e34e8726820705540a8882508d2086c3a8814501bb16fc3b98076819305540a8805101b220941ac814f06ae0cfc08f811b06760cdc01f8885111a1b6c35d889f109611a41514051829e054402888e102062764064833f067600fc36d897081930544028889d029e23842ed837b0206276433d90cd072a041c18d85770c7e054c42880c913b6141415e80dd02aa20d4050814506aa00fc2cc8735103e20843cd89fb08ba08344e7865312e10d562ed837b0cf6055441a814f11c2051436d864f12e2273c106859708ba1eca091c59906e5040e0a9805110a203244ed8505057a03740a8889d02aa20d40a788e1028a086c2348123020604041fa412382a621440aa8835029e238408f811b0545040e091846904361ecc1b08103078624141a48119018d048e10d8122832f086c28282bd0636065c091c123023a1df20cbc31b0aee11a410d8505057a1ecc08d84a681930374028815310a2054444e8155106a053c47080a10bae0ddc0a283710ba21cbc06482b9055e0ad448789a9133227e435d89d9007e11a42cc81970e4e1b9434281070d4a270c2bb850306f1065e0a9885102a222740a788e1028a1a0434d869513aa041c2b884ff12650376028814f11c205441b885db0ba20dec3a8874d13b21f0c08340c980a21e5c39780dd02a621440a8889d02aa20d40a788e10142175c1bb814506e217441bd8361219611841e189050e6244343ca89c309fa243c06489d506aa1c9c37481070bea18342bb875f032e27640ab84690c3601e449e802703c913f602887970e5e03740aa8835014227e427e846913b11e5e0a788e102a20cfc19b803f0d7626a2397c15100a222740a788e106e21744189831b13321cbc08344fd82a621440a8889d029e23842eb814506c2432c482910d0e62270c342835513aa15c427f84fd0f651cc648286198a06445a1aac6810d26041c2bb871681bb055441a82170436243c4fc89d880a302840aa814f028a05441d080dd01ae0c3441780510b6216e42da84ff09f2140c28288f711f223ac47e83550b2a00fc35c870f13f6085c10d88c10c3223ea387c5d7029e0ae415a88c1119e1a6c34246b98bae0ddc0a7882110261ccc35286e50d021a4c38745958bae0ddc35c85938dce17843724355829e0544196833311a60b5e35d803e80a3053c06e80d702aa20bc18683a1028a05441aa88c1042e0ae42c9803f00a223ec3a8846905ae0cb446986bb11fa17e41fa82b9042e053c0a8837106f6009c01682a1222e07943bd815708b71e5c22d42d785720b5a028c155029e20bc0a285db06f619ec32786db11ea01b4465845d00a20cbc52589f48b270e8415c8155029e035c417830d028a1d2c19982d686ab053c06e80d702aa20bc1d080a1028a05441b885d10b2616541aa82af057a0ad446988fd119e27e447d84690d7600fc38886a50d7a23e42c88733103e1e6c279872f8d2a1c9a388c14f02a2035c35d803f02aa20bc234830d0bae0ddc0a287650dce086427988ff0e0a17d43408c1d0e2e203c40889970f361cbc27846bb8bae0ddc35d86e70bc208622cac2df0b291b6e2ed837b0ca219ea2cac0dd01ae164c0aa814f105e02840a2815106e2176c2e8837b0db6083410d88cb11f619ec30c863f0ca6194447588f5007e1c2423385950e4a1cd427989228e1f1c5c47f46db828a037406b8593061a11843bc9117074118662ed837b0c2243322c9c14f0ea21d3c47d89f911f90a2e0a8815312c103760a883710ba2054c14588b70e4e037434a869301310b5e10b808a81bb17441b88151051622dc3938681029e21bc06e833102aa209c1d085db06f622d415e8505072a4334459821b08d2164c30c830b06120b5c440888b0e1e21ec2fc86db17662004131876f03ca009c03c470f86e20dec87c461982a2055441384690436141415e874f0d0217240a2836913f6280c1b088050fee1e344de83c30db625542fc86a50e8e18fc333861902a20554413814f10de048403b46198b92) (q (ReplayFast.packedGroup 6 0x13402783c512e2273c32984508637055441a805106260d5c0cb89d90c66273408087870211065e2bb874d0202055441a815310a2053c47080b500a2185c2eb8377028a05440cb8469067a1ba43cb85f514461fd43fb8997078627ec1bc82af121e0cdc34286bb138600fc28185990fbd0c4e0808155106a0144318863b13b22734017857506261e1c056431382aa20d4234821b00a2185c2e485db0ede1f244cb834907ee199c0258435078a18fc22889ce820302d4028835b06ba0c5c0808313063624f44cc89dd0c6227640aa883508d2054c42880510c2e175c03c83f5078613fc28287f513aa0cf433585f5137501c610d846900e10f2e0a781511166035c47d4373829e054405a85c906d21d0c1b9803e872b053c0a8887b01ae23021bcc2b900f204044fd43738bae0ddc37380510cda2a5c549872b15150cf605a833d13b50d5e05a814f02a20f2a1aac3330e650cf60a781510f250cde05a814f02a226a446880d911190cbe02886350e0d0c561ef82db87c60e4a15bc1e700d9086622383e083cb086c33341a38bce0142083c50516c9040e39586b681f3005c0dc40d588160f7a064c2450d42124a028c051016b053c0a880f914bd028605086f10dde2402050c85311c101462eb837702aa053c0a2815106e217440a980a100a202d407080db1086208c06488710ea2086c23480d5020618fc083803f0e120ccc392873510ea206440e90b50ad20c3c88689970f761c5c33485050d0217d43748872820f040c31f80d502a2014405a80e102aa053c06d8823019221c42348751028a0dc42e88125034613c43fa81070f35068e02880b501c2036c092810301aa05440aa814f10460324438846904361d440a988430142175c1bb814506e217441bd85f503ca1a9439c8725181a21d42b4830f0c361ef43ee879b0542443485d87170d021ba443982bd0bf20adc1b0885910be0cb40b4881510c20a6c0d141e58bea05440a781531086175c1bb83710ba21b9c43982bd03ca041e2b4856510ea041c43541e5824a05440aa814f104611a43a88153108605140f2410381aa054402880b501c205540a780db10460324438846904361d440a9884301420dc42e881030e4e21d42b4830f05b600fc3828333181a30543318c030432140c28288650c0e21ca10cc14f02a6054442185d7028a1eec3d990b5055e0af4399886110e61a9410c42db8ba20dc439385c906d2080e3838744824b05440a78153108613e4282886d0b2a21ca081c0d502a2014405a80e102aa053c06d8823019221c4234821b0ea2054c42180a1028a1a0408188750ad20c3c38b88110f3613fc27c850510d621b4439869b0b2a217c01f82b50b75040e34f815102a61a7404c40d580a205440a781530b920dc42e883690b1a00fc06a87450e0e1c9c34e869f013103560a88051016a036c070814f06e2174406a830f061221d442f869f0e4d035605a805101c2036c0a781510b1a00fc2c588690caa2174197815310861624436859510e60af42d8815510460324438821b0ea2022e0a2808a8193014405a80db01c2053c0a885db06f619ec064858d0b1600fc32788688193014405a80e101b60354064814f02a2176c1bd867b219a0e5443a830f0ad21d3405085d706ee05143cd85bf1022440438b8681020621cc3728a970e721c12081c14f02a6054442182bd222d03560a7815302a2210c281850510ca049443940c9816a053c02880e101b605442ed837b0cf643341ca8875061e1d3431f81551046054c42180a1028a16cc22e846710d221940818653024a00fc42e88730666083415e8278816b01440508155029e05140a883710bb617441bd83590192218c415820301aa212c15e80b50b6611a422e88e311b619ec08186530f8618fc01f88c907720cf4106831b04f102d60a780c900a20d640a8886301aa212c15e8505040615ac0a280b5007e16340f2c16b0b7d02d60a780c9040601441ac80d5109614140a888630ad6051405a85bf057a05ae8809116816b014406a884b029e054406488630ad60d6405083710ba20dec2c485250b16237c46d810311c602d40f282db0e4a303460183b90c3617e415088bf02d6077216dc7390bae17241b885d109ce1c1c083849283cb14140a785c906e217441b487470e8a1a9438387270d021a744aa87cb11b902d6064814f00a2162c46d81030b920dc42e88369016a1d142f087270e0d02d62fa80c9029e238c028815110c615ac0aa882b014218fc1ca84f107721fd43f68105221a02d2081c5db06f6193c33d40d58406053c064805102a2079406a81030b12163446f8595007d080e0a780c906e2176c2e8837b0ea21d3447187c311cd03560a780c902a2218c02883590bae0ddc27f84f90a06237446f88d70b2a00fc092884501aa080c37386e913761af434988cd11a20ee418a82b506721fa2101c125108a053c47181e502aa20ac1bd83690bea184c45f82b900f21db41e187950fea065433481730c7e190c10188c881ab053c0aa882b02a2218c2ed85d1004e00bc06a88d8824b176c1bd812483cb053c0aa882b0bb60dec234846711c6235c092c60d2199040e028814f02a20324431856b06b205143cd87bd0b7e204483a91010206238c4fc88bf023f0ae488b410380a2053c0a880c910c615ac1ac80a10bae0ddc1b885d10206) (ReplayFast.packedGroup 6 0x41fc03b410982e6053c0a8837b06d2012c0fa820710b904160a88155029e208c23385c90bb60f0c03b804b0872114c43440e3829e054c0a880b5009a038442181551046014430b8a230fd61fd485a80e3024a00fc379835481c7241408f4075816a013406283770bae068c37485f500a2185c03a868501c605540a7814502a20d644128863113e224c2c78751043611a451185030fea0f0c3e2879b00f20edc2b38565000e0e4a071c3770bae01340d186e90bea02d4028861702aa053c0a8815301c60384411884310e2219410d84691446140c3fa83c30f8a01e41db8101800e000a06bc04d016a053c0a8858d0b1200fc2ca886c818b053c0a8884b01c221ca050c5d706ee068c37240758bae0ddc0a880a100ea2282050c04d016a175c1bb814f02a20384439807583461f8a026c0b500a205540a88075113a209c02682130436220431683ca813f046409080c4809b053c0a8807510de054c4238155104e227405a80a1013e012c08c804d009e221c456812d020a0d6c184888b02020cf428280c700a2054403a80a1013e012c0a7886f02aa209c0268887009e22b4096889d020a0c244458101067a02d418588810c620f2c01f81090242035c19886170eea1dec85a8997024619ac2fc8394820b053c0a880b500ea028404f804b10de0554413804d110e013c456812d007e1d2c0848121023222741988153108e175c1bb8145023a0cf40828a0308c242d43bc8733018e1a9427f86e50d2622ba096c37b06d21954102412382a20dec1b487330e6a1aa431f888f02fe081a084c0a100a20dc42e88108823b141415e877c813f028402883710ba2027c084c6eb020f179c391409f8142035c0a88075113a053c437833102aa209c02885d706ee051403b83c3013e041c19e86e5020a1d944d5888b14a20c241b0410782a2055403a882701ae01dc1e180a1113a053c437833102a6211c02881450e9e0af4084409f82a2055403a882701ae01dc3b490b5078622740a7886f0662054c42380b50d4a041c19e82a3013a027c08e888f11621ccc35f803e820f02840a88075113a053c437833100a20514082810702130d8418586371101041e0a88075113a02d402887510c520f2a082c15302a201d442382af056a223c44586bb0201028606b815100ea227405a814f10de0cc40aa8827014216bc0828107007e042403b8769024642d45c14123820a054403a889d06ae0c3c3a6814f10de0cc40a9884700a2185c2eb8377028a1dac1e1910d06c21c5415e86810dca0cf2084c14f02a201d44378155104e0dec1b4804b009a221c102807502a2053c4378155104e013c456804d110e02d4083803f020a035c44e80510c2e18fc3298123213e0f2a083c151029e02d41ab80a10ae60dac03a886f02aa209c2e48369021222b4083804d110e19541978744820f01d40a883570142053c2d7889d061e1d3406b886f0662054c4238155104e0514083410982a201d41ab80a1029e16bc44e830f0e9a035c437833102a6211c0aa8827028a013c083c12d111e1aec19e82bd13e904160a88075113a0bac05a40a182a201d444e8357061e1d3406b814f10de0cc40a9884702aa209c05a8145020a1bbc01f80a1115a013c2cb812d020e223c35d833c81431bac2e48369029e054405a835700ea2274377803f0e861a943a2863f00a2175c1bb80a10bce1fbc4fe410582a201d444e830f0e9a035c0a7886f0662054c42380b500a2185c2eb8377028a1c644038811102642d44fd82af057a0ad4447833d11161aec01f85990e661e6c35284ff09b21b9206bc15100ea22740a7886f0662054c4238155104e02d402886170bae05142de85b708c611a422e836b079622b4319862f06ae220c0508719102627ec15c82af057a21ec447833d0c1e23b2050c0b50b92053c0a883690dd61bbc045c03f0c9e1d1203ac0b500ea028406b82df0115035e0aa814f016a01d406b882f00a205443a8874d079623fc317863111de01240178a48814305540a780b500ea035c41780510b9205441b48213041a086c15088cb079618c40508651040502860aa814f016a01d406b882f04360f2c028815104260a8431988ef0c6213cc1ab830d0c2e02843af8811020a0422045c14f016a01d406b830d074205140a883710ba2022c2d885b509f213fc282850311f223dc19e88eb0b2a1c3c01f89fb0d721bac4ae86930e45022e0a780b500ea035c1d080510c2e054404582af057a0ad4469833d119e1aec01f810106ae13cc382895d0ebe204440390b50292164447c86bd06e61c441e5414982aa053c05a807501ae20bc0a2879b08d21ccc1e586a506e504061b885d10d2a02b63848722811702d403a830d01160e8203ac07503462a3a03ac15310a201442eb868100ea0abc15e83370ff60cf203ac155106a01d449e82130202054c42880b5028a02b42dc85b50a0a14cc19e81050f2e0d82056c155106a01d449e802d0426054c42880ad0b6e0fd2056c155106a054c4288075127a00b408087a480eb1a040808155106a054c428814f11c202d402885d706ee0c4c1ab874d0aee01d41af82170436243c4ec87e30c660cf44e6850508c600bc05681490f0a04740cbc779018d01d618983570aee055441a814f11c2014430b85c90bb6065c4ec8633139a118c017831b0ede1f2403a83f70096)))) (q (q (ReplayFast.packedGroup 6 0xc84028412187c64422028c3df07ba0144024411f8e7204762a8878b01aa046e20487b4821301dc12182710212125c24f8dab09a2025406080a68213038c083cd9d1baa0416268827e8177371400481051bc2090c05d89b51b5d02ee2a98985135e125422180bb09b6043a082cde91b8a127c071c489221214741f183de81bf0e4c2e383a881bb0d040f140db86120aaa06cc2c112b5035e008877081a3069c1ba81a48193054c06840c7859e1f8a026c3470099031628889ba81870d4c2d640b585a21e3a056c50b0fcd02861a3893a813f40ec121408b8e56091412182d304e226cc88386b68107158c2e0856080f3135c1d34077853a090a03ac21d040101c6713842d1c1d014623880830ece011a026c6ff007f167c3a2402b8b92053c0a8836900a2185c05a804d0056036c0708077007e01e403885af0b66162c434807510ea0c3c38c880f132e080c0a88155029e208c31f864f03ca21c203ac14f02a202d4026802b01c2036c028807900e2149c2d985af00ea054c42182bd02aa208c3a78617028a18d44338637054200c41fb87cd05be027a03cc3710ba21bac08382e280e302d401582df029e054405a8075009a00ac06d815301c2210c15e850502aa208c3a780510c2e175c0a285db01160284150830b00f215a42b3856510ea219c435862f00e221c203cc8130c2e053c0a281510b7e1c6403c8874814305440aa814f1046051405085bf08c611a4433863310e102860a781510141022e03a80b5009a00ac06d814f02a605440708843057a0554411874f00a2051404f82a1011602862b4856710ea18ec433408b816a05440a7804d005603840a280750e9e036c0aa882302a6210c15e809f05420144045863710e9027e185821313f5022e03a80b5009a00ac06d814f02a605440708843057a14140aa88230e9e014430b8145061e1c644fd88110436084c3cd88710542118c319886680ef01d405a804d0056036c0a7815302a2038442182bd0a0a0554411874f00a2185c0a286f30b1a0ccc03b88750ad20c3c38c881110261e6c4fd846308d2084c43388710c660a8203bc02b0666013403a80b501b6053c0a9815101c2210c15e815510461d3c02886170bae05142ed80770ace1594433886b0c5e18ec43882a1061601c603885f50bee425c432407780a202d4026802b01b6038403c83330b1a1bcc3948075029e054c0a88843057a14143a78377028a0dc41b487bb0b7e42d488087330d4a1aa4353886110da022c063809b00ed022e0a7815302a2210c2eb85c909d6026c063407982a205540a7882308c611a4433862f10e101de1538709019100ae02885e700ea02d40268359057a14143a7805102aa05140a880a10b1e03644128077113e086c234802b10fa027c2b48567077218ec44a402b816a013405080d902a205544128077113e11a410d80df00ea0d6415e850501160464063877b0ede01e40158002811705540a8882508d2086c2604077809a02d405080d90b1e01d41ac85050e9e01440a280d700ee16fc8808359057a141488b4077809a02d405080d902a2022c43c8155104a01d41ac82bd0e9e01440a7846308ba119c44a8897112618cc308887d00ee084c01f833f018602b2045c051016a013406c80d702aa0544412858f00ea0d6415e85050e9e17240a7814506d20314231845d112a225c31783b901ba1bac376808a81bb03640a88155104a05141ac858f01ae031423188950c5e0ee43198883042e185c05687190236065c40640d782a215a42b383b90c5e2252062c217013f027c06e40ad82aa05444128617028a16dc23188950c6618bc44183b913f6204c38c40a180ea02d40268359057a14140288155029e054441588630ad60284056846308d22364471863305420c5c01687a48143053c05088bf02aa20ac03a804d016a01442e48369018a118c234839711b2238c3a2862f0e0d03161ac814f02aa20ac0a888630ad60af4282874f0c2e05140b587f70b7e162c46d80c511c6177c03b40c58bf2288a056c0b5009a053c0a8803f01861634431856b00ea0d64282874f00a2185c0a283710ba21e6c408875f015a0ee2061c3710ba21bac39183e4814301442ef85eb12d501de2ed837b0c9e19f203ac04d016a014430b85d706ee05540a7814502a2054c03a80d90ad6036c415884911ca02840d186850dd21f8c46b85f500ee238c281875114461fd4398879b055e163416b83368143013405a807501b2053c06d8051117e179c05a804d00ea036c0a780d902aa20ac10b88e500a2185c2eb83770dd201dc0508079004e00bc4b788d88143053c0aa882b06ee175c37480770bea054c424821705721db41e187790fea19ac471860d0c32235a03bc46908ce238c30688d680eb013405a80510c2e175c1bb815502a203140d186e900ea02841ac8825018601dc2348467113e1834449407782aa05444128879042e035c03b40c382aa054441288790572053c43183770bae1ba42fa861700960464027889701c6227c51187f5120a030a071c5c90bb619b422940d782aa05444128879042e0ae41bb85d70dd217d43b683c30ef21fd4335889f0c1a186444940a186ee175c02681a30dd217d405086a5016a01440aa814f02a2054c07088231086035c42c82b9042e038c438860d0cda2194545850308ce04143cc81950212) (ReplayFast.packedGroup 6 0x374c6e587b9092636b428e904084a3022c0bfc4970246002419741239baa127c6e6408b81160a2c24b812282ef25b44bf414983e24392045c08b0012125c0bf8009092e127c3dc81488247124404a80970926131428681130a8a0e041ff896d07b9022e14584971baa127c6e68e6f0f72025404b84c5092603042868113016615141c08d9d07fe029415e81a313d1014604c817700a20d641b581230116177c155408b870617cc2fa820f0012022c1bc82511c2240942628e6d05c636ea128c2a7055e093c6f782450d660b4c8118db4811700241c883af18a24424004839108be0a9c15783f10e1a2bc4576824f04a21a2c6f7824501160b4c36c86f710061cb43cd43799c320a9c71a436b9c260a9c71785df032a389a1accdd31b9610b41d283b11b9e177c6e88a3d00022812028c1770132310c028835886bb16a422940518012314c88483e30722251c3c5835d00a231521aec5df076238b46dc835b85d6408a028cc5122120f8c157824f188e1e2c4a38245048601441a0830286b337a4004910907c60e441ef878b076214746f58de30bbe3794157894f049e0b4c1228dda857b0f7c4a3878b0a3a36b46ec894f05a60ba41228dc682ef02641ac835b06ba00241b58e1f1c4238341538e1d0bbe0af470d818d048609c40f8817686d7252c1b582578bbe095c0d3436b86e60a9c1b58e1486e7095c708436b854e0abc6d0824f1bde01dc888831286bb374c1ae8dcc86bf0a0448f435d9b9610b415083a50bbe0ec46e7435b9886038c62643599b8a0d64091cddf00120a9c091435981c637821abc5790b020f7a197c32f1c2a1ee41a4c2e31b7d0cbe24b8009093e38343dc8db705c7008c00142cf849e2f020f1c4dd095a124204ccc4301320b3c19781e305c6125c1a484c5092231321a4c34918990d5606080948693125c3d88c3f092202cc04a433f8aa2124a19ec43d07fe0f72171c49705c6388a0f1c49f1c7a133c19b8e1503c638c42ef8b231c51078e00483e703c6000c1e683a8866f133c1d483318846257c1f0432f892e37a424f8de105c70b8c24842cf80120b3c2ef831b87220c5e1d88c4e859f18fc18b82cf18a20a9c62542cf8012442406f83e3098a0f7421e83df07ba31343ac82cf09210c5e0718313099e442424284cb15ae0ea42b383ad078e162c21d8af115da1f3a189ce17054e38ca091cde50bbe048a187ca851cdd0c361d88ad685c70254249850d0b3602cc27742df8aa21e2c42b83e085af127c88842578012442412b8488835f063400490e50006058e0d78162859f12b4305420f9c2a0a9c71840bb8a5a008c1e9409f849e083a04cc09f0bbe026405d8c430556125c15cc21705710af670d8df1031a093c0b242b99c1e086c70642ab842e069a151c7290df5094e24b821b892207b62628b22813f026410d80990176310c00482ab013e125c28f818b812e042c151409f8012147c0048af115da384415781c32212093c128825307de0fc46f78163072201dc121809f03160ebc6d0827103da1ecc1b084d5120a445c05342af80124424348861f02cd0aae6ef8de11bca0f9c1558497092614744c742ab9bca377c153c009147902ee05d85df0436127c08f80090a3e127c0d342a3936a36d208fcdcb1b9e0ec41d2838d078e122205dc21b093e0a84004851f0012127c70881c30176442403b8a73023d0a866e582031ba1086e70a8dd5042f0094109c009000508362688b22840f09c4262907a84070f9c1c9838d000228141cf8b7083c70f3c49f90f6834f0654707416b87c628da091c9111bc5047e6f783e71be902ee0048391220a44241d484d11b420f9c6d3409982d602ec10180990e72047c08d8e211b9a37c42ab8db702430b948274099813237e46ea8e3f0242070c71885df12fe065c714412185ce2fdc0da8175214502660d380090132102c2ef897f084604841278123092e093c0b283a9031a13142488e1a82470024091419587624352091c4230d221a3c0b383a90e161b2c0de84c50d82193c31e4121a18a37ca04cc1a700120e0c2f98195049e059c09084970132048c24884c509be136c1d4842307ba1d4c1ff83808243002409081e307b906566f88dfb1bea06540e1849712e60e1483c41a79b8e37346ec82e70346374438686f91cf61be40d389f0840737146f48ddb1bc2047c6f581e585ce413a04cc15302a202620f1c4230d1e05941d483a50d96062426283ab0d82193c30a41959bf22b846f88dfb1bea1c3488483e30d1606541ee41a795aa1a2c0cac6cb084610f41d484c5092a12443608539095a439a0b5c16b0e72046c2ab8195093e37546df81a5801226d20cac73901c6065208dc0d5023506560ca81a38bbe25fc6e78197884643120cac9d3023505ae05d816b092e127c6ea800902ff26d43dc8dbe82d7038c1c18dc715aa37648518487091209c4262851d0d921b1c1ef83e101aa26bc20485f30dc2439a08dc11b07bd051613887290d9104b62048380823b157401541098442010205dc109023a02ea091c1c31c3904760918243048a09c414b8c43001205140968739023a05264da8db6828b125c3dc412d860601441f1840b000605f44da81af1b7e370c4b98dba8247090c12282971886048c35980092212000c1f1878b024b00846db412382420f7c02883030aa63132028c36f063e)) (q (ReplayFast.packedGroup 6 0x9bc19380928193095c2ef80c9020e125c24884c50022119c107809302160c42150c10b0abd0a2e16586e884af032408384970922004410780930216124c28e82570622129a107c2c9041d095e2a983111885083e2869084820f041c2ef83131885041e0838257041e375212bc24904ae310a102c31d048d048e19383250636048a083cc550516041a091c36f064e0c940428040820f03241248dd515aa08146e840c98492041c09180c90542313215cd11512fd0a862ef8009093e38a41508e1502ce06f483b83e3146e0d22150c97f0022108c1cb40c98192041a0d1c29b030d041e00881a30bbe0c4c0838dcc8347068c71082518022252c6d541a38492068c00882af1c3a252c6d341a384a23732057c051015e068c15082b90bbe125c249851d092213145918e0f074e0e144c742b9892e0ae400484930a3a1244262824902ce0e9c1c281c3131e384215cc4970926147424884c51646373c2ef84a68543125c24884c5092614742a98551054205dc24b82490926154c0048167038626d46dd42a19baa36b46ec81a71ba2177c23341a78e1a0bac37c41a380a209240d18c430542177c0ca81a7001244241f18167037a002402382e3021636e2150c249041e0abc708800922120f8c0b381bd0012011c171810b1b75068e02880af0492068c15085df06250a860288249034600241508b351c610a86028828b8492095e1578c508347095c0d18dd084af2b546ea820585be376408fc70d0d2102be0288249015e048c00480c90bbe047c24f8de101c6386a08fc0091bd2038c71440c9824609240048426815f032405740e3831a0592064c0e30bbe047c12b80c8823f177c08f8dcc81c7177c18981a28193065470d40af80a2038c05780c9041e0924157837281c701441248c4301c638741578e20819338741538e0c815f0a846e6405180a20324057417f8226011a064c0c90bbe0a2c24b87b9012e02540898111016a08140bf8491092613142cd80110a1a157c1c084ef07e20ae20bfc17f040b03242ef8497012a02d404b897f01aa0044211859d040a124428684ef07de182a102c205093e0e5e4968daa840b431470d40c98516125c3dc83970922124c04b809507ca0444393850d0b360e041c185f3002203242779085011611841b28375052608140c343a180420b940dc439782460e0c2f98497012a00441d0839718aa127c12783cb04e217fa1e5cda3079613b4711828509ae26521e5c36b0dc21b8c84243a18022125c04a80970742090c122828d0306177484290870796146430a8661045208bc02283e30c4902ee1f380ba884f059c1e5c1c30743387424f8e30872f37c424f8df8872b105c3ac431b808e11dc02042ab86820c1a096c3ff0259037e366910a81bb1bf41918722815f037c028801101ba177c05782ab18850c4e004831a815f037405784950aa6068c188c009057b26d462040dd815e125428e82bd094e002410780dd072e093c82780030362059a06ec0af092a147415e84a7072a00241c185f3092212b41e782450116090c14680a107960c4418984d70742109c73680dc8743113c1d044a79ba2372c234c3e7131d0af624884ad092a0f3c1f285510a8a154c1c083ff07ba11c40218045022206f415e824504860a5418142bd857a00240b38c47049e315215ecdd5057a374215cc46908cd02be15c848d015e03542ef84c50556119a242c1850cbd0ae605785df098a0f3c1f28481012a124c05a850d0b3613bc1c083ef0572119e5918dce87e319bc39c8e4d0cb21b0c0fc88e887df25fc2a8833d210a0d9414989210d8502be26283cf07ca0fbc256848d07ee02bc1f8846708d30024213c3a9136a109a233cdd11b5a372c6e9802308c70f9c5c240af821603ec07b8091068a02ba1f8c3f109de16942d1865f089e118c1cb8313072a09ec10744639b8e36746d68a4f1bad113e0c2824287e3022c6218009072e083c12783f11b760b8c70843f787c226bc42743ef870617cc1e783e50f72025c04a84930222143428e859b0e4e13bc1c0808b08c2118c2278467072e083c12783ef07ee267a233cdd11b5a41246e544638a1a0ffc1ee80c90c3a11bc4a0908488c30cf4339855f0e72393482c445d8e721c02228c6570c521c0209ec5a1027910d62ef85c30e7e1b2447686c0884f36d42168dbc87ef0fc41fac42d1c210fc615382af1c290fbe71782af1c6d0f962598113012d0f3e0a9815101210f2e0cf85dd084d0f0e11080848773136c1c043118eba105c2e9847308ea0c4206ec34101ba0dbc18180f1076f011c11380428743197c32c867307410ebe33984730c290eb62be871e81bb03742ee8307063e012404285cd0b8a157a1d0c91308990cbe0ec81d1060d046e39486f681bf014408d80090742037c70682a7075a387206fce2100120eb470e80111b46002415780df049e135c1978df0875b177c4888e1a8743014408d80e30742252c0088009122236921d0c5df129600441ca43979bde0a9c6fa43959b420a9c6d343798e721b0a1b5c6c70d8614342d284e8865f022c62b42519296062e0088d9c82373734008810681331ce408d408b8536090a028c09900a2022c128818b065d0d660f887908317125c1ac8491098a0024812818a86b3125c70984910f72124c2628dbd0a3a0e9c011838507a50cbe128808b092e) (q (ReplayFast.packedGroup 6 0x3d407b880d0dfe155c10085e1089a176c2f685e7082a0eea406c233100904762f6811c8da7296c21c8a8a823b08cc2eb85c9029e054c08e82a5854a268a08ec5e100220034119811d0b92176c2e8837b06d217bc2f390cd0da6266c100842107ba132c22943bb877629c2152c37706d2004415248078a3a03da189c5d70ba20c4a402c983023b172408e480387da0f4a400c55901ed1fee0f98854833b06740c347f9829e054407a47f786e20da43c447f5829e054407b47eb8b920dc42e883690fd51fbe16987da8da717241b885d106d21b4a3f6c14f02a20dc41b4831911551fae181855f00551fa63f4837106f617ac0f085f113251fa63db837b06e225dc0ed47e7891a024a3f2c37106f6291c0ee46d385fa1b4a3f1c23502f91f7e531907715011f7617289188faf1b3441b47b78a460dc41bd863903c11e2645e82fc8c8f175c0a885d102a60f3c049826d0985148e291816f079d0eee54587b706f6176c86683830bae0eec54386470f1210e457d47b787622a02323c5db0706175c1dd83b10cc61e244bd864713fd148e291837106f607742058a768a4706f41f18523078a25e40dc82d3166e00aa291c1bd02aa053c3db806d03ce148a3dbc4230f6d1f5606684bd012512fe25d84bf07011f361a3830284b3096412147cb8b9a0f023e4c511159d1f1605a86e90a2202523c3c3450f0d081614d820501151c8639087270a76160c2494183830605c23e1c6e701160314131892509211b9e37387e50f07144424847258872193219dc72112860cec39247478e8e1e0c2d284948f83143428984908f7f1b0c3c887bd8a160a2a3ddc2eb05ce3a8a391c3290e451ec6110865c8f530d0415447a5844e08ac0b844b1847a124c04780fa867712c4249417f93020e04096817e82570cec09542ab857e0aaa3d0c4cf05062d2456b42918522096c1214585812202542c28114833f07e40cf81868f371e6c3d0852d0a5e3eea3d0cfc50a623eba3cdced31d9214ac763477b86ae1dea3ccc26100ed1e5e12c829104851e5614e86c88f271f84271829d00ee023405f479185361b223c7c24713e609123c6c0f50f0f0d2c12347859ede1c347b54471808611c403087588efb210483d82c50bc61ba23bdc50707ed1de62bc85070b360e023bac01907d20f4a3b9c52b0de91dc617f834501ed1dbe169874e8edb1c1c38b476b80d203f23b4c10b01911d9616980fc8ec70b24137475f85a627aa1aac0a706aa08da3a8c10b01211d3e2ab84288e9b10bc4964749863e0bf238ec71d0e011cd61f1842307b11cce17282388e631c1c4da471585021344245871510ed0d5612483548e5f42142e581148e5b03fc12480968e3310b41d247178502000c11d81b302f91c5607080a88e2707c40bc85fb0c951c461d38389090d1c3e28386c68e0f1344243838907091c1626890248ddf14b401186d789121b5c1e946ed83de387a371c2e510ed1b8614189148db70fa46b046d983e23b9a36bc38b00051b4e2ad802a8da3005c68b46cf83e606ea180c52b20c104761b485d106e20c0408e46bb803e235235cc1f1038600840db46b785d6418a354c5a50e891a9e08c80a88d4309240b3469f800e005234ac6dd0d811a4e1738ebc8d0b3a3c2f78e508ae315c42ef85e51cad19f634285eb0cf91a167a285ef202519fe78085e11df519f62f38f4c8cf70b942934349881e0d22335c1f30efd19a671285e11c61199e2ab80d48cab15f42ad465386ce0772328c1ef21c9193e2ab83de8c871a7c381432b86561c0a0fac1f5218d18ee17290228c6f002485e46358d961ca43604631801222e2317c2c50dd118b61a2813e879b1344001892d079a122a30fc4c51015186630c85f10bd23caa30dc9ad044619dc33f46199f6617ac78c46138b86050a308c4d10f55183621782ba8c17182c2f585ef1fe5182e79585e71e59181e01283e707a62dc424182028bf3028c07545f7836208e22dfc5f70bd616fa2fbcfeb0bca3caa2dfc5df1e51071624f81c48b7b0f9c83b45bb8b7617ac2f88d748b7735142f48d4c8b3316ec2f585988b773a942f48ea88b7316e42f385e91e4116e678e85ed1e8d14ce08c85328b6f16dc79b85f11f8116de2f785ed1e3516d6002858e8b671ce438445b19a4e17c469545af88021ed22d6c18d03d516662f88ecc8b2b3c3c2f88f8a8b27001c2c7c017000516361f983928aef093436945758a5e0ba44a74573845243322b8ce990bd639522b5cdcf0be2380226cc4d91e7d15a624f8910802b00540014565965205ea2b1c1ef21d515860d481708a67135c054452783e62702292c55707c1134e1f184d30749141621c83a889ff14743df869089fb0bac3f844f983860e82279ced305ca3e4a278c43909db07cc86344eb892e11821b0c76306c10cc6198892c89cf10e449644d98be23f2a26ac70d17a1132e39c86588983127c12782ae894f0ec464b44678a3a418464e4461931a0e721f7c3e307dd113e1f183ca884f0a6c36344158bce1784111c739044626b21f8c02118f50fbe0de806f00890f2e1d5839c872f13444b6897c870b13441d343738b82172c2744349882a0e02193c18d189d0c6e085809285bf054416f4313898622a2188c5cd0b021d6216fc1130701095e114822f008903260208add008d02be19281dc80a3014406480ae820f) (ReplayFast.packedGroup 6 0xe020a7c015060d047655e8244813b1c3434586350de900d600a83e1135e125422183b880570a74123401580560f5c3fa801502a2055404e837f0069027640680358056008401a404987960e9a017c42d00c900ae001801502a20554408802b0be20052015ca63000a295200dc4971295005601580150f6e175c2e485db0ba2006c0bf8420803700ac00a840b003600bc00480070bd62aa2017c01b002a0f8c0174035802e2a92015c0150ba2176c024401b802a176c2e88049006a000c00d851d00560dc41b4811d15661f9404e411d802a102c4cd811d117a2eba08ec01b0a3a00ac1b88369046602763fb82fc806b008401a8b468093203420c4035900e006a018c3e1205a125200dc01500362acc4c087e908162f340de8193178e0f8c0a88153012612e45eb897317ba126445e899a8037006c0c98bc70ba2176c00a8027083200b62a88907098a25b41f0401b8ba2176c00a80270832064c5e3879d0fbe148c3694015802a206c04e80310c9e00b41b8837b06d2009c00d851d00561e240ed401b802a006c5d78015006a0274018864f168e0b94369401b802a00d4574809d0062193c5a3801b0fd500d600a8031013a00d408e402d802a0274018864f168e0474016811915d200d64a6883f0f16108c4968bc6806300c400a815502a21fa40248ab30fca2f0c01a82e3168d00b600a815502a201240168ab2806b0274018814f02a243ba018c7e9002a0ddc5598baf178605540a7815106e20da40188035168e0bf417287c7056500d600a8bc306ee2acc0188019006a2f5c4028002806b027434083130aaa2b240154031802a071c5e685e700621fb4189403180322ebc1b88369168e0bf4172802b0a3a0f4c01a80e8802b0054003803114aa0dde0aa8151101d00c600a800702aa05443fc809d09320054003800912ee191c5544015813a00c4327811d06ee0dc41bd8369002a0f7c3c5851d12062d4a00ac0151045209681181f105a640f2411c09d006225dc32789b5154900c60aa81510fd201244ba8002805f05440a98949072500b60178155029e05440188867005a20b2018c155029e054401a80311045208629583d2879f14c448c409d879e027440dc977156502761e7809d002e1fae3f28002805f05540a78151118a216c01788288fcb00143f24523802e05540a7800f172e06ec0f381f100da111c5e943cf8b260f3c04e814f02a2206c45c852315361fac41081bb07ae008407b8aa4904305540a781e700da111c0078ac503e22ab23f5c155029e1fac55c89750fea14740dd81e7206201b240fc1e72055206e0aa81510ff3002402187f8900f053c0a888068ff322f455447e5917a2dca1e7c09d05a6053c0a880f512ee22f41e787df00121f942c78aa48fcb0bac2da8acc8fbf2d1c1758bdc879f2e341758b3a813b0dc41b482ff029e054407a87f90fbe0dc404e836905fe00ac28e881b17ae2d1c5ee83cf129e2f343f285eb16e5206e34f8a5e8fbf0dc41b482ff00560f5c5d781010fbd02761b8836905fe053c0a880f50139201600380050bde2dca04ec09d0ff31fe42918aa48ff305540a887f900862b323fcc15502a213f40de804914a91f7e2918aae813b0dc41b482ff00560f5c04e8101175d02761e7809d168e00ac1eb904b0fbe179c5ac409d879e009c1b8837b0bce17bc0f0809d0fbe2e043f2c1c107411f7e1f981c71271027608e814f02a62f340e3823b1186027442643cf85ca0b9c5b1411d823a0f3c2918aa08e6700140e08166879f04743ef811d0fca2c441e78249117a1ccc58d47e5823a0f3c3fc82d30fca1e7c58d47e5823a1fd41eb88bd0fca2c523fbc14f02a2201407b47df962a00141e782490fbe059a3f2c14f02a203d4169862a8fbf04740e08b148f3b154c3fa46d3823a2d1c5748919163d156e00c879c856f108c15b43bb831a058208ec0110ab604743f483bb00560b4c4c08aad20c6003454d455b801a047401389750ab60eec01582d30da618ac56a46d38ab6004408e802712ea0eec01582d30c56418c5b4462b838206e22adc3bb029e054407b83bb0fee00aa08ec11d117a0eec1ef899d07c6156c4db87df14e1156e2ed83bb07be17443f2898108420e6c45443bb801a047400883bb0c56299c2a9836906e21544181824704e2156a315c11d0022053c0a9862b098a02fc14e86d31736133c5d546d382a6053c08e862b098a02fc14e82710da6206c2678b089037054c0a784c5017e204e13889148da7245457b462b823a00441dd81530bae17240a7881304e2268c03b837b06d2080440d83a9084618ac369481d8bbe352a315c5db06f60f7432d896f0c56433240dc1510bb61d644c0816f0fc9204e2ad801114cd156e48a8a5a877704742e4814f02a217441dd855b21de15621ddca77001a0eec1eb851d16790eee3f4851d07762ba440987751535204e0aa815116960122402c5530aae20120c9c15102a6064c049411d823a29aa291c9810a4625da408c37f101b1fa44c0449986e20da42a8802b0fda0bf220ac48d017d047620a811d029e05440a9880d04e212641e7480f8fd20122406c7e7017d1056119837106d200ac3fa82fc877705440a984b701250a9625b87e0823b0474119837706e20f3c18985f104dd047611985d70b92053c0a982a5023a17240a781510bb60dec1b48011001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c09d81cf00020394008800f187e1d5c2f28c6907624464632802d18e60b9c59181bb098a17ac0f9877918d50396063801118cd031e04d81cf0002031c3ee8139101a1d5c007883d189600b462c82e7214606ec138828503ce315c0dc8239108e06740de82492116313c42b80ff1646310405180e4907b003c00085eb18a2411c28e8495098a17945918c4e901b003c6264139801e311a063c139018d1fae21790c4827304e40e787dd01361d5c2f585e5197e32f42e38cb91646131426b8959198a330401a833d092215143f547dd84c221423e2c11911cd121624a84df101904e609c85e50276073c00087c50fba0ec403c883d1646338c262849512b20e9428e8cdf084612141108ce4890b1ce4242907a8fbb000441e8cda8f8b00b43e28cfb05ce000485181bb129e0a140f9851d19f200d467a47c581361d5c59184c512b21de62488495095a14742a28151067a341c110c2e7129d04e609c85e50bd604ec340800119e60ec403c8d01223233740168d0310b20b9c1388b23037613140f386c7108e1f1209cc09b039e1d5c02585e50272215c1108779011e124424984c50a3a2c8c3ee8c808ef3032402380410102426a110c1cf0096026c3ab813910ae1794124813b0d0200b4391822101fe1de42f580011a06320c173811901c91de6119830507060ef442d80010ef2322a110c1cf019201040cc822110bb43240c3485b85ce1c343488389139121668518d0290af042c51b80c9008202041a4909a82731794133809b039e06f40eb81db1096215c09c8cfb1a06000441e8b2319ca1314495413982160c6473681391019215e425800110ae0e84645883d005a31f242bc3a119050d2e1a0834b01e9209e369834f01e9031e09d81cf10ae32ec0638249039e209c2f58ce8904f000441e8cd9104e08e2063c85719761a0400085eb0bca33a467383b100f220f45918cef19b213144138527037608ec1d28ceb03ce09c421181870d8e196c3e480c690af098404585e519de339c429c4d7164504ee2f7813a909f2c8c640413b827633b40088c6f041a179467b4849989a30fc3988c408277003c09d87618bde315209dc011039e04ec3b085eb0bca21442f78c6f19fe33dc661884f0b8e2124685485184b2423412183410307076c0c1484f9646428c26284d704e21b1c6844761839e0044133826d04c2330c2f28cf70ec2023c24b884f008e0f8c1c0484f800206f40eb884b19fe342c41e8849805a33823b0cc6f0ec2024c3ebc7c121091f0e14282368ec300043e1413b801e00440e7800105a204ec130826d198631bc3b080930f8703fc0858c870ef3046417280e48ec31794062413b85a2107c1c185e50f92025404883bd0972042c6438c6f0dd233dc08c836504b20ec409d8cc305fa0b9446b41cf800e073c2f78c38839f001c0078c21002221242f28c3307620e0c1de884f18560964130908d0f86090c045908b06421de41a08185030630ec0e787610fad213e3408007001e308400888490bca30cc1d88c23000201e461d884f187a0b9c8518b23037609c426281e709221b1c42384ad0dd1213e01685eb185e20f461a484d986e3dfc61a484b80022e62424c007184630c410685e51865211e0cd8293030d20f61f38b128f5b10e486343f9830a41f212cc28d04b10c2641e80770bc60312176c5d307f1036e184823501b61eb417648458bc24332155c31d0555210e2ce846b02a11c3e288870e907f04a4667483786c60dbc100483587e6071c313482f87ba0f845df857b0cae028439f86ff0ab920b624984910a72136c0a8482b89a22432414c5ab1309209e16982e505ce31fc3a78cf0904707c4839481b85260a7c0ed48118e7226b449a8677177d203e1d88c80820f041c04a480d801e042c402848d100f03dc37a80fa900b042c3d887b88ff3131473783908fef0dbc1ba826e8feb0f9c83445c787ce43ca1c7c3a50b8e0e3a3f6c4230a4916be2ab864f0e7216ba1a4c553069212523f5c4ad02a11fa603e80428fcb14f426447df896e3d823e3c4b91ec11ede81380928f63083c04943498aa60d24249479d8a1a024a238c10b08e1190e11e86428f1710141ef47678b3a1d9c1ce846d089a0506248853902a500d61ef875d006903ce07981410f251e261f689728ef711ec042477981da420228cc00d05a10d461a88742845f08bc3d844b1896234cc0e38ea885a30b4428c90848deb0d140a146f18156030a239c58108e60542372c51905a21b92369c31d0686053a357c23909121a2437c466d812e024c008820e8c9319b432b464789520542320c1c713da1bc40dc4635800e309a30ec6fb0f5e06ea2edc3b1196d175e0c683b1194917462538c908b9332dc1d88cbc8a7f0b9475645238a7e0f7a21dc457078e10ea25fc1c11ac112c60e081c31a7512662aa90f509621aca079c79309c600ac079849488f303dc19082fe8833009400b8d5a87ef16842d3849487af198c32443cb98fa337464984f919710ee667b8c97049e32f21c0c3b107190dee00f8377885e246a1b8c46d08f226b21b4c33d0a7e054200ac015097d0d2600a877a865f00541fb4313802a1de2155c01505550c1e00a8348825b005409642b3802a0cba0edc01512a5073e00a81ce8327005442b4029802a00a20bfc0150d5d055600a864082a7005430e4151802a) (ReplayFast.packedGroup 6 0x22c10282470f7e0d1c354886b01e219b2300c491098a06c4300460389221314249832303621cc4300cb230d7916ee2dd86010c0516ee30185bb20a9191619487008b7716ec301cc350bbe30ca2ddc5bb0c0335842f385e91ac635645918195098a125c24f88be84a7094c0ca45bb843609c40c6817903ce0ec459183a50c06180426284230d961aac33086450d8e196c6cc41b1986a17a40d885bb001230b22ddc1b1186a17ac31a85ba836306c410dcc350bd230b20d8c21b186a179c2ef81b1117a0ec4001838f074a41dc1e48d80917f12446ae421b917a30d42ef81b10762435424b80bd043630c245ecc350bbe06c42f585e70b7635441d880bd0e0e3522390cd8b0bc635d2191c6810e410b1624985e70bc2091419182c48e4330d42f38c3886531c841948b0285e316cc22e82f10e4122de831898b122922d6267890c9167097c4f348af89a202a20d8c6a3115e093c11c8d8b0bd235cc00489090362000a2fbc009000617dc48448b1802234ba228c0ad0e7226b426d84510cde05fa457c8af1b1617ac6a548af8bca177c6a646e79b0a177c6c346bd9ada177c6b546a38d4617842f38cf28d4733dc2ef8cfe858b124412186a3058a1af437348ad80ee0a744504873881a0e72286c50d10e522ae1648028858f0b9c6fa42c185820b1c12148a988162532453c2c30592090a451c1f3205518b6036800d0c5a03b402146cd8bda178c11185d30ef91ac636686b091431ce483d888f0d85227e22281508d6b0bac29346878d0e1ad244ec4051299226e2218150913307cc3264897800a30aa44ac1f1218d1046208839c89ff13fc24448939e3e17ac7e8463d860e18f22dcc5b90bde17ac7e94865838e2192284c8930a123772449c1ef03e63db23d8c7b1012d1a5629c8150807f1b7434a86c7069a00fa20ec57b083a157a187c3b1061e0e02447c6990f79209e1b388268f7f0a6c3df408980460222266c02509990da62a583688f1b0bd43c6486190c2210a37ec55320d910ce00e84328c6b002431a432386461bf2421c57b108511ce287847281bb15f406e431390b20c4a446cec305023ad2445c019104100ee01d842090cf219c0e081c31a3922262d185a50cbd0fd61fa8e2e910f0b940dd488588de197a441c739124d14260f88e0488f7142423d81508f3b141c3ce443b8b1610ea440c4470a4921f63fb908a8f9f070c67940db865a036a21dc43b0ace1f3a43dc0090e2d21e61a1883705f921d61a1802890e715ec2cd815090e33244666818d19491fee21c87fa90df15240a8486d853a00ac271804d0d9121ae39c87cc90d3166c27785cb0abd043608682ef01e91ec63d8849090cf34440e38dd090cb0fb47c14863803a07cc1cc44d38762134c834485f8b8a217a379c10b0081193600e84cc81ff1bcc3264037806e0e4c07f89a090c3170c2e590aa8e9716443a590de90bf110c49a42798e9609e242dcef507623bea37ec6fd128521662e285d309d1215e00c83d290a30fec0a840ad9082179c056907a8f07151401840ad8bbe02b43c188ec907b1b1c36183470d51203612f8b028f8b1c343e247a3853643d23bcc36506da096c17f458d800e1632385c70b0e721174381851d05a61e8c244473181160a6c1208247009a1efa383c3b10ff22c8a37ac43f07b918162d386f48b9f0cbc24a453388e20f72242c265048504ee1328103848a0b4c83140eb8e820a7c49340e784ca022a072c2651939031e0048001018e18d407285330022003c62e8c4301d603fc085808f18ea0464249851d01cd03ae00480c701ca004462e80eb191e092408187c3193d040e00480c701ca18d4299800f024603ac00885cf04de0b2404982cb191e310c62e81030d8e131409d848518e9173e25c87b112d114ce00480c7192a00443838c5c884f20540c3410384e2040a1b5c12304dd040e063800901ca09240758237191d03ae0728009018e096c12f8265193a109c138829905360a5462e8c9f029e135c075836b192a324c0168ca1030a040c5918c9b192e25b48474427802200240638533193e091c1698c5d018e002407280010376173c38381e7098a32540d18491084e182406245cf818e00240078c4300022c8c0dd8c9703ce07cc1d481a31936108c3024533818e002462e800109ae091c169800f188606ec0f98b2303ce326c64b896d0c0a061a1b5c0c7001231740078a3f188503ae26b827e81cb031c004863501ca022c64f801118ba135c0078c43048603ac1388c7502320daa075c10b04860044146908a81cb031c00480e518ea323c0008011001e317462187310232325429984c5092a14742e78ca105d203aa2e7c009018e039463a801118ba1cc464a8533098a003c62184950a3a00040168b3d192514ce0638009191e039463a801118ba1cc464a800f188612162428ca1005a202c649448580121cc464a81cf193e046400082e901d612142938c9a890b1474298803519250dae00480a918b9073e142853281cb00240638c8f0c6a042c3dc8091018203940088c5d21160b44161813b193e135c14280a682770044242848d0d8d039600480c70c6a1ee424b8c950022252c62e40c7818e0394082813a833b02d41b540e58022031c09d849f001e30fc07285e518d103961d8911918ca0ec42e78488818f073c06380e50fba04e60088c6081cb)) (q (ReplayFast.packedGroup 6 0x10e40fa49498aa241b24a1c0051369250601080030bc61aaa49fc021034a24fc4da80050bc6345249fc003000a030e42880c2927b056c82d493b8bbe32fa48ec15b13c5244e0e1818d17ed12be1cd84af11b1243e39490fa8e2710b4389871891ef070451a4831801231ea29ac42d204a131429a47ff8356061a32ac4d7130d01ce63a87ff00e631f44188c8a86ef0b9c0af40738ffe01cc32a8c7d004a003c64583771881195663e88f700e61954760906d0a3a003c4df8db08cab1ffc48988f70caa01ca47ac18903451ffe3ff891311ee17a448785e3123a23d462d491d98fa316c3828c84921f23dc0398c7f18fa003c0418c4084ef12dc13b8490911b1bfc83646558bc61952418c2e7004a057a3ffc01100e5057e001815f03711b6601280c70005195614d8205048e0c0c1b28367068606ac0d142c584ca0b12272c249047d0a9601281c103721ffc48442a3885a246a039c07318ed020e1f589be80e701cc240891d18fa0a8c152808318ea243c64042a5854620c447b891318fa0a9463a818d09ca176639c817b02f209c40f3907b205a197a272c5e90dd606340bc893b0db206340a485d91dd90a9647b89130bd201cc15188310902247463e8ea71dc63b0c1278237209e09c444682d31c8a0a9439c907b0b661c0c2728654921f063418280d1191614ac48782e718f124ee5a18b4112763b12480c2470e860a443e6892691eb134449684870846125c40887018c360e72152cea71dbe23d477042a3922601cc48e88f718fa31d464085ed054a322c480852b04e20a4412382a3124d0a9637585e914c2297449d8c8280e731fc47b8913106201cc63a82a50e0101ce48e88f7122631f463a85ed00e63b5476d818d127a3b742f4817b1dae09c43868291048e249c08dc2d3023524f65a88b4d0dd617a476b893b804a036a039c91311ee01cc194428b90da1d0c26d828a9273167c3174329896e41b424884c509be0e9c2af83ab0eba0e72039c8f7122617a448e8939190631f40398c8505e24154138832310d901ce1948ee10e7201ca49ccc8311ea31f249ac1f1126710b458e48318bda23da3cac83d048d0a8e16982a28f27269c5c2470198b6321c04f8c7881b706340e1817902f607a41dd80db037118a612480768b171b2c34542b180ee0a74158879489471ce4056845109b605e425181e7099514d64188494894718a4237817f0e011286271879288b310b486242a787ce0a9c87b8833131e128425184590b1614d2489c913191124ae26890ae9227244c4958c7d120a322a495c8f71226178c63f8925896e41b4248886909ba13842af85cd0eba410a491c4c515a5248643484929227322447b8c7d0bd2244a48ec5e311ed244e0948c82921b43840b24905899e42ba07fc42d03e200940dd80ff07a9240682a8c808f771eec0dd48ff837a242247ec24901c523ee138905491f300240128e9491ef31ec63e821718e923d60e1802520b523be1b6908a91bb125c1c8486d892a124412386c90b3e013439c8f848f271254248886d053a1e4c83d88dc91db133c4c346cd8bd21b32255c4ab105923ae0f7837c82571ce442085110c5d015602a812a80e301c421c842f1fd923a62cf86c888f311e407e48e786ce0dbc17f48e5863a0bfa411c1c11045238e1728c8a8d270b9434948e18a5614c4760488f911e0b9c1728eea911f3eb41758ec48c13182444748df8382278a347c49f0d1d23761fb8f848d8328547c3462f8d8218bc36448db99ce063464a482d905a151424948d987b2226e21e889a91af0ba411c48d595a612dc0a9839c82830e742368140913f10fc44f48d38a721322468c3dd07be10f434a48cf9f3a1c347cc46478b02191a3c3c06d001a1e1c09f43c388ee0f0a466c4a90d29232e3e087b691930dcc202897d07be054c189839c918b054420885e3078110462578410918712dc3ab887302a121460e189e288031004428453b8a761322460c15102fe138424a48bf88720e9245ec1c3146922c60038c229097002462e4835800e30820b1c16302f1163624f858c8517091c121886b05161b0a3a1c247063a090a398c59f10bd1c8638688348d2b151434a4407880e0ff40a846e78dce24d2279c4f305d60b9c75f46e786a21d0c32d8367177d1af623a84208d5730b40028c908d5300740108db2824b0074092466d803a00846d646439bda07bc7ab463da1ae0784114865a833306640cd814e8c070f9c313444b8ba6171431e415f82be08e21abc1bd10950d3617b8247048a0d343218abc8283244c22583570282124a1abc3570a1e0542162c4b9058918060e181608b7706c461a4323848e090c37f82b18f7a1b0a10dc00d01e506c62f58c27018716ec06181b10dce1a8c10d849f186a177c4a588b084371c842ef85e91ae506c610d80c30b7630c41d883850022308a061c21b018606c46ca85df04a6363a0d8cc350bbe086c2dd81b104a622c20d8cc350bbe30cc429821a8187086c30181b10186065435e40c38b760a6c0458205048e003c16980c3056209046108527186d0ac62dd829b048e0c8c3e68c350bbe1efa061c5bb01161804047829b0e1e003c1918011186a177c3df828b01860ac436346018c0230d2301c5bb002206c424b84930c0235b414d8205048e1ec407889c68c03124424983230b76177c30186010536) (q (ReplayFast.packedGroup 6 0x56c039881321e9056e0b9815b00250b3e408839c82b70cbc0ad84a10c3600246238c49096e17b43f08c55059e315a250c15b0a76078c460832f01a601ac16284a10c360024002867918ae31541938c4f1892308425b88730756379a33cc5e31891186e035832f05c6312a197c15b217a00240358b9f199217a4197460d813e334a2f9c739110a132a2bec5e30249128e25185f282b7056c2be8c4c8b5300044aa457d82b626d4004800100d6312c62485ed0a5a31542f18327189e0f4c1ea84891d760f8c211849718a60e742f483ab0c36379c62b420b82f609c486c860082b7056c03589b5041615f44df81ef085e000402d80e1037515f60f785e321ca3f82105c00902e6082c1e5c91d02f1056e306806b136a15f4069815b046617a41e5458b8bda1df417686cc82b701ac4da800102b632e22bec60d0a47002466444c18e7216cc258c7030afa1c9a21fcd691b02027c696432f90a233720c9cf8d1f1206342ec41258ca23e5a067c58b1081030e124816480d700b40358c9500d6030c09280cf065e155c327800d080a14940c98ccb10f6319a197c0cf0aae14943278193018622040358c31104633aa092c0c300d6033c2ab85250c9e064c3b58cba819f00b4092806b18fd030e016806b189a01ac09280c30c623b242f488511dad030e292855708460074061406b80d6033c3278405065e10fc440876b001a12c47838f1f06be393a258cc8f0eda317223ec01d074606ea21fc06b019e0cbc621876f20c50cbe03580cf0c9e10142928423065e003421f8461925a318a21fc64f001a1dac44083e30cce41dc21f876d18d631b40e181f10bee05f411a81b4887f318465e8105127d0cbe32784050cce0cbc6248851199d0cbe05b864f07c641dc197863118a2313c26085e118a90cbe00480fd9172311a072d0f722120eac24b851a819f033c0728c7481a309c419740cf80d6033c202897d08460344230852281a3033c07285e91882214464140cf81ca033c63d800d18b60344268884e81a3316c268827f0b51033e072883101ca22e4620406b80d6033c068864f1102155c3b580fd0806003421f8c5d09a20a0405481170eca08ea21fcd431e2207c421f40fd81fa111631a86aa81fb01ac06780d10c9e1dac07e858f1a8a1db40068d2681fb0f8c6a18f07000e41a478685e121423c4a068c0e500d631d2067c06b01ca033c0688d111a6607bc292864f016e108c2018d431a9a11f46a985e31a96431c4ad8d4e81a301ac62180d10a4a108c2ab80fc887f0df478740fd802e030a068c0e500d636b406785e90962278a067c06b019e34446a2801d0c6a000a067c0170006001c35540c383de06ec3af88de80d705cc06189530e2a149432788810aae1dac222843f0806077c20080150bc601ac034806101a219e407e823105a605540678095049216d411c8c2a82bb08dc0ae817a92a71c5432789530b6a30b24a9c3e3001241a44a98c330bc2442424f8c3892a7005c109476b8aae149417d876a8e2b03942da8c248b53178464340c381ca16d42d4864f0e2a100c4a986eb0bc6030c54e8a991a3a036c68d495b8bda16ba38ac5b50e2a000c4a9c01d18411c5600486aa8b5316d40728d0f0b52178c3288d388b5303942da8d3700121c5205bc5570a4a02dc17d89530b521c224a9d0f505f6295c07e48df803a07bc02d40b78aae43d417d80b701f91c5645c800308cf005c68740e58902039409284670e2a3172233c481001a039409289b518860b94233432fa0f60de4285836907be1024197446780024112072c125191e049464a88df01ca119c291895b12a5118625d846092a7049400683311c9d209610c851d12050cc6268833088cf039446f89b508ce04943558825193617a44a985d1866e327a233c1250bc63242072c125192a0e0c46f812501ca26d400685d1070a212a072c8df024a26d4006884b09a2039464d82190bc2119a072cf5f04fe039246fc8df024a310a4afc8b71e0d237e46f8125191d2576211892c912b07c444a48df8042056e0f7815b1229225648f815b931606ea092c02d11be04940ad89b500122cfc6658ce712fa22742f4842319d62254674495b880a25f425d842308c1148e29183dd07c2152c0964523888a227c0968522824b056c092802d199617a44ad412582b600b410980d30249256e67489418386278c626415b82b60c26010895482b7237c4ad839702b626d40048cb682b7237c184895b02e6056c4da800910e239dc66a89411d7633420adc80d004226d4004815b19aa0a442ea85df029e333c0e1905b125a334421181fb211d056e004802109a239dc0ad905b19a2257c10c495b91be0c244ad840512fa1bd42118445002a11824adc309001a26d44abc00918c50c264ab85e30612311c2f481ef21ca19347d2430991be25f4211890b02e6256c202897d07be108c1d483a5098a0eac1ce83090025256e45b8c5692af26d40048cb7116e31224a0c8a912a524fe2f08cc291bf250c49f88df128217a40068c33184630d40c68e770d7230ec4a98c36928324fc1c1894092a725342238810927f069435589b491bf00844a988df1286255468948df92a624fc01081ef11be43946b5895585ca057a4a9c93f12a6069401089551a36063468a85e910ce05ec1388989037125560e080051469254e4a180c283eb) (ReplayFast.packedGroup 6 0x71c3c4496185d626924adca051df925560f58c2c92a7070c27e493f838e25ca3c0c3e9000e0e4c73d88568c930b9c1728e4886a31e041a88648927b0b9463e493b804a008463e493785d6408248ec91d10aa3f348638fd4923b3f3c8638fd691fb099c0a748fb818e22e246fcf25000e355246dc8b71ded230e2a984f6918339440318e6491633cbc3708ef6910b14c40d346b18d6232da41acef5000a3562413c57d19491eae65b8009191d1dae12a8c8c8ecb20d462446058c0a310a38dcc43000a308235cc8b118c51ac60038c2a8ce3335c0038c3c8c1b31ec0038c248b2333540038c3a8afb001c0638c2882bb0a0c0ae450185ce4142257c0f121150aa6130908d04860d04154836d114e0c0c3a880d8894712dc3d8443b9bae04a46e8412b82561242032c42300c910c616e856f00b50f3e22b843a872b055c46d434d895212ba199c365104d0c8e00085008077161c01d40558b2e01520d8c61703610c4e24683128517145c56140b78ed602da031c15700c500de003803681d70d9407542798cb60d4432b425385d60f3a126c5c50729092e14182370476261c358817b049a092c1998591031e09e211ec14f03f619c426541ad8c3e162a0c9c0631929036e8638e5680c7064c2be80db00c5064e2be81ad00c7094c04d806b00c6064c3d58009197232dc25b906d04ee17a42488547112e330465f8129198a136c461837102fd064e03181931975018e129809b00c601ac0b98431093201cc30680090eca063416284a3096e41b42f48491069a0a2c0a4871b047a070c35c8b9106451ae63f7878e847b1244162880d19fa340414884db047a0c8a145ccdd0d721c6c66f8ce311f60a2a251c18d0862018c0a4871b19a2128c66a476580d61264039806319b633343b285ed101a12dc2f4849119e633d40948cf90522136c145823d8982421411e80948863064c0318ce7031a1c6c67781490bb233aa129c88500c601ac2188c69031a31940a482530bd231b463581290bb231c2129c25318c522160c9843118cd064e0c9857d035a15f40c980db80c6036c00682a718d106b60c68001035915f628f857d0d57000c280c18d02c5064e3558063032632f40c68ebb1cee33042ec8cc483271eac00081930d5601ac280818d110a05ec138861121ea01ca442c18d0e36225467185d919bd14061c1806300d6336c2688a8314fe17b467b892d090e10ac212849d093614041c247ab80d6183428f8cb88c1b018c035860d0a3e336a0c9c6ab00c61eac44280091f12063475d8f89031a05ec1448192910b147c46047ab910a1eac47d90f48f571aac46084d100d61eac03948c18d562214035820d19911836035800300421832442c063110a002466648858a3e15f2355c0db110a1df4460818d0d56063403580730a5a05242188c6d0bb2122c2678c709183018c06d800d18d12216035843118c9064e0c98f909103003473a46ab972243d2306c07311fa1aca2bec06300d6336a22ac52d00e510c600680da854f0a040ae41218002059a031c12101b601ac03184990fbe1f1c21882a7001a1f1c3ef82170c1a318a153c06b00c6048424c87df0f8e10c406984810dd632dc5368a6919860a9c49d443199723324670824f0bed0d5614084548037006c1aa42af801a31920a5c945024b017437940638bc6048406d806b029600241578ccb19920024355810b000215f4218815f19a20f8c1698a37008625144f08125044e018c3c080ae8863057c58b83d2855f052c004800101b6048403586ab199232dc08584310d6620343c6851d04b6053c03d90fd0085052e03582af0295213e3f48150855f0abc10b85f7049e1dd62f08ce08297052c03582af8a3e33220a5c12101b601ac15780d30dd6336453d8a7919761acc0a5880d04b609946188ced02160a9c3c6867519d10abe28f82ae8ebf1e3433ac2b30daa053a157c12100d632e4359824904ca338424f82af0bbe3372321c54f026e03da0a5c1c100320bec1f487750a3a052c07d447d837a1bca090c5e300d6036c039867508fa213c0048cc90bc2334c0908cb70eca20342ef8cd10ebe17541488643029d213e2f1883f8012332a408c00d1d0d1df60068c608a7714ec460476f801a31b23b2c02314c91d7e41f8cd48e2b0b4c3f94703800215f233ac47d0bc60024035807301b6148c296800d1206318a321c1fb0cea132a2bec93d1d7511f603589b500e5036e32180db08fa00042be8c4f064e06b2321c47d0afa178c30241ad82be05e40bd8235035a0eea302c009189115f623e83cb83de0f2a23ec8b900d60d3e28f8c4a865f0c9c0f58c2082b7042c2aa8e6d063210a405c8604824b10a44a289e10a3a0d3c24488ab092e0c6a06dc06b02b601cc375812500020cbc321847d15be2b8c2f18df30bd2036c6fa447d80d6056c0398125065e190c2be870303de26fc28e847c8e0700142f186511ad5190e002800902e637b47c38d670216190c4df851d01f60b4c4e0432f824a01ac0ad807321ea09c41979055001231242f18c4e8d9b1e3415446798e7224dc2d944ff8f721d4420989b8824b147c09244a1893e13fa092c4a100d619e40928dee8cf301ac0ad80730d6643d4124827101c62454707432b8e720cac260461b9c5e04a471c44a18a3e01ac0ad8073117237bc35982490bbe2cd4708432f80d6)))) (q (q (ReplayFast.packedGroup 6 0x25921e0c51707811b4601286d090b317b4111c7390bc600442c5837310b21ed411182ed13bd0d362a8834d067d269e3dc85130ea109ee6718ce104f631924d1c5570a4a03dc2d58806934307040e18d30933f00240028d7c80cb008c2988064933b0014617499b800a30c24ccc93b0371265e0e1862688c7400c80384631f8526567db8fb111da3ee24c9c1c11b15262e26791110d0e08da4bdc3030c3b0c84845406580ca18724bcc2e70c5525ae17f831d11dd0516174823b028a1bea315c0170c5523de00b88f6928f10041ee48cba18a339a44fcd47038e3caa44ac9a51df921562f1832912491b764b78ef4813b147404e466d87fe1bd2323c1e721d50d7e0c98ef885b7172c2e1855881b7326c3368c930dba191c1af80db05b62254000802d0c6a003c650876b03e206ec82d867b85a60bac0de814b18e90b6e16d835f0c8e19ec39ac553092a1314249849707261cd41d442db85b6000c0108c748fa3154c24984950a0e13bc2d1898485b70d7c2a98647092a124c28384970966227c16d83da8dbb1b74649835f01b600343e880110c0a22dc3b547d1801a00043d58605005a07cc1cc8ca08dbb324c1af800d0dba123c33d473b892a131427084dd025a25b41ed46dd86be0d2436e8002891f154c085848f01ee20a409689468cd710e433546dd80421cea1afcc9b06be19b63238025085a28148628c990bbe325a323c0db19210d7e1af86471926325436e800f18ea25e4646464786be036c649800d192a191c3368c4318ea0044646806b194214bc830813b193919b63368c8f188631d417286ce8cf719b400146478cda3724752867b1e0e191c03580111de90d7e64980db10aa0d7c3e84895818e004a3e8cc950dbb31742738c4286bf32541af80b704663244007807718ba134413f8c8d193a0d640f88c9f0dba40ec3ca435f801e323c646835f18b9191e7928dc9087207cc3e886470055215642a80db001a22544658011192a3234621801d027632748308b172041232e6e48011116e3bd244ac8950872149c1d48c9505a6133c0158c9e912b11142c78d1090ab0034008885500d6323242acca11886218c64747d190aa3c8a06dc0db19351bfe27184948b4f0c4c27785a701ed19965af83d48c8f0b4c367454b925a397207cc02300e5036e07c827701b511b60c08f3086d717b425b87b906360b241b540f9992a036c3828c5d01f2036c2f4800d08da3dfc64c446d9b8a24d46e840db81b6324a07cc5e901b603e406d846d01b63cac00887051cad11b66498f7f0022003c3828d9c81f33c9c79a8f7f001e373206dcc9b0bd217b464c85e31196036c37f80f90c8e10144be83df0a3a152c0078453192a11b433284888c8f03e400786471b9e352c0e384328c8f198c32388671f060e841f1864f1b5903e607c87d1001e2254173894f0f1714743c540f9801e225417388631a22219c07c47d1801e1f42465c0db0dfe252400785e311963d2c4318dd0919725243e8889505ce0fae1f5894e912b3d0c2788dd88fa33d4c4318dd48f5f005c0e38b9881b7036c64746238e1a188a37fc5e30dfd1cee00b8d328dff0f1403b86ff1dfe01ac7a782e710ee418c72c800d1ba51bfe646806b19420f1403b835f10c62e4a346c3c50807178c03b411b8486046c3ca40db8bc608cc1e280770806003c2f4801101b63ccc4bd8f3c81b7325406d8c9a8d071014238897c81b7310c21c81f3125a036a323c4390d05101e3df86ff0e760f844d784528807050437e84b70022234c3db87c1114e42121bec7c1095a096c04a429d880e234208dc2490d961a3203bc8951926323c3238efb0806046c42d8ef5041a392c56b83a71e06131403b829d0d8e092413286cb0d1e3c0208dc11b06fa3c0a08dc5ed0bd23bf408d83311c95046e08d8f0086fb3bec267890b084625f43e885ed1a823bf4780837d0f5e433a08dc8ad1e0a1c3408d46478806191c45b8c97192208345d0896a8c8f22dc0358647099e0ea421185ed0bd225f4621894d001a0cc41f1898b1845191e1c1806b0c8e17b42f488cb129a2274006833107c616c44c5ce5f1cb624fc72b48cb8bd217b40358dd913163744386811b06623672323cdd7001a0cc472e42b19eaa0bac755411b8056046c158440388063bcc78586471e1a3c1c1d887ab071d191e4c98dc70432253444e85530a7215141fd84010c8e232a4c9c06b1e2e1bf435b8ea289570cf401884ab0d29100e2018f331df601ac7a188b71b9e086428e844706923a9c17587fd0f5e1bea201c4031919263634a8989895a20b2201c4031312325445b8c75131a25341f1830f1921263601086050005100e64a806b116e310c10c894d088e15141fd8403119a20b4373498b8bda37524c4c3491929225644a8c9293070034728496b9b9218142694895991a25ac6478895192d26061f1897292f7373c2738e54912b326c4bd8895192208345d0497b930222564bd81f1218e2254211801712fa309a4bdc5e9193125ae649897b191a325464b86fd0aa612542628b2312d525ee4bd8c928283101425b814112f925ee4bd8c8c9303310c21c90c5192125ee64d8c7512f301ac1ad8ca08ff31fe41d3415d82ba33520b5c1bd02d525de1bb8cf082bb0574001497583de0e624b8c0070a3d25be00480071a811b6e5d486da92d721c475d8f1e92cf) (ReplayFast.packedGroup 6 0x9ee073827b1bfe20fc45c427b81ce09ea0cfc33118c503f60cf814e81cf0d3c000809901ce313407e8cd905a217a467442d186d233bc14d82d086d3202c00884d718cd03f60738099133600446338c4d0bd20014000836919d6178c07e897d19de108c4944369913233a2073c09901ce2104625836918a60ecc62b8011048230fc4958c58876729642678ad7222217b42f184fb18aa313c24e83a9215e433c4c383b308562c621b4c0110e0a30fa073c005000202641b480110536039c12085e30bd203f41ae842f125a246c639435d80023374168c897048d03f62f48241053617b407582470e860b4c18181cf12ca30d2073c5e901320da4073840705360044002835d01fa178c426807304861e5406282d10635101e04c80110f4603f403943978bda338207ec00106ba1d34296903f18d9039e2f483c501320da41cb80050bc6004414d840701fa039c4804407887207cc496864b18d2198c63543978bc6101a1b4c3970b0617a41b4882b19c60dec686482b800202644f2899d19ca337445a89650c9a31f4169801103ce251412388c714ad0da631f86eb0bda00442f1836919c61d34638436993ca29d4670836919b5160e19b83310b050e5e0028397119a20ac2c148cd9056338c3828d04872f0e5c2c184cf0a0a23260088c6c872f0e5c2738c369187070427e489785a625921a7c34f11723132341c0990536090c1248683048d21661f083dd0e620fec373434f869e22e4420c011066230fa341c2d30d05101e14d85ed0486101c123482b899e1d9e282880b19bd1cb62d081428d0700742c7c1bb02ca079c47a41cf880a0cf41ef80f10eb1026604c8c8f0132073c621457fa18a3d02204c7390812124a230c90b1e45073e04c81cf086f22e40638c9086af0b94074872d0471073e008857f06ae0dac04c843708c20d5c0398b9f0652073a2bfc5e906ae118421b8099173e152e7988d470f5e3caa111cd551e62088c7a5446186ae026406d84610a2b101419e897d07be23343b3446186ae1bf41ab8443896e234c3db84b720da1d9c3e08545128d10de1ab809901b60d345cf8c9286af026464a801101320d5c221843711720004230842f0e9a246c72f446181323cc4728882b00e6042c2f4895c88870d5c21b809901b6101419e897d07be1d64221857f0d0615721abc357013232521abc0110bd2026406d85ed086e22e41ab885908c210bc00082bb07aa01cc28e810b085221f417989aa88cf32640948c9e88c33cb47978e51050a262a0e7cf2f039e39421abc09901b6101419e835712fa170c21180150022242c1ce88c90a2a21042a544378132325421b846119260dec65044618bd20264230809919421ebc64c4437886e17a404c8c9301b621644f28c9e88c300441988d26886f0264008833118b90ed6175896486d3133c56b911111da242c86783b50766127421b8b1886af0da41ef83e1088604b2111c42f0ab504e601084668133026409c871b06ae181209cc099044604e21abc5e91185088e04c8009112e088c23084450022056c0858cd7136621f41ab876888c3225c111809906d617b400287df132d0a8e37e899c844702640048223107e0a8c664842f00221182151c00904f70cc42c742238bd209ec111809911860a8a4aec5ed1351230e44b80110bda230a151c42f078a0014000899b13ca30ec42c891b187909ee2f482230132225c4ae827b000a00044cd8c3d054630da4aec099112e0004217800507aa0f4428e83e30bda2134008810b085228dc43e82f303b909ee008842f00020f541e8851d07c6042c40385c50eb1088e4ae85e90132225c111827b19ca17b40f28ce084f7026400288970bda1a0c4cb42238bda26b4111801104f526b6002864f0b5e10144cd83371875257644b895d0131265e61e81e5187125762f4800501fa10e400081f302be0b4c02d864d022e251461a40fd99be1a0c61b4099813203f2461c10b13511b3e1f1870d132d026628f80990d9e225c45c88c318951b3e45c8099112e1b3c4ae8c4a92f300446d0495d989a257462c897918420b9c11c82490216278400889ac92bb178432783e3189241a462746cf8bda0262218c1f3085e00741e8903f0d9e159c21847b598ca33241068cda8b1f00446314583802231c2204c45d0b061ed204cc099069f22e41a7435d99be139c6324099813200b445c89bc84a3079463940998b1e225c45c809912ba388471f89791a4226dc12487b9092e094204ccc55049e17dc2ab89af0c9e14946ff85b51a2a199c2048099066e382204cc09906ba1ed24dbca151c7d163e45c88970b1e26dc12785b5142a1a0c69249b79c7e25e43418d208b1f155c32789b7080a219c539858f1a4126f662a895d83ca316244bc95d137a04e662387ab112e273465c8139010632ea09cc74d027127364e68cbb096e41b43b3897c939b00444e3c33118c126364c68030937b25744da88b91b6125764e689c7000a00044188073137a30944ae8377191525764a4897d12ba31fa4e6c5a9138f22e415e49c39276000a4dec01118b526ee18b87f8806b147401a48198216154c07d834581ee0d144b5476386361d8c3dc412790321be483a8126936712e43d849ada1160d944b549ab83ba1da2414c553091e042c07b8829100d26a643e876911df077405788ee90fb0dd443e451785ce)) (q (ReplayFast.packedGroup 6 0xed20bbc18b01fa01345cf8177069a324a0bbc0110bd20f342f681951eaa3aac1588f491ea21ff40bb894e832b178c2f48929084621620c5c011009a0d240c58b9f1ca1062e07e80990bd2013424c834903160a6c04582470bda0b4c2f187bf0e5206547958f31125e3cb20cac099009a03f40c5808b0536178c30f8368831717a424c8349002217b45cf8f311e5e3cb426b83a707563cac25b8ad3073a128c1f1889f12e503f602680fd188505de0f3851d041d03f6026843681cf0a6c3a18247048200443e683030d861e441b2836703fa142c0d184e90356168c307865c818b279456b8f1907623ca204dc04d013637340628dcb01ce3764495818a81cf01342f4843a818b013404d8dcd009a0cc40c5409b8136013464a40c3809a3cec2f68f370bd23cd44d2894f0f16352204dc09b009a327a04dc04d066e2794649404d8132039c04d808b040a0a6c123804d01860bd4062809b01ce026404580f30186137c14d8195048d030e07e80990136013412080e709ce0a6c123808b049208141da83030c0a07f40d1818902c9013604c80e701360a6c12380f3009a030c0bb834e81870264073809b009a0a6c123808b01fa09ec41e86310c0a0a6c10282470116420c0d18189018509ee04c80e701360134016893b0132026c14d824705a6022c12480fd04f618142c7427b8132039c04d829b048e022c318888d0d85026e07e8011187e026407380fd013609ec1ae8c49080e385c15288f91a460af4719440789ae312c47c8b2318a2177c627435d80221f4215ec5e700a109ee07e809b0c0a0af204dc0e70bd2026c1a480fd04f60094625427b8132039c27d801101fa09ec45e84070e3509ee2038d1c81370d7407383cd0132039c04d85e901fa145413d435d81ce17a407e802d1896315c0948c508137039c07e809b06ba25e4008802514ca36a204dc5e901fa0d7404d809901ce160c2f189250bda13ec304802514ca101c68f46099c22384c70c8e0f1c2a070c300c6630c45160e04c80e701fa0d7424c893b1896299430d435d81fa0264073802d02821bf42f4827b90ce13ec68784fd1a49065613d8177862603c43d840fd8132039c0bb801d01fa06541ae842f0cc90d76273829b048e0b4c04582490a46163a0cac09901ce03f4045829b02ee139c2f18369098a17a4405835d03290ed6123886b10da18c436140fd876a039c07e834911722e7c29143b58132039c00880fd076a2e7c25b8ad3100a0a8a1dac3490bd2065600e88bd173e337207ec19501fa0074008895700050e5e254839b11a1065604c80e701fa0654039839709ae180485e4397936a202c2914195805a0e5c26284d70922125424b8601076a177c4da8ed1032a3b921dac51d003a0ed42c14601801233521dac01d123222f4175901c872f0e5c1d483b5084600144bf81b0876b0ea4211897f11ee06c21cbc02d003a0e5c41883b48b0722f477443b5917a320a1cbc01d0c12002412bccd7076a333a07ec09901ce03f449185e90bc6202c45c839719b6338c4c3827106b903f604c80e702ee178c1a680fd048e1d0c181836506ce07f43ff40fd8132039c0bb834d01fa097c14682950022053c0fc84b70922234c3d887d3022a1964202825681fb02640738177069a0914121829506060c8482640c589221b1c16580fd018909ee13d849286d3124406286c6841f1254444893082ef0044073809906d212640bb860101160a6c0268247041e160a300c7d10c0200745328e910ff63a4a1b4c1770132039c1b480f30536091c169852718d90da607381770cd601cc1b4864b002218dc34189230a090da6335809901ce05dc32590ad0e8e00441b48c648cd7039c0bb802d119200443358009217a1a9a335c66b0d4f391c3fd8e488cd719ac341c6b51d0919ae0a085e9134210ca325c0110c032e7c74641778132039c04d817701160a6c026820f048e160c30046318bda178c3de46018132039c0bb804d098a0a6c12382d30a4e1d9c14d824701160924102802d0f2a0c0c16583670686068c0c481ab0c02177c67e41778c6205dc073864b098a135c24884950a3a19ac25b8fd88cd707cc35d864d1fea17a47dc464b82ee039c2828b9f19bd05de31881768c131a9c1388243048e1d0c124830302ca0d0c0c4818682ef039c1a4801d0132039c0bb84c509ae1244483864b0cd618247ec464b896e3b420bbc01d005a14140bb8ecf028217a469e8ee7000a22f20bbc6091fb60bac3158d7712ca05dc7e84609828217a43048005186d182645e90171186364a2c1c34f01e21f9a026c29b048e1254026879080cb0bac03244fb800a23da273c29b048e0904102808b06920c0c43581fd0f221b0c30481a28947042c402879d0b4d101e08584a2879b178c49243b38216169a1b4c1f30d76270428e82d30e110d3e249808b122e09ee047880681cf039c004851f04f6312c13d8c4d108209ee31880e78132039c13d834f1bfe3ebc1b4829b0116091c12482d3107e007c2c7436987660da47e143b3802239fa1b4ca3f1f5d0d3e13d80e7069e37f43028011079a367a1a7c27b01ce02641b483b304820d3c34143b386d209ec07383b2869f0d3c29143b381320a6c008824705a60ecc217892d11463a021d9cfb509ce39f21b4c27b01ce22e429189e519a90d3e21780011236335a168c5051f69) (q (ReplayFast.packedGroup 6 0x122421183e3092e1c02019c2fb0239007e01a80990066007c77c81931df203f409d8f0a803f026400f80330bda05da00fc0330106016421785ed003e0ea4267842f1e4643142ef8f4080b300cc0418059085e036c04d89bf0bda1ce41e2851d0a5a1c742d9807305f63c1c4198f0e813700cc041805901b626fc28e85b305a6202c103823a80b301641bd813b1e2d01661e285ed00b1020e041806b1925020e0198099010603840514083810600cc04c809b0147178403b409b80b222e406d85e701360cf42f080c50146033c38884c510261b1a067c6970d321b7c16f8096814700044ba8f2481370074001897511bd020e2f68033806a0264041835f013602640198176813700cc041809b019e028c068801f803e10bc0c589e5140a3c8a051c0db0e72007c217806b0146177c06d806b085e007c39c80a312be185c21780db125a43140a388ad0ae1028e051811d07aa0bec22a40cf8136007c2178033019e118450280e701a3177c06840cf8136020c019801f085e036c1ea800310160f4424180cf22320e1c790418b93ca3d220a3cf131e0e3c3424f83b10f560e42073c90b1e91034621789e50afe3c8a04dc08300d6026c041806b00663cb478c849f01a2444479740d180d63cb424f80db019f121c38584c5019d00ce041803501320d7c06d8083013200cc0688ef30bc601dc21789e5125a3c0c4568e4a81a3026401980d11e060cdc4f28ef681a300cc04c80db010603440d68ef681a317a42d78ea105ca051c11d80d11a8100ce04c80330806039c4f288b71e29039e04c8083006606ac20140338066062c04140338066020c0f78027003a01ac5bb8b790706178c7948003037605e416a82dd031e06441b04033810600740ca842f0356039c001842f07a200cc4f141ab80d606b406d419580d6351c035838311d618620c5c06b01b6202c4f284c50b16327a073c90b1aa5020e0738099010605de00e814d8ed6000a02cc01d12ea000c02c88de8107020c00e89751941039e04180350132039c77c80fd83023cea073c0830132039c07e8f0506f63bda07ec0fd00b300744ba8f3103de278c21790f307de016207ec01d12ea17a411140e781060264073814d01fa35020a6cf0505ce051e2f4889481cf039c07ec40512fa0f7c211851d09d61222073c0830bd206046aa88eb1e95031639f885e810700d404c80830d4a039c06280fd078a01dc0a38ef31e0e2dbc5b68f131e2e07bc00e81790376278c16c82e10422041448a82ad0299051e2ef8147116e3bd47828efd020a1c34725862917a1051e45b8f0081fb03f478b8f090a563c1c8308f1281cf0264073868d01fa3c5c1bd8f0881fb236c217801f123622dc78240e7806a0264062c1471df1020e01a80830ba23252056c3c500b5020e073803501fa020c056818b02ed02b60628f1b1e4e10bc2ef90c50159062e26789e504fe3c620bbcf1b1e4e171c79a40c58bbe0312073c099006a05dc77c80e71e0505de04c868d013200d407e814701cf178c0734147916e3c2a07ecf391e5e0dec7aa408381063cb2073c9e500ed02b64f28f328107279479b4035806a020c4a480db010600d42f680ad072e20b42e983fb11a102b6056809901ce020c01a86fd01c23bf47828f010d260faa073c5e9006902b604183c5006a0264201408381b600d404c80ad010617a4073858b0bda131427184db081205fc40585f31dee191c7284083810622c2073c0e7173e11b2056c09901ce2e7c04dc8b71e11016e2ef8076806b036c04c80ad00b600d4061809b003a039c0f78b9f1e1206ec16982e50b66155403940e7973e3bda061c551067e102434e845c8137026401a88b700b602b4119809b1dee01dc2a885e105e1026e0568efd0b8e3bd201ac099003a026c01a8c8d03de030c1cc8f310692221c75640c39e2e3c241a487ba806b026445b809b046601dc2fa80ad00b63c1477e8ef7069219fc75082eb006a253a04dc0ad003a10bc061809b03de039c1cc8f25140a3d2a073c42f003a028a061c42f015a007406140ad80b6039c056902d08a1039e02d85df003a039c0f78b9f00ee0e64798856302fa397c13884e30fc210d4387829c81cf3bd442d8efb0ff243145cf86dd084625fc77b405b81ce016c0bb80fd00d62e7c0a38f0881fb3c0c77e812901f905de0738c8d01c2323a051cf07140a3c3a02dc05b0bbe028c0358b9f00ee051e3708f2e81473bd477d90c5164610bc26289071ded016e2ef805b00ee028c070c01d03de1b841cc8f5481473bd442d8ef7074a108c4bf896f0ff1016e07385df085e0074240880b07a20f542c485672232216c22f84f503de05e44f1906302fa016c156821106160cb40a380e101461ecc2b7818116dd03f60168ef681cf22dc64640c3916e026e4ad8ef481330134621804d01b603f40bb809b0132039c04c80fd02ee026c14d824705a601342f480110706062c0e780c31cae26942d840c3813203f404d829b048e0b4c12083310185062e14d824705ea0b4c3a1808b0bd209042f1848505221efc0a7872903f2068c11582250de6062c79589a51a8d062e00e842f0316156c6a48d550a561bea0c5cf3512363d2a0bbc04d01b6004407e85e9009a062c0bb8e571c822e7c728834d0bda397c72d82eb134a253c3c58d2682ef026407e818b02ee0a6c045820509ce) (ReplayFast.packedGroup 6 0x418c4f1818905a608d417281bd02e22af4394872519d6128477640d38bca05dc37580d3036e044c59190c5076213141fa803502fa09c4364872907ae384c1508e1e806b07c401a8e13054338dc102c49f221d044e0898e0e836f007483381ef20c6278c0c482d3037a05c455e87290e4a06dc3f58cde836f01c47f68a052011034e00d815702e61424151817d04e20a040698e031bfa24cc70240d381a6006c83182d3049a3efc2188fae82ef006c2f281b702ae078407c82a30b2608140bb82a102fa0ac481490631a1d0ac6169823505ca128469f42a382e6142435481bb05ca3b3c765859903ea36ca0dbc1b703c31ce42ec8189046e05f413888a1124e05c41ba836d03c108de0c481e702ea132c2f982370ae62b1a0dbc0fd000606dc003820502ee0a840be81bb05a608d42508d8d1b2e256469042a182ea245448f8d1e836f03f40ab81730a12083c0c481b7037606f41698171157a1ca41508e011c0637f470288651a290a86392889311d635da0bbcebb02ed0a762588708849b2514214851d0912122c24b84c5063602d437886c4841f05cc0bc85d90a11080e24f827f039f0e7c887418f804a17f423140f98aae193c29289af08a616ac2e089c4818b127c101404989b605fc2208371059d006e0248063003617c4836851d12921f7c03984b7092213142f1817301f201dc01180c481f3012400d89490be21f7c039906d0a3a12dc49d8356806b07c4376401b8092018c2f8801b02e6100c0c785ed032617a403180db08ce01ac39c85e9006603e401a418f80c6323a01ac06b0e7200cc01a8072822b269416983ed10ae1fcc4f6401b809217c408a800d0036064a0a9c40d0fd1006e024806318ba0a04268801a829333bc53c8ced0496339a01ac5e90bc614b401a41158092018c0c741139c4a24d471340e3839a076c0aa81311289027e66081f5197d024e70d8e2115ea092a024c5f1029212dc24984910b36024c04f8049001a1d5c15087b08093027c0a480490bd2024c2f184b709260454459800d0f6203c44e58247048a09c412484930a7a12442cd851d046605cc071811300ed038e0718113804a044c0a9847b00da079c0be4113a1fa0e72071c2a301c6336a04fc149096e124c2488093013e044c2cd84b7073a21cc208850d0636157a089c2bd0291027e2f185e9039e007a049c149096e1244249859b11a61bf404b87b701261f041078694812f234c089409382921bf42214049829217b425b8093012e0124006824d06da1d8c194892115a501262f481490126025c04f8ad3098a12dc83680490a3a0f8c6478c2710ae152a08acad3096e0ca408a84e109ba41b420e855f0f960e7208ac2d915a5027e0a484b705aa0524049800d20da147404b85e307c617b404f4097896e234c00686fd049a025c089c40511aa25f204bc36d0f6e04541648096820f05cc00940938bd2007c0a485e3020e024c2e685c5039e0dac2af906c8127041c0a485e3003e12dc0b9829d0126073c1b581130026124483684e10abd027e4c7809f056216b421f42d990d241b2083c1490bc612dc08383fb05ab0e7415ecad307562a12083c6fd11a617b425b829d020e02543db8375015e1014733429d896e0f04569839d0a1a41b2126c5ed096e1f5c083420f88021bd2105c88909dd081e32c865f08ea1132102cd891b0a361c0fa8d188323003474b409f9ff63e7404f8e9282ef419c68f41498bd217c40c885e3041605dc102824d0bda083c00682bd0b5a052467e8331113a34c20bbc20b0bc609340c88207072a25040e481770e062274675420790a2081c00685ed06620b52105c191049a178c105829d19e616b461a429d841633cc328814918a2227467e420b853a2144105818d064e00341988c68832b00740ca42d598c209461288c6e845708ac62c42059ffa3e841029004857b403c7d281e520150ac67f781e51f2d09ee71682e71be5093613d85e3032209346748395039200044bb8cba849b17b413d85e3032209340e18851040e0ac415e8cdb19c226c465c42bd804a259449582e70ef90ac66638d0b136233ea13dc5e3032209ec674829d872a082a13dc5ed04f6093666e80251a0624ac48d842f049a314213dc1c3053a336c191889704f50a760e18025099a259482d81e705a609ec67b8cfb19ea188c386891b0cc2243c3b9427ba0aa0eec13884e4849b00346354241801a308a115c00d18e5088e12187a90489083e1078651040d083e7d28e250302403a103cc4f18b2311c102c32306ed073e0e78205064e07ac68e420593c619444c941cf90a20cba0cac3cb0005064600f8195032217a479a800d1cae209406d41ad801a007a0cac5f1032906ae7d18f951d820bac470894e832b17b400f8191001a06ac0ca801e8357007c79b8f3b01b622744a68d4907c624fa0cac19501b622744a683e30662396c49f8d26832b0cc472f41918bc6007c0b98ca1032a064403b41959942325400f800d125631720c8c2e710ee260a0c7c5f1003d006600c880283170e0c36d4177933632520b1c99f11bd051e4258c62823b25bc41a40fd803a1b4201dc4770075039e0708ef8809b055c02640e1801e0262068c00102c5033e00b864080b708cc02d40c5874e113c1e9401f803e310a051c49706ad026e2e0824c81070b9c35740598466028a01ac3d507a6))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec61880251042366c6c8849f0762443a01bcc2f0bd600d401b8fe91fca1c847f14037806a17ac0a4801702ae05dc30581c707e61ebc01b82611f3505de00381570b1a02f41d885be82933fec2c68ff68213006c01a85eb02ae042401281491f8a16dc6b889671f79052601a801b029235e42dd8d7d0a56253c1e982d305ce42345d641498bca17ac01a801b029214ac2f581570036222c48d83ed084616e4041859504c2091416981bb20421bec0f38a43112505267eb8fcf038e0fb443287d9096a3f6a084c03502ae006c6b78fbb0c32269416982e7211a3e1a049c72f211500d601a802d006a024c24c82610401024e0a485e50bd600d40bb8093197a0c3c1f38cbe812705dc0a485e50bde17ac01a818f01260ec438c8b9f061e2c8c1f384c51cda33f40958109001a31ac4298d00821336ec82e8e3281272e7c0f08109001a31a46798877050227bc049410982e6056c08481b720ba36e20f0c02514ca33d20c7c177029200d40c8830f0bca164c6194177997205242f285ef0bd600d40bb818f03c2336c107800d1646319426288530256338a107c63f0dd605cc70a8aed0212092c70b41e1829200d42f28177043e063a084c10901a5063e01a85e5031e0ec431f85ef0bd61bac0f087f9000e2adc6c0824b1b05063e2c98d7e82ef336c59184c51cda31f431d8cde8293006c65b82110bd617940ab823502ee009431f801b006a2e7c2f786eb041e00340a481e7046e318c5378cd310ee092c1698679031d08de00d85e51999083e31f85e50bde17ac01a86eb02ae006c0ad856b15ce381c6d9824b05ca38240dd8237041d05de00d8177126a334211ac01b0bd600d410885e50bde1bac0128a65046a35cc5588d791aee07841258d7a846b084400d85eb022a333a10fc04b20c6056c49e42118036332204fc73d053900d601a908d04c2090c3598211013e0b4c10f8271051e20342f282d302f608d40c48ed502e20084825428f8036332a11ac5e50bd605ec8628189084605c431e81cd105d087e130824304e205ec0c4817d02e207c40de87f11db1084601a82610d66080684682d3048609c41004035813e00d465d4201846a266204fc09f211a0b4c13086b304020836130824304e217940bd818902e206f40dc899900020084407838e813f17ac04f40c5826a251204fc09f040200d40628035040217943038fa5041a15b2062c5e5004a08442178df5018a37ca108d0c5140a3e9204fc5eb013e080401a8211001a271a108c0350bde3e6c0828880813f080401a85ef0bca311c0ab81ef13c624548318179037a0c2c1088271065a0b4c0c482ad02e2092455e809f1142087c1868cc4843f2ed45d88fa90eb6116c347409f8e5207bc04f87251f4d0806100821f04c24234169824304e200940dc8235837a159210fc035040b006c65b4201840200d4102801b0bde179410f8261048609c400d8995066e3352100c035003632dc84682f704c2090c138801b02e605ec0c481710402076c1478012840b081400d821f20fa098440687990522175413886b3029e422c0bd818902e207343978584843f3e1c00683311ce50816102801b196e41f413082910baa09c40bd81db1651081600d8201822607d60018765116e1ac20c8c3e707d216ea0a4d0eb18c5044e00e80171a2903161d887f51646000410040b5843e220a01ac5eb0069024e0128603208e1c540dc40358bde179405a86eb006a18fc0c88093018a0864006851d02921db408990611d3d0316049804b0bca02d401a81910c7e03143758148818b044c06290c507622c8c26381f5004a080480c9061093e0f1c1c04201a21e120c82341f597d22fac7fc849f20c20f3c1c040c5a01a40440628ff08127179405a8035032218fc37580930292044c67c90c50846149462b83e120c6147417290611ddd024e2f280b5006a064431f86eb03ea080437080928403388c7f385c7200507d608981b70762338c88c8e33040a38f20dbce2b201a171c7f841918036332c0ab818f05061e842678bc122221a1c26c418f8036335207cc26701961d4201ac5e5016a00d407c818f001a0af20c7c01b036e07d41d881911fce063c8034191850601e448f819083eb40042fe8ffe836f003415841138506414456b911102fa06cc1c4800281f3006c66a8283123e3f243d08fbe806b179400d80b503ea00d407c8235054243141d88423071e0f741f0800107c614741c0849706ae37041868c7e806b006c2f280b503ea06dc08990c507620fd401a817d0506315a0fac1730a1205f41418fcd1faa38240fa8fd8816b02d42f2801b0402176411b800d02fa09c4450837920f6067404a87c906e6130a100c2a3001a080415ec2bd05020cc448f8cea857b31b431d8c6918b61fb48624201803608047df83311d010a8e151800d0562232c675891f085a0a0474342b180360ac43b68c6c856307c448f82810f6a24cc63542a3803600346688201923e0a0463141778c323f1c3898fd0821320dc26088790686042c03a81090401034e39c85f30cbe0bb422685a30c5d02d60bb85e50466034c39c85d9031208dc0be827111420de44938171016a0d9419587510e91034e2f2801b02ae034c07c82a3046a0a8486283b108460e3c1ee83e100020f8c28e8381092e0d5c6db90611b7d0a86713863b1b7108d6833891503de) (ReplayFast.packedGroup 6 0x19d208fc0190036047c1628cb6823f00d465b811f00e624ec12b81ea83df25941758cd683d700d478c8f1d01fa3c9208fc11f004a332208fc00d023e333c0f4c1c312ca335c66982d3021625cc4a283e303c30174021411f806a3c8478e8f250522042c84587b10492047a00cc0190bd2185c2dd85df006a05cc43881eb039700d464840198396006c7c38d671f1600647c941cb858a006c0e541d58e3e0eb426441cb806a041c22281ab036e3c9445e8fd6836f23dc01a8f191e42259c78e41ab806a351445e8d7480ff12b4259815100fe053c12f88b3048a3e7c845407f83f619dc03f823083230b9c74d411f892e047a067cc79019e311a09cc01d0271027e17b809e830333b4674897319e105f685f823e82ef08644a6844703f615ec35e865a82271104081406180c2245a081c1fb045e01b2049c297012503f61758531042a0222076c3a7075201c41d88c4901b310bc66440a3852e1d04493409385ea091a01fc4e3007e125201bc44706a100d6049908d04c2090c1a085e5006a05cc01b816f014500de01a8037012642341308243068205cc2f280d901fa0c0c0a787a504e2040c84580f101da004c24a84c502fa0adc1d44103801a040c00d8113012608cc0fa4103806a00dc04985eb211a0984121834102e6179406c80fd06060b4c081908b01e212542628b2319e626946194103803600340818765137503f61b7831f0ac1027619e898c8127024c00d809d196d033e2a98218813b00dc07e85ef012600d42f585e5197e330c6638c61197a214c591830f0e0e3314262838b013a125200cc0cf0031024e0498035003605dc0068191030213cc43b8c62830300dc3ab809302e617940b7801b006a0d240a4810b199214742a487b1004a0f4c25683e3109d05de01b80930bd6179407e80350bde006c1de81730b2605dc0b78757067606041a48149021614742a487b1095a054403e804307c60c3c4c78cda83030c140c0828110ee428c471418198e631a46378c6b0c920ec444841779846229461e4107804a005c6b740fd801a024e01a8093188e03f463c86b7198d03f601b8349173e32e2049c0fd006a024c1828037003617941de85eb0bde05cc083816f0676312418b8c4118b2315462882e51121041e3b280030042044c2c98d0e81fb024c01a818111c6418a049c5e50bd617bc01b803502e60d24049816f0292147407e8c5918aa088462840fd973e06046724093806e0d2400d80fd02ee00dc1a48035003606ac07e8101030230f2041c0930b0901862e1859b127100de030801b1996020c01b80610036067a041c083001a0184130801b02063122051c109060501860518083006e00d400d81b70bca041c0308cef19ce214c633406184c209141488061095e0712083c1b7020d0716130824520fa0a4414b897a836f020c13080a3001a040c6264061801a0984122907d052217ac14b908b07c226bc1ef83210bba01842c384210606073437940a3806e020c051800d036e127c4a581cb129607120e5c00d04c2091483e829105a609c4845820d123e31b40788218838b444463841b7806e028c00685ef066231ba051c1730146004a0bbc7650005028e04187990146127c0bb418f8ad2313a0bbc2610206444462b40a384c2040c3b04083810632ec04180a3001a00d467888a518cd028e0418035189a060467840838bde05dc10280a302ee00d400d819119ae00d400d82e7214608e414082491d06020c297818f1c85064663182810e2e428c33840a3803600d40bb800d032206ac2f581b71c16380c17385750472028c6d941b7806a006c0c086e1122a418c7ef85e504e20b4c12684f28357044c001867103021d920c8cfdd0302381a0bbc1770322330c0cec10518c1064601a800d0bd6311c0f789e302f206f40c481710492330c66384d5197d05de01b803502e61db40bb81910bca05bc2f5819d20c214740a48c6b18b615d4639419d806e1db4637819182ee1db401a8173001a17940b78191093e418428e814907be0f8c1c6880f05ca14bc831822a832300d40c841778eda00d400d8177001a1db40c8849f20c214740ce81810eca0c520cec671117208aa0c8cc550302342a0bbc6b90006005c611416f86de0db4135816e814709240c740378bde00d40b980370bca028c1308243048a0d04084830306de0db40b7c1d30ac1042613080bb8486042c3a880b1114e422a051c035006e17ac05180bb004a009c00d816f19e204240d58fa08213009417390a3073231fc13e827303d214c407482cd0df102ee7ca8fe905ce08ec0c0828110223832051c0370212028c01285eb006a055c00d816f017614ac48d90470846223c0dd90210df641840f38a430cf902ee0bb901b01763bc20bbc1c51915028e0848025006a00dc0138157003605bc3cd84f3133223cc1e981bb08ae07a40e586f901463e4a0b7c18f04d605bc0bb40a38f363b4c0518488821300d40ab81091ff63e6c0c090a31c2a0a040068684821300d42f580370212006c24f8ce503aa31f40c7824904d61a440a488cf0a3a020a0c7c7b90ea2144c26185790b0205240e98a36821317942f5803500363ecc7c38fb71f760b9c0c08575214641446fe8c7d04e23ee40068109033a1d420bbc149050e28da0a4c10b0ee210a2084c24904c21b0201bc0350bca042401b819112e2)) (q (ReplayFast.packedGroup 6 0x38ac5918e08830306040cf8c44830306042f28098830306040ce801b1889067604c85f10303067c622809920fa067c622819d18aa09c414c829b030238046cf86551c1106060cf8c4505360a640c0419f846600620cec233033a0064622419d8bde02620c9c87b0031060e1fc83470332068a0c0cc3f18ae04ee4298c4e823f04ec0c0811f0132179401686d91c1d060609d811f02e7031c383413b823e02642f88c48823f311408dc03500c6007a06bc5eb01c1020e12c907d04c2060c04140b5813217942f780d303f202d400880d6816b02640cd80b481af179408d85ef0e72047c1b68293098241ec36182fd01ae142c393845d0aaa277a08fc7391106076c0b882ab1579046e1b381fd1c9a03ac2f98844820f00d403541058036382a080c0630012006c66b40ff80363a12067c419000502c611c8f5c8147140400c4089837a077c1d181b880ff0c8c1bb801880b317bc204404b87fe26240968695122d00de6af90c51ab100ce22381fb0cb5006600c8059006e00cc10983230bc232f201bc01900b20024031803300fe00dc0258195188d012e0068c61198604144da8cbb103231e201bc0370012022201bc0371976330c006819c806f012c0048c2b002e070401b89b5019d022645c811e80ff006402c8033042e32e202cc0350066323a028c10b001a26ca019c019006a00cc03580590012014409d848504ca289c083827105a60d0448f862b00fe0224051830306de044418f80c8814705cc3a880b1002502262f08d1a80ff0024162807f001a064c07f808880a3040408d80a3006a22dc028411b8202067c006804b001200d403581070356046c0c081b70456316c1ad876e836f04144da8c868357002433680310d2a1f0425680950922092426289090752070c211897f034f26d4641419f8202002447b89b51849040600487350202067c00488b7189a315424f839307c614ca0cfc101116e13ec6104101820200340c9c10b11661e340c9825b2126090a0c9d08b029e092447f86d4830300244a688a906620f8c6358c6f132222f208dc03500d633b46738cf118ce0604675891f06b209c467785df02361c346744181929a22a41f18ce903860602080c0090e6a040447b8c39020a090203fc101001a0cc403f410189f630c207fc219088e178445487530e621572051c139042502264da8c8480b712ac07f4059806a00cc03583c5003205cc00f80db00ee0864223894d00b214741f1805b12fe32746508c9912e619ec4a7405b806a01ac64e8ca1184e177c3908c9880670064019805b0112084c00e83231896336c3ba8105055d0226044821312760074004810b19b2312c3f2800d0f62125c256839307c6010c049c05d00fa21bc07b40898426005c617405b8032085c019c0330bce00cc00c805b011200d40cf8f2681130064019805b012600d400f80db014600940b9816b0dde040403980890d6643d4006810b04b61b320b5c0350325028e40682910baa08f2049c05b006a024c051816b1ea20c047aa416b85ae24147a940a3806a3252049c0db003e25c404980a300e61bbc0328f3a8147042c3c681ea812735446a483011aa902266a88d5305ae352202dc03501b6007c1c1817300b6177c3c084a7074a0e9c21184c50922125424b84ad071a0f8c044817f0cde06c403e83bd08fd022624884b3092a036c2ef801f0362003462e8079193e0a4421a80a303d6157a019c035003200cc1628c93006a024c79a86ef00e6289c52282d31e96009408081b9104205ac6a64033806a006404480331e4e00d40cfc01f1e5a04144c14033806a036c0498f351e8e1bbc16b830100e63d240198f4a812700d43038c948113006401a80db192632641c18025003e411c74a83e70a3a12542498093033e01cc04484671941067e256800d07661112049c2f1012601cc0448ca081270a4400f8093116632842228c9d029e01ec23e8972823f16d468940198032006c6248035032a007a083c18d121a415200cc0190036047c083417b83ba02bc18f8244823f047c665800d033d047e664800d1996018c63189030a56335a083c01b039500ce39c803280330814162801881ff0864223894d0bc222a419e85450dcd006600c8204806f416c66040198032041c00d803701fe334466a8359001a318a07fc11f006a01ac454834918f60fc412b4037823e00dc07f8823185900de01a806b023e069c3c18445006e0d241f8817a823f00d403583c502e63c8406d8f250432016c1a4851d023e3c72083c0190036041a0bdc4fb0355041e0e58063020e00340bd85df1992333c01288bd03de07a4418417b806a05cc438817b19aa0a2463141078396069c2ef8035088a041c03181ab036e335a0d3c03502e621c44aa4177903a353203fc4fb1845006600c801b00fe32dc04e803500d6334403383f119ae24dc63d40678522154c04988b3021612542148917029e03dc26d807b00ce01a4096862c823f069c752407f8032006c65b811f0522086c3c1803502e60864223894d0692263429c85d307fa11dc842817703be1e1c0d081ff00fe1eda00cc019003607d603181ca81ff13ec6bb40198032006c6688cc901fe335a08fcc2d006a111447b80da8033006408f85e9196e00342f385df00c20a443ab80a3056607ac2af849509b60c1c0a8807d008907ae14888b30216) (q (ReplayFast.packedGroup 6 0x1c40498043017204dc18383e30082003c00684b90a3a011c08580bb006a020205dc87d11dd02e60858051096612b40388093008600340238945063203dc421806d068625aa04dc429063a0522038c07100a212b425984b70216004c05d809b02a203240de80b9006a07340e980fb021a2b244a2410d815604c447e87508173014425684b3096e042c03880bb0136054406481bd0026056c25c8047021a1d4412487f7213a0afc1b2812101720b2c0be881502ba0ebc33980430ef618520aec01f0e8a1b144848167000209540ae87aa82fb02ec25684b302a203240ad8013021a1d4412484b7003e06f40724121882a03da086c0470156251418f865305fd02ee009815b097212b425b8497008e042c05d81bd03ae07640e8801f029215242468307008611c41df877b021a0d94098834b0342251405f82d3068e1b2432b86e50c2a03940908bf721aa175c1dc41218a1206d2086c1d7003e07440ec81bd008e053c06587510492205416581098c2a0396484887102c102ee0ad8047146e1da418383670a9204cc23c4071813217ac008809902b6014425c84ad096612dc085809b100e054428e80c9037a02ec2f2810900e223cc0728cda80e301c407283c9085e299462940e582e60392084c98f189610cc66f40e59bfa10cc7da40c98de611dc51b40bb8132011c08581d300ce0d941a581fd084e422a028c7b906360b247b08047021601443798a3704220f8c23b894501ee1434472831d0a3a25a41b38763019200d4059c00f0103263c65340518f720c6c1648047037a02040078051006a329c0ed81350fde2512040c10b010200443d84081808e1ee419281bd0636004c05580b3128a25a41698763006a0482033c2ff01e9011e11981eb01020834023855300ce124a023c047041e01de2058532808f07ac03b804706c60db412f810d05de1e9c055817c80ef02040f58233041a08cc00c81eb021201dc4a2810d05a60bd410a801f188a02ec0748cb104b6053c0f783e301ca1dac0e18f6b21423dd205dc2650175085608580f70a8202dc00682150ea2422c10282c3090908564a282f5021603dc086825b029e07bc36a807b10c221d403642058f7226e43a84077817602dc0f581090492099465882150636125c03b86f3146e01741f1801f22121e143484077842a0c6c0f5826504be09240408109046606f40ee820503de089411485410b42130c239851100ed08560f5810904be096c12480810466042c055828b042206f40ee820506ce0894114880901ea146403bc76b0c2a059c03b42118156042c379805d019242141b38612841f02040f5819f194d083600c8ca6840b10a4177810903ba0dd40de8047021603dc0f58205025e08643b5908b0d42036a102c429037a0b4c0f58121988a039600e81b8808f02040f581090216006c6538405008d0226006908a810302ec085825b04be1e340a781ef06ce0f8c0728081078a042c10285c3019a04840a186d503a222ac11480690cb60222090c5c30b9643bc4004089821206f412480db0112147409083d28113092408481bd02ce0004044420581020234102810b01ee02ac0858754831f311400e818f07a108161f1851d010202340f5819f02161d5400681ed988a00741e940e581020234085849101661ec2040c25f04b6042c18d80e5095a1e340a781ef01020c1c1fb854901ed020612f825b021603943c6814f03de0c6c25984b7092e07ac0cf8249078a042420b8081008206f43b581671dea28f477e40e58636039412f825b0212042c2c08a3703de1e3415981dc81cb0c6c12f825b078a042c07281ed0ebe08120f6c25f04b6042c25d815302a2190c09b81ed01ee0bd42ce814f00f61b5410e806c840b099412f825b0216130c3c685d3029e080620b81ee81cb0c6c132825f0212042c07284c30bd20804023c04703de0772100c39b063503960f5819f0636042c2e984bb0eb20f8c652831b0a22141c08480e5003d07be0858043044e28da0f6c10b085225142d085590b9615e418d80ab0ea907ae08480e080cf12b408585531052123c24a80670b4d01463dc831b059201443b1909d03d30c740a5416f829217940b740fb801a03ea0dbc2e3036d077e2aa840883972e7c62241c1801200340ce41b7805a329a0d5c5e91ee9068e0e184be833b22e462240fb803a311207ac0fb0e5a03d20c7c439085e3dc20c1c0c7031d04ee12e82630bca1efc0c18246827304e40014127862e3122087ce011b4a04ec71541058be2026207ec297056503a608587b90ea2144c26185c10b9a150408780ab100d008e08f8c5901d206740cd80230bde315431f82e90e1a29344a786f70a3a148419c83e107be108c1f183a9074a188427a86ad08ca17943a585f1062e2b9a011c023189503a60c08c468047047c0c080e91bf6008c07e40e9820a14c417480e90bde253c62a40e9820a0ba42988023033618fc04c801f188a250c8288a4d07aa1bec13e842b0e6e049c07441058046041408f81a30a3a411c2f88e0a820b047c04c801f020a31120d1c11f0bca17c424a8e2d03da382a082c2130209066e0cd8c550bde06720cdc19b033b026400f8c4509f200620cdcc530336047c62c419b8302311c3868681006a31141748a4d11ae253c37b827104921474394872b0bca17c427e81bd02e2066c24a8927098a) (ReplayFast.packedGroup 6 0x1f3a019c0e101b6070c0584015808201440148a370066155c28e83e3002a125c070806900c6020200ac041008e00a40648a37006615ec2a781510aae005420b85e700ae269c0f48762802b015c019854f005203240208047002a052c2f682f30ec5015e0148a3707c6010407080330aae046c653851d03d900ce08580f7007a00a4019805700520e6c51b403d8052032451b86f30f721d444d3858102a204dc099808506ea4212019c10b01ee00a4019803d00af0c6c021c2c9042100f621482f3021603dc01480c9146e01040238581007a09bc25e85e702a2105c2d58524807b00a41ba87688067042c07b81250053011c0148363006610a417c8148806700cc02081bd01c2010c2d0894505a601ec02b8041037a00cc02185a1128a0b4c03783e300520d0c2ce803d00da0d8c1b381dd08261ee424b801f0fb6148c88488b91bf901be01480430b42251416985c30b8a00cc020810b06ca01bc3a890ff0eb101be0de824901c21f6c02ecca704720062021c0430b9617342bc857b02161d54006875880af1e7c00c404380660104014836306ce077402b82f9128a0d4c2f4895106ca0d8c0208051008e09bc1024033808200a41b1836700ee0772014c047021600a402180f5063e0bfc4d18043021600a4023804101c206f407a82d3063e00cc17f40438052010c037812300b901be0208029003e06f402880e1021601bc124881700e20dd406582cb04d2077418d85e90622130c2e9850f0eb218cc0844071808203840378043005201d4023810b04de053c3ea81ef045204cc096810b00e2054418880ab063501c61f1804101c2173423580570236196c0c78ca680af0144023805680df010c02ec0ab0ea1015e2ac8148808701040708029037a011c085894501ee0b4c18f82ff0aae00ce08d807a8053003402b83250082011c0858033128a25ac321802902a617b400a87628053042c01980f7008e25144b5854300a201040708057049206f4014805d00c609540b340298ba601f43aa8043098611ac134802900d90176085803301ee011c4a2896b0a86155c28e80510082015c192805d0bce1d8c24b80688067042c019807103c100ce09b80510082038402b8817037a042c019806f0eaa054424b815300fa130c02182690d360f8c207846b13a211d401486150cb6036c031910902b501be019806f00ae042c2e9805d0c720782034c0e109120d7a033c0e100cd01760208047021602ec05785ed040100ce09b8051008203840238057064a09240de810b0292156402e806906fe25fc05d80af04521784019806781ca036a02bc0410216015c006908b06ea0db42f381dc80af00340208051008e042c05d81d900ae01c427f40578f72011c085804300fa015c00a805d0c860bfc4a240578216010c3dc8051134e130c2bc805d01ed010602880470216015c020842901ee04d4097896b0be2019c0e681db0a6e099c4d385ef098601742c0804280cf0104214810b00ae03dc09a8047025e25ac17985f100a228dc36a85ef00e2053c13382048083019c02b80350a3a010451b83e30165010602085a1128a0b4c0338057006a06f4007807b8fb6329a020c057021601042e58579001a1d52020c0a5146e015c020807b0126019c028855902a2269c1338155018a076a052c09300ce15ec84d40418126019c08580410086075c2bd90988127015c028810b0b9a174c0a9800d0149019e02b810b0126153403383ff0fd1019e033809380ae003c023810b01ee05bc037c0690a49019e02b800f008e17ac01a810b0a3a155c2a08151134e09241368cb100ce01bc021406780ae003c01a89a704da32c42ab804700a2092428e85eb10c2019c037c05d128a0b4c04940678216010402b826703b604d4199806c80af0144023810b0172015c020804303a60524033857b0b8a0ffc2ac40678216015c0218047017201040e981490af607340eb85f1082e1534096879d00ce03340868751128a0aac05f40678216015c02080470172074c009806706ca0d2c84581690666061a02bc057018202e4023806f02de15ec23b909a80df030423b80b9008e042c042836706de00440334057818217bc23b80b90be20144023810b01d209ac02b801100ce0d9c04240578182011c05c85ef0be20144074826b0292153409688610a3a11dc0378035188a004c066808507860efc18d8367092e23944a2865b022e038c0f9801d00ad030605c803500a2011c51b81ef037a074c0a4851d010a17342e285d30ab20304008833d021a31144a282d3024209b43dc849701f1048602380b903a6052428e81d70be200d4028820519620924049c239012503e621980e389123dda05cc5f1021602e407185cb0ba61d6407c88070aae17ac20b40f98216038c2e987590b9600d402380cd0ea20924008909b0e9e0b4c11c8ca281c702e408580c101f2038c51b80c902a216042bd831b042203da060c5f100a2042c3aa88070af222ea05cc5f100a2042c2e085c30a9e03dc09980a591761d52049cf5d129e3d92038c5cb0b021d52028c047021601440168553091e0d142144051808e042c02884b3095a12e4038800f001a024c02080430172045c09a8137060e0484214831f029202ec736803503b6131413387510182029462f415b9ed23db47c18f6a82631eac43b81468243042c02884b3095a)))) (q (q (ReplayFast.packedGroup 6 0x53c0fc885c80a703842f8801500c2003c1f280c70abe125426283a707520364093404b895601da024c04101c217c401980c9001600c400780c700b62e7c024805308463ed402583dc80b7005402e40538872012666784ed19a100ce45c80330082003c0248003004a1aa41a48dfc809301d402040338082003c45c89ba80170104070800b001e004c2f885e5006622e471587071c1100ce07085e50be217bc26b8285000624a4054805318aa00cc087400b8082031c0708031004e055c009804909ae0a1405783a7014e0ad4281800b0eee445a024c041018e03842f88cd480630104070805b009200c42f78013018e17c4669859100663332018c04101c217c402080e10bde016c02080c700920324000823301c203b433882e701ea04844c685d3214606ec50a827103ce092442390850dd202543638313006103d602d8041173e003c3b240ed80b6010406380c90002004c07a860d05ca00b407684c5092a14742fc823a81db016c02080c70192012407a860d05ca0004076800f1476034a076c00f01d903d61a4800f1cda077c08f84c5173e0b42024c0490081032606b8040815f1f0c009405b8006005c0018041003a003c61040418026010402d80c9015e041c01a8355114a14fc43b40af806a154c1aa80ae8193016c0098001016102be00f821901b5016e020805b015e032430b85e9023a03d403882e70c5616ea07ac5e91dea177c2698efa81930f140648d411dfa1ebc05540c980e2068c173862b03ca32c427b8553074234d2057c5eb00b601042f8807105ce30a400b8593205e3daa02dc015008200b4119830500b617ac6568cb505ce025c2f7875719621c7c38685e5194a32ac1de83b11391016e02d8c77012e02963b589b480b7009c06740418026010403b80a50e2e000402d40a5850217fc03190a31ff60a9c28f405b806a0a04851800304760b940528ca10fbe02ba020cca7004a000c020863f00ee004c02d8cb1194e2e7c0648073191a16d406740c985ca16a41d09029047608e45b58b6704120cd40fb82750aed016e65385f10bd617946528cab01920c3a020cca7004a299465740138082319402d8c3f01ea23ec00940f581ea004e02d801281eb318c03ac5f101c1016e0078075006a016c01680f5088e261407f864902463a0c8278e4e8247006c03ac02d01ea111c4c280ff1cc617a444e807481ff317c01a884b136a316a07ac02d00b6317c01a825101b5016e2f68c6300b600b462f8c73006a036c1098c6d0bee034417381f102b206d202dc02d0bc2253402d83e301fe31cc2f6830f1cc600d403f80f481ff39a46978191006a18ac72a40ab994e01c60168cb4808300940018041018e01c2020c041006a317a038cc630be20106020821718b90106012804101ea018c1bb80fe808303840388e630bda32c41278a15173e010408f8cb480ef17bc055812300ed049600a8162824700942f68003015f005422240778bda17bc0558123194e006403b8281214602bc3e381931e6102be78c80631f7501de0918ca70bde394405785e100ed048e2f780e082433e1c6b78fb30f5e3eea055c5ef0bda01cc055801f0132048400c89b500120b147ab41218612007a055c00f00e617b4055876b01ef0b8c65340ab80e626d405580f6822f08cc00c8066821b067c77a410b8466006415288f91ac104261fb813e81f306046f640f7806a006c0a340f58036393a074c91709be23a2072ccdf1896336c3d68cdc81c701840a884ad0f82136c3e4851a81bf21fc09e8494819f005461440cd802a062a065cd5f002a3ad2064c3e7195903160f186950b9d030639586f6804738940118db8817f01ac00140bb9d6600546ae40b991a641b425b86fd0a8a1edc3e0840111aa0f72059c799038902c638b8018813f0d8c04f40af81362302055c6e30031029601a8072813700d46534093804a329a046c0151d6d021659190c5098a10b44838ca680f7006473040779d2601fc74440759ce239ac3d78d2880e30384725406f802a3562035c0150239019e0338f6a80d33114016802880cf008427c8f5704aa22f2023c8bd002e00846ac80471d6101766d9819b1c05015e65988531955014601080171a6901262f280e0806f177c06b8037005a012401b8f61005a17a401a8063002a324424b8617006a18d448883931e520fa40bb403781ae17a40288ca500a2035c02486670bd200dc2c98d5e806f193c1f18525084641c401b40518bd205ac0fa803500c601ac02883b1218a2c8c64980250dae120c1e3838c80a300d4031806b1e5225c400a8d4a809300542f585e9023a033a021c5e7196101060068c5e807b1234024403389ae037a014cb9f194d005602380290de6032400a803300821d4401e894511ce0214021836521fd010e02080290de6042c01e80c9008e00544a288e7010a00344b54041805200cc51b8051019215ec0a885a1128a01042a682d30a3a09241f180e1131e0172019c0290082011c4d3803300860c6c25e87f70ed1010e02b89450052010c4d340578066005401489a7008e23941b387688067005401489a700a20104023803302960c6c3bc831d097a09ba028c015008e026a019c9a7011a01440208047001a00a41248015146e1bcc43082db081610140a5805f05a60c744728763068e197c2f08067006604c406d8165031a) (ReplayFast.packedGroup 6 0x17c43ab809d01d2019406f85e5016a172418281d50abe016c24980c711b9019600a8013801e00cc04c8029002617c402c8011001600dc2f781df0d6204e2009c011001600cc01b8105002603e47c58d67173e26947c3834909e5016607085e500b1016e00580371ce63afc27980f91f263e2c3e28f8e802700cc0098593185501660088058808f00a401b88d91136011a02cc03301c2002c6628059001632f202cc00b18c2002c03c85f10bb5011e373847504f100ce02d801101160a3401980e1030a1f5c014908d04c2024404a80f1095a082c24a403381c2022c146829500220984122861d010500c601b8cac805f025c05c4029805200c4023802f0066328a023c02900620062017c19f006e00bc06d803300b2019412a8047195a22f4010873518ed011e02c802f01b600cc12a8037008e3daa032c0590066067c6528033033e329c01b802f01b623e465640598bc600a2019c0e1005f1794014c029005e02642f88065005e016408f8033173e1414262890719910166014802f0132019401980370be217bc051807101f231547018e0b00b23822051c0110016016c01b8ded1f1613c47c4407183e610e448e402f801e00a601980a3194a17c4051803300ca00a401180370146036c01781c3195900be0518037195a019405180a7194e00cc038802f196a02a40398ca30066019406d803704ee045a054c4990aaa41b47ab402f8f1200bc31186630195029e0198065006e01c405180db078a02ac05381a309fa02a43008cac81533da437e8eb4814f00cc05183c50156036c01380a712a60292053c03702823daa052c0cf18ed00a606d8c4503e600dc219864d03463dac0a08028814701c40328035033e00640f880db004605e43818063209e063445c827a80e301c406d8035010b17bc6584071806601c465885ed194901c60328033006e00640f88023003601c4431839906463802038c0631fae2144705406580ca01c400d8cae80e301d4032c03319a1015e0028053802e22f2019c0650016004403280570066036c02981950046313a019c0650016015c0198035001a3df46228863087232d40168833194d019602b8019195603840328057001e01c46f98fa7087207cc0088e79002a1dfc76140718fba01962c980571865016638682e70181015e019805701b600242de80e11226134c653404d809a311202bc5930066019400885930066016400580710b8e015c0c08df680e3164c019806500b200dc0638071010a312c0f980e4810b031c269407189a6337a032c059006a0ec462288bf195d016601a800f001a002c651800f001a00d41d88c5f195e015c04d802d00f232cc06780b280af0f9c3c94033806e00cc01a805702e632b202bc057006600d401b90091ef6003c02d8181201a1fec5cf900f005a3faa02bc033006a00dc02b8fa500263dea02bc03300ae00dc0098fab001e25646fa4057806a00dc7ae8f8100ae021465a4033806e036c004805901c201941d886ab1eba3e0445f803280cb00dc7d280231172389202cc03700b233cc06d8009076201940048037034d01962a988dd0925016602c8233003200dc6538f8108b23dea02cc03700b6004402c83b100ca11647fa80791d15019674e80792029016601b90090a6a3faa02bc035006e3e040118863188900de01b82c500b100de02c805700b6067c0328ca70146035429c8071006e0d2403b897f0bbe263404e85d308de1ba422580fd0f29019602c819f00ae17a4052815700b60f14032807300d6147a032c05700b2067c02d80a7006e019465a40a780b2067c02b805b014a055c1e280a30bd200540398535034a3db2052c059033e015c02d85eb1919028e02c819f00ae016c0528ca70bd606c42f480a312e20432051c0a300b1029602c805700b608cc2f580ad014713ec0d8408b84860984070407786ca0db4181896280af015c02c819f0bd2035c65240578b2606c403b8059076217d40cf80d70572329c5cf8181001a015c62f40778bbe01640cf80d7195501c602c80370e460374122405b8536022c09d80e080b3016c00580590bd606b202ecca70ed6147a02dc0590032035c2f58ef280b3016400c800b00b217a402d805d00e2084c2fb81b30fc501c60ab85e9006e13cc09288b9001a382a02ed04f00b600dc30b85e70d4606bc7ee405b8c2e0b9c03f904f0d4501660ab80e100b2055c0708ca280b300dc65a82e7209e010a029c1c1001500de2f480368083002c65140378bd600da01fc43d0a7500de020806301c200dc052803e80830104070801f1dea012601180188083038401b86eb005a01cc024804100321dac17180aa809306b40708063001200dc0db803f805a01ca018c00b001a012401a80db006200242fb824f1172018c0058c55007e315c14180a3123e38ea024c013001603ec0118003006215f40098c450466005465781bf0a4d00ce0118c448063002c00680310066006c62440338bca036c0ca8031802600c42f18c451eda218c03840318026179406d8ca70bc6095428f4023801a002a009c0110017010407085e5008200cc06380c9009201040708031001e002c0198015004617c40098ecb05ca04642938fc9013a3ec483582530a3a01647e74049801600c4024809d0062002c024804b019208cc02080e101d600cc00780b500a609240b6826704d6)) (q (ReplayFast.packedGroup 6 0x29400581c302ae13f465a812905763de201cc00b19520cdc6594031805a015c6144005801600b40e1906f0062329c01284cd0fb60b4c2f68cb1007222f4123800504e2294c6ae8d29115e24b44a5861100aa165c212849b093a021a01cc0310016329c0ab801500e632a43088c5e806300c42f68cb0806300c462f81c3125a252c26883850846122c4be851d07b60f8c31386250d121ccc0b085fb0bc6357a018c00b195100a6016815707061dac0148cb5006222f2014c1c3121209240ab83830ed6072401d802d005200e437584fd1a6a00f46588a27090a22f403b8341003a0c0c0268111011100f627e8189093e1c3431180bd0d1619842fd83ab0d961854065403b802a00e46144029801600e401d8f59001600a201dc00b007200ec01080ba8077055c1c1805e8073055c1c1876b00a600b201bc0671d6100c60128021194e02dc63b402f8006005c037402d994600b42da8c28805b0c2400a8c76805313e405d40238dde3292009c00b003a2122005c013001606540098029001600e4011811b18b100a601180370026046c0058029030237d471a82c7209e01fc334402980160654009c029002600c2014c00b005200140008013005a32d44b282eb014900b6009802300d100a600980230339002e011801f006a004c0058029005e329a014c0130046012400f400b806a004c005803d194d002e01d8013006a00fc014800b00f63d5c7b184d7164617947ad40298692004c01a802d196a00fc0148249008a1cec50a8040808b004c01a803f008e17bc65884a50089011e17382eb1d5d00a60148047067a0f940624047802600d40168cb50bde32c401d803f008a016402082e5129e179428e84c9092a13742708046807f00ec0098261048642342f2834105a600a41a480350046311400e81bb0372079c0de81710582088c0f181a906de08b4181803f0cb501160098035006100ee0098035007600a40228ca7013a0d240254049806a072a01dc029006a004c2f78cb1004600ec846907d0bca0b4c1a08049194e013c02d805100c232d440f80d280c300d400985ef110a32c202dc2d3134a11a4037404f806a004c01485ef1962008c01d80f3211a179483e83410092329c030814304c21e5c622801d006e14742048cb503aa1c342988051002a22cc5d4841b029e23c43d28839009e0f42028c013004631142e38eb080930b4c0148013004600dc0618349131a32d4181843d06de20dc4a7865b0a3a2efc1ec403b8052004c01a80370076002c27186ff0a3a0114653809d01860d2402c81451969011601a8013007b008c0e5403b806a004c0148023188a01047ab809d0b8e329a01cc1c300320b9c28b90a301a200ce0ba81b4804701240098037195a004c0118045006600e401d8051196a04a42f1803d1e0501460098d410bda259c658403b8066011400980391a82071c01185ed196200a465380ab1302253201cc013004617b465880290072329c05586cf129900e601b80130066068c02283c5004a00ec0398051007232d2028c0230bc6004c0228129006600f408a8d648077008c019803b002617b46588499196a1c344f68c288047004c01980230082011402d810d00a2005c02fc76b1179016e2c980518066008c0208013008a1dac01b8d591a82042c653834900a222f202cc0131a6a164c758404b802600dc6b08f6b0d3e3ada020c01300823d5a022c5f10066004c0148037008a329c05582190aa6012c7b58d5912c23ac2025c02900260114653894d006e00cc10c8539084211d41f18553088e02ac41385e50cb6079c00990690ffa3ad2022c033002600dc0228d610f023daa022c0130bde32c401980451ab2071c3c481151969011600985931851010600985931aad00ee00680408067012c00680450be2004c02c8037195a016401d8033008a004c653801510aa04a465940598036011602c8029058a00cc009803700b60fdc2248065092a1694081804502f6191415440458052011402f865e80cb00a422483f7002a00cc00980370b36167c2a38491020601dc154822302f620ea02dc757002a00ec01482c50066004c01b89310abe027c406813f0f1e028402d8491098a13bc1be814f12da040a02dc0331262004c01d8029058a00dc3ab80150abe027c3c780a105a604fc02c84ad02fe01f40898045037a05ec3ed809a80b300ec0198013006e0f8c3ae84170b8a24c428e819f010100ee0198013005200dc10c894d088e0cf444e85450aa61a5400684ad00960df43d8822300761e1c0ff81fb0da61e3a025c00d0016006402540338052027401985f100b200cc01485ef001a00d400a8757008202cc3cb85e504c2042439c8ba7077a038c089814e80b300cc01485ef001a00d401b80150082027c059404b8026328a019c0330bda003400d80410096178c030404b80b2012c462405989b612a4248404b805200dc220807d02a61034022817b03f608a403687870c5a19740778528807b17b40148037081200f4095404180260102019c01500260034019804b033e1daa025c00d001601cc009801901ed00ce00587ab1385004e0078059002600a404e80110096026402d881b0bca0184149829f00ca00cc01b87d70eae107c8488199029e13040b881f90abe125424986bf011e081c1db405b80b2004400580290026012c01b80330132) (q (ReplayFast.packedGroup 4 0x18c0034009803200160048005000d00260708157000f001c2f8801b000e01d46464007800e0024006800b0bca17bc00780c71172060c62a400b8022003c06380030016005c00e8013002a3462006c00700220034010801f0c22318a00fc0250006007c3a68022803f007c35c4023801e3122010c0111992318c00583311995007e00a8e42801b002c6654007800e002401a8ca4800f0024003800d0bde026c2f280351962418428e83e1032e32aa003c0090bd600240068035003e005406680211ac2001c850808480430024006802507a200d42f782031961007e004800d006a02140048035004a127c830827f0a5a3adc0e78a04801b002c01a8ca880130024070805d0016007c073833117410026004800b1929002664880190eda2e8400f4005805a055c0068005194e009c004802300e500260048157004e02fa004c093000b0024014800501aa147400690610085002600285e91949001600480050052008404640098012000a014c00509f616ea004c009194a009e00285e9195900360058157004e3d9c3b580051eea003465385df09a63dca013c00b000a06aa006c00b000a3dd400685e91ecd0036012838302ae0532002c157000a185c014803700d600ba002c02d000a070c018800d188a00740dc82d30056009c01c8ca7085e) (ReplayFast.packedGroup 1 0x5000e002c0ca800300020024058822a80130024003800500060b9c0688a152146056401940038012001c002815f00060b9c080400b800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36020 : (runProg 6 (evenMask 217) (s36020,get4 s36020 0) p36020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h35 h50 h51 h53 h57 h67 h68 h74 h85 h99 h114
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s36020 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,Z7821,(R u1 Z4 1)⟩,⟨(R Z1195 u85 85),Z5786,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1955,Z6668,Z1955,Z1955⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7131,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z395,Z5097,Z395,Z395⟩,⟨Z1374,(R (R Z6006 u4 4) u68 68),Z1374,Z1374⟩,⟨Z2083,(R (R Z6787 u4 4) u68 68),Z2083,Z2083⟩,⟨Z2946,Z7358,Z2946,Z2946⟩⟩,⟨⟨Z679,Z5306,Z679,Z679⟩,⟨Z1515,Z6152,Z1515,Z1515⟩,⟨(R u48 Z2259 48),(R (R Z6876 u4 4) u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7498,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u67 Z968 67),Z5555,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1658 96),Z6382,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),Z7013,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,Z7623,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3886,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1235 96),Z5833,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1976,(R (R Z6713 u4 4) u68 68),Z1976,Z1976⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7155,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z522,Z5145,Z522,Z522⟩,⟨Z1406,Z6038,Z1406,Z1406⟩,⟨Z2150,(R (R Z6805 u4 4) u68 68),Z2150,Z2150⟩,⟨Z2991,Z7398,Z2991,Z2991⟩⟩,⟨⟨Z739,Z5393,Z739,Z739⟩,⟨(R u96 Z1548 96),Z6262,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2305,Z6898,Z2305,Z2305⟩,⟨Z3206,Z7528,Z3206,Z3206⟩⟩,⟨⟨(R Z1036 u68 68),Z5628,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z6427,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2431 112),Z7060,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3542,Z7713,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4903,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5869,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2013,(R (R Z6733 u4 4) u68 68),Z2013,Z2013⟩,⟨Z2795,Z7293,Z2795,Z2795⟩⟩,⟨⟨Z565,Z5203,Z565,Z565⟩,⟨(R u96 Z1444 96),Z6080,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2182 74),(R (R Z6835 u4 4) u68 68),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z3046 u115 115) u121 121),Z7437,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z774,Z5462,Z774,Z774⟩,⟨(R u96 Z1599 96),Z6305,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2330,Z6946,Z2330,Z2330⟩,⟨Z3255,Z7555,Z3255,Z3255⟩⟩,⟨⟨(R u21 Z1101 21),Z5708,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1869 u68 68) u99 99),Z6532,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u112 Z2472 112),Z7080,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3620,Z7751,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5061,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u74 Z1341 74),(R (R Z5971 u4 4) u68 68),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2044 48),(R (R Z6768 u4 4) u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2840,Z7321,Z2840,Z2840⟩⟩,⟨⟨Z634,Z5263,Z634,Z634⟩,⟨(R u21 Z1481 21),Z6126,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2228,(R (R Z6860 u4 4) u68 68),Z2228,Z2228⟩,⟨Z3086,Z7475,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5505,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1642 32),Z6344,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2346,Z6966,Z2346,Z2346⟩,⟨Z3335,Z7585,Z3335,Z3335⟩⟩,⟨⟨(R Z1145 u85 85),Z5749,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6608,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u114 (R u113 Z2550 113) 114),Z7100,(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3760,Z7797,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3874,Z7833,(R u1 Z45 1)⟩,⟨(R u32 Z1203 32),Z5794,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1959,Z6680,Z1959,Z1959⟩,⟨(R u114 Z2669 114),Z7135,(R u114 Z2669 114),(R u114 Z2669 114)⟩⟩,⟨⟨(R u74 Z497 74),Z5116,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1380,(R (R Z6012 u4 4) u68 68),Z1380,Z1380⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z6791 u4 4) u68 68),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2965,Z7371,Z2965,Z2965⟩⟩,⟨⟨(R Z697 u10 10),Z5324,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1520 32),Z6162,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),(R (R Z6881 u4 4) u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7514,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z989,Z5574,Z989,Z989⟩,⟨Z1727,Z6392,Z1727,Z1727⟩,⟨(R u48 Z2402 48),Z7018,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3456,Z7691,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z258,Z4769,Z258,Z258⟩,⟨(R u96 Z1242 96),Z5841,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1981,(R (R Z6718 u4 4) u68 68),Z1981,Z1981⟩,⟨(R u114 Z2771 114),Z7160,(R u114 Z2771 114),(R u114 Z2771 114)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5160,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1411,Z6046,Z1411,Z1411⟩,⟨Z2164,(R (R Z6811 u4 4) u68 68),Z2164,Z2164⟩,⟨Z3006,Z7406,Z3006,Z3006⟩⟩,⟨⟨Z747,Z5405,Z747,Z747⟩,⟨(R u96 Z1558 96),Z6272,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2311,Z6919,Z2311,Z2311⟩,⟨Z3211,Z7540,Z3211,Z3211⟩⟩,⟨⟨(R Z1040 u68 68),Z5658,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z6440,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2435 112),Z7064,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3572,Z7720,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4926,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1307,Z5879,Z1307,Z1307⟩,⟨Z2023,(R (R Z6738 u4 4) u68 68),Z2023,Z2023⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7306,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5224,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1451 96),Z6092,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2192,(R (R Z6840 u4 4) u68 68),Z2192,Z2192⟩,⟨(R (R Z3051 u115 115) u121 121),Z7446,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5475,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),Z6312,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2334,Z6952,Z2334,Z2334⟩,⟨Z3264,Z7559,Z3264,Z3264⟩⟩,⟨⟨Z1114,Z5715,Z1114,Z1114⟩,⟨Z1875,Z6544,Z1875,Z1875⟩,⟨(R u112 Z2476 112),Z7085,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3675,Z7755,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5065,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u74 Z1349 74),(R (R Z5985 u4 4) u68 68),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2050 48),(R (R Z6773 u4 4) u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2865,Z7326,Z2865,Z2865⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5267,(R (R Z643 u9 9) u141 141),(R (R Z643 u9 9) u141 141)⟩,⟨Z1485,Z6130,Z1485,Z1485⟩,⟨(R Z2237 u99 99),(R (R Z6864 u4 4) u68 68),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3104,Z7481,Z3104,Z3104⟩⟩,⟨⟨Z920,Z5521,Z920,Z920⟩,⟨(R u96 Z1646 96),Z6350,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),Z6984,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3392,Z7591,Z3392,Z3392⟩⟩,⟨⟨(R u21 Z1149 21),Z5759,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1931,Z6621,Z1931,Z1931⟩,⟨(R u114 (R u113 Z2554 113) 114),Z7104,(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,⟨Z3764,Z7802,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3878,Z7840,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1212 32),Z5811,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1968,Z6692,Z1968,Z1968⟩,⟨Z2673,Z7147,Z2673,Z2673⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5137,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1390,(R (R Z6020 u4 4) u68 68),Z1390,Z1390⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6796 u4 4) u68 68),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7375,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u74 Z714 74),Z5374,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1530 32),Z6234,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),Z6887,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3175,Z7518,Z3175,Z3175⟩⟩,⟨⟨Z998,Z5585,Z998,Z998⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z6405,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),Z7026,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,Z7695,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z263,Z4802,Z263,Z263⟩,⟨Z1250,Z5849,Z1250,Z1250⟩,⟨Z1991,(R (R Z6724 u4 4) u68 68),Z1991,Z1991⟩,⟨Z2775,Z7164,Z2775,Z2775⟩⟩,⟨⟨(R u67 Z546 67),Z5178,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1420 32),Z6061,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2168,(R (R Z6815 u4 4) u68 68),Z2168,Z2168⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7413,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z762,Z5427,Z762,Z762⟩,⟨(R u32 Z1575 32),Z6280,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2315,Z6927,Z2315,Z2315⟩,⟨Z3233,Z7545,Z3233,Z3233⟩⟩,⟨⟨(R u21 Z1050 21),Z5671,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u35 Z1821 35),Z6509,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u48 Z2457 48),Z7071,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3595,Z7742,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z310,Z5007,Z310,Z310⟩,⟨Z1322,Z5951,Z1322,Z1322⟩,⟨Z2027,(R (R Z6743 u4 4) u68 68),Z2027,Z2027⟩,⟨Z2822,Z7312,Z2822,Z2822⟩⟩,⟨⟨(R Z616 u68 68),Z5247,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1458 96),Z6112,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u35 Z2204 35),(R (R Z6844 u4 4) u68 68),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3056,Z7451,Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5484,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1607 96),Z6323,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2338,Z6956,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7564,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1137,Z5728,Z1137,Z1137⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z6553,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2480 112),Z7090,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3708,Z7759,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z356,Z5069,Z356,Z356⟩,⟨Z1360,(R (R Z5990 u4 4) u68 68),Z1360,Z1360⟩,⟨(R u112 Z2065 112),(R (R Z6777 u4 4) u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2870,Z7331,Z2870,Z2870⟩⟩,⟨⟨Z654,Z5283,Z654,Z654⟩,⟨Z1499,Z6139,Z1499,Z1499⟩,⟨(R Z2241 u99 99),(R (R Z6868 u4 4) u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3115,Z7487,Z3115,Z3115⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5537,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),Z6360,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z6994,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,Z7608,Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1161 21),Z5768,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1941,Z6636,Z1941,Z1941⟩,⟨(R u114 (R u113 Z2558 113) 114),Z7121,(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,⟨Z3829,Z7806,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z3882,Z7846,(R u1 Z201 1)⟩,⟨(R u32 Z1219 32),Z5815,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1972,Z6704,Z1972,Z1972⟩,⟨Z2748,Z7151,Z2748,Z2748⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5141,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1400,Z6029,Z1400,Z1400⟩,⟨Z2138,(R (R Z6801 u4 4) u68 68),Z2138,Z2138⟩,⟨(R u114 Z2987 114),Z7383,(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨Z735,Z5381,Z735,Z735⟩,⟨(R u32 Z1534 32),Z6244,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),Z6894,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3182,Z7523,Z3182,Z3182⟩⟩,⟨⟨Z1016,Z5603,Z1016,Z1016⟩,⟨(R u114 Z1752 114),Z6420,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u48 Z2411 48),Z7032,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3514,Z7707,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z287,Z4874,Z287,Z287⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5861,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1996 35),(R (R Z6728 u4 4) u68 68),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u114 Z2779 114),Z7168,(R u114 Z2779 114),(R u114 Z2779 114)⟩⟩,⟨⟨(R u67 Z556 67),Z5186,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1430 32),Z6070,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2172 74),(R (R Z6831 u4 4) u68 68),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3031,Z7419,Z3031,Z3031⟩⟩,⟨⟨Z766,Z5455,Z766,Z766⟩,⟨(R u32 Z1579 32),Z6290,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2326,Z6940,Z2326,Z2326⟩,⟨Z3248,Z7550,Z3248,Z3248⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5703,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1865 u99 99),Z6516,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u48 Z2466 48),Z7076,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3616,Z7746,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u135 135),Z5057,(R (R Z323 u3 3) u135 135),(R (R Z323 u3 3) u135 135)⟩,⟨Z1335,(R (R Z5957 u4 4) u68 68),Z1335,Z1335⟩,⟨(R u48 Z2035 48),(R (R Z6747 u4 4) u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2835 u115 115) u117 117),Z7316,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z622,Z5259,Z622,Z622⟩,⟨(R u21 Z1475 21),Z6116,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2212,(R (R Z6856 u4 4) u68 68),Z2212,Z2212⟩,⟨Z3077,Z7470,Z3077,Z3077⟩⟩,⟨⟨Z894,Z5496,Z894,Z894⟩,⟨(R u32 Z1631 32),Z6330,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2342,Z6961,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7581,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1141,Z5743,Z1141,Z1141⟩,⟨(R (R Z1918 u97 97) u117 117),Z6560,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u112 Z2484 112),Z7094,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3733,Z7764,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5077,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1369,(R (R Z6001 u4 4) u68 68),Z1369,Z1369⟩,⟨(R u112 Z2073 112),(R (R Z6782 u4 4) u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2887,Z7347,Z2887,Z2887⟩⟩,⟨⟨(R Z668 u69 69),Z5298,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1508,Z6144,Z1508,Z1508⟩,⟨(R u48 Z2249 48),(R (R Z6872 u4 4) u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7494,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5543,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1654 96),Z6371,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z6998,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,Z7616,Z3434,Z3434⟩⟩,⟨⟨Z1181,Z5775,Z1181,Z1181⟩,⟨Z1950,Z6652,Z1950,Z1950⟩,⟨Z2646,Z7125,Z2646,Z2646⟩,⟨Z3858,Z7815,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z3863,Z7825,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R Z1196 u85 85),Z5787,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1956,Z6670,Z1956,Z1956⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7132,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z403,Z5100,Z403,Z403⟩,⟨Z1375,(R (R Z6007 u4 4) u68 68),Z1375,Z1375⟩,⟨Z2084,(R (R Z6788 u4 4) u68 68),Z2084,Z2084⟩,⟨Z2958,Z7359,Z2958,Z2958⟩⟩,⟨⟨Z680,Z5309,Z680,Z680⟩,⟨(R Z1516 u85 85),Z6156,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2260 48),(R (R Z6877 u4 4) u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7499,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u67 Z970 67),Z5564,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1712,Z6384,Z1712,Z1712⟩,⟨(R u112 Z2386 112),Z7014,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,Z7624,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4751,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1236 96),Z5834,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1977,(R (R Z6715 u4 4) u68 68),Z1977,Z1977⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7156,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z531,Z5146,Z531,Z531⟩,⟨Z1407,Z6040,Z1407,Z1407⟩,⟨Z2153,(R (R Z6807 u4 4) u68 68),Z2153,Z2153⟩,⟨(R Z2995 u121 121),Z7400,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z740,Z5394,Z740,Z740⟩,⟨(R u96 Z1549 96),Z6264,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2306,Z6899,Z2306,Z2306⟩,⟨Z3207,Z7529,Z3207,Z3207⟩⟩,⟨⟨Z1037,Z5649,Z1037,Z1037⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z6432,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u112 Z2432 112),Z7061,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3563,Z7715,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4904,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5870,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2017,(R (R Z6734 u4 4) u68 68),Z2017,Z2017⟩,⟨Z2796,Z7297,Z2796,Z2796⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z5211,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u96 Z1445 96),Z6084,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,(R (R Z6836 u4 4) u68 68),Z2183,Z2183⟩,⟨(R (R Z3047 u115 115) u121 121),Z7438,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z775,Z5464,Z775,Z775⟩,⟨(R u96 Z1600 96),Z6307,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2331,Z6948,Z2331,Z2331⟩,⟨Z3260,Z7556,Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1102 21),Z5712,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1870 u68 68),Z6538,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2473 112),Z7081,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3656,Z7752,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z335,Z5062,Z335,Z335⟩,⟨Z1342,(R (R Z5974 u4 4) u68 68),Z1342,Z1342⟩,⟨(R u48 Z2045 48),(R (R Z6769 u4 4) u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2841,Z7322,Z2841,Z2841⟩⟩,⟨⟨Z638,Z5264,Z638,Z638⟩,⟨Z1482,Z6127,Z1482,Z1482⟩,⟨Z2231,(R (R Z6861 u4 4) u68 68),Z2231,Z2231⟩,⟨Z3087,Z7476,Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5506,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1643 96),Z6346,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2347,Z6968,Z2347,Z2347⟩,⟨Z3336,Z7586,Z3336,Z3336⟩⟩,⟨⟨(R Z1146 u85 85),Z5750,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1924,Z6612,Z1924,Z1924⟩,⟨(R u114 (R u113 Z2551 113) 114),Z7101,(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,⟨Z3761,Z7798,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z3875,Z7834,(R (R Z61 u4 4) u10 10)⟩,⟨(R u32 Z1206 32),Z5800,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1960,Z6684,Z1960,Z1960⟩,⟨(R u114 Z2670 114),Z7136,(R u114 Z2670 114),(R u114 Z2670 114)⟩⟩,⟨⟨(R u74 Z498 74),Z5122,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1383,(R (R Z6014 u4 4) u68 68),Z1383,Z1383⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6792 u4 4) u68 68),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7372,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u74 Z702 74),Z5336,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1521 32),Z6164,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),(R (R Z6882 u4 4) u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,Z7515,Z3158,Z3158⟩⟩,⟨⟨Z990,Z5576,Z990,Z990⟩,⟨Z1730,Z6396,Z1730,Z1730⟩,⟨(R u48 Z2403 48),Z7022,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3458,Z7692,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z259,Z4773,Z259,Z259⟩,⟨(R u96 Z1244 96),Z5845,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u35 Z1988 35),(R (R Z6720 u4 4) u68 68),(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R u114 Z2772 114),Z7161,(R u114 Z2772 114),(R u114 Z2772 114)⟩⟩,⟨⟨(R u67 Z543 67),Z5164,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1414 32),Z6048,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2165,(R (R Z6812 u4 4) u68 68),Z2165,Z2165⟩,⟨Z3009,Z7409,Z3009,Z3009⟩⟩,⟨⟨Z748,Z5413,Z748,Z748⟩,⟨(R u96 Z1560 96),Z6274,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z6922,Z2312,Z2312⟩,⟨Z3222,Z7541,Z3222,Z3222⟩⟩,⟨⟨(R Z1041 u68 68),Z5659,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1818,Z6442,Z1818,Z1818⟩,⟨(R u112 Z2436 112),Z7065,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3589,Z7723,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z300,Z4932,Z300,Z300⟩,⟨Z1311,Z5883,Z1311,Z1311⟩,⟨(R Z2024 u99 99),(R (R Z6740 u4 4) u68 68),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7307,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z594 74),Z5230,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1452 96),Z6096,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u35 Z2197 35),(R (R Z6841 u4 4) u68 68),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3052,Z7447,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5478,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),Z6320,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2335,Z6953,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7560,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1121,Z5716,Z1121,Z1121⟩,⟨Z1880,Z6548,Z1880,Z1880⟩,⟨(R u112 Z2477 112),Z7087,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3677,Z7756,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5066,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u74 Z1350 74),(R (R Z5986 u4 4) u68 68),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2058 112),(R (R Z6774 u4 4) u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2866,Z7327,Z2866,Z2866⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5272,(R (R Z644 u9 9) u141 141),(R (R Z644 u9 9) u141 141)⟩,⟨(R u21 Z1486 21),Z6132,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2238,(R (R Z6865 u4 4) u68 68),Z2238,Z2238⟩,⟨Z3105,Z7482,Z3105,Z3105⟩⟩,⟨⟨(R u114 Z922 114),Z5526,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u96 Z1647 96),Z6351,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),Z6986,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,Z7592,Z3393,Z3393⟩⟩,⟨⟨(R u21 Z1151 21),Z5764,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1932,Z6623,Z1932,Z1932⟩,⟨(R u114 (R u113 Z2555 113) 114),Z7106,(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3826,Z7803,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u99 99),Z3879,Z7843,(R (R (R u67 Z139 67) u68 68) u99 99)⟩,⟨(R u32 Z1215 32),Z5812,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1969,Z6696,Z1969,Z1969⟩,⟨Z2674,Z7148,Z2674,Z2674⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5138,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1395,(R (R Z6022 u4 4) u68 68),Z1395,Z1395⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6798 u4 4) u68 68),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2984,Z7376,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z715 74),Z5375,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1531 32),Z6236,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),Z6890,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3176,Z7519,Z3176,Z3176⟩⟩,⟨⟨Z1002,Z5586,Z1002,Z1002⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),Z6408,(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2408 48),Z7027,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3467,Z7696,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z266,Z4848,Z266,Z266⟩,⟨Z1254,Z5850,Z1254,Z1254⟩,⟨Z1992,(R (R Z6725 u4 4) u68 68),Z1992,Z1992⟩,⟨Z2776,Z7165,Z2776,Z2776⟩⟩,⟨⟨(R u67 Z547 67),Z5183,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1424 32),Z6062,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2169 74),(R (R Z6816 u4 4) u68 68),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3022 u57 57) u187 187),Z7416,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z763,Z5429,Z763,Z763⟩,⟨(R u32 Z1576 32),Z6282,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2317,Z6932,Z2317,Z2317⟩,⟨Z3234,Z7546,Z3234,Z3234⟩⟩,⟨⟨(R u21 Z1056 21),Z5679,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u35 Z1824 35),Z6510,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u48 Z2458 48),Z7072,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3596,Z7743,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z315,Z5028,Z315,Z315⟩,⟨Z1325,(R (R Z5953 u4 4) u68 68),Z1325,Z1325⟩,⟨(R Z2028 u99 99),(R (R Z6744 u4 4) u68 68),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2823,Z7313,Z2823,Z2823⟩⟩,⟨⟨Z618,Z5253,Z618,Z618⟩,⟨Z1466,Z6113,Z1466,Z1466⟩,⟨Z2205,(R (R Z6845 u4 4) u68 68),Z2205,Z2205⟩,⟨Z3060,Z7452,Z3060,Z3060⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5486,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1608 96),Z6324,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2339,Z6957,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7565,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1138,Z5731,Z1138,Z1138⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z6554,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2481 112),Z7091,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3710,Z7760,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z357,Z5070,Z357,Z357⟩,⟨Z1362,(R (R Z5992 u4 4) u68 68),Z1362,Z1362⟩,⟨(R u112 Z2067 112),(R (R Z6778 u4 4) u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2872,Z7343,Z2872,Z2872⟩⟩,⟨⟨Z660,Z5284,Z660,Z660⟩,⟨Z1502,Z6140,Z1502,Z1502⟩,⟨(R u48 Z2243 48),(R (R Z6869 u4 4) u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,Z7490,Z3121,Z3121⟩⟩,⟨⟨Z936,Z5538,Z936,Z936⟩,⟨(R u96 Z1651 96),Z6362,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z6995,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,Z7612,Z3399,Z3399⟩⟩,⟨⟨(R u21 Z1164 21),Z5770,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1943,Z6640,Z1943,Z1943⟩,⟨(R u114 Z2574 114),Z7122,(R u114 Z2574 114),(R u114 Z2574 114)⟩,⟨Z3830,Z7809,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z3883,Z7847,(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z5816,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1973,Z6708,Z1973,Z1973⟩,⟨Z2749,Z7152,Z2749,Z2749⟩⟩,⟨⟨Z512,Z5142,Z512,Z512⟩,⟨Z1401,Z6030,Z1401,Z1401⟩,⟨Z2139,(R (R Z6802 u4 4) u68 68),Z2139,Z2139⟩,⟨Z2988,Z7387,Z2988,Z2988⟩⟩,⟨⟨Z736,Z5386,Z736,Z736⟩,⟨(R u32 Z1535 32),Z6250,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2292,Z6895,Z2292,Z2292⟩,⟨Z3184,Z7524,Z3184,Z3184⟩⟩,⟨⟨Z1017,Z5621,Z1017,Z1017⟩,⟨(R u114 Z1755 114),Z6422,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u112 Z2428 112),Z7035,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3533,Z7709,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z288,Z4875,Z288,Z288⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5864,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2001,(R (R Z6729 u4 4) u68 68),Z2001,Z2001⟩,⟨Z2780,Z7169,Z2780,Z2780⟩⟩,⟨⟨Z557,Z5189,Z557,Z557⟩,⟨(R u32 Z1431 32),Z6074,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2177 74),(R (R Z6832 u4 4) u68 68),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3032,Z7420,Z3032,Z3032⟩⟩,⟨⟨Z771,Z5458,Z771,Z771⟩,⟨(R u32 Z1580 32),Z6294,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,Z6941,Z2327,Z2327⟩,⟨Z3249,Z7551,Z3249,Z3249⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5704,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1866 u68 68) u99 99),Z6520,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u48 Z2467 48),Z7077,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3617,Z7747,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u135 135),Z5058,(R (R Z326 u3 3) u135 135),(R (R Z326 u3 3) u135 135)⟩,⟨(R u74 Z1336 74),(R (R Z5958 u4 4) u68 68),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2038 48),(R (R Z6764 u4 4) u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7317,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z628,Z5260,Z628,Z628⟩,⟨Z1476,Z6117,Z1476,Z1476⟩,⟨Z2218,(R (R Z6857 u4 4) u68 68),Z2218,Z2218⟩,⟨Z3078,Z7471,Z3078,Z3078⟩⟩,⟨⟨Z895,Z5497,Z895,Z895⟩,⟨(R u32 Z1632 32),Z6332,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2343,Z6963,Z2343,Z2343⟩,⟨Z3330,Z7582,Z3330,Z3330⟩⟩,⟨⟨(R Z1142 u85 85),Z5744,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6564,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2485 112),Z7096,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3741,Z7765,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z382,Z5083,Z382,Z382⟩,⟨Z1370,(R (R Z6003 u4 4) u68 68),Z1370,Z1370⟩,⟨(R u112 Z2074 112),(R (R Z6783 u4 4) u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2890,Z7348,Z2890,Z2890⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5303,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1511,Z6146,Z1511,Z1511⟩,⟨(R u48 Z2253 48),(R (R Z6873 u4 4) u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7495,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5547,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1655 96),Z6372,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z6999,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,Z7618,Z3436,Z3436⟩⟩,⟨⟨Z1184,Z5776,Z1184,Z1184⟩,⟨Z1951,Z6656,Z1951,Z1951⟩,⟨Z2647,Z7127,Z2647,Z2647⟩,⟨Z3859,Z7816,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z3864,Z7826,(R u1 Z41 1)⟩,⟨(R Z1198 u85 85),Z5788,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1957,Z6672,Z1957,Z1957⟩,⟨(R u114 Z2667 114),Z7133,(R u114 Z2667 114),(R u114 Z2667 114)⟩⟩,⟨⟨(R Z404 u68 68),Z5104,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1376,(R (R Z6008 u4 4) u68 68),Z1376,Z1376⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z6789 u4 4) u68 68),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2959,Z7361,Z2959,Z2959⟩⟩,⟨⟨(R Z694 u10 10),Z5311,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1517 u85 85),Z6158,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2261 48),(R (R Z6879 u4 4) u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3155 u117 117),Z7500,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u67 Z979 67),Z5565,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1723,Z6385,Z1723,Z1723⟩,⟨(R u112 Z2387 112),Z7016,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,Z7627,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4757,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1238 96),Z5836,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u35 Z1978 35),(R (R Z6716 u4 4) u68 68),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7158,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5147,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1408,Z6042,Z1408,Z1408⟩,⟨(R Z2159 u10 10),(R (R Z6808 u4 4) u68 68),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2999,Z7401,Z2999,Z2999⟩⟩,⟨⟨Z741,Z5401,Z741,Z741⟩,⟨(R u96 Z1556 96),Z6268,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2308,Z6900,Z2308,Z2308⟩,⟨Z3208,Z7530,Z3208,Z3208⟩⟩,⟨⟨(R Z1038 u68 68),Z5651,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),Z6433,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2433 112),Z7062,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3564,Z7718,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4910,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5871,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2018,(R (R Z6735 u4 4) u68 68),Z2018,Z2018⟩,⟨Z2797,Z7301,Z2797,Z2797⟩⟩,⟨⟨(R Z588 u10 10),Z5213,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1446 96),Z6086,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,(R (R Z6837 u4 4) u68 68),Z2189,Z2189⟩,⟨(R Z3048 u121 121),Z7439,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z777,Z5467,Z777,Z777⟩,⟨(R u96 Z1601 96),Z6308,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,Z6949,Z2332,Z2332⟩,⟨Z3261,Z7557,Z3261,Z3261⟩⟩,⟨⟨(R u21 Z1104 21),Z5713,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1871,Z6540,Z1871,Z1871⟩,⟨(R u112 Z2474 112),Z7082,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3658,Z7753,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z336,Z5063,Z336,Z336⟩,⟨(R u74 Z1343 74),(R (R Z5977 u4 4) u68 68),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2047 48),(R (R Z6771 u4 4) u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2853,Z7324,Z2853,Z2853⟩⟩,⟨⟨(R (R Z639 u9 9) u141 141),Z5265,(R (R Z639 u9 9) u141 141),(R (R Z639 u9 9) u141 141)⟩,⟨(R u21 Z1483 21),Z6128,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2234,(R (R Z6862 u4 4) u68 68),Z2234,Z2234⟩,⟨Z3101,Z7477,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5507,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1644 96),Z6348,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),Z6969,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,Z7587,Z3337,Z3337⟩⟩,⟨⟨Z1147,Z5751,Z1147,Z1147⟩,⟨Z1927,Z6616,Z1927,Z1927⟩,⟨(R u114 (R u113 Z2552 113) 114),Z7102,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3762,Z7800,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3876,Z7835,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1209 32),Z5801,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1963,Z6686,Z1963,Z1963⟩,⟨Z2671,Z7145,Z2671,Z2671⟩⟩,⟨⟨(R u74 Z501 74),Z5127,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1388,(R (R Z6016 u4 4) u68 68),Z1388,Z1388⟩,⟨Z2110,(R (R Z6793 u4 4) u68 68),Z2110,Z2110⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7373,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u74 Z703 74),Z5362,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1522 32),Z6166,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),(R (R Z6883 u4 4) u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3163,Z7516,Z3163,Z3163⟩⟩,⟨⟨Z993,Z5581,Z993,Z993⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6398,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2404 48),Z7024,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3460,Z7693,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z261,Z4775,Z261,Z261⟩,⟨(R u96 Z1245 96),Z5847,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u35 Z1989 35),(R (R Z6721 u4 4) u68 68),(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R u114 Z2773 114),Z7162,(R u114 Z2773 114),(R u114 Z2773 114)⟩⟩,⟨⟨Z544,Z5167,Z544,Z544⟩,⟨(R u32 Z1418 32),Z6050,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2166 74),(R (R Z6813 u4 4) u68 68),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3018,Z7410,Z3018,Z3018⟩⟩,⟨⟨Z749,Z5414,Z749,Z749⟩,⟨(R u32 Z1573 32),Z6276,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2313,Z6924,Z2313,Z2313⟩,⟨Z3225,Z7543,Z3225,Z3225⟩⟩,⟨⟨(R u21 Z1044 21),Z5660,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u35 Z1819 35),Z6444,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u112 Z2437 112),Z7068,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3591,Z7726,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z308,Z4955,Z308,Z308⟩,⟨Z1314,Z5930,Z1314,Z1314⟩,⟨(R Z2025 u99 99),(R (R Z6741 u4 4) u68 68),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7309,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z595 74),Z5236,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1456 96),Z6098,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2201,(R (R Z6842 u4 4) u68 68),Z2201,Z2201⟩,⟨Z3054,Z7448,Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5479,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1605 96),Z6321,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2336,Z6954,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7561,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1133,Z5720,Z1133,Z1133⟩,⟨Z1886,Z6550,Z1886,Z1886⟩,⟨(R u112 Z2478 112),Z7088,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3679,Z7757,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5067,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u74 Z1353 74),(R (R Z5987 u4 4) u68 68),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2061 112),(R (R Z6775 u4 4) u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2867,Z7328,Z2867,Z2867⟩⟩,⟨⟨Z647,Z5274,Z647,Z647⟩,⟨Z1489,Z6137,Z1489,Z1489⟩,⟨(R Z2239 u99 99),(R (R Z6866 u4 4) u68 68),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3108,Z7483,Z3108,Z3108⟩⟩,⟨⟨(R u114 Z924 114),Z5529,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u96 Z1648 96),Z6357,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),Z6987,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,Z7593,Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1159 21),Z5765,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1934,Z6628,Z1934,Z1934⟩,⟨(R u114 (R u113 Z2556 113) 114),Z7118,(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,⟨Z3827,Z7804,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3880,Z7844,(R u1 Z199 1)⟩,⟨(R u32 Z1216 32),Z5813,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1970,Z6698,Z1970,Z1970⟩,⟨(R Z2679 u115 115),Z7149,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5139,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1397,(R (R Z6024 u4 4) u68 68),Z1397,Z1397⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6799 u4 4) u68 68),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2985,Z7377,Z2985,Z2985⟩⟩,⟨⟨Z721,Z5376,Z721,Z721⟩,⟨(R u32 Z1532 32),Z6238,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),Z6891,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3180,Z7520,Z3180,Z3180⟩⟩,⟨⟨(R Z1014 u4 4),Z5592,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1749,Z6409,Z1749,Z1749⟩,⟨(R u48 Z2409 48),Z7029,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3510,Z7705,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z267,Z4854,Z267,Z267⟩,⟨Z1255,Z5857,Z1255,Z1255⟩,⟨Z1993,(R (R Z6726 u4 4) u68 68),Z1993,Z1993⟩,⟨(R u114 Z2777 114),Z7166,(R u114 Z2777 114),(R u114 Z2777 114)⟩⟩,⟨⟨Z548,Z5184,Z548,Z548⟩,⟨(R u32 Z1425 32),Z6064,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2170,(R (R Z6817 u4 4) u68 68),Z2170,Z2170⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7417,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z764,Z5430,Z764,Z764⟩,⟨(R u32 Z1577 32),Z6284,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2318,Z6933,Z2318,Z2318⟩,⟨Z3235,Z7547,Z3235,Z3235⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5692,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u35 Z1826 35),Z6511,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u48 Z2461 48),Z7074,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3614,Z7744,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z320,Z5053,Z320,Z320⟩,⟨(R Z1330 u10 10),(R (R Z5954 u4 4) u68 68),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2029 u99 99),(R (R Z6745 u4 4) u68 68),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2833,Z7314,Z2833,Z2833⟩⟩,⟨⟨Z620,Z5257,Z620,Z620⟩,⟨(R u21 Z1471 21),Z6114,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u35 Z2207 35),(R (R Z6846 u4 4) u68 68),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3061,Z7468,Z3061,Z3061⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5487,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),Z6326,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2340,Z6958,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7566,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1139,Z5733,Z1139,Z1139⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),Z6556,(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2482 112),Z7092,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3719,Z7761,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z377,Z5071,Z377,Z377⟩,⟨Z1363,(R (R Z5997 u4 4) u68 68),Z1363,Z1363⟩,⟨(R u112 Z2070 112),(R (R Z6779 u4 4) u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2873,Z7345,Z2873,Z2873⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5287,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1504,Z6141,Z1504,Z1504⟩,⟨(R u48 Z2247 48),(R (R Z6870 u4 4) u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7491,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z941,Z5540,Z941,Z941⟩,⟨(R u96 Z1652 96),Z6364,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),Z6996,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,Z7613,Z3432,Z3432⟩⟩,⟨⟨Z1167,Z5771,Z1167,Z1167⟩,⟨Z1946,Z6644,Z1946,Z1946⟩,⟨Z2628,Z7123,Z2628,Z2628⟩,⟨Z3831,Z7810,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3884,Z7848,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1229 96),Z5819,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1974,Z6710,Z1974,Z1974⟩,⟨Z2750,Z7153,Z2750,Z2750⟩⟩,⟨⟨Z518,Z5143,Z518,Z518⟩,⟨Z1402,Z6031,Z1402,Z1402⟩,⟨Z2142,(R (R Z6803 u4 4) u68 68),Z2142,Z2142⟩,⟨(R u114 Z2989 114),Z7388,(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨Z737,Z5388,Z737,Z737⟩,⟨(R u96 Z1546 96),Z6252,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z6896,Z2295,Z2295⟩,⟨Z3189,Z7526,Z3189,Z3189⟩⟩,⟨⟨Z1019,Z5624,Z1019,Z1019⟩,⟨(R (R Z1760 u66 66) u97 97),Z6424,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2429 112),Z7054,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3536,Z7711,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z289,Z4900,Z289,Z289⟩,⟨Z1281,Z5865,Z1281,Z1281⟩,⟨Z2006,(R (R Z6730 u4 4) u68 68),Z2006,Z2006⟩,⟨(R Z2784 u117 117),Z7170,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R u67 Z558 67),Z5191,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1432 32),Z6076,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2178 74),(R (R Z6833 u4 4) u68 68),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3035,Z7422,Z3035,Z3035⟩⟩,⟨⟨Z772,Z5459,Z772,Z772⟩,⟨(R u32 Z1581 32),Z6296,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2328,Z6942,Z2328,Z2328⟩,⟨Z3252,Z7553,Z3252,Z3252⟩⟩,⟨⟨Z1095,Z5706,Z1095,Z1095⟩,⟨(R (R Z1867 u68 68) u99 99),Z6524,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u48 Z2468 48),Z7078,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3618,Z7749,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5059,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1338,(R (R Z5969 u4 4) u68 68),Z1338,Z1338⟩,⟨(R u48 Z2039 48),(R (R Z6765 u4 4) u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2838 u115 115),Z7318,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z632,Z5261,Z632,Z632⟩,⟨(R u21 Z1477 21),Z6119,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2219,(R (R Z6858 u4 4) u68 68),Z2219,Z2219⟩,⟨Z3080,Z7473,Z3080,Z3080⟩⟩,⟨⟨Z897,Z5498,Z897,Z897⟩,⟨(R u32 Z1633 32),Z6336,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2344,Z6964,Z2344,Z2344⟩,⟨Z3331,Z7583,Z3331,Z3331⟩⟩,⟨⟨(R Z1143 u85 85),Z5745,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6566,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u112 Z2487 112),Z7097,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3758,Z7767,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z383,Z5091,Z383,Z383⟩,⟨Z1371,(R (R Z6004 u4 4) u68 68),Z1371,Z1371⟩,⟨(R u112 Z2076 112),(R (R Z6785 u4 4) u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2891,Z7354,Z2891,Z2891⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5304,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1513 u85 85),Z6148,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2254 48),(R (R Z6874 u4 4) u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,Z7496,Z3141,Z3141⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5548,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1656 96),Z6376,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),Z7000,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z7619,Z3437,Z3437⟩⟩,⟨⟨Z1192,Z5784,Z1192,Z1192⟩,⟨Z1953,Z6660,Z1953,Z1953⟩,⟨Z2648,Z7129,Z2648,Z2648⟩,⟨Z3860,Z7818,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z3873,Z7828,(R u1 Z42 1)⟩,⟨Z1199,Z5792,Z1199,Z1199⟩,⟨Z1958,Z6676,Z1958,Z1958⟩,⟨(R u114 Z2668 114),Z7134,(R u114 Z2668 114),(R u114 Z2668 114)⟩⟩,⟨⟨(R Z405 u68 68),Z5110,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1378,(R (R Z6010 u4 4) u68 68),Z1378,Z1378⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z6790 u4 4) u68 68),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2962,Z7370,Z2962,Z2962⟩⟩,⟨⟨Z695,Z5323,Z695,Z695⟩,⟨(R Z1518 u85 85),Z6160,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2269 112),(R (R Z6880 u4 4) u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7512,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5568,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1725,Z6388,Z1725,Z1725⟩,⟨(R u112 Z2389 112),Z7017,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3455,Z7689,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z247,Z4763,Z247,Z247⟩,⟨(R u96 Z1241 96),Z5837,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1980,(R (R Z6717 u4 4) u68 68),Z1980,Z1980⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7159,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5152,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1409,Z6044,Z1409,Z1409⟩,⟨(R Z2162 u10 10),(R (R Z6810 u4 4) u68 68),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3005,Z7405,Z3005,Z3005⟩⟩,⟨⟨Z746,Z5404,Z746,Z746⟩,⟨(R u96 Z1557 96),Z6270,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2310,Z6918,Z2310,Z2310⟩,⟨Z3210,Z7539,Z3210,Z3210⟩⟩,⟨⟨(R Z1039 u68 68),Z5657,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),Z6437,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2434 112),Z7063,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3566,Z7719,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4916,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5872,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2019,(R (R Z6737 u4 4) u68 68),Z2019,Z2019⟩,⟨Z2807,Z7305,Z2807,Z2807⟩⟩,⟨⟨(R Z590 u4 4),Z5217,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1450 96),Z6088,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u35 Z2191 35),(R (R Z6838 u4 4) u68 68),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7445,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5473,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),Z6310,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2333,Z6951,Z2333,Z2333⟩,⟨Z3262,Z7558,Z3262,Z3262⟩⟩,⟨⟨(R u21 Z1105 21),Z5714,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1873,Z6542,Z1873,Z1873⟩,⟨(R u112 Z2475 112),Z7084,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3672,Z7754,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5064,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u74 Z1347 74),(R (R Z5978 u4 4) u68 68),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2048 48),(R (R Z6772 u4 4) u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2864,Z7325,Z2864,Z2864⟩⟩,⟨⟨(R (R Z640 u9 9) u141 141),Z5266,(R (R Z640 u9 9) u141 141),(R (R Z640 u9 9) u141 141)⟩,⟨(R u21 Z1484 21),Z6129,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2236 u99 99),(R (R Z6863 u4 4) u68 68),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3103,Z7479,Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5508,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1645 96),Z6349,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),Z6982,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,Z7590,Z3339,Z3339⟩⟩,⟨⟨Z1148,Z5757,Z1148,Z1148⟩,⟨Z1930,Z6620,Z1930,Z1930⟩,⟨(R u114 (R u113 Z2553 113) 114),Z7103,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3763,Z7801,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3877,Z7836,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1210 32),Z5803,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1966,Z6688,Z1966,Z1966⟩,⟨Z2672,Z7146,Z2672,Z2672⟩⟩,⟨⟨(R u74 Z504 74),Z5133,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1389,(R (R Z6018 u4 4) u68 68),Z1389,Z1389⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6795 u4 4) u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7374,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z706,Z5368,Z706,Z706⟩,⟨(R u32 Z1523 32),Z6168,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),Z6886,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3165,Z7517,Z3165,Z3165⟩⟩,⟨⟨Z996,Z5582,Z996,Z996⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z6400,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2405 48),Z7025,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3462,Z7694,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z262,Z4779,Z262,Z262⟩,⟨(R u96 Z1247 96),Z5848,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u35 Z1990 35),(R (R Z6723 u4 4) u68 68),(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2774,Z7163,Z2774,Z2774⟩⟩,⟨⟨Z545,Z5173,Z545,Z545⟩,⟨(R u32 Z1419 32),Z6058,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2167,(R (R Z6814 u4 4) u68 68),Z2167,Z2167⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7412,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z761,Z5423,Z761,Z761⟩,⟨(R u32 Z1574 32),Z6278,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2314,Z6926,Z2314,Z2314⟩,⟨Z3228,Z7544,Z3228,Z3228⟩⟩,⟨⟨(R u21 Z1045 21),Z5670,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u35 Z1820 35),Z6494,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u48 Z2456 48),Z7069,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3593,Z7741,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z309,Z5001,Z309,Z309⟩,⟨Z1316,Z5942,Z1316,Z1316⟩,⟨(R Z2026 u99 99),(R (R Z6742 u4 4) u68 68),(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2821,Z7310,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z607 74),Z5242,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1457 96),Z6108,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u35 Z2203 35),(R (R Z6843 u4 4) u68 68),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3055,Z7449,Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5480,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1606 96),Z6322,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2337,Z6955,Z2337,Z2337⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7563,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1134,Z5727,Z1134,Z1134⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6552,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2479 112),Z7089,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3684,Z7758,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z353,Z5068,Z353,Z353⟩,⟨Z1355,(R (R Z5989 u4 4) u68 68),Z1355,Z1355⟩,⟨(R u112 Z2064 112),(R (R Z6776 u4 4) u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2869,Z7329,Z2869,Z2869⟩⟩,⟨⟨Z648,Z5280,Z648,Z648⟩,⟨Z1498,Z6138,Z1498,Z1498⟩,⟨(R Z2240 u99 99),(R (R Z6867 u4 4) u68 68),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3109,Z7486,Z3109,Z3109⟩⟩,⟨⟨(R u114 Z927 114),Z5534,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u96 Z1649 96),Z6359,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),Z6993,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,Z7596,Z3395,Z3395⟩⟩,⟨⟨(R u21 Z1160 21),Z5767,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1936,Z6632,Z1936,Z1936⟩,⟨(R u114 (R u113 Z2557 113) 114),Z7120,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3828,Z7805,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3881,Z7845,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1218 32),Z5814,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1971,Z6700,Z1971,Z1971⟩,⟨Z2734,Z7150,Z2734,Z2734⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5140,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1399,(R (R Z6026 u4 4) u68 68),Z1399,Z1399⟩,⟨Z2136,(R (R Z6800 u4 4) u68 68),Z2136,Z2136⟩,⟨(R u114 Z2986 114),Z7379,(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨Z724,Z5380,Z724,Z724⟩,⟨(R u32 Z1533 32),Z6241,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),Z6893,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3181,Z7521,Z3181,Z3181⟩⟩,⟨⟨(R Z1015 u4 4),Z5597,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u114 Z1750 114),Z6410,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u48 Z2410 48),Z7031,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3512,Z7706,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z272 u134 134),Z4865,(R Z272 u134 134),(R Z272 u134 134)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5859,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1995 35),(R (R Z6727 u4 4) u68 68),(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R u114 Z2778 114),Z7167,(R u114 Z2778 114),(R u114 Z2778 114)⟩⟩,⟨⟨(R u67 Z555 67),Z5185,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1426 32),Z6069,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2171 74),(R (R Z6829 u4 4) u68 68),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7418,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z765,Z5453,Z765,Z765⟩,⟨(R u32 Z1578 32),Z6288,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2319,Z6936,Z2319,Z2319⟩,⟨Z3236,Z7549,Z3236,Z3236⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5694,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1844 u4 4),Z6512,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2462 48),Z7075,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3615,Z7745,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u135 135),Z5055,(R (R Z321 u3 3) u135 135),(R (R Z321 u3 3) u135 135)⟩,⟨(R Z1333 u10 10),(R (R Z5956 u4 4) u68 68),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2032 48),(R (R Z6746 u4 4) u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2834 u115 115) u117 117),Z7315,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z621,Z5258,Z621,Z621⟩,⟨Z1472,Z6115,Z1472,Z1472⟩,⟨(R u35 Z2209 35),(R (R Z6847 u4 4) u68 68),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3075,Z7469,Z3075,Z3075⟩⟩,⟨⟨Z883,Z5495,Z883,Z883⟩,⟨(R u32 Z1629 32),Z6328,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2341,Z6960,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7578,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1140,Z5738,Z1140,Z1140⟩,⟨Z1899,Z6558,Z1899,Z1899⟩,⟨(R u112 Z2483 112),Z7093,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3724,Z7762,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5072,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1364,(R (R Z5998 u4 4) u68 68),Z1364,Z1364⟩,⟨(R u112 Z2071 112),(R (R Z6780 u4 4) u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2876,Z7346,Z2876,Z2876⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5293,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1505,Z6142,Z1505,Z1505⟩,⟨(R u48 Z2248 48),(R (R Z6871 u4 4) u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7493,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5541,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1653 96),Z6369,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),Z6997,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,Z7614,Z3433,Z3433⟩⟩,⟨⟨Z1173,Z5772,Z1173,Z1173⟩,⟨Z1948,Z6648,Z1948,Z1948⟩,⟨Z2645,Z7124,Z2645,Z2645⟩,⟨Z3832,Z7811,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z3885,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1232 96),Z5832,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1975,Z6712,Z1975,Z1975⟩,⟨Z2754,Z7154,Z2754,Z2754⟩⟩,⟨⟨Z519,Z5144,Z519,Z519⟩,⟨Z1404,Z6032,Z1404,Z1404⟩,⟨Z2144,(R (R Z6804 u4 4) u68 68),Z2144,Z2144⟩,⟨(R u114 Z2990 114),Z7395,(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨Z738,Z5389,Z738,Z738⟩,⟨(R u96 Z1547 96),Z6254,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2300,Z6897,Z2300,Z2300⟩,⟨Z3205,Z7527,Z3205,Z3205⟩⟩,⟨⟨Z1022,Z5625,Z1022,Z1022⟩,⟨(R u35 Z1770 35),Z6425,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2430 112),Z7058,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3540,Z7712,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z293,Z4902,Z293,Z293⟩,⟨(R (R Z1301 u73 73) u81 81),Z5867,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2007,(R (R Z6732 u4 4) u68 68),Z2007,Z2007⟩,⟨Z2787,Z7171,Z2787,Z2787⟩⟩,⟨⟨(R Z561 u73 73),Z5197,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1440 96),Z6078,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2180 74),(R (R Z6834 u4 4) u68 68),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3044,Z7434,Z3044,Z3044⟩⟩,⟨⟨Z773,Z5460,Z773,Z773⟩,⟨(R u32 Z1582 32),Z6297,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2329,Z6943,Z2329,Z2329⟩,⟨Z3254,Z7554,Z3254,Z3254⟩⟩,⟨⟨(R u21 Z1099 21),Z5707,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1868 u68 68) u99 99),Z6528,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u48 Z2471 48),Z7079,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3619,Z7750,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5060,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u74 Z1339 74),(R (R Z5970 u4 4) u68 68),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2041 48),(R (R Z6766 u4 4) u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7319,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z633,Z5262,Z633,Z633⟩,⟨(R u21 Z1480 21),Z6125,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2227,(R (R Z6859 u4 4) u68 68),Z2227,Z2227⟩,⟨Z3081,Z7474,Z3081,Z3081⟩⟩,⟨⟨Z900,Z5501,Z900,Z900⟩,⟨(R u32 Z1636 32),Z6340,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2345,Z6965,Z2345,Z2345⟩,⟨Z3333,Z7584,Z3333,Z3333⟩⟩,⟨⟨(R Z1144 u85 85),Z5746,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6568,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u114 (R u113 Z2549 113) 114),Z7099,(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,⟨Z3759,Z7768,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z389,Z5093,Z389,Z389⟩,⟨Z1373,(R (R Z6005 u4 4) u68 68),Z1373,Z1373⟩,⟨Z2079,(R (R Z6786 u4 4) u68 68),Z2079,Z2079⟩,⟨Z2892,Z7355,Z2892,Z2892⟩⟩,⟨⟨Z671,Z5305,Z671,Z671⟩,⟨(R Z1514 u85 85),Z6150,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2255 48),(R (R Z6875 u4 4) u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3147,Z7497,Z3147,Z3147⟩⟩,⟨⟨Z967,Z5550,Z967,Z967⟩,⟨(R u96 Z1657 96),Z6380,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),Z7010,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,Z7620,Z3439,Z3439⟩⟩,⟨⟨Z1194,Z5785,Z1194,Z1194⟩,⟨Z1954,Z6664,Z1954,Z1954⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7130,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3861,Z7819,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36020 ok36020)
