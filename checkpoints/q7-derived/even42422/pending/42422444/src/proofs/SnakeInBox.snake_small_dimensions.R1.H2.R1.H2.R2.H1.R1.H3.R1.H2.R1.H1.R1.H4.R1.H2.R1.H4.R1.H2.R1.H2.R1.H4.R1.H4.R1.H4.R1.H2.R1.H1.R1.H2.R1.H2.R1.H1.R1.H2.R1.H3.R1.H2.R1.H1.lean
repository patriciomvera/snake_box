import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s32272 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539321) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 8855355976573503766558) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1157559257807093828) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174948529) (lf 107763280150548) (lf 16174948529) (lf 16174948529))) (node (node (lf 9887797121270329483274) (lf 7379454313390888255504) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12550856851) (lf 8043618185729653817398) (lf 12550856851) (lf 12550856851)) (node (lf 8929206032956583854226) (lf 891802895299936264) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204713140443) (lf 9002893895968383074326) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14161207443) (lf 9150395792063801491480) (lf 14161207443) (lf 14161207443)) (node (lf 16845889723) (lf 108862456791048) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 76973061914636) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 882796797436133412) (lf 3383707) (lf 3383707))) (node (node (lf 51129237069845) (lf 8043618171436002656284) (lf 51129237069845) (lf 51129237069845)) (node (lf 1663171) (lf 141297310711830) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 891802895702589454) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359035) (lf 7748542345840383574084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 1342104577880981514) (lf 9372080983420424912926) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 990906280989720716) (lf 115459526328402) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727329169461) (lf 13288439828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 8043618164838932889616) (lf 1171471) (lf 1171471)) (node (lf 16443220149) (lf 9150503904843137646664) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206611) (lf 909835985507401736) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727732084797) (lf 9224317875248083648534) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 47832447000599) (lf 9150539907251877609496) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 141298385387532) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139083) (lf 7453367388276404027404) (lf 138003542139083) (lf 138003542139083)) (node (lf 3178773) (lf 108862657888292) (lf 3178773) (lf 3178773))) (node (node (lf 52231030431771) (lf 9150566931048665137180) (lf 52231030431771) (lf 52231030431771)) (node (lf 8412634141899923931268) (lf 1157562553255018518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 7748515294555805351950) (lf 1925349) (lf 1925349)) (node (lf 3162443) (lf 1098989373041311818) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110512261111941) (lf 954870335600754742) (lf 110512261111941) (lf 110512261111941)) (node (lf 103365905588364) (lf 7822230229749414133804) (lf 103365905588364) (lf 103365905588364)) (node (lf 13893197967) (lf 891790800671850504) (lf 13893197967) (lf 13893197967)) (node (lf 9298276040563618382004) (lf 137455463251988) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 113811198713999) (lf 9298086833846011674640) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577388711) (lf 9372081008709192351820) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748119) (lf 1108019657879486472) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093889002893577273406) (lf 107763280150554) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 963870386419859607) (lf 8043492070646436053020) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325087) (lf 141296773840910) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 1108019658147921932) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 945863685028069444) (lf 3375389) (lf 3375389))) (node (node (lf 270365) (lf 6862972508620426952734) (lf 270365) (lf 270365)) (node (lf 119310502125705) (lf 134151224066074) (lf 119310502125705) (lf 119310502125705)) (node (lf 598057) (lf 1098956382189486094) (lf 598057) (lf 598057)) (node (lf 3391829) (lf 135253487091786) (lf 3391829) (lf 3391829)))) (node (node (node (lf 122891) (lf 6346382602065745772560) (lf 122891) (lf 122891)) (node (lf 3288702993) (lf 9298239971626505338924) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 7231799291609604079624) (lf 14027432137) (lf 14027432137)) (node (lf 8121131065) (lf 738672809508896790) (lf 8121131065) (lf 8121131065))) (node (node (lf 82208726765350394861289480) (lf 6346391613663047041048) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639145) (lf 88520216551438) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 76973061865484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105585) (lf 13288439834) (lf 2105585) (lf 2105585))) (node (node (lf 972878685320454280) (lf 7379481341585722294300) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564849) (lf 88520752545812) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 7231799294908138962958) (lf 6376054815) (lf 6376054815)) (node (lf 3457321) (lf 115459861872722) (lf 3457321) (lf 3457321))) (node (node (lf 99517145063557) (lf 7600896314765679738910) (lf 99517145063557) (lf 99517145063557)) (node (lf 129207314784459) (lf 107763280912452) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114734799) (lf 11140284436) (lf 17114734799) (lf 17114734799)) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3277179) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 8043708244528061857822) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082885) (lf 1157562556342026308) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662547) (lf 11140956180) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835723) (lf 7600833256674315042832) (lf 112711552835723) (lf 112711552835723)) (node (lf 133053390700724) (lf 8043699252721969889338) (lf 133053390700724) (lf 133053390700724)) (node (lf 64327403610195) (lf 882796795557085192) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204578791611) (lf 945864783465955350) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 46732801155093) (lf 8043618169236979400728) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124077) (lf 1098966828892192776) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 891802895568371724) (lf 16711884953) (lf 16711884953)) (node (lf 3178765) (lf 91270471843876) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280076) (lf 9371783744745506291740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463857270853) (lf 91269532491798) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105567) (lf 9002749776382260445198) (lf 2105567) (lf 2105567)) (node (lf 3408193) (lf 945863681135755332) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13745036271623) (lf 981891930814890000) (lf 13745036271623) (lf 13745036271623)) (node (lf 1417261) (lf 7822230227550390878248) (lf 1417261) (lf 1417261)) (node (lf 1504253957957607438) (lf 17248993388) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 139104664576213) (lf 945866977925742612) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 25840603766799) (lf 7896107262643771342864) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675520925860) (lf 9150666034429723279432) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 990910679573217476) (lf 135253218885640) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 114852675792889672121417788) (lf 1108019658819010582) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10256777031044749778950) (lf 9372026936926361485336) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16980091053) (lf 945844441829752844) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855819) (lf 909835985775837196) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326229) (lf 909817291930681380) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614550798350) (lf 9298275991627431346204) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 963883583378350274) (lf 11141390362) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1925315) (lf 945864782929084430) (lf 1925315) (lf 1925315)) (node (lf 3293515) (lf 1098993771087822930) (lf 3293515) (lf 3293515)))) (node (node (node (lf 110512261243017) (lf 981901280086278228) (lf 110512261243017) (lf 110512261243017)) (node (lf 1360121175547961358) (lf 8043618180232095678508) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14966972559) (lf 1107963582785634312) (lf 14966972559) (lf 14966972559)) (node (lf 140204444672215) (lf 108861717692438) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 783713206245908618) (lf 9371927853336512643088) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802505322647) (lf 9150666042126304673878) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068499) (lf 7231763265011608305676) (lf 135804653068499) (lf 135804653068499)) (node (lf 17114816703) (lf 11140956186) (lf 17114816703) (lf 17114816703))) (node (node (lf 48929945346069) (lf 9371657643955939688476) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325175) (lf 882794047180668942) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 738668406630416398) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 1126007670123216964) (lf 3490077) (lf 3490077))) (node (node (lf 1319069) (lf 6862999530218191224862) (lf 1319069) (lf 1319069)) (node (lf 7969930299079227113608) (lf 137449758998554) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8120770601) (lf 9224470993237368012814) (lf 8120770601) (lf 8120770601)) (node (lf 3424599) (lf 135254023962706) (lf 3424599) (lf 3424599)))) (node (node (node (lf 614411) (lf 7379400270195359711248) (lf 614411) (lf 614411)) (node (lf 11879702701) (lf 7379508373079091216430) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 675614718144200712) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410315284664) (lf 882796796496609302) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 79724190736521) (lf 8043492068447412797464) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622745) (lf 17248993313) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 6051207673089068548108) (lf 8120901719) (lf 8120901719)) (node (lf 3227907) (lf 945866977925742618) (lf 3227907) (lf 3227907))) (node (node (lf 32437539397643) (lf 6862999529118679597084) (lf 32437539397643) (lf 32437539397643)) (node (lf 1548465) (lf 141298250317844) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 1107967981234864142) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 134151559610476) (lf 3244331) (lf 3244331))) (node (node (lf 125906229502117) (lf 8855274911780210950174) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634058124478226456770) (lf 141300801519690) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17114685615) (lf 115454224056340) (lf 17114685615) (lf 17114685615)) (lf 3285391)))) (node (node (node (node (lf 106662426919044) (lf 3391869) (lf 106662426919044) (lf 106662426919044)) (node (lf 101716168335497) (lf 8043744273325080887326) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793849485) (lf 16510402721) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023667) (lf 108864805044244) (lf 2023667) (lf 2023667))) (node (node (lf 112711552868493) (lf 9297933711458680799248) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 9371864826031473524794) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 91268592795656) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372081034555501134010) (lf 1126008768561102870) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1243039680132481045) (lf 8855337958876459368472) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107765) (lf 141296639574028) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 882796795825520652) (lf 67626072694859) (lf 67626072694859)) (node (lf 3211535) (lf 891820489365291044) (lf 3211535) (lf 3211535))) (node (node (lf 990895282853224588) (lf 8855355975473992138780) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111747322053) (lf 909815645481811990) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105565) (lf 909818393724010510) (lf 2105565) (lf 2105565)) (node (lf 3522881) (lf 1098986069003436100) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852274697) (lf 954870333855924252) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315234829) (lf 9371846801737359360040) (lf 7315234829) (lf 7315234829)) (node (lf 14027448519) (lf 141304023400570) (lf 14027448519) (lf 14027448519)) (node (lf 136905641205941) (lf 1126010965704917012) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 25840603750407) (lf 7600977371862391160848) (lf 25840603750407) (lf 25840603750407)) (node (lf 16577405111) (lf 9150539935839179931724) (lf 16577405111) (lf 16577405111)) (node (lf 1098999269854716100) (lf 9002920909869565952008) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1153060609606975708) (lf 882795691481792538) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 100615985504407) (lf 6641539521041959993372) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341883) (lf 1098966829160628236) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051466) (lf 1126008767890014220) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3424537) (lf 945846088949710884) (lf 3424537) (lf 3424537))) (node (node (lf 122608365592727) (lf 8043537107742221467678) (lf 122608365592727) (lf 122608365592727)) (node (lf 1646665) (lf 13288874010) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1126008768024231950) (lf 16443547813) (lf 16443547813)) (node (lf 3359055) (lf 16510402668) (lf 3359055) (lf 3359055)))) (node (node (node (lf 900812294652502148) (lf 6346364587667236257808) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105015105872015) (lf 8855355984270085161004) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 909801896485748744) (lf 5436465169) (lf 5436465169)) (node (lf 135805995245751) (lf 1098960780235325462) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 927837191354310794) (lf 6346382606463792283672) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655833) (lf 9298239996915272777818) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 639588120148426764) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105473) (lf 108864805044250) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107210772) (lf 8043537106642709839900) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516157) (lf 1157536164438687758) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 909805195020632078) (lf 16980353237) (lf 16980353237)) (node (lf 3440927) (lf 134153707503732) (lf 3440927) (lf 3440927))) (node (node (lf 29140078370853) (lf 8855247890182446678046) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 108862658322468) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 91269531615252) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539291) (lf 135256305729644) (lf 3539291) (lf 3539291)))) (node (node (node (lf 111060205011083) (lf 8043483056850111528976) (lf 111060205011083) (lf 111060205011083)) (node (lf 11879686313) (lf 9372026949020989390894) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 91268592123912) (lf 185823237144659) (lf 185823237144659)) (node (lf 2056315) (lf 91269532319766) (lf 2056315) (lf 2056315))) (node (node (lf 114910844559503) (lf 6715371531134182948888) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622809) (lf 725157614459142152) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 1107967981100646412) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 1098993765584617498) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 9297969746852769595420) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515681) (lf 13288874004) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 108861180821518) (lf 17114587351) (lf 17114587351)) (node (lf 3391789) (lf 1126034058402283636) (lf 3391789) (lf 3391789))) (node (node (lf 1026915284316102788) (lf 7822320294045380313118) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8634058124478159274122) (lf 141303620092020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139654084772014) (lf 137447140966420) (lf 139654084772014) (lf 139654084772014)) (lf 3277173)))) (node (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 828759099802173604) (lf 9371927861033094037534) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8117504253868195217548) (lf 111061479817290) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 135253084110868) (lf 2007157) (lf 2007157))) (node (node (lf 7527046280383705464964) (lf 7822230214356251344912) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593222676) (lf 9150566947541339553850) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 891820487486242824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9372076526007534436538) (lf 1107996569074483222) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 30238650343447) (lf 9150503878454858579992) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107381) (lf 141296639623180) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961242) (lf 91268861231116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440913) (lf 1107993271479074852) (lf 3440913) (lf 3440913))) (node (node (lf 34636696870935) (lf 8043735265026314502172) (lf 34636696870935) (lf 34636696870935)) (node (lf 125908377247941) (lf 1157559254720086038) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777825) (lf 135251071451150) (lf 1777825) (lf 1777825)) (node (lf 3227973) (lf 9224471022924181962820) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205152083657170950) (lf 954870334661230632) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103915460010125) (lf 7527055302971760164908) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 1107962483273990152) (lf 13893198023) (lf 13893198023)) (node (lf 139104664330421) (lf 134148204101652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 81605370723237347941498886) (lf 9150503874056812068880) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12819292327) (lf 9150666036628746534988) (lf 12819292327) (lf 12819292327)) (node (lf 12617996333166656897046) (lf 1108000966181535752) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1153060609204125884) (lf 90167201529882) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 118209782210711) (lf 7526983236581629083676) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243487) (lf 88520215658510) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 1108000966449971212) (lf 8389369947) (lf 8389369947)) (node (lf 3244315) (lf 1108019659758534692) (lf 3244315) (lf 3244315))) (node (node (lf 999903581619609742) (lf 7822194193255813709854) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114912455614661) (lf 115459526115354) (lf 114912455614661) (lf 114912455614661)) (node (lf 925769) (lf 945833994321805326) (lf 925769) (lf 925769)) (node (lf 3227987) (lf 9002956974950468698186) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1812045835) (lf 7822104113566684741648) (lf 1812045835) (lf 1812045835)) (node (lf 855780697969049742) (lf 9150539918246993887276) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448525) (lf 135249057185800) (lf 14027448525) (lf 14027448525)) (node (lf 1117028513516011702) (lf 7231862349700968775702) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 44531361898509) (lf 7526974227183351070744) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825541145) (lf 9298276037806919712880) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 91268860510220) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056881) (lf 135253084110874) (lf 1056881) (lf 1056881))) (node (node (lf 828750302635278472) (lf 7822194192156302082076) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 499769) (lf 1157559254183215118) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 135249459838990) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 111061815361610) (lf 3227941) (lf 3227941))) (node (node (lf 160532187676709) (lf 8043600158137004769310) (lf 160532187676709) (lf 160532187676709)) (node (lf 1486237360156401674) (lf 141298250907684) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1639378441600868428) (lf 82470620020756) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3440993))) (node (node (node (lf 42334217707533) (lf 7379409277394614468624) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686377) (lf 9150539922645040398388) (lf 16174686377) (lf 16174686377)) (node (lf 118211795902611) (lf 945830694041632776) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827243499579) (lf 891820488425766934) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7674638256168252850316) (lf 7527046284777389129752) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624193450011) (lf 88519813054472) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 882782497342177292) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 16509665306) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426501148682) (lf 8043600157037493141532) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105505) (lf 141303619682324) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 1098956382188814350) (lf 17114587295) (lf 17114587295)) (node (lf 3391797) (lf 108864805371972) (lf 3391797) (lf 3391797))) (node (node (lf 100067236446375) (lf 9298059819944828796958) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551710789) (lf 108864805806148) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 945846087204503572) (lf 1974385) (lf 1974385)) (lf 3408249))))) (node (node (node (node (node (lf 17314168838) (lf 3187075) (lf 17314168838) (lf 17314168838)) (node (lf 26940786647049) (lf 9150503881753393463326) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458639373) (lf 135253084872772) (lf 51132458639373) (lf 51132458639373)) (node (lf 140753663295664) (lf 13288914964) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 9887797121271134789642) (lf 6420241635954756255760) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16308986039) (lf 9372026953419035902006) (lf 16308986039) (lf 16308986039)) (node (lf 8929206034056095482002) (lf 7748371176069194350600) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204713140411) (lf 1107993270539550742) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1728659) (lf 9297969744653746339864) (lf 1728659) (lf 1728659)) (node (lf 137451705696443) (lf 909815644542287880) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368537) (lf 135249325670412) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 108862792564772) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025421) (lf 8855274910680699322396) (lf 33537051025421) (lf 33537051025421)) (node (lf 1728707) (lf 738678859641421846) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 7453223274187839537166) (lf 1827037) (lf 1827037)) (node (lf 3522875) (lf 909834884116725828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (node (lf 163830319906826) (lf 7527046293573482151976) (lf 163830319906826) (lf 163830319906826)) (node (lf 1695823) (lf 1098993768604794962) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768852) (lf 134153707094036) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 17043571204107) (lf 9297996761853464100880) (lf 17043571204107) (lf 17043571204107)) (node (lf 16443154597) (lf 9371864833728054919240) (lf 16443154597) (lf 16443154597)) (node (lf 134704470319301) (lf 945864782526431240) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727732019261) (lf 1098960780235997206) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 30238650327047) (lf 9298113859841822457880) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685058205) (lf 882794047046451212) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 7748515293456293724172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 1098987171736354852) (lf 3227925) (lf 3227925))) (node (node (lf 34636696838159) (lf 9298140883638609985564) (lf 34636696838159) (lf 34636696838159)) (node (lf 8412670170696942895236) (lf 90170758299674) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 882783599538503694) (lf 1990885) (lf 1990885)) (node (lf 3195211) (lf 135253487829066) (lf 3195211) (lf 3195211)))) (node (node (node (lf 92919001391241) (lf 954870335869190202) (lf 92919001391241) (lf 92919001391241)) (node (lf 103365704188044) (lf 9150395803058917769260) (lf 103365704188044) (lf 103365704188044)) (node (lf 14966972615) (lf 7453124191697502322696) (lf 14966972615) (lf 14966972615)) (node (lf 9150688575524852891828) (lf 738672804676976662) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 96217938911371) (lf 8043735258429244735504) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577388695) (lf 9372026966613175435342) (lf 16577388695) (lf 16577388695)) (node (lf 135804250415303) (lf 1126035155900645384) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720445434923302974) (lf 13288914970) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 963870386419851410) (lf 8855148809891132719132) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325179) (lf 738678859104550926) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 9224470992137856385036) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 107763280478276) (lf 3391773) (lf 3391773))) (node (node (lf 270361) (lf 8043564129339985739806) (lf 270361) (lf 270361)) (node (lf 114912455598217) (lf 141303619682330) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121098313) (lf 135249460559886) (lf 8121098313) (lf 8121098313)) (node (lf 3424597) (lf 1108019662308671562) (lf 3424597) (lf 3424597)))) (node (node (node (lf 5033287691) (lf 6420169578360718196752) (lf 5033287691) (lf 5033287691)) (node (lf 7583703085) (lf 9372026947921477763116) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 891795198718427144) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070710125068344) (lf 9002749780780306956310) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 82209907429036952849072140) (lf 6862900447727854010392) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 10805583892) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 1098955282677137420) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 134153707094042) (lf 3162371) (lf 3162371))) (node (node (lf 17044376608779) (lf 7527055294175667142684) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564833) (lf 10804740116) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 7453160223793056235534) (lf 6375989279) (lf 6375989279)) (node (lf 3506473) (lf 1098993768940339282) (lf 3506473) (lf 3506473))) (node (node (lf 125906229469349) (lf 7822257243650597011486) (lf 125906229469349) (lf 125906229469349)) (node (lf 120410282221707) (lf 13288915105) (lf 120410282221707) (lf 120410282221707)) (node (lf 17114734767) (lf 107756703137812) (lf 17114734767) (lf 17114734767)) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3309947) (lf 1204363) (lf 1204363)) (node (lf 101716168335525) (lf 9298086841542593069086) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724082829) (lf 141300801781834) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007283) (lf 134151559610388) (lf 2007283) (lf 2007283))) (node (node (lf 112709673787525) (lf 7822194185559232315408) (lf 112709673787525) (lf 112709673787525)) (node (lf 133053122248850) (lf 8855355991966666555450) (lf 133053122248850) (lf 133053122248850)) (node (lf 51132995625029) (lf 108862792335368) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578660539) (lf 108861718364182) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 46732801187861) (lf 7822320290746845429784) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 1157562552315494408) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 7748371178268217606156) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 1098969579550310436) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736230924) (lf 7822320292945868685340) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 178125984563269) (lf 141298385469462) (lf 178125984563269) (lf 178125984563269)) (node (lf 1826977) (lf 1107975677816373262) (lf 1826977) (lf 1826977)) (node (lf 3440961) (lf 9002956971651933814852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541129293831) (lf 954870333587488792) (lf 22541129293831) (lf 22541129293831)) (node (lf 7315267629) (lf 7896026211044618059816) (lf 7315267629) (lf 7315267629)) (node (lf 114912858300615) (lf 137449758998636) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664576181) (lf 111057922768916) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43432789811215) (lf 8043681215233716191248) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 9372026963314640552008) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716114) (lf 1126008767621578760) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 114852675792886373586534460) (lf 9224470997635414523926) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10256777044238889312262) (lf 9298275989428408090648) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228341815) (lf 1157540562351046668) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 945864782794866700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 9002920925262728740900) (lf 3211543) (lf 3211543))) (node (node (lf 86441664369572614550765582) (lf 6715371534432717832222) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113263121064130) (lf 17248337946) (lf 113263121064130) (lf 113263121064130)) (node (lf 1990851) (lf 108861181493262) (lf 1990851) (lf 1990851)) (node (lf 3342667) (lf 135254024699986) (lf 3342667) (lf 3342667)))) (node (node (node (lf 756688309946753156) (lf 1117009268907638868) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 97318524477583) (lf 9150485875051465343020) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 74768535683080) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204444672183) (lf 909809593067192342) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 927828394321764490) (lf 9372026932528314974224) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135801968320663) (lf 9372026971011221946454) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 891790800940285964) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783967) (lf 134151559610394) (lf 17114783967) (lf 17114783967))) (node (node (lf 31337759301641) (lf 6641584557038233780252) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819226783) (lf 1157532865903755278) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 91268994727950) (lf 16980353243) (lf 16980353243)) (node (lf 3522845) (lf 111063963320394) (lf 3522845) (lf 3522845))) (node (node (lf 1319065) (lf 7379508364282998194206) (lf 1319065) (lf 1319065)) (node (lf 972891882211819656) (lf 141304022384666) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2056427) (lf 1126035156303298574) (lf 2056427) (lf 2056427)) (node (lf 3539287) (lf 1126015363751706706) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9597722763) (lf 7526974222785304559632) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 7822230230848925761582) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 9002686722688942260232) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302812229816) (lf 108862792450070) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 114908697059469) (lf 8855148807692109463576) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622837) (lf 141304022384673) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 747680010911006732) (lf 5973401625) (lf 5973401625)) (node (lf 3252619) (lf 1098989367538040858) (lf 3252619) (lf 3252619))) (node (node (lf 50029725442059) (lf 7822230220953321111580) (lf 50029725442059) (lf 50029725442059)) (node (lf 1548449) (lf 11141390356) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 738668406630465550) (lf 17114587355) (lf 17114587355)) (node (lf 3260715) (lf 16510140524) (lf 3260715) (lf 3260715))) (node (node (lf 125906229436549) (lf 9150422816960100646942) (lf 125906229436549) (lf 125906229436549)) (node (lf 8043708269824413548682) (lf 115459862306898) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772278959) (lf 7247970324) (lf 15772278959) (lf 15772278959)) (lf 3482023)))) (node (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 8855419026968287068190) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724033677) (lf 17248993478) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846315731) (lf 909834881834975252) (lf 16846315731) (lf 16846315731))) (node (node (lf 112711552835717) (lf 7379481334988652527632) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325524299797) (lf 8043735281518988918842) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135158293) (lf 1098969577671262216) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372081034555501002938) (lf 7748542320551616135190) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1243039680132513813) (lf 9298059816646293913624) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094009373) (lf 725162012774154252) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 108862792368140) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 7453367401470543560740) (lf 3244303) (lf 3244303))) (node (node (lf 990895282853224588) (lf 9298077833243826683932) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125907840344261) (lf 945844442500841494) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810593) (lf 945847190743040014) (lf 1810593) (lf 1810593)) (node (lf 3547567) (lf 135253084438596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098951421958) (lf 878304192522305566) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 59926403915789) (lf 9150503887250951602216) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 747674513084350472) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641074869) (lf 115455969345556) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 43432789794823) (lf 7822338300747308433424) (lf 43432789794823) (lf 43432789794823)) (node (lf 101717107859607) (lf 8855419052257054507084) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1107996568134959112) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975676) (lf 108862657298458) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 118208171548823) (lf 6715326497336932417564) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309039) (lf 135250735890444) (lf 4228309039) (lf 4228309039)) (node (lf 1126020867820241098) (lf 7748542315054057996300) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3490073) (lf 1108000968060583972) (lf 3490073) (lf 3490073))) (node (node (lf 855771900802154638) (lf 6862963501421172195358) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 44535120437257) (lf 17248600090) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 7748542316153569624078) (lf 15369543845) (lf 15369543845)) (node (lf 3539279) (lf 135256306401396) (lf 3539279) (lf 3539279)))) (node (node (node (lf 900812294652559497) (lf 7379382255796850196496) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819226791) (lf 9150503889449974857772) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 945830694041583624) (lf 5436448785) (lf 5436448785)) (node (lf 140204310192311) (lf 135249996759062) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1187857) (lf 6641530511643681980440) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 9372026973210245202010) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 1107963583054069772) (lf 135804653068487) (lf 135804653068487)) (node (lf 1056895) (lf 909834881834975258) (lf 1056895) (lf 1056895))) (node (node (lf 84628054252200188107210760) (lf 6641602571436743295004) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516153) (lf 945844441963970574) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 945833992576466958) (lf 14832803997) (lf 14832803997)) (node (lf 3473695) (lf 16510402726) (lf 3473695) (lf 3473695))) (node (node (lf 1315079681447624741) (lf 9297969747952281223198) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1486237360290627659) (lf 909817295487451172) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727060930605) (lf 108861717659668) (lf 68727060930605) (lf 68727060930605)) (node (lf 3318163) (lf 137455463252076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 9297861653864642740240) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 8043618184630142189620) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 882780298318921736) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827377979483) (lf 1098969578610786326) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 114908697043081) (lf 7379454317788934766616) (lf 114908697043081) (lf 114908697043081)) (node (lf 1531963) (lf 88519813005320) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 9224047653772882788364) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 135254023749658) (lf 3326211) (lf 3326211))) (node (node (lf 10404224882845128286218) (lf 6863008536317934354460) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105529) (lf 111061479538708) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 909805195020681230) (lf 14967038111) (lf 14967038111)) (node (lf 3506477) (lf 137455463612538) (lf 3506477) (lf 3506477))) (node (node (lf 1026919682362613892) (lf 7896107270340352737310) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1679437) (lf 16510140577) (lf 1679437) (lf 1679437)) (node (lf 131957100495022) (lf 91270471254036) (lf 131957100495022) (lf 131957100495022)) (lf 3309941)))) (node (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 828759099802173576) (lf 9298239963929923944478) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 936861435992506508) (lf 1098989370558283850) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727597867093) (lf 1126007667169984532) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7527046286980976582794) (lf 7379517363785671557136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416622757) (lf 9298140900131284402234) (lf 12416622757) (lf 12416622757)) (node (lf 119311307530437) (lf 7748515291257270468616) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072701) (lf 945838392368316438) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 9371864807339775852568) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107373) (lf 738678858970333196) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 135251071434764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457297) (lf 9224254832549881741348) (lf 3457297) (lf 3457297))) (node (node (lf 52228882915351) (lf 9150539909450900865052) (lf 52228882915351) (lf 52228882915351)) (node (lf 117111747289221) (lf 135250735972374) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105553) (lf 1125991175838187534) (lf 2105553) (lf 2105553)) (node (lf 3260741) (lf 1126035159927177284) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92918464454789) (lf 954870334929666092) (lf 92918464454789) (lf 92918464454789)) (node (lf 846773498580074636) (lf 8855220876281263800364) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 113813078204559) (lf 6051171642093026263048) (lf 113813078204559) (lf 113813078204559)) (node (lf 134705544077493) (lf 16509665300) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 81605370723245044522893318) (lf 9298077826646756917264) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12819292311) (lf 9372026965513663807564) (lf 12819292311) (lf 12819292311)) (node (lf 1540282755513507862) (lf 9224317867551502254088) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 2089087) (lf 1098968476816801818) (lf 2089087) (lf 2089087))) (node (node (lf 819742003801809042) (lf 7600770212876601507868) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8523341855) (lf 141296773791758) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 9224317869750525509644) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 1126035157779693604) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843072142) (lf 8043555122140730982430) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502125765) (lf 141301337702426) (lf 119310502125765) (lf 119310502125765)) (node (lf 925737) (lf 9002956941965119864846) (lf 925737) (lf 925737)) (node (lf 3277139) (lf 1108000970610720842) (lf 3277139) (lf 3277139)))) (node (node (node (lf 106507) (lf 8043465042451602014224) (lf 106507) (lf 106507)) (node (lf 3288719405) (lf 9298113870836938735660) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 1125974681820758024) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371592886) (lf 891802896239460374) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 26939175854089) (lf 7822122132363240767512) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639529) (lf 9372063014101892137072) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 108861046554636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105599) (lf 1126007667169984538) (lf 2105599) (lf 2105599))) (node (node (lf 972865490711134344) (lf 8855211860285916020764) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 96718788214909369626001440) (lf 135250735906830) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 675618011176157198) (lf 8523604059) (lf 8523604059)) (node (lf 3260709) (lf 1098989370893828170) (lf 3260709) (lf 3260709))) (node (node (lf 99517413531813) (lf 9297978755151535980574) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486237360290619402) (lf 141303754293284) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639378441600868396) (lf 1098960780235292692) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3490145))) (node (node (node (lf 42334217805837) (lf 7526983229984559317008) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856885) (lf 9298113875234985246772) (lf 12550856885) (lf 12550856885)) (node (lf 133605092909203) (lf 74774038659080) (lf 133605092909203) (lf 133605092909203)) (node (lf 1702428837122097210) (lf 7453367393773962166294) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7674638256168252850312) (lf 7822194189957278826520) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8254873627) (lf 738678858701897736) (lf 8254873627) (lf 8254873627)) (node (lf 16711885015) (lf 108861046603788) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 137447141638170) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 7600896313666168111132) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 137449758998548) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 135249459888142) (lf 778329) (lf 778329)) (node (lf 3424565) (lf 1098987173883838532) (lf 3424565) (lf 3424565))) (node (node (lf 11678318759) (lf 7600977379558972555294) (lf 11678318759) (lf 11678318759)) (node (lf 42336231399437) (lf 909834887673495620) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194641) (lf 90167201529876) (lf 7584194641) (lf 7584194641)) (lf 3424633))))) (node (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 9298077834343338311710) (lf 2751766537) (lf 2751766537)) (node (lf 59928551661581) (lf 141303754555460) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 111061815083028) (lf 16577896691) (lf 16577896691))) (node (node (lf 95117487743115) (lf 6862963493724590800912) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308953235) (lf 9372062982216054931510) (lf 16308953235) (lf 16308953235)) (node (lf 1744981) (lf 9002749773083725561864) (lf 1744981) (lf 1744981)) (node (lf 139105067163867) (lf 9224254824853300346902) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 29139004497941) (lf 7379517368183718068248) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548349) (lf 945844441561317384) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 747687707492515852) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 909818395200405540) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069837) (lf 9150422815860589019164) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 91269531705366) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 7748371179367729233934) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 1107996572161491012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (node (lf 163831125213194) (lf 9150359772062875484200) (lf 163831125213194) (lf 163831125213194)) (node (lf 44535523139599) (lf 141303754670162) (lf 44535523139599) (lf 44535523139599)) (node (lf 1675405039931916340) (lf 16510402580) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 17043571204103) (lf 9371783738148436525072) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702591025317) (lf 9298140907827865796680) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 108860778840072) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792889672658419772) (lf 135249997430806) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 47830836371463) (lf 9298140881439586730008) (lf 47830836371463) (lf 47830836371463)) (node (lf 16980091061) (lf 108862456823820) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 1107993269868462092) (lf 138003676356819) (lf 138003676356819)) (node (lf 3277077) (lf 135253219115044) (lf 3277077) (lf 3277077))) (node (node (lf 86440483642843358226989070) (lf 9371927859933582409756) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8412670172895966150788) (lf 90168610816026) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 1107993270002679822) (lf 1876163) (lf 1876163)) (node (lf 3244363) (lf 1126010970805583946) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110511187435657) (lf 981891933633462330) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 9297969755648862617644) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 7748272096877392019464) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298262528114529304756) (lf 91269531648022) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 113811198697611) (lf 9298113855443775946768) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015642742935) (lf 9150566961834990714964) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 639588114645499916) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114816759) (lf 111061815083034) (lf 17114816759) (lf 17114816759))) (node (node (lf 1253401) (lf 9150296715071022415900) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 91270270795790) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 675618010907705358) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 1098986072358944836) (lf 3440925) (lf 3440925))) (node (node (lf 270353) (lf 8855220868584682405918) (lf 270353) (lf 270353)) (node (lf 119310502109321) (lf 16510099482) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121098281) (lf 1125977980356362254) (lf 8121098281) (lf 8121098281)) (node (lf 3539285) (lf 1126035160329830474) (lf 3539285) (lf 3539285)))) (node (node (node (lf 221195) (lf 6641530507245635469328) (lf 221195) (lf 221195)) (node (lf 3288670225) (lf 9298276000423524368428) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 7453160220494521352200) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554777) (lf 1107975678353244182) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 82209907429036952849072136) (lf 7379409281792660979736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 10805583898) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 135249325621260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 16510402586) (lf 3187075) (lf 3187075))) (node (node (lf 32437673631771) (lf 7600842270470639566876) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105535) (lf 17247191060) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 7748308128972945932302) (lf 8523603999) (lf 8523603999)) (node (lf 3162411) (lf 135254024437842) (lf 3162411) (lf 3162411))) (node (node (lf 125905424130181) (lf 7896044219945569435678) (lf 125905424130181) (lf 125905424130181)) (node (lf 129207314800843) (lf 17248600230) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174932143) (lf 13287768084) (lf 16174932143) (lf 16174932143)) (lf 3309933)))) (node (node (node (node (lf 1597579) (lf 3342715) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 8043735266125826129950) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849541) (lf 115462009790546) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846348531) (lf 16510140436) (lf 16846348531) (lf 16846348531))) (node (node (lf 95118293082253) (lf 7895981161854204739600) (lf 95118293082253) (lf 95118293082253)) (node (lf 133053390684306) (lf 9150503897146556252218) (lf 133053390684306) (lf 133053390684306)) (node (lf 64327672045651) (lf 909818393321357320) (lf 64327672045651) (lf 64327672045651)) (node (lf 138004481663163) (lf 1098987170796830742) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1243022086335823893) (lf 7896107267041817853976) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8389107771) (lf 725157614727577612) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978075) (lf 9002749775282748817420) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293453) (lf 135251071631396) (lf 3293453) (lf 3293453))) (node (node (lf 120957017759884) (lf 7822338307344378200092) (lf 120957017759884) (lf 120957017759884)) (node (lf 178126521434181) (lf 882794047717539862) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810649) (lf 882796795959738382) (lf 1810649) (lf 1810649)) (node (lf 3473729) (lf 1108000970208067652) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40133852209159) (lf 878288799225069596) (lf 40133852209159) (lf 40133852209159)) (node (lf 3020201997) (lf 7379535391378320605224) (lf 3020201997) (lf 3020201997)) (node (lf 14027448523) (lf 141304022384748) (lf 14027448523) (lf 14027448523)) (node (lf 139104933028053) (lf 1098989367538040852) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 43433863553039) (lf 9150485859658302554128) (lf 43433863553039) (lf 43433863553039)) (node (lf 1396149973103861782) (lf 9298276015816687157320) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 1098997070630109380) (lf 7748542312855034740744) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139105067245789) (lf 1126035156840169494) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10256777044239291965446) (lf 6198817663272125448220) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341807) (lf 88520082161676) (lf 4228341807) (lf 4228341807)) (node (lf 999920078253867210) (lf 108861047275532) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 1107996570014007332) (lf 3277079) (lf 3277079))) (node (node (lf 105014031999119) (lf 7379454321087469649950) (lf 105014031999119) (lf 105014031999119)) (node (lf 117661167575234) (lf 107762944606234) (lf 117661167575234) (lf 117661167575234)) (node (lf 133056612303042) (lf 1098987170259959822) (lf 133056612303042) (lf 133056612303042)) (node (lf 3391821) (lf 1126015368852095058) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900803498022609028) (lf 1144046259834699888) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879702695) (lf 7822338316140471222316) (lf 11879702695) (lf 11879702695)) (node (lf 5436465229) (lf 91268592074760) (lf 5436465229) (lf 5436465229)) (node (lf 136905775308983) (lf 945838390623027222) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 927837190414786698) (lf 9372080975723843518480) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9076653869361651826838) (lf 9298276023513268551766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 7453124193896525578252) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783935) (lf 16510140442) (lf 17114783935) (lf 17114783935))) (node (node (lf 48929945329673) (lf 6862945485923151052828) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325167) (lf 108862456840206) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 882783596853755918) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 115462009831506) (lf 3359007) (lf 3359007))) (node (node (lf 1319057) (lf 7822230222052832739358) (lf 1319057) (lf 1319057)) (node (lf 972891882211803272) (lf 91270472278052) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1925323) (lf 82465117093908) (lf 1925323) (lf 1925323)) (node (lf 3359067) (lf 1108019662845542482) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624254603) (lf 7600761199080276983824) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 8043618181331607306286) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 1107967980832210952) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 909818394260881430) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 97316511015049) (lf 9297870665461944008728) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524441) (lf 725156514947497992) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 891795198986862604) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 135253486813210) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 8043591149838238384156) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105533) (lf 17248337940) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 91268994777102) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 137450094542956) (lf 3309867) (lf 3309867))) (node (node (lf 810742502202318980) (lf 9297996769550045495326) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8634004080183119200394) (lf 11141390444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114456239) (lf 134148203429908) (lf 17114456239) (lf 17114456239)) (lf 3506545)))) (node (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 9150566932148176764958) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793800333) (lf 141304023007354) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056435) (lf 945863679390810132) (lf 2056435) (lf 2056435))) (node (node (lf 6346382602072256233604) (lf 7527055287578597376016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987297813) (lf 8043744288718243676218) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 135251071401992) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372081034554964132026) (lf 909809595349286934) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1237015) (lf 9371846792941266337816) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 1157507577001721868) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694811) (lf 909818393589792780) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293455) (lf 7748515306650433257508) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 9371864809538799108124) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 88520753250326) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777873) (lf 91268995448846) (lf 1777873) (lf 1777873)) (node (lf 3178821) (lf 1126007667170312260) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205143287027277830) (lf 981891931754414110) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90673421238059478307602444) (lf 9371864816135868874792) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448463) (lf 891789701160206344) (lf 14027448463) (lf 14027448463)) (node (lf 139104664461525) (lf 1098993765584617492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 43433863667727) (lf 8043699229632225706000) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 9298140910026889052236) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587159) (lf 945830695786921992) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445872513900345000124) (lf 909817289648668698) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782161559) (lf 6862900449926877265948) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309023) (lf 1125988426924900364) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967331868874) (lf 945832894810177548) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522841) (lf 9224317882944665042980) (lf 3522841) (lf 3522841))) (node (node (lf 999887088878010510) (lf 7527046288075924013086) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 48933166948361) (lf 111061479538714) (lf 48933166948361) (lf 48933166948361)) (node (lf 134155788124324) (lf 909805197302775822) (lf 134155788124324) (lf 134155788124324)) (node (lf 3162451) (lf 137455463874682) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1138699) (lf 7526956208386795044880) (lf 1138699) (lf 1138699)) (node (lf 11745419407) (lf 9298077842039919706156) (lf 11745419407) (lf 11745419407)) (node (lf 5436416017) (lf 74774038609928) (lf 5436416017) (lf 5436416017)) (node (lf 1144050661371822294) (lf 1125982378402201622) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 9346855575561) (lf 6862891440528599253016) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 9298276025712291807322) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 9224011624975863758860) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056893) (lf 945863679390810138) (lf 1056893) (lf 1056893))) (node (node (lf 84628054252200188107194376) (lf 7527046286976412385308) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516145) (lf 88520216379406) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 78072573493262) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 137452242387066) (lf 3490079) (lf 3490079))) (node (node (lf 160531650773029) (lf 6863008537417445982238) (lf 160531650773029) (lf 160531650773029)) (node (lf 12175256455500821782538) (lf 945846092506480676) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129722466349) (lf 909809593067159572) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375457) (lf 1126035163148402804) (lf 3375457) (lf 3375457)))) (node (node (node (lf 24740957921293) (lf 6346391609265000529936) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686381) (lf 7822338320538517733428) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 108860778168328) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827377979451) (lf 135251071516694) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6493974569610265067656) (lf 7895963151853741735960) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67624059232283) (lf 141296371138568) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 738667307118837772) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 1126015363751493658) (lf 3350935) (lf 3350935))) (node (node (lf 10404368998033204142090) (lf 7379517370382741323804) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1450145) (lf 115459526115348) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 945833992576516110) (lf 17114587343) (lf 17114587343)) (node (lf 3506479) (lf 909835989533933636) (lf 3506479) (lf 3506479))) (node (node (lf 1026919682631049348) (lf 8043681222930297585694) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388921925) (lf 137450094862458) (lf 44535388921925) (lf 44535388921925)) (node (lf 139654084542638) (lf 108862657298452) (lf 139654084542638) (lf 139654084542638)) (lf 3342709)))) (node (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 828759099802157192) (lf 9372026940224896368670) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 990906280989769868) (lf 141303754604618) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727597867061) (lf 111063962566676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7527046286980775231620) (lf 7379535378184181071888) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16443187381) (lf 9371927876426256826426) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771155) (lf 882780301003620360) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727732084845) (lf 9002956946363166375958) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30238247673863) (lf 7896161310237346398232) (lf 30238247673863) (lf 30238247673863)) (node (lf 12685107357) (lf 1157515273583230988) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 1125991175703969804) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490065) (lf 909835987386449956) (lf 3490065) (lf 3490065))) (node (node (lf 34636696870927) (lf 9298113862040845713436) (lf 34636696870927) (lf 34636696870927)) (node (lf 8412670172896167502018) (lf 141303754178582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1712289) (lf 891820487888896014) (lf 1712289) (lf 1712289)) (node (lf 3293509) (lf 945866985710436426) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92919001325701) (lf 954870335063883822) (lf 92919001325701) (lf 92919001325701)) (node (lf 103365905588388) (lf 9297942734051098345516) (lf 103365905588388) (lf 103365905588388)) (node (lf 14966972619) (lf 747675612595994632) (lf 14966972619) (lf 14966972619)) (node (lf 9298276040563618513108) (lf 135256305729556) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 96216999387275) (lf 9371864802941729341456) (lf 96216999387275) (lf 96216999387275)) (node (lf 16577454263) (lf 9298276018015710412876) (lf 16577454263) (lf 16577454263)) (node (lf 119311441748167) (lf 1098953083654602760) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720445434923532382) (lf 135250936365082) (lf 1720445434923532382) (lf 1720445434923532382))) (node (node (lf 963857191877664914) (lf 7822131141761518780444) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819325111) (lf 725162012908371982) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 1098955282677858316) (lf 8389369941) (lf 8389369941)) (node (lf 3293467) (lf 108864805847108) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 9150359766565317345310) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 10805411866) (lf 110514274869385) (lf 110514274869385)) (node (lf 991305) (lf 1108000966584188942) (lf 991305) (lf 991305)) (node (lf 3293523) (lf 9224317903835385970762) (lf 3293523) (lf 3293523)))) (node (node (node (lf 5033271307) (lf 9297843639466133225488) (lf 5033271307) (lf 5033271307)) (node (lf 3288719401) (lf 8855419034664868462636) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 6051207670890045292552) (lf 16174948559) (lf 16174948559)) (node (lf 1144050111280234678) (lf 7453223278585886048278) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 44531361882121) (lf 8043483061248158040088) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639513) (lf 9372081028500401651824) (lf 8120639513) (lf 8120639513)) (node (lf 8191327264458147414166) (lf 909804095509004300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105597) (lf 111063962566682) (lf 2105597) (lf 2105597))) (node (node (lf 972878685320454294) (lf 9297933718055750565916) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564861) (lf 1125988427059118094) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 6051207674188580175886) (lf 6376087583) (lf 6376087583)) (node (lf 3309861) (lf 135253487566922) (lf 3309861) (lf 3309861))) (node (node (lf 95119098552453) (lf 7379535385880762466334) (lf 95119098552453) (lf 95119098552453)) (node (lf 120410416455883) (lf 1125990077601628196) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639371844329504812) (lf 135249996726292) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3514795))) (node (node (node (lf 9887652997286160605194) (lf 8043492064049366286352) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12282405011) (lf 9371900851529957670964) (lf 12282405011) (lf 12282405011)) (node (lf 8929206034056162730178) (lf 135249057234952) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1702429936633724986) (lf 7748515298953851863062) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7674638256168252833928) (lf 7379508360984463310872) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751533025091610) (lf 91270270746632) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384921) (lf 909804095509053452) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 135256305729562) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 7822257242551085383708) (lf 15944730714125) (lf 15944730714125)) (node (lf 1614019) (lf 141304022384660) (lf 1614019) (lf 1614019)) (node (lf 778321) (lf 747687707626733582) (lf 778321) (lf 778321)) (node (lf 3359031) (lf 135253219377220) (lf 3359031) (lf 3359031))) (node (node (lf 12215189671) (lf 7822338308443889827870) (lf 12215189671) (lf 12215189671)) (node (lf 59929625469003) (lf 945863684692525124) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194609) (lf 135250936365076) (lf 7584194609) (lf 7584194609)) (lf 3449251))))) (node (node (node (node (node (lf 1204357) (lf 3244411) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218129416) (lf 9371864810638310735902) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 100344827939109294114897932) (lf 1126007669787672644) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846332147) (lf 115459861659668) (lf 16846332147) (lf 16846332147))) (node (node (lf 112709673787531) (lf 7527046280379342618640) (lf 112709673787531) (lf 112709673787531)) (node (lf 102266796671122) (lf 8043681238323460374586) (lf 102266796671122) (lf 102266796671122)) (node (lf 48933972369477) (lf 1107975677413720072) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105067032763) (lf 909835986446925846) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 46731190542357) (lf 7379535382582227583000) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 88519813726216) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 7231862344203410636812) (lf 14564270233) (lf 14564270233)) (node (lf 3326217) (lf 945847192219435044) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736280084) (lf 9297996768450533867548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734412161093) (lf 91270270861334) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 738668411462385678) (lf 1827025) (lf 1827025)) (node (lf 3375425) (lf 9224281871739832057924) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 163831125229578) (lf 7379508369780556333096) (lf 163831125229578) (lf 163831125229578)) (node (lf 52232104534031) (lf 1157562557281550418) (lf 52232104534031) (lf 52232104534031)) (node (lf 1675407238955171892) (lf 137452242026516) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 43431850270727) (lf 7822320286348798918672) (lf 43431850270727) (lf 43431850270727)) (node (lf 134702859460773) (lf 9371927884122838220872) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 1098987169857306632) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658288700) (lf 1125982378402873366) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 47832447049751) (lf 9150666008041444212760) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 909815644810723340) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356811) (lf 9224254819355742208012) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293461) (lf 7748542328248197529636) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614550798358) (lf 9372026939125384740892) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 118211393167559) (lf 141298250317850) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 9224254820455253835790) (lf 1990891) (lf 1990891)) (node (lf 3260747) (lf 115462009356370) (lf 3260747) (lf 3260747)))) (node (node (node (lf 110512261177481) (lf 981897981551394894) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 7527109346167288709164) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 9002650693891923230728) (lf 13893165199) (lf 13893165199)) (node (lf 9298276040562678857908) (lf 882787994900316182) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 113811198828687) (lf 9298140877041540218896) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322663) (lf 9372026969911710318676) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 6051171644292049518604) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816735) (lf 115459861659674) (lf 17114816735) (lf 17114816735))) (node (node (lf 13745439023113) (lf 9297870667660967264284) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 141298385403918) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 78067070566414) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 135253084913732) (lf 3473693) (lf 3473693))) (node (node (lf 1319071) (lf 9297942726354516951070) (lf 1319071) (lf 1319071)) (node (lf 972891882211819716) (lf 17248993306) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7583899689) (lf 1108019658282139662) (lf 7583899689) (lf 7583899689)) (node (lf 3359063) (lf 1098993765584830546) (lf 3359063) (lf 3359063)))) (node (node (node (lf 5033385995) (lf 6862891436130552741904) (lf 5033385995) (lf 5033385995)) (node (lf 7583703057) (lf 9372080991117006307372) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 7748308125674411048968) (lf 16174948553) (lf 16174948553)) (node (lf 136905775554745) (lf 9224110709665224228886) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82209907429036952849055752) (lf 7822131139562495524888) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 17247862817) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 675616911664529420) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 137452242026522) (lf 3195139) (lf 3195139))) (node (node (lf 50029859676187) (lf 7822203199355556839452) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548473) (lf 90170758299668) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 675618016679084046) (lf 14967070935) (lf 14967070935)) (node (lf 3195179) (lf 1126015366704611410) (lf 3195179) (lf 3195179))) (node (node (lf 99517413499013) (lf 8043618172535514284062) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416439435) (lf 111061815795786) (lf 120410416439435) (lf 120410416439435)) (node (lf 17114685647) (lf 111055640674324) (lf 17114685647) (lf 17114685647)) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 9298113863140357341214) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 13288874092) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 137450094542868) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479126669) (lf 8043555114444149587984) (lf 112710479126669) (lf 112710479126669)) (node (lf 133053390700690) (lf 9298077849736501100602) (lf 133053390700690) (lf 133053390700690)) (node (lf 64327135158341) (lf 945847190340386824) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372081034555501134042) (lf 135253219000342) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1243039678521868309) (lf 8043681219631762702360) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094074909) (lf 88520081440780) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195803) (lf 1107975677682155532) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326221) (lf 1125991177314582564) (lf 3326221) (lf 3326221))) (node (node (lf 120958896832669) (lf 8043699236229295472668) (lf 120958896832669) (lf 120958896832669)) (node (lf 178126521466949) (lf 108862456905750) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810641) (lf 108862792384526) (lf 1810641) (lf 1810641)) (node (lf 3506497) (lf 9224317900536851087428) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541666230281) (lf 878304192388087836) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315234853) (lf 8043618178033072422952) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300559) (lf 1157562559563251828) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028021) (lf 135253486813204) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 25840603750411) (lf 9371846788543219826704) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416639143) (lf 8855392030659290234956) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269653364932) (lf 909801898767892488) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664395965) (lf 91270471254042) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 118207768879251) (lf 6346391615862070296604) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341791) (lf 141296640294924) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051474) (lf 135253218918412) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3408153) (lf 9224281854147646013476) (lf 3408153) (lf 3408153))) (node (node (lf 122606218043535) (lf 7895963155152276619294) (lf 122606218043535) (lf 122606218043535)) (node (lf 117661570228418) (lf 141300398063642) (lf 117661570228418) (lf 117661570228418)) (node (lf 16443547845) (lf 135253218934798) (lf 16443547845) (lf 16443547845)) (node (lf 3490125) (lf 134153707094124) (lf 3490125) (lf 3490125)))) (node (node (node (lf 900812294115631236) (lf 5756068777307456864272) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879702671) (lf 8043699245025388494892) (lf 11879702671) (lf 11879702671)) (node (lf 5436465225) (lf 108860778119176) (lf 5436465225) (lf 5436465225)) (node (lf 140204310421719) (lf 82470620053526) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 927837191354318991) (lf 5829873772398985314328) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1515577) (lf 9150666044325327929434) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 7748272099076415275020) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099733975230) (lf 137450094542874) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 48932092846101) (lf 7379454319987958022172) (lf 48932092846101) (lf 48932092846101)) (node (lf 17114325151) (lf 909815644944941070) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 108861180772366) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 13288915052) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 8043591150937750011934) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 882795697723179044) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 738672804676943892) (lf 16846250187) (lf 16846250187)) (node (lf 3391835) (lf 1126035160866701394) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624270987) (lf 7822122127965194256400) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 9298239972726016966702) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846528083) (lf 738665108095582216) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153058410180837560) (lf 945847191279910934) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 114908697059465) (lf 6641584554839210524696) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622825) (lf 1157502079175065608) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 7748308127873434304524) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 115455969345562) (lf 3293443) (lf 3293443))) (node (node (lf 32437673615371) (lf 9150395794262824747036) (lf 32437673615371) (lf 32437673615371)) (node (lf 1515697) (lf 107762944606228) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 882783596853805070) (lf 14967038159) (lf 14967038159)) (node (lf 3326251) (lf 135256306139252) (lf 3326251) (lf 3326251))) (node (node (lf 1026919682631073957) (lf 9371783745845017919518) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8634058123378647646346) (lf 17248338028) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139654084772046) (lf 16508993556) (lf 139654084772046) (lf 139654084772046)) (lf 3539313)))) (node (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 6789194545579406164104) (lf 9298140884738121613342) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 990906280989769924) (lf 1157540566511796298) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1990867) (lf 107759387836436) (lf 1990867) (lf 1990867))) (node (node (lf 7526974222789667537028) (lf 7379508356586416799760) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11363716799950966136868) (lf 8855419042361449857082) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 102762974726248130400632852) (lf 1125991175435534344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298289549712696230074) (lf 9002920917566147346454) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 17044108140551) (lf 7822338305145354944536) (lf 17044108140551) (lf 17044108140551)) (node (lf 8389107741) (lf 88520081489932) (lf 8389107741) (lf 8389107741)) (node (lf 67626072629275) (lf 945847190608822284) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408145) (lf 882795694166409252) (lf 3408145) (lf 3408145))) (node (node (lf 17044242358287) (lf 7896161312436369653788) (lf 17044242358287) (lf 17044242358287)) (node (lf 125907571875973) (lf 1098966829831716886) (lf 125907571875973) (lf 125907571875973)) (node (lf 2105561) (lf 1098969578073915406) (lf 2105561) (lf 2105561)) (node (lf 3195205) (lf 1108019661906018372) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205152083120300038) (lf 1080971123556745246) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318390243469) (lf 9372026945722454507560) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 7748263089678137262088) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664461493) (lf 135254023749652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 81605370651179753903570950) (lf 8855355968876922372112) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 135802102669463) (lf 9371927886321861476428) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641470487) (lf 9002956938666584981512) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153060609606779068) (lf 945846087204503578) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 100615985488019) (lf 7379409283991684235292) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341879) (lf 1157562552583929868) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 9002956940865608237068) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 1098968476817391652) (lf 3195163) (lf 3195163))) (node (node (lf 999903581619609750) (lf 7600833264370896437278) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4899512329) (lf 141300800765978) (lf 4899512329) (lf 4899512329)) (node (lf 991345) (lf 1107996568537612302) (lf 991345) (lf 991345)) (node (lf 3195219) (lf 945866979670638666) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1006739467) (lf 7600743184681767469072) (lf 1006739467) (lf 1006739467)) (node (lf 12819226767) (lf 9371864818334892130348) (lf 12819226767) (lf 12819226767)) (node (lf 7583965201) (lf 1098953083653881864) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371822262) (lf 747687708163604502) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 26939175854093) (lf 7379400274593406222360) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639541) (lf 9372063002007264231514) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068439) (lf 738667307118788620) (lf 135804653068439) (lf 135804653068439)) (node (lf 1056889) (lf 107759387836442) (lf 1056889) (lf 1056889))) (node (node (lf 119307280507017) (lf 7600833263271384809500) (lf 119307280507017) (lf 119307280507017)) (node (lf 1056831) (lf 1098966829294845966) (lf 1056831) (lf 1056831)) (node (lf 14832738461) (lf 1098956382188765198) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 945866983562952778) (lf 3178789) (lf 3178789))) (node (node (lf 160532187643941) (lf 7379517371482252951582) (lf 160532187643941) (lf 160532187643941)) (node (lf 1486230763086635018) (lf 90170758889508) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68726792233005) (lf 945838390622994452) (lf 68726792233005) (lf 68726792233005)) (lf 3408225))) (node (node (node (lf 42333143965709) (lf 6862900443329807499280) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879653521) (lf 9371864822732938641460) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 909801896485797896) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727731871803) (lf 1125991176375058454) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7674566190327676371080) (lf 6641602569237720039448) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8254906427) (lf 725162012505718792) (lf 8254906427) (lf 8254906427)) (node (lf 14564384981) (lf 91268860559372) (lf 14564384981) (lf 14564384981)) (node (lf 3416479) (lf 134148204101658) (lf 3416479) (lf 3416479))) (node (node (lf 10404369013426366930954) (lf 7822239228152575868956) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 2105521) (lf 8657928212) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 78072573542414) (lf 14966972575) (lf 14966972575)) (node (lf 3522863) (lf 945864786552963140) (lf 3522863) (lf 3522863))) (node (node (lf 100617059377319) (lf 9150485867354883948574) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162635) (lf 141304022745210) (lf 59928820162635) (lf 59928820162635)) (node (lf 139653681889454) (lf 909817289648668692) (lf 139653681889454) (lf 139653681889454)) (lf 3252619)))) (node (node (node (node (lf 882795696314450053) (lf 3383707) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 3959808045) (lf 9298275992726942973982) (lf 3959808045) (lf 3959808045)) (node (lf 990904631520952460) (lf 1157562556744679498) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528305913909) (lf 115462009143316) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7527046286980976582788) (lf 7527109330774125920272) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685058213) (lf 9372026955618059157562) (lf 12685058213) (lf 12685058213)) (node (lf 121510330785989) (lf 1107993269600026632) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727732084829) (lf 1108000967121059862) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 47830433718279) (lf 8043735262827291246616) (lf 47830433718279) (lf 47830433718279)) (node (lf 16980091067) (lf 91270270779404) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 891820487754678284) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522833) (lf 945864784405479460) (lf 3522833) (lf 3522833))) (node (node (lf 52228882915343) (lf 8855419025868775440412) (lf 52228882915343) (lf 52228882915343)) (node (lf 7822338331541218279556) (lf 1125988427595989014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445732885817342951584) (lf 7453367389375915655182) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342661) (lf 111063962845258) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110511187370117) (lf 981891932828155950) (lf 110511187370117) (lf 110511187370117)) (node (lf 96768634421388) (lf 9371729710346070769708) (lf 96768634421388) (lf 96768634421388)) (node (lf 122609439694991) (lf 7231763262812585050120) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298276040563618513076) (lf 1126034055449444372) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 113809185431691) (lf 7822347307946563190800) (lf 113809185431691) (lf 113809185431691)) (node (lf 12282290327) (lf 9372062994310682837068) (lf 12282290327) (lf 12282290327)) (node (lf 135804250415315) (lf 135249057906696) (lf 135804250415315) (lf 135804250415315)) (node (lf 1720445434923532350) (lf 1125990074983677978) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 963870386017198226) (lf 7895918118056491204636) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819325103) (lf 88520215707662) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 135249326342156) (lf 6241820701) (lf 6241820701)) (node (lf 3326235) (lf 909834888009039940) (lf 3326235) (lf 3326235))) (node (node (lf 270367) (lf 9297933719155262193694) (lf 270367) (lf 270367)) (node (lf 114912455614601) (lf 17247862810) (lf 114912455614601) (lf 114912455614601)) (node (lf 991273) (lf 9224317870850037137422) (lf 991273) (lf 991273)) (node (lf 3342675) (lf 1098989367538319434) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1812062219) (lf 5829873768000938803216) (lf 1812062219) (lf 1812062219)) (node (lf 3288719377) (lf 9298140892434703007788) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 747680010642571272) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 7748371183765775745046) (lf 2039929) (lf 2039929))) (node (node (lf 44533509398537) (lf 6198817661073102192664) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639157) (lf 9372081032898448162936) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 945832893064839180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105593) (lf 115462009143322) (lf 2105593) (lf 2105593))) (node (node (lf 7969822190145161576584) (lf 6862972507520915324956) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564857) (lf 1157562552718147598) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 747680011045224462) (lf 8523604055) (lf 8523604055)) (node (lf 3326245) (lf 1126010968658100298) (lf 3326245) (lf 3326245))) (node (node (lf 125905692598437) (lf 7527109338470707314718) (lf 125905692598437) (lf 125905692598437)) (node (lf 113813212455051) (lf 1157562554194542628) (lf 113813212455051) (lf 113813212455051)) (node (lf 1639378441399271468) (lf 90162369609748) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3539297))) (node (node (node (lf 9887797112474236461066) (lf 9297870661063897497616) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12550840467) (lf 9372026952319524274228) (lf 12550840467) (lf 12550840467)) (node (lf 8929188018558074372242) (lf 747687707224080392) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204713140459) (lf 882787997585014806) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1237139) (lf 7822230218754297856024) (lf 1237139) (lf 1237139)) (node (lf 16845873339) (lf 882794046778015752) (lf 16845873339) (lf 16845873339)) (node (lf 14564368585) (lf 945832893064888332) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 137455463251994) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 7896044218846057807900) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630403) (lf 88520752578582) (lf 1630403) (lf 1630403)) (node (lf 1056857) (lf 7231862345302922264590) (lf 1056857) (lf 1056857)) (node (lf 3506487) (lf 1126008771648110660) (lf 3506487) (lf 3506487))) (node (node (lf 12215238823) (lf 8043699237328807100446) (lf 12215238823) (lf 12215238823)) (node (lf 59928551710733) (lf 107762944933956) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132188794928) (lf 1125990074983677972) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p32272 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c56d8a370b922aaa323c5d10bae298a18ac1191739098e30e9000846b0e3c0d1d0b303ad064e37f871e8083064c86781930db61b7c55f86dd15821b8455d859106f20ddc1b9836d14ae170c2e28aa3146a08740138047008222f4323899503221b8436d8abb117a115c36e8ac114ae174c573831504c6064c368807301324354073806d0e2e2a4437b88110d49064e36d86df157e1b8455d8ab70db61b7c55f86e11576064c2e18aa28327064c03981cf0db61b7456086e115761d140138047117a0714133845701ce1c5c37b8771034629dc0ed8a570ba60c5411a41a38db61d14024891b008e22f436f8abf0dba2b0430e81a28e8b064c00c86db0dbe2afc36e8ac10b220de41b687450c3a29dc0ed818f140d436e0818010940f166c1bc8377013e027403580fa8e8b064c00c8073039e1b7c36d8abf0dba2b042cd859706f20ddc1b98a07117a03ec03590d7132a02742a2831703b629dc16b8745020a436a3a2c1c10e89435e1bc859106da063a503c193003216441bc836d01a6281c0ed818f013d281e36d859706f20dcc53b90db03471b6c2c8837906da068c08290d683471b7c36d8abf09ea0b5c36e8ac106221b8455d845704ce07140c98073039e1b442c4837906ca0a643bc86f70e2e1cbc3c480e302a20d6c0508115034606ec503419386ee0db412086db0dbe2afc3708abb0b862a8c2e28a3521ba22f436e8ac10b220de41b68a570ba62cbc03a8193132943762cd837906ee011c07e50db82c2246a86cc38b2166075286bc18f1329435636f86db157e1b74560837306da186430e82a914ed434e3a188130e5d2ade2e28a34952319c436d86dd158216442c4836d06ca0c0c2988a910cee2ada868c0190551433e1bb836d0479191e0bd82290ba601d404f8b2e8c83191c2d18640a193045486450cd8c22195a865c013002143262c4837906ca06da863c01d002e0872862c37706e6086410d90c3802a0042860c59706f20dcc00880ff02b942fe0368010a17b19c41814c178a2e305a85dc7f92173204c40850b7871e42d63cf875f03b142ce3ae879d8fa61e72542c6090b591cd637f873495071b6c36f8a850dc216dc54150b18cee2f2a5eccb2f045a2f62857c5cb0d2942b62d18feaa157018c1eb4a6f8b62182c53750a988ea1eee00187bb0fd21bb2853cfd90f7142962cd85970036004c1e650a3828e200e00180390dc61c0e4018702a143133c3de509f852a076284ec51108e5426e36d85750b3d42661a081b8a12f1f6c0c550758b121b6c83a509586ca16240dc508983921534844509384d607dc10d50918392063a847c1c9063a0cf41bd508d8c2a0a2a845c269048142262b4859ea0ef0df422d8569210a41dc2cf83dd09fe0e92832c6e120c9421e2c4858b06f5180e3708602a10b151c2a483a4a10718348194b6996d22d9c1bd508187ba112a83fc6df0a0a19ba83ec78906b541ee14686170c1612aa83bc45b20ee167a83cc37d074506d60e381b4a0ef0eec2255075889617342f850738c1a1952838c6ff0fbd1fee37c87fa8fb716043a188130fad1ebe40987c08ee71bf43ed85808a8315042eb8235080e1dcc3ee87ae903b207c40e47378e6e1cae402872a9e5f3cd42898f2ea0df1414336506d88e605e4835c7b90e731fdc39c50698b1a0f32833c3010c2a0ae4144506588ce180a831c3010572418630a828ea0bf2c7458d837aa0bb09c419081db0475416e18d828c97bb2f745ef837aa0b3072c0af859706f51d160c582990e8a1dee3fe877aa0af022400850558b66105a0acc1cb02b106ce0e381b2a0a70e441e64b6d96d62db41bd48df838e072c46f505182f24124112504f86fe0042826c2ab2097091c0ff50498e761fa43b5504787ae3fd67fa8224a08b18542d650438a9e12c20afc1cb02bd410619f8302a07f071c1a081b2a07b0f6481dc7690f7140e63fb8712a06f16cc1be90358c2a40ca3c0c81f0f0137e60818df8a067172c2d650318d8a19721d4c37f075140be36285cb0bdd1b0e36986c2a05b1b542a2835b03161e24815c8130e851b9637287a0a0531ee4403c7f7100d409e2d885aca04b18442d643af801a0eba3e3c81f0f8d1ec640f87b08f7b0dfc1d746f188e61ef431386f10fe5176e2ed87650fc3200c3f0502385460a22372c6e50fc2177a396c7e90e5940861bb836d003a006c122501f9ffa0f6a374c6e900054076034901b87b63fd4113500580d6401237ac6f50edd40663b686ef80061bc4377501787b63fd47ed5015832e05e405d87370e23201438847a5899e050a3b4c7f70f491bae3b481d50dd61d623afc6f50ebd404e1c0801b081e0e92808c7570ec9403e3ca87b4a01b01647ef4fe380063f8c0ec472190061c82805c05902fa05da804c7d30f79401e3f487baa00b006c008500382fa044a800c10916f11d5e40187568e13200c3844fff87b23ff600187a51ff71fdc3744ff980d20f62537c6df0dba0a8c31f4a3b8dc21b745378a3a9fef3fc41c54ff58eda1ea63e987a89fe70fe41ec4ff18f421e5640187949fdf1b7c36d84cd0ca93fb603580e901993fae081828e94df1b8436e85d50bae29ba51dca3d0ba228ea7f4c0ff00213f9e0eb8fe580063f8e3ab88030dc53f86033823307fe3f7e0be80829fbb01ac0084fdb80ca089a7ecc7f70ed13f5e2ea85d715a1) (ReplayFast.packedGroup 6 0xfe1bb8373043900f62cb837906e6057404286db0dbe1b8456d859b06f20ddc01e88cb007e03f201ec6db0dbe1b8456d81331596036c53f818f007a0b6c1318a36807b1b6c37080db14fe04cc01e8aca818709ec54f403d8f12070436e86db0dc22b7418b86d10dbe2b6c0c7835b0fae165c1bc837302c2098c01e837906e6165c0b080d30db61b84426804f21821b6c36f86e115b613a436e8add0a8a070404286d10b3616240618a1d0ac20ce42c08a7108a611440208ac314ae03141ef83bd0895030e37086db0b120de40988a8306560ccc54f8a7101864262131c37906e6165c0b080270db61b7c3708adb09d21f5c38b86dd15ba15140e086d100922aac22a858101ca15840509095143904ce36d86e10f121b7456e831703821b7c56d86d1026604d450e8a8305a60cd41ad86db0dc2036c53f86df15b6165c1bc837302c2063c01f88ca831f021437086db04ca098451b905d14c5036e3c4874f0e5e1b7436d86e115ba0c5c0e080850dbe2b6c368859b06f20ddc16b818f1252098c2bd84e909e22b2c5558a67026604d450e8a83066a0d6c0d580a101f2232c06d86e10db6165c1b9835504ca035c51b81ab00922874099815e81b71b6c37086df15b6098c2788aab09d22b2c2bd872f031e24a416b87890e9e1b7456e8317038202143688b15026604d450e8a83066a0d6c0d5826501b628dc0248aee84c71b6c37086df15b60b5c36e8add0c3a1fe43688662807f010c02285c2807b00fc01e85c2831f0b5c0e084f5020a0542042c6dd0db61b8456e86df15b601cc3808929038613d416e818f14fe021486b8aba810b1b8436d87011252098c50e811b159604540c78a7f0e9a021442685970b2216241bc836d157e137c081801100d62d1c0828b65032e2cea0c7c74d0db61b841318a1d010a1b7c56d870112520b7427a80730dba2b7442685970b2216241bc836d157e0c54537860b1522004403587eb031e269c2a28317132a041c563877d022a046c08c8acb1506137c23b827b15a61a4c54f816721611df636d86e106da16441bc874d109a1c044948085157e0c545488011031e269c036861904c62874039877d15060afc13d8b8102ca2a7a548c0ff16822e7218ac74d0db61b841318a1d0e0224a442683151522004407f827d15ce2e62548c6db0dc2098c50e859106f20db4035806d16b2063c5e18197134e2a8c5cc4315810a2afc36d86e104c6287438089290dba2b7442686df15b6165c2c8837906da186c56384b10956040c802818f134e2a445e38165153e09ec18a8a82957f1b7c36d82c121991fae37086db0b360de41bb8373004e087407d8a37005e232a3b0c7eb0ec126560e189948f170d6c0a9878b0e631ff4398474d86ee0dcc00c8abe84c71d3436d86e1109a2de4008801b00321c0449486dd15ba1b7c56d85970b220dcc1b68ac104c52de62c4837906ca03fc0db4ac194de0ddc1b98abf8026087455f4abb934e151408285c921a6054255bc78b06b51d361bc806b2129021637086db109a2b043a68fe90dc21b6c1bc837706ca01ac55d8259212a29c450e80a91196021c04280410c8e2fba3a6c6db0dc21c044948b8b156e2aec4268ac100221b7456e86df15b616441bc836d168229fc30e874d16f204145a3c18f134d1d363808b8b0db61b844948ab715762134560801116821b7c36e85970b2219043a6863f0b5e040c254474d8dc21b6c2cb858906e60d943028609059a137c3a64b418dc21b6c2c4837906ca09f454181b702322872573c11915052b061bb83730032004c10b8abfa14a1a92131c4b105522b1c1318a7e957701ac5a34ab797161b6c370858906f20d9405081bb143a065c5d54a778dc21b6c2cd90750be9203e0e1815501ce1c6639887fd0e311d36565812115051c0653380ff14ee299c08a80730dc21b6c42685910b120de41bb8365002201ac03690d7212a269c50e8a910efa2a0c09a8acb0ac21c040b3816515a62a7c298868d057e09642f847018dba1b6c3708add062e15140e086d106da0d940c487410e921c0437e874d1032069c353832f0ce20c0c54f477d8dba1b6c3708add062e15140e086d10b22162419a877d03121d043a487010dfa1d3440c81a70d4e1574338853115a51df619a86db0dbe1b8456d82d30dba2b7418b85450da216442c4816715a614c433886a7055a203c40f877c95471b7436d86e115ba0c5c2a28379212a287408a86df15b61b442c8858917862d640b3819d15a614c433886a717e2203c15f870115061df416982ac95231b6c3708379212a287436e8add0dbe2b6c2cb85910c32186c30e8ac714fe12ac5488143057e09ec54f816517552a4636d86e106f2425450e8477099e2b4c0b38bb294ef165c1bc837300260582533c37906e6165c0ae47db8382059c2ae87db0311295e37086db0b3616441bc837706da10641f1806f07be2b4c07c8191212a2b0c46589a7143a02ac0b38b408e671f743994a3580de00423a2c6e10db609542f845c9862e062a2e1c6e10db61d142e185c88e8b1b8436d874515551c6e51887d48df71bec38d4a31903e1d324cac15521a6062a37fc5b10c7d191e37086dd0db6191c37f8adc923703f446545c98b9228da45ec5b103e51dc660283f918391d162e28a308e3f137432a46ff8baa299a323c6e10db6191a352c6e10dbe)) (q (ReplayFast.packedGroup 6 0x19f43c2880c8e9b19d4339901a8e9319e433b83788e871b740208a8f0ce62a22397c3f9175d1c7603490468e372cdc1ff8c2c8e27225445880b510f51c0605580ad13851bf655a8ab30ba6293a37cc197004a02ec0018ffb0e2518d60e0810705b20552314c6290c6a16b237bc27301f11aae2b884da8d53116484046a588c215242cf469588d203e2349c6110206120a328c3170d5104d609a82e309d1191e2c185870839170e27c856f08b6167a2a1c5810e3606aa2a0c1c500ee150c0c544f183820c4c03a818a89db01b41f544e989fa057224bc0ed0426013a229c41d073d113e3078fee880f103c03680968747184432a43878fba1c72071c26708ae038a1bcc6df0dba1b6c56f85b700790c56267813c85b70dfc00b83bd07410b4e3ee8748852f18142d64263877a0142130c60b0b5909162d785ac81b7036c4d2898902e2252206dc0db13de059c54e419186fe16b20c7c3910841036e0b681651431031617d8224810b1b8436d85ee807b1b8436d859106f20db4042803d0322269a061c3bd009900f604286db0dc2166c1bc837706e60db41b2803d022a031407e9059119624a4061804100ee2bbc0a38b108187166c04280c30b221072062c0c3010a166c2c880c5083a0102062c085018a098459740c58db61b8401380c5158e036c061808501bb2edc1ff8b1881b700f408a86e10db6165c2c4837906e60d940db8a1d02ca059c54f824515a50316061803d022a1b7436d86e115ba0c5c2a286df15b61b442cb85910b120de41b983650c3613b406281b7143a059c56985310a5a19c423686a7102a1be43e18497020e063a062c6db0dbe1b8456d86dd15ba00f408a83170a8a165c1bc8373031e13b40e082dd020e05548698186818700f408a80850dc21b7436d858906f20d940db8a1d018a2b4c0b3855d16320a5c49481191506036c0828a7f01862f2c2e7827b0d29030e36e86db0dc22b7433b80c281b71b6c36f86e115b60b7427a86dd15ba0c5c2a281c1010a1b442cd837906ee061c3a186f70e5e1f5c0aa8581004e037448d40c5807a045436d86e10b2e0de41b9818f018a1b6c37083650b1200f408a8379036e287436e85970b22046c08c8acb1506036c1318ac708ee14bc26f85cf0ca21a4206dc6db0dc2031406d8ac704c7041c5b240c58db61b841b28589007a04541bc81b7143a0db40cd8165153e098c56382971252041c0624297807a045453340c5a17a0312131c6db0dc20d942c4803d022a0de40db8a1d02ca2a7c2cb8373048b036c0c7c15d1251036e36d86e106ca162401e811506f206dc50e86dd15ba1b7c56d86d10b2213d416e811b02322b2c54184770a5e19c406d861d04f629fa06dc3170a8a1a9c85d8662818b1b7436d86e115ba0c5c2a281c1010a1b7c56d86d10b360de41bb861b09da1a9c408881510321bdc37c86fd0e5e1f5c3e187490b0212642e4840100820f745618451089e232c55580fd21ba01140138a3712520b6c0aa403f88ee12a201ec03d010a1b8436d837706e60db41b2824514c600fc062822f20bd031601f86db0dc202141b68377007a0914062403f8db61b84042836d06ee00f41228bd914c500f606d803f002a00f437b87c10dba1b6c3708add0a8a021436f8adb0b3616441bb836d031e10841c283910b662b1c30d84ed0932041c4948049048207c20c7c041010a0ddc1b68261031e2cba130c0850dc21b6c1bb836d00f60904531418f8482191a06dc03f002a00f437b88110dba1b6c3708add062e1514042884d0dbe2b6c368859b0b222aac06d8ac70c361aac099842100820e1c3238c010c82076c35241338b660e8a06dc1cf007a1bdc3bc86dd0db61b8456e83170dbe2b6c35280db14fe187416b829681b700fc00a86db0dc2078c0ed820d14c604cc53786e10db621342cb8591096212ac1d0810301b64312099c6db0dc202142cd837906ee03e446580751641036e042859b0b2201bc20e40c58462298a01fc03d0dee1b7436d86e115ba1b7c56d81330c32187453f80c501b6021436d86e10b360ddc1bc80fd11961b7456e8545038200f437b87430266186436f8adb0c3a29fc06285c900ee010401f8ac70b2e414a062c6e10db600fc563859b06ee0de404280fd11961eb436e8add0a8a165c2c88373018a05842588929070a0e44020807708a6063c20341338dc21b6c01e86f7007e2b1c2cd837706f2021407e88cb10221d0c36e8add062e1514368859706e61aac09981611252041453f80c5079a0e440208077031f191c57781db005e28da062c6db0dc20de41b9859702c224a40828a7f0b360ddc04280fd11962aac35280c503b601d453141338db61b842cd837706f2021407e88cb0dba2b742a281c10b22172403b804108420e4406dcaab0db61b842cd837706f2021407e88cb0b2e0dcc0b08af5006224a201fc6db0dc2166c1bb8379010a03f446587c10e861b7456e854503821b7c56d85910c3613b401f85c9093201dc1c28421008100fe37086db0b2e0de41b98107007d031636d86e10b360ddc1bc808501fa232c2cb837315de00c401fc161125100f636e86db0dc22b7418b81c1010a1b7c56d859b0b2e0de41bb872f01b629fc01e892909ea0b740a98151004e041c07e8ac7119600bc0188a37155600fc0e781db14c601d41e68261070a0e4402084530a81) (ReplayFast.packedGroup 6 0x454e06880cb22a309b407e514f84fa07b28a6c3cd0b0e137a8a5c3f9071e0f64242850b0901452680c8224a28f1c2c374514584160abc0fe5143943a08928a0c025013d44fe2e583830fc544f6376873b02e944ee0db80d0a2730c84134837aa26f337c24a8d36a26b008404f50f98d321a442a590f896572cac594837a97772eec5dc837aa267142c7fc5131a032088a897c4630c0544b62478e0aa2270ffc1fc8d10a17b444c3cc876907ae108c85e87bc9803185414f8c00a257000c3ca90e0a253140c0ae512784520892892c54f0839448e22e83aa97030edc5c051218ed20f6288fc2a3051544768028b58854b0a9445e511b8a1611ca88bc447222d446600c8fdca22f0eac83285f2a22b1254870511387120ec41d690bd896642f2888c2310101443e238910d8762442e25983aca21316cc883c37f2069416682c87aaa20b0e3c2428480a207008c37450e187f20e3a04fc6e921761da4870409b813e001404d51018c26120423f84bd21bd43fe218902ca1fb3f940ea50fb855604aa87cc3250d7143de172866aa1eb2b4c3b650f382060a3284ac3ab212a0eb2878c7591fb20892877c02315cd43b61de83aca1d7025c1348327047943a6802838ea1cf1db4872c79d0f52438e1c590e195760f5a866d0cd0901437e28f85250b3d43760818480a1ab128c23f90cd800e0e92862c613090543063ca838aa17b11c43dc87b50ed21e541eb8abb071142ee802838aa167008c37650b187b6429681d8472a133172c51b509788e200843dd50958886137a842c0211ac1420624984709633144c58c5075a0760f6a38ac7150ed941c63dd8470a0df1c3c3cf505d8f7a0eb421183b11fee0f5a82cc6f50445411e00b83bd20f140b61dc83aaa04f401c238501ba00e11d280bc50b08e940163ca8002a00303a40274813803a40243d485131ff211cc1f9848510253fee10081fc9fdf08340f6412b828e008c095872d0dd93fa601086ee982f1bcc3d583d6980b1a6c2ef4c0185fe0a325f8c2a5041622f25f7c5b30fed2ece23280fa975f1b1c2f74bab85e608925cec24d173308240fd4b8b882a0e925c0c3f907152de61178b4696cb117413c860296b30fe4248838e968f08140ea4b4187b62cee2598b2f88461ef2590c51307560eb421184b316330f6c81d87da962b0fe4588c5130fb640ec7fc4af58d321a3c17f86b895cf1ba40018fd90eae2b7e11287dd83b20bcc3ee4add9fb21d5c5334adb87561ee4211876907b52b4e01186ee959740243ae4ac784aa07ea561c44707552ace0ff81fd048e08045594ac1848e088a55dc3b108460eaa559c6eb04452aae30386ad0d2d2a8e242839e953f12443f84a9d80420354374870b01012a4615f81fe9507185407f82bf051d29fe117806907f20f5c3d087ab0eae29c637a8a6783aa298e1118a578402091c0fd4a3786fa181c1224a1d845207d24d3c5cb06fe1f8a4d2c48f08e108ae2fe822b0bb9207e3b98824902716cc1d248058b6600741d247fd84620ffc2ef47f7803a07d23f8c4710fd3403c1c747e38c0e409a3efc5f30bf217723eec29105191f6e28984748fa7152429747938382425a229c37d08a51e1629d87da8d830704816463589de18d2131c01704c5194636a86508b9307042e44189838206220c3c1c1030d062e0e0818a8d7f1b4c36046bd8da61af20e2c6d30d7d03860e280e08cc71b5c33140e7838a039a0aac1c302a905460e1815082a7070c0a946a78daa1a9a2ffc6d90bfd1e0e3c987828eef1e4c3bb474b8f261d2a3aac7dd0ea91bce3c286f28e7f1e1439f47298f0a1ca2387c7850e1d1c1e3c287068e7b1f4c39e47278fa61c9a386c7d30e191f263fe87c88f9f204c3e747cd903e1f323ecc7e90fe11cee3f4873a8e4b1fa439247d78fee1f8a385c7f70e151c1640287048b031f7c2c047d58fb216023c7c7d70b011e363ea858086b71e3c1ad46e38f1a0d6a001c6e300051bce37980028dcf1b9c001499586fa40120d3c1bf034d06a60df81a8834b06fc0d240e5838a03920d5c1bf03551aa62b486a893131b7c83746f7839a1bda34ac1cd0d29101e00d84068d270e0c34944e9839613a2099c01d026513b61c084ec92930c6c8454497802a125a071c1c501c524a61be908481fb073407e40f7839a03da07ac1cd01e903ee0e680fa87430df41d040f9839a03e20c6c1c903190fb61c083ec8377071c0dd41b7838e06da1cfc37d073d0e961be83a488ff0e0c23f447d870611f21cec37d07390eb61bf83ac87570dfc1d5448187061202241c38309050fa61c083e887e30e041f84161839605820adc1cb02b505760e5815c87d70e041f543ef87020fba35cc6dd0d7119be36f866e8cdb1b7c336466b8dbe19aa334c6df0cd106e60e381b88d9f1b6c36746b78dba1ada35ac6dd0d691ace36e86b28d631b743584135839604d248dc5f9084617ca3c8c35b0b0241c43c848cb8aae105a3c3c78706b522c61ad87930f21225622387bc909b01ac0748098902b03a406546f980be1be238fc65705961c7a408c01707951bb63768002901b035405c47158fa61c52404c6dd0db614a434747f98fd220223f5c7eb182e2eea3f5c5150a222eda3e1c5910b1214c23e0c6e10dba00f45688675152d1eb603387ba8f13019c28b83da8efb01a480b47798cfa40a423a476f8ede))) (q (q (ReplayFast.packedGroup 6 0x1b744c985d3140205944c847a3948e25540b289b48ecf46a44aa474d807a2cdc397871b0b2216242988bcb0b36107451f837706da0d941208303147608c44e28171148d021602a800b21ae432408a803d22f208ac37086df0db6166c2cb85910b120ddc1b2806b16a22a945e5853116be00940cb80850b4e1d341d587bd0bea12cc12382590ece27148ca81f1230e07dc50383cd0cae0e4424084de8ecf015401e86df0db608a411187670e5604b4155918a8e9b169c01e8b510b2216242988bcb0bd61d345fb90cf001607ec0ed828c8e9b28fc3a687a3138b24bc4dd816d13651e8e37086dd043e27a42e989ec8e9b28fc39786e10dba1d344e385d3138902163978a3f007a45e411586e10db617c40428247084602ec38887670f46088c855822907e6465c5034b51a2f208ac8834ad78046051c37387050b7e00e256ac9b5110e2a9e05580a920b12a1e074804c92b717444ad4a61a09e45e252ec0ab182d11e623c84aa947f30a401e8c2d0efa45e2020c379008128ee37086dd0dfa293c52f85d114b91bf611486e10dba3f5c37e47eb803a07c201ec03d14761faa51ec023214528ee397803d0a2e45e42278bc6807b19c42c885890a6200f2515c3db0846463c3de403d807a19c41b6836506062a9a01ec6df0db600f42db8ad69357201c7ec82250bae19ea478c2fb044d1f064d58a2b023623c23a6c6db147e1b7451e86e10be217d42e5842320b21d3451d8c2c8e5f1cbc5f4477d845618348cc47438dbe1b6c8b1463b953605944d1422b8c7608ac2d086e10db617bc3a18b51088e302a3a4c22f15cd1d0e050822b0c76168437086db0be20ddc1b282590e5f2afc60e4661899e120a115c5a10dc21b6c2f882470bde108c31d85a30b3616448c4806904560fcc82a91a120b245948d591950f561bd411382f30e921f042dc8a86845701a42d086db0dc217bc21185a30be2091c8c4822b0cc241648b291950f561bd411391ab0e85198611580690b421b6c37085ef0846168c2f88247231218ec1bb837306da0d943308bdd232a0c2411185af0eca30bc3ab909f16f919862d086e10db617c412385ef084618ec330877d0b5e1cbc36d85a10dc217bc21185f1048e2b523bec6db0b421b842f784230be2091c330836d06ee08ac11e86df0dba2efc5d38bc3045e1a7453046618a2e0bec3be422b8b421b6c37085ef0846168c2f88247231218ec2d985b1235608ac184866115ab2b5480e8517177d2b5617d8bbe8cc318ec2d086db0dc217bc21185a30be2091c8c4830923561b7c36e83790e9a198456a85b715a1198631d85170e5d0c265db8c2c845701a42d086db0dc217bc21185a30be2091c8c486df0da241648b2804104521e843d587e10dea089c18483310e8630b45758c2f04561bf42ad86bf104e22c43308a5315711d0e17987490e8546ae31d87c28e871b740208ab50cea1d0a8d4c16713691bf637086dd0df9298653085b714c9469e15f813a909b004c4264a538dbe1b7455e85d314a546962898472a34318ec2cd85910726105a8cec76922fb019c1ed4ff587620e3260fc0690e3f3fd47fc463b8b4245cc2d1863b0b421b8436d85f122fa304c36f86db0b2e162438f4bdb985208bc5ed4c15848e034253bc7d70bb90de601e85d106f1202603780d08e6f065c012805f02f21cdc096463ba33a29dc1f385a1183e20242d285a30b2e16241b9836d06ca0c0c21c8c15020643cc271847f002218ec0f582a8a02b017c012901494ef16848d0919d183e168c2cb858907de002c0378483087229dc8d384e2982b1b8436d8abf182946868d291a10b4246742208a77234f2afc8be51a5a342307c2c4919d07ba168c2cb84e322d9468e4f289d50242238a8d0c5a122e5467e02f90baa33b168404250ad80da103c1f64a8f8baa174c5474c1f8b42202437086db06da0d9418190ad057e30568be85f097cb08f404a4ad984aa45823a2c6e10db6166c2c48acf15b2172c2f7844b0e8a2f9256ccacf15b23052567cad9220e2b3c2278c30959f2b648838c270b2216242958c1f0b7a1b8436f85b9159e144c5e54b2180ce2c828cdc61323330dfc819519787e60b6c5db519586ee0dcc1b68365185a08bc5ee51938c1a137a5eccbd9045e08c458e5191802a461a5dbcc1f07f2302256cc6710b7200f456c86730b7a1b8436f85910b1214c4567472f8e5e2eda56cc5b90dc21b7c36e85bd15b1463e2598474a31b076c11e50c786ee0dcc863518b8cae30c28c4c6dd0db61a3c348850b05e640728c3c20d03e1461614a81d6a3070e2c8c0c7950ec94166034905907ad2a9e3e085b70dbe1b7456a867515312a961b6836506052a1e36e86db150e2a9c33a8aa4a2ff1e541c6517d8dc21b6c1bb836504b211042f7517ba032089a8bccc13157e2f92404c613101145de0cb80baa16b42d41c55175840207528b9c6e10db610e42f7476f8ede089a3b5c7f90ed5406e80d879aa2e3123c237516fa21a11ba8b6c103090504de09b81b68dd71bac112474d80d21d320f3c00703ce0a328b5d0b90f1d45a61f984851009459e2888474a2cb01a41eb4a9d80ae2a728b1c4d90cb5458610681faa2bf016c111515d85ca19b28adc00501f203dc13b8050a2b3151c2985157803a0e824c9ca0502ca264a8aac34b0371012602482ed02c12d2e5a48b4b0b3d) (ReplayFast.packedGroup 6 0x131c3de42398cba195c261866e846f08dc11c836c9fdf11c47ebd00f071930c6035825101920d1c0ff4c2f80de10ec1f643fd86fe0e9c1fe91570a9e04ca616c7bd0be617d42e586d0985341948918602984f0eac3de8c2589f20f3260ec5cd08820fb2162c2c503fd304e394879e981711a407d4c098b6607ca5fbc2e303f92fa61d587bd09f2137a5efc3cd07592f761a7857903712f6e2a586b697b311848348420979716c414b4bc7891e27da5e1c56b0d161b3a5dfc5050a0204ca5dbd0af0d32181c35c45758aea2e9e1a486ce974317bc5bec5f716cb09bc30143fd87fa15bc09984f706e52d7e1d587bd089f159c2274b5187f60e2a59bc57322a92c7628890b09633144c852917c961745ac3534aef8f2e0e32575c1f505ce07c2574c015042a07c2567c015042a07ca566c4f709c52b2639f87aa958b00541068ab8957f09540ff4abd8a9e0dca55cc1f1064207ca20fc31903e9106e20f858f08352ab600a8fee9553195c32e8aa589f619ba550c31d01292a3e01c838b0e0f1c1c3cf4a8d85de0872545c147007129862888a6095130ca41b64a7b84f207ea537c68b0da1113e27c844e94c30f6c529d03b08e929463cc87692155292e20683bb06e506ee1708a3a82730d1c09c8573037528fe2bb85790bed28ee138831b06d928ce24a838c945311cc39487be944b2e0c57b89ff839a072c4ff4a23963e281c58949ff802a27fa503c1c70396469a4ffc20d009527de4c8838e932701843794991a01e11ca4c7c61708fd25c62b981b49297006c2d083bd05b641e41d683ab082a1164493c4f7123315bc1b949038d8a1952477c68b051d22e62f885f716ca07ea456c52907dd208e30a828c8fe30fe48b247c380d603a4009884d012e0c9e1939090818317bc06085f08efb01bc2e783ee8ee30b9433747458c9a43da3a1c4fb0cd91cbe27b847709bd1c6e190831b21e6137a370c10109a2183c23f46df85de19ba16bc2d70c3a198a368c5710da11b7606786db8ae604e41a381b68da30d2432986ce8d7b0004014807e8d4b182c15082888c5713643de45fda1a60542284c5090cdd17ee4778a29020e252a2e8c62b064a16b42e586b68b8714a430983ef001612022cfc5490a9e12022cdc09d012e09cc07d4597804a1c4439580bb167604b201ec03d2271164601e91008b1300f486f444f807a1a921fec03d0b850dee01e907686f300f48444377807a423a1b9c03d0b3d0db601e837a825f04bc2744365a00a0e320d1c22f156500f60d185a7007a45cc3088c12861318ec50b428594f6240c08389708457059c4c341a3807a0e04115815f8b9a16b206ecacb08e502160d1838c808308340fe403d96a200f40208ba122f230c43a182cb17ed0116118915e8083021402086df0dba45e408a815f01ba2b3411580448083057c06e8a3f0082021408a917904561b8436f85d115920116022919882bf01040428115147e00f48bc822b0b2e0dcc8cb815f16160c2437086df0dba249c2e8892a81bb12cc01e917906ca12d4142844f01ba30c2142cc27050a30921b2c03d09660d9451f804106f2157c39783fd07ee1b443b988250d790d965758ae9050b1b7c36d907281bb45e4115919a808b165c2c48613232501065a880850b36164406e8417050a28fc37086df1572294c01e86dd157a0104575837706da09040398aa5151a0c3419886df0b36164420b86e1157228fc020803d0da2165c2fe85fb079a009c0e28823104e1bec45880e71172011c0228a3305b22462142d17904561b7c5678aa081bb021408a8a3f007a45e4397822b0dc21b7c36e859b0b2216241b2874501ba0eac5508aad1552108c20e85d31496024422388ad03762d7c82c80a913ed03760428a3f0dc21b7c2cd859106ee0db406e841d1572090452940dda2f20ef406e8285007a2c2c08a859706e6057c04286df12320c260a38b7c850b45e41de8285007a0074042872f0dbe0e440448a610f862f2c5378103185e2df461384930a262b12142c01d06e608ac1bb81f1043600f455f8c3081bb021401e917904561b7c2cd859106ee0dcc1b68285082e08f45a891950e8a292c1de821d01ba2892142c36d06ee28fc04286e10dbe2ae411e8a5281bb2c2c1028bde810b166c2c8808501ba408400d801d218e10741428bd90dc229442e28a22850b021406e801d002e006c003872f147e00f438d83ff0c2a2bbc58e8bd900d243ba06ec285219203748bc844f0c221b6c36f865509661df401e8c2f18120c2461386fd891e1fc2142c03d16a230c206ec59b0b22105c51f917906fe08ac1bb836d14de182c2d680dd089e263c11e9091178e0a144c8868d14762f6c3b342858ee228fa06ec22b0dbe1b742cb8591095218f2042d0c921ae021406e8b51007a29845e58103007a309c53087c30dbe1b6c4c786fd09661954142865a8dfb1cbc2898069147e00f48bc822b0b360ddc23a8b1916221ee421183f3232e3f6404b86fd01f63054111498f807a30c23a6c81d0d7d09fe4c789ff02ca2a2206ed0d721921d3408a808514c2264c1bb836d0482166c2c8841d147e45e4397822b0dbe1b7436d85970b1214b48578a3b05e60a0413f86150cae07d426f8c2517b21ef4289842301ba1c724c9d17906fe436a042d0d7219202145a8874c93231b8436e87a313222a3c54549918dc2)) (q (ReplayFast.packedGroup 6 0x71c472812502ca241c2f2c36b06c60c0a1b2c37106d6164c0e58619091e0aa45ba88fd0a52188435a8912834b072c48781c711ca072446b858b0b2614c4338868b0d0e24544898565067617243a68740824b00ac5b141238ce21a1c489811d862e1a9a070c441019500ae0b790d3038e07240e580e111ae23940158163175a072c0e380e111ca072446b90d302de00ac0b180191746072c0e380e111ca072446b90d302de00ac0b1801315f2072c0e380e111ca072446b90d302de00ac0b180a300020474091838d0f2e1c1410280388247073400281c70396038447281c911ae434c0b7802b02c6028c59f80c90196001c1b58363090a14fc24a849117822ee430484810246062418b89130d0e0c0a091c1cb0e8e1bec07185e5122104760e581c711ca072446b8007120e0cbc185811d090a14fc24a849103122f045dc87410c12263c5188781051e06a417e85650ce21b4448a411d8b32164c0e5890b071a1e7c3948111052241ea015c1cb038e23940e488d7002600640038005039a0474091890702ca2be45d181250056008c05288f317522dfc59f88970275048e0038019002604740e581c711ca072446b8123121e059c57c8ba3034a04920f0c27b0275069600380231752281c5bf41258e2e000c085917e824704740e581c711ca072446b81e10246042c485803f121a06944798365024a00ac57b41a586e20dd410e412386e20dd40e588fd04f6048c10e81fd170d048e0e58905038e239409180030e061d5c0d282010e2e07f45e6471780061d5c0e681c9217607641f982ad8452026a0d2c03903ae2bea08ecaff023a06940f08b8d0046000c381803904022f840fe82ab025612cc1d68bf883c3072c0e488d7038e04f409d803f1216042c13d88fc834b072c0e388e50392235c4838165175904760e581c711ca072446b890f02ce2eb2070c16f0026434c00380e115fe051c5c68a0717c10386002800702de006400981a501c2001c017816f002624dc57b40e182de00140038019002607843bf8105020e0e343cf875f03b20c4c0d28265005e434c2cc81c70b261d541568117023a009408f89f11396275c07089f3096218e413d8717007e18644fc89dd217227d42a286770d4d1dfe002800702de006400981a5005e07843bf8937940e2bf23bfc1c9038e24dc57b8117055a1d560328af8855b07340e486f3000642ec3cf875707e60e3404d8109045207620d2c1e106e2071c0e483750396458c8918937129e085c4b081f7027625d408c82d1066a2bdc01482ad00061dfc3aa80a300ca06924d6c60b051525860e481c7126e0734064896101522bc40a38a07167907861b881cd038e07241ba81cb15f6051c0178b830276078449b894f042e07dc06489ad12c107860e581c715f6051c5c1813b005e0dc40e68375020a078451389cb042e07dc0648a69135b02a45a141e18396071c09d837106ea281c13d8217145a26b40b28ba282df434c1b881cd038e07241b5837506c62c8c599816f10f224dc88089ad161e04148b189cb03c2417a44bc1f7019105be0038b3302de045c511416f9666434c5918371039a07241b5837506c62c3c44b8ffb10d243dc58b910115da05bc00a90df0005225e5878b33039a072486b8869113a2bbc08288971135435e86b8b1ea1bf448c82f50d79666440458790d316460dc40e6836b06ea0d8c0e590d715da27fc029905f22c6437c0fb90eea1af2c3c86b8b32912f09ec44b50d7800e435a891c7950eae0e3408481d6a20307340e58201005e014c5764b338392072c46b8b1f15de072c48282c116653fee0b28b1695df2c7c00381c703960aac09d8b13023a3fec577411d838e072c091811d11c92bbe00381cb038e0aac09d8b1322462c7c8698b23220208340f08aed161e051c01c88fd0e0a042c5775101800e072c0e382ab02762c4c8698b2306e207341b5837506c6417c587916310a623948808127121a00fc485810b03ae1d7437780a322722c328b1c107020a021289cc005039a071c0658069164a10ec5935123838e072c4d6811911e500fe2cc8593007d44060e581c711ca243c0b38b16a1ef07340e481cb10d2235c017894f21be43bc0fb8b1ea1df072c0e488d7038e24dc003813b12ea046458950df8392071c49b81cd10d2001486f50d3800e00141b881cd038e07241ba81cb003a005c00d8b0f15da434c434893711ae051c0178b13129e04ec10b81f721bf032487b8960a1a7005c00d8aed21a6080486f50d3802e006c5768b0f21a6051c87750f781522c32877c0070036288a869c01700362bb400e800706e2071c1ba81cb11e6239410b8a071626008c01c870521a61b9a86fc01b06c60dd41b8836b003a417c0038205161e072c47990d7828e288a869c163162d433e1db8b00a193185417f8690a18f0b9c16f81fc805b1c9c3ce86ef022200b41c650ab8a2a11d2121c04b00a211a437b423f847e0da412150a386de0d9c16f824103d91c66028804b09f211a41b944e585ba13d40a9871901c91386272858509c1424e1c1837f070215bc225859509b5423e1be837f211316742cc83c6a0ef0b84849503f8206185c844828f207e0d040dc84cb20ed422630b8103068e04e40dc90778ada120a839c51508e541a62d381ff03fa0a2c147833f04d60b9c150836ca04313fc27b83aca01f) (ReplayFast.packedGroup 6 0x19c42c9836b0d6e071c0de81cb0a1a145428783570bfe08ac36a80df02ce1fb48d189e509d61f543e484b881bf1b540e381cb028207340de81c9126a219c4b9897f02320b4419a84eb09722e543e587c70d461cd43c3878d01be054a1abc1c70392198a17ac3090b260dac33886b7038e072417a83570cc705c40b68677128d0d5e0e681c910020d5c33187ed02ce219c22b8451130617844bd46638bfe13d416e859306d619c435b822b0daa143c28681cd037a07242ce83750ee61ffc30186630d421e443f7816710ce099c4c147ef839a071c43b826713d10d5e2c9836b0ce21adc11585ff0fde0d5a400c1c7039227ac0b389848457071c0e4822a8fdf07340e487ed02ce0ce4433895f08ae178c4c147ed839a071c43b845708a227a42f089e08bff071c0e481cb11aa059c471435786aa0d4c1ab850f0a1a071c0de81c90b3a0dd427a87730ffe1fb430186630d3a17fc4f4816713050bd6338859306d61adc0e681c7037a16741ba81cb0c06272c17a89e711422a6c4848a99152e1b5418b82dd09ea099c22b87ef03261cd4458819d03320be6071817d02a10bd60e681c7037a0bd417c84e702ca285450b887d1002284a4e5c1cd037a07240e589811346268443888dd133e0bd417c88018daa0b7427a826708ae22c43f7c8010fde198c34e85fe8d8705942a28a1689cf071c0e481cb11d2059446e43098b260dac33886b7039a071c0e4859d06ea036c18489cb1142139c133881e89cf07244c0859306d619c435b8a9b0a8a0c5c0e389e70aca0cec36981bd09ce22c441386c2903f180c54b44e7838e279c2b2833b039624240e688a10da616641b881bd05a20b7416a8a81153229cc4f88a9708ae19b4485864d15261b0c54a84e7103d27c62ce83750c05275e07286fb0dc50c260e381c90cf219d418449cb838e0724339822b845627b2486cbb5162e0ffc5de412f858218442e586c52062195c4e584fb121a419c1458007001e040c07f81ff03fa0934177836d210e04bc4eb81cd09ba1f8c5468c29009a0e9c2f7490d8c220b042e586c51396195c81882eb13e2243434783010ace275c31885ad07020e0c29681ff0b2609341b649f18d8a0b0430886570c5e275e16086110d8a195c5529030921b0b04308865709f60a247f586910d322a0c31782391219272e17f90c9064a0a224bac40f003642b41f78c2f06f60e824b0c2df0599253e1ba836b039207345f2493787561ef4493c3b109663fba48ac0ff0aee06dc1ae835f068e0d041548288922746743dc4911845a0752487c8fd17bd24362b384dc92170bac319866e920f017c37944a5894a129c1b9490580ca1bca47ec3ad08b61ef2479c22511cb40440ec48d787de11641f848bd80d244aa457c6b5063e0a7c87948ab802e0e7a38fc05b04620ffc38f48a98f560f6a35ec6bd021d229e151860b0c89227600d8b8a9137103c1f541bb867a07d40dd88bc912f0eec83c459f88b2184c2cf8613218a249c2404893892211ca440c4cd0f7921e62e683f082670df40994869845a400c0ec88538e4a1d6a3cbc0131fb91dfe23990290cf51d56158829d05111d360e681c906d616742c98375082e026c11e8747839a072400c80968e2f0a8c45e4627891e3f5c8b845fd80b62c4a2e4c4b302790d9634e86f086b307340e380ca86a316640e6859d0396012c0298017078d0c560e681c7044310ec06542038d3a125414a862683a310e41f6416f815e07340e381c900aa01840b7806500b62c5c0e8836b06ea08f40e681c70392069404d41d18032025c0d2c3dd019505be0328b3e8297052c0338063167d052e5a7805f1769049630185f28247071c0e58101062902be0348065176900fe2cc858b0b3a164c5a5849116a500ae0e681c70392072c00390d302de0064009802b10d2214c43c80af020e229c092803f1156059c5d68af902462e8a092c1cd038e21e40e58853039221a409e88a902362e0c57b8b8d024708148b140af839a071c01581cb10a60724434816f00260064869800706e20dac1ba836315e62b8c5b78b690246052c01f80af114e2d8429f84ef027606941108b63039a071c43c81cb10a6072443481bd06c6058c0b2889d03a222bc2b281ab0042049438b82d904060c3c0a882ad8e622ada110c74f0ea240ac398818b06b205420e8c653178506961a883530bfa062a0a5c1cd038e21e40e488691156059c5b140af86e205bc1b5836306ea00645b4801315e6001401590d316de02bc5b6820103f6091c10181cd038e21e40e58853022e052c003812315c6072443481bd007e229c29f81a50dd21c5c7ec830f03a2062c169835b065e08820d2c1c9038e07340158879034a21a2057c1cd038e21e40e588530232226c08b836b06e20dd41b18b691102049410b81f70192224c0578b38824707340e388790396214c09e88a902362d82015c16f002600ac5798123005e00a41b5837100320dd41b18b6921a62dbc092806516c506960b18b62824b07340e4800321761d5c1f982ad03a9048e0b790d30056004c5798007038e07240e588d711ca04940b18167121e069429f8122834b2dbc0e381cb12160e3401f879f027a1bcc0118b60824705bc01590d316de04940e581c711ca072446b816702ca241c0d2890f00320d943a386870246244c40c82d30b911d1e0e581c911ae)))) (q (q (q (ReplayFast.packedGroup 6 0x16741ba845702a9054607181c70392039c49a853b037a16741ba87730f1e160440c902b0f5e064c39a815102ab180c4f4415181c6071c0e480e7126a05ac29d81cd10ee17fc06f859906e2099c0a886190cdd05460e381cd10ee072449a836b0b2604744f686b90c5a18bc4f189c905aa0c3c184849881cf07340e480e302ce219c4f8898308ae071c0a880db0da6039c2ae85ff01be16641b881bd06d6164c35f882502d21adc11585390ee613d440081550cdd05a61b585930b962eda0aac619104242e441281bd039214e43538773062213bc4b4863312f905460e480e302ce16741ba81510c06260a0a8c0e70392038c0b385ff01be16641b881c7039605440aa880104fe09944b9814102322e7c362866c82ab07340e4816710ce257c054845704ce1b642ae85ff037a13d40aa87730eea09220aac1c906d6164c29c898702aa1ada0a8c0e702a2038a0aac67f02a905460e681c902ce219c22b86d90aba17fc0de85e90bda25ec055815502a2200413f826512e625fc08c84eb0a85054627a815082ab0724417836b0b2614e429b898712fa18a435c4151839a072443384570db206f43c687b10851039e0e681c901c6059c433882f0bfe037c0e38355067606740cc8339066a036c4af89730bc609fc4c1880108ae1394017894d031607dc5fa85e90d8a1152071c0e70b3a0dd440f81cb01ce24240aa8a9909ea0b740b481c91302073445081c713ce06f41b5837504ce115c0a880e3061e0c4c0bf818314e62924407802f231a28ba0a8c1cb1212073445081c713ce06740cc8339066a13945368a81004e00bc83b8a2e81c7067c22b82670f220d6c0c08185070e1ccc071819702a1067e13381a1033e066c1ad83870e660be20aac16901ce072c48481c9039a22840e389e701be166414c815505b20b4416a8a2f150229cc4f8827f152e036c22b85650dbe072c48481c91302071c4f381bd0c3218cc3178a930c7614fc2778b0a82d3039c2ce83750db2207a0aac0e7055a0a640aa81cb121207244c081cd1142071c4f380df0b320dc40de835b20fa1ccc85c81c5145e00bc31a8a9302d219ba0e2c0e7055a0a640aa81cd1142037c4f881c508ae2a5a156c1c713ce072419d833501b609fc54042998392039c4c081c713ce0dac2c9830f062e29cc278863a838b072c48481c91302071c4f38599037a0d6c83e873321721b7c0b48a930a7e13bc0838791033605420b4c6190c5a18ec2a286a682ab0734450826713e22a5a073c0df039a071c0de81c909ce07140b2830b10fa039c2bd857f09de13ac27a8a0d142228540aa826501b60a64156816911610ab62cc81c705b20b544d889cf0c661b7a14cc8270d7d09962cc83710c9219b20aac1c703920cac19889d904fe036a073c1c7038a05940e6887d0616139c06f81bd039205544d8802f04ca0b6407380db0532284c36c8457055a0cac4ec827f0b8a2852156c2d904ca00bc1ad82ad070e0c1a14cc1cd038e21f40de85e10bc6282406789c308a21c041968ae113ad039e27382d9039a071c0b2887d04ca00bc18581bd0da60cc415688b106b605f4413838701ce15f435f4155838e07140b281cd10fa139c06f81bd03920dac2c9829902aa0d4c16882dd05aa276450a89cf13e2284c22b827f01b612e43268a110abe1afc41287730d8613c631786b8897316641b8866c84ff16641b8864b0cd905560e28165038e20d40e48155065a0cac19889c313b2036c2f18a13031617a413f84558b160d8c36783578c2a1a5a13fc1c70c9616dc50a418b83ee0dc41b5859306ea1adc35c867f06ad05560e28165039a071c43e815502d3099c13f4155838a059414c81c70616037c2cc81bd1162206c0aa89cf02d2285436f86190c5e1b0c3538a1682d307140b281c702aa273c27381cd10fa06f414c830b156e1cc41ad8387061227c450982d311621f1440d816906d6164c22a86b90c3218e4506853f093105560de81c502ca0a641858ab70e62139c082818b02a9126608381550a82126401490ba88ab0714185816501be071c0e4836b06ea1b0c50b86510d4e18742e989cf231a2712184c03108aa0554183c17d01cd0a660e386d904ff27c4509418b838e07140b2859d06ea062c36c86031425062e0e281c702ca139c0e6887d006227d40138105061616640de81c90b3a0d6c169854104fe062c8298a0c831715040e681c70b3a164c29f84f1031601cc54e841d167201bc1108b70838b139c1b881cd038e06f40e4836b0b260dd44a08871065e07144d186b90c320c24317862d12da266418382d5021213bc57182ad12a227c44cf8267156e1cc43bd81550532009c0e7821c855b00bc13282ad02a90c260e4830886af1f8c10c41c583920714184c9a103920dd42ce86030b6e267a17ac103051e194c34941c5861a1b540e381c912820cbc0e6887109ce037c2cc8371037a16741ba82f501b6180c337899f0c32099c0e28821104e42e445886a705aa14f44b6863313310bd634d85990b160dc41b182f50d9e19ac2e586070d2d0bd60e381c91282139c06f81cb0c9619244bc814102321b145cf40df8b160d8c33883090d9e0bd4325864901be0bec0e381cb0b260dac33886b7039a06f40e4859d06ea279c4508a9b1302242454a8a810daa151418b84eb0ac20b4419a8603152e099c22b879081bf) (ReplayFast.packedGroup 6 0x68612681fe833f0b2c0ff419d8c220b0c14541938c16190a0c7c26904b1062e2c0819301c9062626c83ac830713d416e878a81b7185c06d4169838e072c003813c82a31b1434c414d8c1e133424140e7888221e2071c44107e1037e30880db870616b206bc1c9039a0dac2c980db177a035c0a680df045208bc04d81691745037e1b5837501ce08f407180df02a1038e07183f306d60dd4073823d01b62ef40a6874700da2ed41fc8bad100a16cc00680d70b160dc40e6859306c60f440c186710a221adc5dd818909461b3c5e086110d3a16b42f388c08307036c06f8bc881c7035c06d81c9039a062c44f88b5030621ac0718bc883170dac1ba80e7047a035c06d81cd0b2605a606f86b7179205440b48189831219dc33988a48313228c33c88cc82d3061c0a880db1792164c1b586b70b160d8c367861102d1061e2ce859307020df420b416981ae036c0e48bbd0b3207342c981cb02d22f0434e887310ba0bd45b184ab020e23120b4c37106d616742c9837506c616c42d685cd176a105c2888bbb094618f4132847c82a3036c5e4859306d61adc06b8bbd039a228446386750d3a23245e0860b0b620a8c811827f0c7d037e06d80df02d1038e071832f0ce2053403980db0a760c2c0c487410f020bf2073c14d00e6035c06d81c901c616642c581cd03962144442888f10c20cbc2ae80e70a760c2c0c486710e8228c43e681a70a32045408d846d111a05a436284de829b035c06d8bbd039a0dac2ce859306ea2c5c1208231029a10744868886829b072406d80d706ea0dac1208bbd162e08c40e68885111e039c3388861061614ec071855d065e0f3c28d87d10f060bf2073c1cd06d6164c35b8bc90cee224206bc0db01c62ef40e681cb01ae039c5da8151000a01b40a68b1715f210145d680c3176105461f985cd07dd0536036806f162e035459f40e787e62ef40e681c9079e01a41fc890d175a026c00d8229012e01ac59f80a904461db4035815081af072406d8bbd01c6073406b8229045e08c45d18b170032025402a806b00da2cfc5da80a514b9035e06d81c701c607342ce859301ae05345da841d154e039c59f414d81b605340714151967e0294377414d829a2c5c0a8818580de11041ac415180b62cfc05480a5029f40648af414d839a071c0368bb104422cfc0548061014a44c206cc3c90055035e06d81c901c62ef457281bd06d60dd40e58185162e090402d895511f2293c523853b0aba0cbc185814d176a0544338877d0a362cfc3e887cf01ae03643a588b10f1e053c0c3415186d6164c35b8bc90cee29520a6cae5037a2a9c0d4874f0ea628c481586fb030e062c22881510f1a088c0a6876501ca1f8413385dc83170f5c82c87a10f56097c3f086f30bba00a422b80e4830b07340e4836b06ea026c11e874700d601b459f8aa71769060e0e6836b0b2619c433b86b7117505fe1db8af882ab294c1ec40e780d60d6421180e720b1038e0aa80e301b6037a0aac16901c7071c06d8bc9177a038c34e8bc102aa174c2c5836b06ea0d8c0c1818513ce20cc4d989c10ce605fc4f741858b16071c1b5837506c619dc33a88351376270c50c817f8d9e17a40bf4183838e036c5e48bbd01c61a745e081550ba6162c0e6836b06ea0d8c0c286770cea20d443e89bb143205443678183141106160e380db17922ef4071869d178205542e9858b039a0dac1ba836313ce20cc43b89b30ce605444f789e10d9e060e2f3817f8c0a16b42d8823c81c7071c06d8bc90b260dac35b815501c62b9450b89ed0a7619e41858a2102fe0bdc0e381cd10fe099c0e588ed0b3206f41ad82d3030e041c0828a0f13a6242c2db8a1e82ff072c0e388ed05a20b744ed827f143d054612381cd038e108c0a8415586ea16740e3859306d6055435b80db1792180c4f48a130cee286a0aac0e301b605fc2ce83750c0605520a8c0cf02a105562c9836b038e286c35c8837039623ac0aa89d1020a2d8a0c0c06b06b105fe34d81718b960d5a073c2470191038e0e481c701b6038c073894682a302b459f40e78b260dac35b85cb0d7207240e3882d0396233c0aa8629126224f40848b6281c7071c0e48941126a036c34d8677179242bc06fc6c51789036e2cc8371039a071c0de81c906d6164c0e580df01c6039c0b8816d119e217c4f889430db2115c0a8817f01b605a419886b70d7e251c410881d0a720c3485c878d0d4e13d430c866f128905fe07180e702e205b40bf8151039207340e3885f13e2250c22b82670db2072c46780df0b320dc40de836b0b260dd40c086c50d6e30ac4a38539061a174c3c787d50ee6271485c87fb0d4e1864337894505ba171416b835b125a24c419581db12660b0410c41818392071c2cc83710cda16dc4a2417f8392071c0e588cf09d613d449f82651289055631b85d082a3039c071817102da071c0e4855b01b6156449f8265128a27c42db894281cf16741ba8603038e039c0718151100216dc4f4415182aa071c07380e3039205fc0c081510ab2156c4f2826501b505560e380e70b3a0dd436c81548303071c07381c9126a038c2ff859906e213bc27584f313c627944ee826501b627c43f781810cda19bc485864d0c5a27244ea822b0622041416a83370d8106060e381cd10ee072449a859d0b2601cc03b818f13bd05fe0e381cd10ee)) (q (ReplayFast.packedGroup 6 0x108c05d487185820102435c0ff1bb5219e074809490bb11043c5412584aa2e74220853f024920ce03086a0905f0ad40ff40bb8e221cac05d904d025920b62d08ba0902b0514088478b891e1e423bdc1fb03fe0b8410e45c3891e170a381c04d00960ec410090d88d4f08bc2ddc5c121b20e2c2dd87fe8b8317042dc867583aa19d42ee4359852a124c41740c1820603fc3bd80c106b21c0c2d7878b1f3a3a2476f8ca31eee1a9c7d3478b81fe20cc40a885d0f1637946e98e111c421a9e0338023076e1a9a3c5c0ff105a03fc289806710ce39e43c58e8a90cf2b4c3ae87d5168e08bc7bc485d9932313c63a8ca510a7144c03383f90f0e2d62419cf1d1bea3acc6408f111e42144c033878b89221e2c168470386b2030407f81030e063c7c7ce8e1f1d123b7c6518fa900ce209e14a855f840a2b4c2af470381fe03041ac882710a621743818de51ba6388403384108e071c0c7248e8d0a26124c10284730fa32b2c8c24703828e1c0c4198ee28e07008c0a380070016144c033855915a6000c3d5875d0e0608141ec8b4700660fcc3e8485d994e313c63a8ca5052a124c28986f10d3a322c655812f1951214e70e8ca11d0e3e8441bc14710670a542498205105f04444299184904f03fc78e8f231bea396c7598c810926209a416ced10faa3922413c023103d205670e8ca11d0e1f547ba4359818203fc41288150b5e0d62412c7c50b06161c2c287c3055a0e4c1e342ad81d2001c1564821892a3f1a40ac5a3122a205240fc51300ce0b4a40ec51300ce206e24982d290333a643c78e6c8fdb019c289855911510d66003800b01d20d640648577036e0d741b0823d0e950d6607480070fda116420b858d078e0d6240ac007001603a406487ed0b6a0e4c1acc359009e0bb4135825504310ab61ac82ad009d1fb60748007001643ac42640c181fe040c00585a10f5e030470f8e89088242b41f883ed1eee1fb41f98ca30046051c1db8205151d203e609838e90031d5402547ed80161fb23ffca770f311fbe17d806522911f2e190828881831ebc07f800b0b421f2c2d780c11ef23b4473c806508820fc42088c990fdb03a43e2856d01951046011840b9fca2de2060c7af0206002c2d0844107e20fb4208840b0fda19c4297856d0ad603440658b6501811fb600585a107da102c20883f101fe040c3f685270f8a1f4c3f747fb84da0db23f7ce8f1c4a1f5465447ed801614bc3f6856d10291fb67488e2719561f5624882050e0f008c0a383b705a21c1c01c47c580161f122e3c5dd0b8e07523e9c5a10d8a2df481747d184521f3e06980988973001c005829509711f3624784911c451f2e22085a1215a16d23e4c2d1004640123e2c0e91fda032c3d8c34b036d1ebe792878f1e051eb6220879180161684279478f85822afa3c5c3f90f0f44843cc47838a261eb4237478185822aca3bec22f21f91dee6c78d810eeb36ac6b88065045e2acc3b9c2c11b5d1d560ac815d0a0e013a3a9c4f709511d3e2c1858d09b91d2e04a80990aae42423a2c56922b11d0655d87f08e6b43943ae472f8f3a4024380d10f07191b7e26783ac8db30fe404f46d387e20fb42b387d28d8702545d9809c86430c8411e46c185d619ba35fc22f00ca3f8a353c3f9217502161db820501091a8e0e481cd01291a8616081a28cff169400845338a661efa33cc2c103f10d9628883648cef1a7433d46758fae1d62339c6c521f119ae597917c8cc70fe428d466184a607fa32fc34d0cad142621b900e864f025c193809889e313c42844651867a18d231dc5a30c75192e1e083ac8c7712f4810847e8c730fc446b89188c6b0cfc0ff46338b42094c0ff83490bed18b62c18585096117fe2c785950961178e362868e8bc308440fe45d38ada06d22e8c2e302b9171623f84830a8e12c22c0c1030b01170e4c8838c8b3f144c1ec458185820a2a0d4c2bf035115fe34e877e8afb0efc1d5457b82060a2a2b0c2f305a9157e3ae81d68ab7151c2a783ee8ab3019c37945458a2645f22a0cb57092a2ce229fc06d085a102c1f6453d8b4a432a29dc5290656167c1f845398a8e0dca29bc50d0f7914d632f83108a6701a4379451b8a26019c7ff44af8f7641ca256c4af0b1a12b228cc3850b69143e3ec875a8a1b17b432e45099aa612546dd44f387da0fc41f9850b13ed13c624784911aad139628584e489df10e41f684eb96be0fc2273c439126d13961f983ee8973044c84f849982f608a404e42d38f7611ca0e1c5b105a5060e0e1818288ab01b44ba44518c2e22ba0ddc5b103750ff62d983fc87930ee4525438780b64442110c4590441071630481c486b70b84851435980262a1a1abc5af21a904762a2811c86ab16c445343538c2e45b219bc1010cc10cd63058754866301b444d432f8ace1cba195c5cf11590c5e07f8a06862b173c2e143138c1a40c2188c60d12050c3e3059022833b03fc0ce430d8a02242a184c06f06290c1e28286de85e30bc428442fd86fa2efa17cc4fb0e890bde081898e85eb0d0c5e140498a0e012216cc6171fd50b5e2d9915685ab185c87942d38c160a8c811828b05e6001c8a142d1876e0e32156c2ed02b90a6622f80f884ff0ca4132c5510d6d08ae2d882a703dd08862c7859508b60e841cf85af09550716251847f000e41e20d4c0ff0515069e29a85830a65) (ReplayFast.packedGroup 6 0x943774913839e275a3c9c4ef12991e1e1d88b208cd715cc0654487891e121a2ddc54b0a5913967fc8ac902f1122e3c3838e87eb19ac245893708460fd427285bb16321e4c49b448b8cd6122c27285bb00d21f247d88ca510e23d3a335c48b0b6216ec45446638a261efc3d584b78fb612cc335448b87ea13942dd848b096e24dc21186630f26228e289891311251e4e2238d768cc7108c58c8dea896f122c1fa85bb0922355436d8e0889170fd42dd80c111450fd633184e500c600941fa84878de622ba1fac66309ca018c01285bb0922121c2458deb16ee144c0cb86f30dd21efc39c87db02f205d425984b706160eb41d889d507f60fd43c949e189a6268622187bc8cc7009427285bb0cc6207c770488d888e36d23c8c0d302f6025a272c4e5111a1e442dd8db513c227423c8c7910b7612444f38d54911b139444689a10b7627862488e2a911b139408a846d130d21ce2908aaa8f2310e43c844e589ca16ec7cf88730b762232451cee11e4234b47d88065045a1e047a7488d8f2211046d548738b76198a3c5c88d03fd13962dd8f9f0b76198c01288a309ca3792331c4911c4116ee2dd84910cc60fe45ac87990ed2167c3c58069217a21cc761478b8cc60fe42dd8b590f321da42cf84910f1622f47fc87f1004614442118ec318e23b3c1d583bf0fa63b32465c8cb01291e2e33183f90b762d643cc87690b3e1e7c3af8fd90f1601a44c78d6b0db63aca4c7c22f14cd198e3c586630b7627844c78491126e111c6c8498f93c21b6c4c7878b0cc616ec2488d7300ca1f246db8871188527864c786630b76124476e80650f923e8c65088711e95273e02d8cfc931f16ec24886630f16263c49b84470cc61e2c6c18d73045e01946db87811b21263e76e80c11e3a34a442ec2330d4d1e2e3c585bb0f5b0094248898e8f1721742dd8663004a12443c587ad00c21f247d1887119411eb601287ac90bb217401286630b761e2c4178f1c90bb009433185bb0f5b3d2c3c5c06322391a9e02c86a68cc70e1433189b30b7612443d6878b10ba198c2208daf1b1e35c443880650f9231023d6c663070a26cc42e86630b6216ec24887ad1b59217627285ba8cc70e142d089850cc51a9e202817d11d60e3a331c5bb0922198c06087910882360466584050d4d198e05085bb10ba198c4178eb28c6f18dc34848a58ffe0e3a42ecec31b1e198e24888a48b7721742dd85b113c227a433189e5139e27ac36d8e0493d70fe4289859f0f421e9c3ca9007071345bc1c449cf8b7616c442e89e113d2198c4f2848f1c5a273c58a46638b7621744f0802513d216c44c78025091e198c71649e990ba278c2dd49e78b42002c27549e59aa224cc6ab49e18b6237b424789e113c70e144d949e19bce27661fc89c890bb16ec2d88de51c4624cc70e89d910ba353a4ecc5bb0b62388c2478de51266229470e48a380be16840058907114643a22ddc5bb13b237d44ef8d490dba37ca4efc3f91bbe167c4c087aa93bb225422384d30f8927061fc89c093b3272c2ddc9d908da04542dd89871bed16ee23689d90b76276e08a898693b337d4353840519b603044178e0293af0e142d0898493ab00948cf49d3845230124e8c447126d273e259889490e70fe487487c9004a31d456c8d708dbb22542238255157e2b1c02388730db9011e44a844704aa2afc56386dd008e0eaa4e5c3f90d4d272603490bc938b1cec0bc49c3848e165a4e0c59f16421e841d890c09377018c8a049b38b42002c21c84ef13320eac1b183750612419412c85f29363065c83649a1804a263a4cfc3850b422662275c30909d52666005843909de16744ff8c26931f264c457c7bf0f3e1c02272c49109c92296012805f1149139601288ae88e70e3c27284728db7002c44a8255157e111c36d80d0920f009448349878b42002c21c84ef0f7a16742c585990da61f4c26f4985800e002c21c84ef07da164c2ce894f084120be11789828b7738740058e2f1c0a08bc2dd840519ba260c6a8844704aa2b1c0668fed105e09dc10e4983804a01840018add0dd1260601289928987130c1d6464b8986192a275cc2f087613aa447c103111d21ae6ea8dd910d624cc6e647c38b1a165420b87c292ff040c70a497d820638ca4bdca3f036d25e60818e2892eb019c2898ff28b3f019c2cf491582062452476c10311d925ce76b85af1ded25b6249847292d31254874493387f224ca4afc0ff1c8d254607f8e7a919f040c467494d82063ba24a3c3f3109925167c185b31e51250e81787d30c02419249fcd970b5e363249acaa10e9524ce0338513207a24c624791a4901f203c80148c7918e3ae2496c5b10b5e3ac248ccf170b5e3cda48ac0ff1cbd2436118822492173f1c2d88f309213397c2d88e9c920734dc2d88d0a91db03fc6eb48eba0de020a471c0ff1d35235602d822d1fc5233e07f8e4c919b15dc0db48c9919216cc2d78e62919339642d88e80918f16cc76b48c584623f7a2e3c2330b8d23061238044917708b484f48b58e42400a458c0590de522be03088a4915b095445c48a98922123c71c48a78922123c67148a58b42002c87486f311470fcc3df911b07dd22864888a5722bd227e02c86ee9137091c3b688f0911f03fc73e488d848e3f6a443c22f0eba1db453348858eda089243bc2951fc521ce13b877a8177))) (q (q (ReplayFast.packedGroup 6 0x9546168abe92f30a9c0fa489b83e607c455c81fd03f6431c1348241068a1d3411b48718c8a18f4175874289cf139c435c10300160e1427785cd17aa26645f544e78206013c43583f900ce027c07f88710db6226c27389b31ac9139e07f806709ce00946de489b9cbe00946c2487181fe019c0818e6f1eca139c783486b801e3c9c7ab886b1f761b6c749908310e20b046d98fbd195a07fc02f8ad3113521ae7ab8fbb009301240cf886b0c5615dc8aa44ef8b9a13ba23dc47b02bd200e0118147076e200a23dc47b13d9242e1fc806720b91e0687a822489cf013c007908307f20fd401284e710e21b6c62244e79ece323c6c9851705f6277438f8d16809f03fc02784e71ba6139c027878111c703fc724478189ce013c07f8e8b009e03fc27388e31cb601941178e6b0f023a3a471c04f01fe139c0818e89092216c47468e6b1d1e04bc74885150d3a0bec3bf48198a26019c1fc848a89cf013c2738819118303fc6e6481989ce013c07f8b610b42002c4bc84e7009e03fc6ec804f09ce270447644e7809e139c07f8e4f09ce013c07f881889cf03fc273486b8c560124063819e8a33136444a44e790d61244273886b09221464485804f1d291fce3f9862490d7040c02788e30a33040c4c3886b1182146402f89da8a3321ac4608519009e08bc73687811d31276e0278d630db639b2435c103009e16840058b9309de013c4cf80670a32013c4cf8103110e39ba28cc0ff009e146447689090b621684005886b16c213ba484c0ff1b9d146602785191212270e07f8e4e937703fc721490981fe14640278909092224dc21189bb11463a524ddc04f0a322094484c10311c5146607f8519009e20664678491126e108c40c89f71c9520660278825119d14661c289090922230449b85190c3216d421c87c31182013c4828e6d10323a644388d630042319228cc04f070a1462484c04f122a242424a89e3133e019c1fc90e109161e6428b876902063a841eb84231d3e250c1d549b3804239bc74f887118cd24260818908933f040c749497989de37520c1c6d7030525ae2d184d90cb114662d085190b6226cc74b45198016146472e49138922242e49b84231145230624889ea915f0acc2f048a1896642aa412c49109cd012616584d9031207f402481408f8712444574519970613ba222c1031ae9013e081804e87eb0edc01190ba824b12543e440bb80ee25aa027c04f07ea0454092851900d202ec2228f6107f21f0c6478825092a27dc24584230f7a0eac27c83bf1d8e145c7b3884d905a1f4c2b884de904b0fd409285190176381a272c06909c902ee1fa80bb104a21342e38db8909b209405d806907ea1f0c2e38c4510e236f2412c3f5009e02ec36e8d848f87008c36c40bb80d20fd401280bb0dd21b9c36c89bb20721ce477783fb032e34d44e181df02e902ee0128069009e0fd46fc8eb7032e260437386d90f3e242c24a838d07620eb41d584b301751e4e0ba8d348a33049402783f5070a146478389b31ead1466092804f07ea146403087c300c21e4a28cc04f07ea14643e18793933e209228cc04f07ea168401287930a32267c4a68979032e125437387c91386083465648258b8e36ca3e1cf2713ce36123c9c3f50b42002c3c985b1184613bc7dc479387ea013c1c285a1130a3c9a2e3c5a1173a095488b451980162f542778f26888b3c1c2d88f62824b013c1fa81151e3e3d342d88fa71f5204947ce80691c3e125445e90e113ee1f2401287990846328c6d48fd9104a45844608d2a824b0fd40278f1f088a018402d8da91a561684092444587ea013c78f85b11f52387c24a87c9194621c47d5404f8a32244c4ed806707ea1e4c2e383cf02060e1408a89f1088a3d8471989f3009e228469a404f820632d43e1804f109a2aca222c3f502061e4c48985c713b6019c4f883cf039e0e1408a85a107f227bc04f876d0fca008c22280730466106c11f86db1c0e3d8c0be822512aa0bcc17d818d1ece153455544458b46168436d8c8f1a2e08bc11182250bbe091c17982fb0d3611147b386c90d2127c66c98db9110f27bc44349db87ea1e4c48985c702063bbc03489ef0eba1db44c78ec68b8f040c0e780c11dbe387c69583fb1f4e3f84385870d0eb21e643f285c70715260e0a389f12165146630c81cf0a31244e1fa810313061e4c4898db30db63d5a4c1c3f502061e4c4c181cf0182387c695805902fa040c1fa8793039e03046958fa7080a08cc0418f4d0e161c343ac876d131d260e76f89f51ae91e4e50389db13ca00943c9805f0dd21ce481c819702060fd44dd83fb1a6a05d411489831ec105d61f9805f000e002c0ba4a09845e088a4edc10307ea276c7db882f1ead276e503810313b51e4e503810307ea16840058bb90f260fd40818a0713ca3bba503c10307ea3e9c4178f4c901f0fec40749f994c624424fbc7f11fe24382450c22d07f643943ae876d114105d604c809d01a605ec05b83d102e927d64f3894c8783133444a404f800e03a4618844503ee013c02583c10ba11116074800b1fda032422281b693e7008c1db8147040a200a4f8c725022127be1fc90e4938707f40fd82ab138527b621c87bc93d3111421983729197134c22287bc909b001c0058229045a34d415680e9109a0efc465474187f21e743d48741071527961fc89ba93af) (ReplayFast.packedGroup 6 0x24c61488868832b003c027903503291f360f981f5041608da25bc51113224382156c5cd052d031603280c4832b12dc1568de512620ab407f84b7009e002c7138dd31c3a26140ca87cd13562c5471049ab801e182c2d684b31c4a380c160865d0bd207fa0cac06705f641cc58e906d0f72108c0ca81971fb2353c60a83d292630ab425b8de5055a03fc25b804f001e002c7138dd312621f34305815e9263019417d851520e641b43dc8195032e3f646a783d3048e110406848a38c22057a156c8a3092203fc25b8e491dce24c476e8069163a1444211889309161ed43df900707f61e544c090b319f60e346b88c750f8a0ec42c282ac9263228c25b804f001e17342d686111dc9228e07f8a17096e261424888930f6a1e541c790070f7e1ee4003800b1262241c03290b3135632ac7d28f551b62228c1fd825508463fb469849ab80ca0fcc7ec873905f6402c0bb8225135605ec114809d1a59285e24880ff096e013c007800b0b9a1fa42d684410c223a3c7da90730f7e241c6d749858a2a144c7d2493189223a1c40c8e8a922714547d244b788da12da446c9070cc51f0e151871703ea085411b8301057a0c3a25bc931022a013c007800b142e12dc1c48e2b143e1f0c4c0888c896f002c007804f022a285c4c289130cc6019425b8389130231546aa80471c1126165318de7143e1f0c223898494c7003c027903500d2298a533c48f11e1298e1c48deb131e3bea25bc5130046440c2ac87690f7e12da52ed04b07a5294e12383d2943311a41e64931871224c407f8ea492630e24527804f001e420c50f8423204a293c2e6893101fe3a52498c8a312622862527c0ff1bb1292e030917a9493009403189e4948f41ac80547e989220fb41f883f30a161fa2518c58b0b32137c4874597832e165a3f4c7e9112528be1fd8d18945b016c6664a278b2614ba511c19702f127d628990a50b3d24de28989dc91e323c449b49f187f642f24f2c51113bb1bcc85487ab16811f1e1fd822d183d1c06247870089771f1c25d49318a2201a483a88928f0f1e1c49849db8dea198a4e9c021192d170e28a85c29263123c7eb89309397144c7af49c1876245fa4c7c491143e23c62888423216120be07f8e9e88f703fc737444581fe3a621c4c04f071211ec1c4804f001e002c07f8a1687a701944784389820620bc1c48f57105e0e2422283d3143e1f0c22380ff1cda241c6c8438993960e22417c44507a60e2436d898f0f86214c0818db301fe20bc4cf498f888a0e2444dc6f50ebe01944c748538f3e1eac4f84445809e111423d8852888b040c22248538712226c222c9c110a63ba44f284450db63b1a4e0c85307a61f0c50f8423088e12444fb8985930235ca429c8cf07a612444ec8a1487a7040c4c28e0710a626141e989c11c09228680488a093930bec8a4498593a60e240e78385110e26144e449d38712221c2e689c98712284c41786db1aa10f4e6f083d311820e240058887105e379c2758d4687a737a42e685cb1bce0f4c6f849c588761ef2096c05f004a065c09686ec9137073c44d4853870a0e240e7885287a714441e9488780d2221a4ccc69b0cf5209602f8025032e271437643d387f2209421183d30f421e9c3ca90070716443423a482587561ef41d884b320360e2a383c0ff1ba1139e07f8e528713139c1c4882507121c1c4ee412d8e5a04b244dc38510a717344c247078712139c41287068fb7154c2cd470787121c1c0058b6b09dd1c1e1c289988713139c3ed83890e0e214c4e48007009e1eb41fc800b070a274c625889b041201a4614809f170200843cc876907ae108c4ed862b1bdd276e4c38d4493a7001c02787ad07f2002c1c284911136082454f84b311fa0eb4614890f0b1a40842828417156216dc55749c989ce1f6c4e0870690a7139c3ed8707071203fc6e888531c891c1e1c4804f000e002c1c287070f5a226c1048c2901fe284c632849105a21e7c63289871ac625d601089928e0f0e2407f8e6c8713013c003870713920fe44ba87ad0712276c625497587f2013c00389f4926719742f387bc87130fe402780070a2624cc4ba87a10f4e1e543f09007071212144e98b8118ad27d66f08067126625d485e8e0b0f4212143f089d293931c1c027800f000e38143d68de718a2019481a910307ea38c417d851513551eb64ff89f48e0f1c1c1fc849113911c1e027800700160e1450f8a231136080410684910e0e111c3d68c429447287c22387ad1b2128862e58f5e8fb71f6c48484e7092228841fc8819143e42f422380631ad528863ed89df81fe39723edca211bbe139c5108a2312ea1e9c80387db096622544ef8d48944737dc510c4e70922276450f84470f5a360a50fc491126d286607f8e54942f10e42e684ef0f7a16b4369858b0b32464a50ac0ff1c95284e07f8dd493a70a8c1aa89d303e92846007903493bb0f3c4ee4a0f8a2e0f62321c1fd04fa07ca13fc64304fe18fa356c6430c7e1ab42544a078b9e41124facac522c208348c881fd03e609a41a290c706d911ee007847a93e30fe403390e293d7431c01e49e3804632324eec00b16ce13bc6fb49db80d20fd24ccc5cd133121ae2aa842089cf21ac27349b380462a2a273c4e70206013c003800b070a3adc763889b04120834614894d07f2261c034809f1aea008463c4987888e)) (q (ReplayFast.packedGroup 6 0x48c07f81c70396172418b80ff0b32162c0e681cb07c605a443184db0e26030c00a801306ea0dac11d85930b3212a41b881cd03920d8c5f58b1f17c22db45e68491045a2a7c445c95900ee222a389c31702de142c5f58b4514ee42a21f1c953070203fc85f837506d6090407f837506c60c5c12c895307022d1458f83e307ce00421f1c38101fe07a41f1801083d307340e381c903d21c4c4b78a3900ea258a4b7c0a9015a27ea4a9c58b0b2614b4091c1c71666048c6084089839a07243518089012d04264a988d102122562070c06f01c125962e68d4692bb052c04d439b873612024adc5ed0d1d24ee01090a8920325bc08389009113256c4ae488387f625a20eec1dd02960dc40e683750396351c841800903e2086c847804c90c7071c0e58c1e8e9b306c5b9896917f507a60e681c703d21d34431807b10ea02d44414863839a071c0e48863016a217a3a6c1c7039201e40558077125d07a60f48077127507a60e681c9111201ec436414b8e9a052c0eec12f1a8d052e0a5874d06d60dd4665806b0481052e66d874d13fe0c5c608837f0296077481a8d7083bb16cc518414b829630441bf8cdb06d60dd4081861703ba0904651801905aa00440f4896499471d340fe81fb048e336c4ff85990b3a164c179827b1a8e2d644d384b1184e2d4c211850b203a2d3c80a8bb483bf40745b941dd8c2e040c608837f19b607740ef8d7682971d34608831719b6052c0e78229144a2cf45c88021194640641148223044a091c17981fb03b60b52651c5990b16137c3de86f30dde108c3d5876d194535de4b280109ae72cf4578812b16712596006896497c71c14373496592ca16b23a6c74d17c5307e161813a98070fcc60f49658b160dac2c983750b96090448985e49277071c0e48965015224ea3a6c36b06ea09043a6806b1ae51d3666d836b06ea09046a38c0322121d32601cd4719b6300c0ef910698070d8c0c78d47220e336c1b58375048200640e581cd0096002c5f38d470c2a08a42cc859d0b4216cc0f4890f079a180c1458823075617c417984230ca6300c38e83f917d935ce0e681c7088e032a6b8c58b0b2614ac2f24ca399460f6a6abc0211a933f945a34d478b16164c29885e49a8b1bbc56980211679024e04990569a5700945c34053839a072c85d800307621d5c8ba80528bc718342f14cfd840a2f3266ec36b06ea02241204a7780422bf20c3cb530fc612c2044ca770112061c04990db19b917962f280d699bb00440ca8bea981b01940308b3e94ef336c044809319ba0e143a685990b3a27fc0c383cd14ee00440ca8c0c99bb02240c3809321b5336e1b583750479332e0e681c7194f09540644ca3844a320628582f301ad319618180d6988701a460b4703839a072c3814a2ba0121ea45154c418c220a2a618c27104350d0e1a18302985f182c88f4c2b877a086a274c2ed09d130562a784aa9827163c1e54a89803a2d640fa8209151130260d081ff06960db2602c2a30b62064a5f2c3fb09152ece5d9815c97bf00745ac8a3b03e92f561a98b5309ee15bc2714bc985820682552c6b30d72147c2a88b528b8b138c2e2430d8c2e040c5e28581061a0a8c55282f6978b19b43a1850108fd2f0e12681fb04f230b25dfc6b317b62e0435b4bb98be2110c3674bb785d215ea5d9c4fd0a0611fa5d7c6110cae2cbc5cfc4fb0d812e6627b855106e5244e03685308f670d1c09f81b48eef0bfc411442988523b744898f9c885310a47d685171dbd10a628985111dcd092621482490eee1eca3fdc3450ff52e2e2d981f0811f11940478557083906ee30582a30375154e2a984aa970312845714b7d84962e62514c4931452400a162c25305892dde305828c96e30afc0fe4a2380be288a5b5cb6b16e2144c28a8f8696e33e3c28b8f8096d73b6c76a85111da52da65b38ebf1d6e144475a4b679e5e145c28a8f2696b300746044b579eb23cfc2028d149397272c7b38ec70a2e3d5a4e5c9cb0a2a144476249cb93963b3a5a9c61721b918e62ad8638969715242984b41854616c40f74b33820613441618142965f1844160865c92c30b644b082d48ce71854147882305be19cc1664b19962a3d047a284931c012c5658a912d1c0d2c5624a84911ec524a6494852e89c3138426f84f907552c2e16a8823034d233606488cd019915ee30b857a95df18441474ae583de07b42d18007051506ce07f81b2837706ec1464ae38c121202137c34504de0db256ec443175d2b160a38110898b13140b0813a957b0c443b8831295771824251847e8c7313dc31c45e38b96178a55bc54709ee159c1b94aa1954241e2558c05d07f60f62557c8d721360fc2553c2df05ca18fa550c3a5089e120254dd079074213dc55e4a99881e0e8254bc5151049203681c880c952b123c23944f3888213ca3e6c0190f99281e1c08a068a77173c29d45818c1e16020e2c5af0389030e00b80c286af18241ab453f8b9a14fa549c01320012a3e1bf8fdc8b7716ec3484987930e2b1c545c27918512a1e01d877a950309c4194824094ef10e41d54a738e4a043a4bdc06f04aa11044bd80d094db0c2403784ee94d301b4277415f8702057a531c01503e511ce3df879f08e50ebe1d78878946b0e0451a4a1f88760eaa275c06f09d5285e07f8e449357123c813499181fe395a4c2c0ff1ba5) (q (ReplayFast.packedGroup 6 0x3845cd407d81c2008417c807d15ee1c0c5c64285845a088a11ac38900210786070802f123e2e420b2c0e1005e2e440e681c9080e01b45c680bb15ee2e3c1848b3d004205940f090ba82cb038402f8b7e8177004c11a8122805f03840148b97039a07241e7814b005e02ec04d85cb0b3a164c51b8416817703845c380bb005e0f3c0a580e100522e5c0e3859d0b26172c0b28a37083226d20b2c285017600bc1e7814b01c200a45cb81cd038e07242ce85930b96095451b80cf0832108c4aa8b7f02ca1c72142c0bb005e0f3c0a580e100522e5c0e681c70b3a164c59e85cb146e106456a40bb81c2028e05d8b12805f0f3c6a34029839a0724070802f162618640148285014601b40a5809b1a8e00341b8836b0b3a164c154905521062e6a142c37106d64342051c0e1039a072404486a310c62e32017c0e1005e2cf448f80e116c200a41488b9101462e3424a880f16fd028e0708b9116fe01745b080290522028c285851301ae2e4c1798b53090a400c3918fd9044a02ee1188b94814703845c88b7f00ba2d8430c837100520dac1548073052216742c98b95083a0ffc40283d9090a22d43d0407f9fb2457a03ec0e100421c4a017c07d00ae00a430c80e106e20dac1548b61005e121424a8b8d05f220145bf83f302fa451c03f402f8052028c03e829101c22d8402b81cd038e07245bf802f02fa02cc42f40a380520a4405184850c32164c2cc84b105f2015c01740a3805218641b8836b055201f407081cd0392072c5b080a310da215c08388be814703840518b61017601f40e681c910de03845b08493092a2e4c5c682f7074e04ca051c07d014203840e681c901460a144378b61092612545c98b8d16a61aa4402428581c22d8405dc17d16fd028e03e80e1039a07240e5886d10ae22fc0838b6080fb038406a8af7005218641b8836b055227fc5c3402f81c20cec5b0402d80f22562014c61901c216640e381c90b260dd41b1802908a201f459e802f005a2c4c05181cf096202ec03b80d5127a2894054825912cd02ee07085990b262d842588858814703845c180e1005a2c4c0178451005218642cc81c90b262d84258829501762162016c029005e0a141f980e100fa2cf42288b8d0c3216640e681c70392164c036809b16c212c40d58123045221645c18af7052a427c4e6875d014600b2142c0e1171a2e441fc8b94805f038422880290c3216642ce8593005e2d8425884170e6100be22880e100522e3430c85990b26072c5b084b110b21cc41c78cdd0f3e1d7c1428b1300da1a8c0d5801317062bdc14a9185005e23fa142c0e116c2114430c85990b2600a4258885900fa2cf40e3805701aa1bcc69580a507c6289203ec45101c200a430c85990b3a164c03e807316c212c435a8731050a1062398c1c9039629d44c68105122d1ad60708029171a01f42fdc405172911460708029171a12545b0407d81c200a45c68b1300d62d840d58b83052a01f4142c309171d08d666e86a283570064044407d81c218640148b610b32164c2588b8d092a216403581cd0392072c47f814b0112026c00c801307e62e0c57b802f046900a6070807d167a00a4589801b00d60a144a7402980b60384039845116c206ac24281cd0392072c5bf900302fa1c9443288d30eb61bb401488bb0bf511460708b6106d60dd414a8b830b66007412081f485bb0c245c8407d81c22d8405082f905ba114414a8b830b6600740fa828504522c4c5bf817d01c2000c384807d01aa17ee5128b8688a3028416e82f9035612140708b6108a20cec58945c9917608b4878445181c20a145c180e105f22dfc35f8b948677000c390900316fd0a1600d81c9039a101c2d9814b03e906ae0708b6111322e4c14281aa85f303840e681cb0042254a16ec0e1167a07340e480570b92101c58942858c32072416a857b05ee2d4c17c82dd050a187c085862113510a160e481cb050a186c48042dd86d6164c34386b4835703845b08451039623fc0e389cd0bf6216444c8b9306fa186430b82d50af60bdc5a98a6f05f2142c0b78a7d14f2159419d82dd09ea06ac3a8873102a600a401780030de61d5c3d59185170616cc40285ad07e60f841ec8b9088a3038444c8b9316c218640e4859303960a545c182d50af60bdc5a982f908a2258c08289210c3a248a4b1c99b0c3a2672228c68708a117ee0708b6111322e4c0e581cd12de030c57b885901aa2c4c00d837d0bf60a545c18617020616cc6bb81f48bf703845b0896f039607340618af711322e4c30c859906e2216433781c70392273447f80a9005e2e6c53585fb0c1e133483b8658913303845b086190b3207342c981cb08da124c255896310b222644a9c95315ed230e1d881329133124c07081cd03920354589840711862dfa42cc1cd0392072c44c886f020a21624b1c5930c32166423684ab01c22d842498b3d12c62dfc0708af71186247e184896e918711b4070858b039a164c0e58b910a5a144c40f88c30052247a4b7c0e1171d258e07081cd0396254e0618b8e90c7101c0a54713944a34aa2e4c0e1167a018c5c843e3852a273218bc0e1175a2d244128b8c83c3038457b83b7171905a60708ad3171d036603985990b3a006c06c4123839a0724009809681c30c5c070819d17e5038607f80e101ae071c0e581e081c307340e3895301c2) (ReplayFast.packedGroup 6 0x65c1208046805b046c015807f005a04941958315000a121402b8029004a1bcc3cf81cd03960e341d8804d02fd0496016802902360094015805706e20dac1ba836317761bcc3df812516c612442384125896627b45d8411b805a046c59f83091761046e015807f005a00a40e681c7037a07241ba8363039604940378ae1035607a416e811b167209640be886f11b624f44c689670292051c0cd84010806097c0c542dd8b32164c254411b805203842cc858b038e07240e58b3902fa236c49e8119023625dc4cb82c109bd07a601f8b388357173c070852907d206ac2948439025e2f520d5c4391b1d0496016807f0b9e0fb421c802d03c22d32044c60d165e0b04477402b80fe00b401583e3162e00a41b8836b06ea0d8c48387bf0112142c2948b2b11262c3a044c0d705e61854092402b805a01fc2e7806d0112048c1f685990b3a0f340158439219d00b60e681c9005a06ac4ae8b16835700b40f481ab07f62ed20f4c05d176906ae0168029039a071c0f4814b030e011c08b86f30dd21eac7ec8bb522ca108c5de81ab019d011e02382dc830f07240e5818711b107a6014802d167e009437986e90f563f640a58bb522ca108c5de81e9035708c45604187839a072c47c807510a902be0cb817319020982023c1cd038e0724023893900ea21ea023c1cd038e072403d807910bd00b602380af005a052c0e4818716e630640be8405046225520c3c89f0eda22c43d5805901c207340e381c907f62ac48b2850b0a261d9c21180d7045a08c41798bd7184245ec1a985b10546070c12384b303ea0aac0f480cf002a35ca016c14b015e011c2cc85930962061c2cc8593096201640e681c916e6306c3a6817d092a00b4437418791621eac02c83fb1562142c2898b5316ea25a461140af808e0dc40e681c906d60dd41b181ab029602bc04d86e9164e3f64112818720be08bc59641878dd23f6411382470de61eac0e681c9013601fc0e38187161a033c21187f11659061e01485990b26209428585130b962ca41c18186883b19bc32a41ab808e0bcc06b816f0de61eac28581cd0392052c04d8b271ff20fe45964053840a075a023c029039a072401184510296026c0d58053008e2c7c5928aed13fe1072023c2f3038e07241fd87a30052008c116823117da2c1c4ff804717a106ae0e681c90296026c014802303962c9c5818be713fe2f4c11682dd022e06aa029c1cd0392052c04d80010bca2c7c1fd805304622fb22f2c4511996114401480230bca27fc4c38b008bcb07340e4814b013600a401180010bca2bb457d83fb045a014a2f2c00508a207340e5804d130e422220ec1cd0392052c04d837106d60dd41b18b2d083a417a228c029004a2d54014802500462bc45a289ff16862d345a7841d9136214a203c023004a2bc21f1c1e116190cee28b882482cb0dac1b1816483c301bc60e4169832e2d2203fc07f0052162c0e681c90b2605a40f08b2301361794489822902de048c11290f515fd07860f08d46835706ac42842f9839a071c379917b0f56091c1ed8423019d0b760e681c7039226d4497807710e902d605a917a83c300a40b4807f030a2d24012805b22f6091c0f0843917f105a60b48d4680a700a40e381cb044a23e44da80530ed908ee02d822d21e224420d5c1c90396234403b88f882d305a402d807f005208ec17c807f02d2061411d82dd087206aa16ec33b0b9a162c2c983e905ba14ba19dc05b00520be6012917a8477091c0c2816900fe0dac1b1823b03c20b740b2c30302c90b761b5836306060b645a282c116b5078602d8029004a07840f4423b80fe05a402d8029087206ac01286ef0eda08941188c0e835706145a6416980fe06ac0b48b0d164a0c246a341698052162c0e681c90b26026c2f289130452052c0b780bb02d20c243c08af082d3162c2f28593122602ec0b78b0102d222120d5c029004a018403f81cd0392351c0d5809b03c308a48a441ab8b9a06aa092c06100520094377876d0b9a2c7c1128381165a08bc58d89ff15da16b458785b1024a2cc20d5c1ab08722c920d5c02907d2142c4128b1680ff0bcc06b81ab0b16164c489853103a201bc1f382f302ca0b5406b816f0a1600a403f82fb166a2d74130817d16f501fe1488029162e2cfc012807f17460a8c5b18bc112d210145de407f86d60dd40e7822d047607640f48759048e01fa0d5c1ab03a32eb417d8c0683570bcc0e4816505aa07341ba81d1013606ac19041d185e607842c5859301ae14c416e8bb10b9a074216ec2f3038e035c0b7850b0052073417d8b7b166a05f41308ca716b909860128197227907865d482fb17e9036686780d882cb035c2c58a2680fb1bcc54a4053822e1bba017c80d0dd100a601480e1172200bc1f981cd0392052c04d8b1307fe2e52014c05300fa03840148b97014716bc0af407d81c200a43058b9680a703840298b13005e17ec5c6405380a600bc1f980e1039a072403687470246026c5c18af704522e3c1848d450eba2d1a029c0e116fe2e3c02f806705ba2cf2017c0e102ca17f4070802f172217340708165162600bc5c8859d0b26078459e8261171a028c54e8af705f2014c03e8b8f000a10e421083ec85f303840178b91070200a45cb8b830b620a5c17c40a381c20594051426181c200a45cb85af005e2e441c0826085f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb206cc0290f7a15a447e847f0c7614e206bc51102a902ee1618aee816b01bc07340af85c60582044c3bd0dbd011e2d987ea80631bcc3d580b507b500b617981768057005c51a4029805200b4608402980560df42c58593005216cc02385ad0062035c057880507c20222057c02d005600a401880d701c216cc1be80470b5a162c2c9832f0f7a0f94044d1070a6100c6014802b0b660d8c1b58030808f185430b81648063441c18140298b1603842cc802d0062137c0e5802b039a030c1b8837506c6011c1668217011202bc01481c703961f02044c37506e2085c01480af0112049c09088de815f33f457e40898052071c0e588f5023226ba023c58b01c21664016803109be164c02380d713da14b2023c02d0b1603842cc803109be1ef40e5802b039a030c1ba877b0bda0dc410e81fd075a059430a837d06d6164c14085cb032228dc1cb86b900221a3c1f3852c806300c44b2861700560df41b8836b008e0914154404780620dac1b180ae8063185c01581cb039a030c01680e106e20dac2c9837506c600c45a984a3055215ec16685cb03221dec1ca86b912b60eaa018c1030c2e00ac016859906e20dac29480310b421a343428b0b0552128c336863c806314a428581030c2e00ac0e581cd018600b41be80e106e20dac1ba8363043a16b451b82a905aa15ec179868b05560b340fd803108ee0e541d64031848e1674014847f096620b436e8423203a2ed439b8b4e805b00ac2cc837106d6184405d8047020600b42668353157600c415482d50d161072018c02b099a040c1a9808901c616cc00e814b006207c2016c0bb0b9602ec023802d00560df42ce87d3210500b6015861101c6040c01480e10b320dc41b5859d06ea0d8c211812f005a1b1406c8a3704320aa4285816f157a19cc2bd860309660bcc15585f1048e077c1a8812b15f9038e29480d8808f02ec015837d01c216642c5859d01c6173c84186c5146e011c41640e38176162c2c9852d01b300ac1be836b0b26420c2f185af0d7102ee1b5836318ca00ac1be80bb0b16164c451853081770dac1b18c65005616cc2d7858b06e20dac2c983630a5e0aa4057c30305a901fe0fb85f0808f2af421c84dc807f001c1cd403180560dc41ba84cd18560eb2016c02b0b660df42d685cd03b900ae02380e3005600b41f980290b3a164c210806d017600c41fa8af8806300b402385930b3a00ac210806d0176337406c8309015e038c1f990bb07621b9c39586e9207243a43518007005201fc01f8b39032e0eac08b8423006202da01fc3b1008e0c240168029028e045c0cb803f0a81045e1d88029221604a201fc485008e0c24015803f15c60f741d5407f80560fcc0718047005a33742ce8593084201b405d80d9061202bc87484850dce1cac351800700522bcc57889690922065c03f8b09160a041c3048129096611fa06cc047005600b466e859d0b26108403680bb01b21a8a086c14721661c9408640e380ca011c5d88309181902be2038028808f16742c98417005500b6023802d00ca2eb2023c02b005216742c98023004a2f845fc8aff169227fc1848cdb0832004c03586a2805b00ac2ce8593082e2eb40238423005a142c06b836b06c60c0c2e783f100da01bc0578b22808f164c2ce802b0842011c5fd811701c62eb208bc4410301038e0238bfb0dd23f64016850b01ae0bcc0148b49032e449c5ff806d0052071c0e586a30032004c5b78bcf15fe051c11788e0808f00ac1f98c16805b00ac1f98029022e2c8c0168b4900d6011c5fd814b03021a8c211801315fe008c071816f0245038e0148117164600b45a4806b0056011c0a586a300262bfc0118b6f028e06042118bfb07e6071c0e481cb11d223745d681630ab21eac1ea4047822e2c8c0168b4900d6046c02385cf01c5046e0168b49022e2c8c035802b039a071c0d2402d805a2ff4050811b0052009401583f317f6018c7ff411b862e0bcc0e8852901ad045e2c9859d005601cc210404783a2061418b402d805a2eb402c8047015f046c5a440478b261674015802d00e602bc20c402d964600b408b8047029605240928bac829300a43518bad00d605a2092cb230052045c0238197169201ac0168bfb00ce00ac1f981cd038e004c0658aff0846008c091cffd07a9045e2c9802d08da162c296404788da045a016cb23008e11b401681178392071c4a081cb11d216642c98b6f0952041c506402d815e2d240168028815f0c245fc404780560f7402381811691011e01583dd02de00a401290a909661ef45fc402b805200ac0578bad008e08a408b8b4900be00940928b2300da1d1c0918bcf1a922bfa092c02b022e2d245d6805f023701fc0be8b6e822f07840574047805602bc5d68029008e065c0f08b48815f00ac01481cd0392072c0a5809b008e2c8c0578117030e049403b807b10a102be057850b005607340e4814b01362c8c5d68bfb120a1eac7fc83ff17fd02be01581cd039202bc5a4814b01362c8c0238bfb175a019c01480d705e6046c0b38125022e1bbc3b6822504622ffa092c1cd0392072c0c388d100f2213a08dc0d705e600a40e681c903960be408b818711ba01dc42d40af80562eb401481970296011e01581cd0392026c0238b2280ff00a401286ed0e7602ba016c197175900ae08d837506d600ac0398029005a) (ReplayFast.packedGroup 6 0x391448584b31622213c737485180da05fc735484f899a39d2408c37f1cd5203e1fd8bc6887b161c2e6843c901b01ac07488cc8cff19fc0fa4407857e068420380e08ff7018450447b181961ec406647f780160014137c5af04dd05060dc8140843307fc10c47eb8a5e0fa221ec43d17411a1e3438bda8fa7040430b82bf0f9b1f0414544dd8b0e165426e43a988660ee41d447c38af61f0637282d88f67128c571442b885640b23c0cc2f22ba3012372c3190ca20684372474d80de0612319c74d088218ca3b7c48309021d9e263849f01c5171e2e386dc8de3124c14a86f08ea30fe47fb83d88e9b17344bd46e5a18e038231dc6e507b10f7e00585a308fe131c240863b07be14743a3c3b901c51d1622d846901951cc6155812c8e5b168c32c8631051510be21783ec807f16bc2518609073a00fc83c41298e5a04a2395cbe300690dd622183748e4700140bf471998ee0fe463d471389b227b2381c1a101c11b0e2b385308c8f094c45c834903fd18e68a290630adb3004252cb9d01c10f9e8a282c103860ca60ff800915510a0e081802885030e0485f41e78c260e0c81941e5859a082407041c786c20ae410d40098d764514123834d03ce0bcc2f685e9049a038420182ff0636002414182c1050211440fb86d10d9e120c0f687bd0b0616140028019038e0ca2004c1e7069a451412680e106360c7c2018aad063a0bfc12a85ed05e6091c35d81cf0af600240fa85a30b6616c4145800b009e1b0c31c8b6b034e106c0f287bd096612941f38f951a4e1c7c7c343e7809e19f43bc83e71016223c64d806915a512967cc87791f1507965b58ed11efe1c741844009a28a079c1268403069a038418d8ae50af617a455682ff0bda0bcc12386bb000a002400e801903ca409436782f50b0e0fc4613832988521c743b78fb483cf0d348a2824d01c20a7c0f3861518020a240fb856d02ca0ca438941e7869a451412680e1053e17a412a85ed094a06a4144828d058207dc368856d00161b3c3de81650b0616142b581c703cd12961a69145049a038414f82d50bd217b412386bb0b46182c308818b0d9e160c2c385850ae215ac3de871903ee0a1c00588790956191c25284290e3a1c0c0ca8fb506123b7a38cd145049a03843de829f03160b541238b5908420fa438c871d80d201944e7471988523ed41848ee48e073b441848f7e83cf2d6416a81e7051a2ae402784290e051c4e2f482550bda0b54362861518022a0c36382890d2e003c27081f70a1640d43de8b59009e1c0e68f8e111da239e46ce832b80b60caa2b6c007229d0cc63de902d0661031e2b687030a5e069c03780c70a920fb2381c56d22a90f7e002839f07be0eaa365c4cd0d6b120c354c47f0f7a23f42b485472042038a351c5a712651a3e2b4845901c51a362b781dc8d170cf40fa81f305c20492342c5b30f5919ce20781e08cdb173c51b45039766140c2e88bb684b30d741b482588c7316841f683f1225e15242f782f50d961a2c2974637803a16cc3fb81f10522080456289b3090a230a31ac60f090211fc28e84bf01c5180636285cb205e2e84300912e824f0eac1d68459024d17f676e806d19f517ee2de86228bcb17cc2cec5390bdd166628591048a1b101411990b4833f3ddc7c684d90c56168c7a082cb0a1a067a06cc5a301b2120a2c9c529090109ee2d185a104f618da2c8d03f1665162e1368c0a88ab0d3c22a427984f20b8407045898d8a172c2f8457986021a641a4828e8ab30ef41d5454184da03e229dc5af0c12433229cc34d0d9d14161b086ce89df127c5a944c9957e095432988b8896310e4816849f0936142407144a5874a20441ce446b863e0382014c029185d041e23588f7020e2902235c10b020a23ea1a8c35119ea08c475c44558af206da228c2c105e9113e2a7846101c510c620e8f210462342220ec22f045a34b220cc60f0992120a203c1ff06960d740d090c708060a3c30581fd0276050c27e82a9041a0582201c319067e0382200c1f503e60a1c1fec63502490f9e7ba894518521a745688a5f0baa2ad21f1c01d03f607f45ac8b8b068a07a21eec82d07490cc680981bd06610f56282845b01c50f2634c89ca873715c42f7439788d617ba1bdc56f0ae217da1bac43101c5053e116814e86e71ecc0dc43719bf608c466b427584ea17ca1b6c76d0e7a05da1b5ce17115238ca1b1c22d1a310d46116822f1a0105661748158865f1e7c3af87991fb2015411689f8865705f413040af827a050c28180ae862f01a402d8d14862b15b42b9835286130bec3b74211841e084407041518c1a172c0a842f98ade0e8422c81dc85bb11fc3a2848284df18242518217842e11fa12fc45b08ce40ba11bc52101c506ee147828b0ca20c640704029805206ea10bc029154107a601489ea83bf00a43fd41dd80522a6a0e8c029151107360148b98839700a413741c9805218e20e3c029155d06f60148ab6835700a45ef41a5805230220cdc0290f85062e01487cc830f00a44f44185805214ea0c0c02914d105fe01484ee82df00a4252416980522d7a0b3c02908a90596014823682c700a438c414b8052113a0a4c02920d1049e01483fc824b00a451d41238052252a090c029079100f6014803c823700a42c841198052162208bc02906f5039e014909a81c700a41b940e18052)) (q (ReplayFast.packedGroup 6 0x98a30fc2771199187646e861d14b21884532461d8c3e187452d48dd948a290c30d8a40822708bc0328007052a427c3ae87590e4e1ea47ec83db07ae08940b683f31546044a46cc5130926037437885d713e91c563fd8715111922fe005817f1425223602f802522ed20564eb875c8ca7194c6af866b804a19aa131c493052a420444687b504021c8440a8262911b461456590808f8b103c25c44c38776130a0dac971036a15dc3de42f185da2fda0a0c5a309b227844b585190cba0bc436681408cd7008462f4653804a008c61e4625877a2c822f6c0670a2628aa29ac415073d0f9e005817f1dd50ca60128d788173124c8408625096614d2024c1030092013c76080b91e7a002c0bf8f3f0cd60f9c07f888d1cd1067e511873f0cc502e6024804f1e81012633583e7009e067c024865301fe0ca473e802501723e32194c8dd01fe19ac1f3804f0652257c21c805f1cf6144c47a8e7f11921a8474143298cd60f9c01287c501730b040ff824703fa2f24194866b07ce018407f85a3000e17b45978657074e13a43188a8d009a0a2406982f301721c5411347c58cd60f9c012804f08723b643f68f848df3015c3764653809e22fc3298247033e19ac1f3804f0df23b42329c04f121607fa1f8c5a10bee0dec32984e0833f108c024c049048e07fc16080ff0b42067c3de837b09c1067e0278f7c809319ac1f3819f00920fc44c087be87e319ac1f38025022a013c2d0800b11b212cc3de8f7d123e0fc428587c4923f19ac1f38025009e3dd40978f7f0a221f1646e896d0f89236602785a1001611d428583f116d6244c46c8ed092270eac3de84f9123e138412f884c8f8b3dec03085b11ef23c4480c87fa8093013c3e28049117f03fc73c4049809e22fc73d80491f091f160cf804f12261f1449080491db124860cf8913009e391a48fc5871099244e02780ff1cf23a0c0978e8511f7276c1e9419f809e23ec0cf8e7c91f7013c76a866b07ce00940278f77001605fc47d82f305f63e3c2dd8f8c91f7013c7bb800b02fe3e0433583e700c645ea47bc04f12e519ae33588f7009e23ec78883291ef923de2e3866a865345142d885a305820ca2335c04f0cd6040c7a0466b809e3b0402788f71e863cf47a38895088e232c28c84b30cd6444c58848fb91ee0f3c02781031226247c7a08ec100ce3d0c11788ef1e923d1c47d876d11fe089247dc913123e013c0818f411e8623dc7608f471196237407f870d0f523f842a288fb1a21247e36d8913839e23dc050804f1e7a03047688d1f00ce08b4559890b85823df2483cac3088e250a480c9190b623e4247fc2f30b7523ee211866a8fa31f444b647c5809e3b42335c3ab0f7a19ac3e284f9143123e61ff851a91ef23dc4f3804f11f123de0278f75009e03fc47b48f98b8e3cfa47bc6331e790f9e0278d8d009e040c6d088f71afe35bc6ce85a3001605fc6cf80690cc61bd41f38da491ef013c6b78d9d11a2367c0338da31b1a1a846d248f5a0ea25b2477c9db018923a6289896c91c3124c4c148df89260a54032822f213e03743ae87590e4e3f64089816d044905ae14a91850eba1c9c804849312da0d640898471023e05ac37748dd809e002c70888dd02fe384a46ec04f1c02013c70888dd1c36378c4bf86630dea38641608a5c91bb013c700804f025e38622ddc5a30b4216ea46dc007001624d21a0c341019123662898f7491a70fcc4fa45bb93c21b142dd815091a3002c0bf48bf917e0eaa461c025149522fe2d0800b0f7a0fc40a583ec8cd7002c3de866b0f6122ee28e80e2916b18fc322850122b922a6372828e898b13140a14137868e04da395c28d0d163102346c01721da0ef4110868d07550886110902c87eb01741fd83f48c6318c45cf414f80b6053a130c05f04c1140e011872a86db01941b641e585c20792084c6170a05041e08381088613019418445c980b61722451c2c1175d07462d981d0833716c40cd40dd8926037244dc067141d22660348a08838f0d7c0e345798c2a15e2142c05d05090ab61c082ac861b451418641ab8b6606aa29dc4a30a751a1600b86848b27184c2c948858702228a436c5cb15b9218e00d8a988f5b00543d64687863e1a1a347c5490d1d113e27f844e817703fc05d46ad8c0e1ab20cdc01903351d3e034901e8e57051c3954745800e002c06880cb0e8a218c8a844dd8cba195c3a784dd0ae613ec071474580161d148a94865a06a383a428c3ff00ba14447ff439790a208b41178cd082c710d41cb816281f303e4026485f88ba17da234c02511a9112627c846901c50e6e2b7839a82c7032c224885e81f3038c27e80f901ee09dc0b1437186e208b41178ce090c711941d0478d8232431225dc4bb0f19217e21a80e2807b0cfc01e485b8a92159c07147c18c2e040c3d586f50f421d5c1178ade8b03160416087c090b31b141a144e38ace138c2c6853090af0dfc16186110d4616b215ac2c7056a038214ec29d0542038242ac013151d214e2e7852907d1214666382311b0d165e02f8596909f1e7480487008907183c24144798a2a291c839436d818a0bec1b640dd81ba427a049c84f012639a2091c2e92251024e73585b310220b6c8238123082a024c73a864b179611e487640938b66411c16d83bd002a0044049808715d644a4026484f9ce239ac4288e6d07f2) (ReplayFast.packedGroup 6 0x16cc0488001004a008c05c80dd1e5502e601980490b6602e46c186dd1e0902e601980490b66168428988f51642108c1de87bd187631fc2648c86812300cc02485af0b6602447858091006601242d9881d1e09024604780490b661b7401980490b5e16cc0488d89103a360a048c037006601242d785b30172024479588f91a1902e602f808f006601242d785b30172124c49b8f2a81bb189464240c1832e017c0a38129216502e60cb808f022a06d4024800708da088401985af0b66002c0488f2b0a261e0c25983ad0f7a43b41c983bb072a166c1bc8a0c812311b401980490b6602442898b69025e3cb2048c05f1035023e01b8033009216bc2d985a31e4637d40818eb31e3e124c781808f1e3a144c47489f50f6e1ee41ff87af0e221ce46848f251b02288c5e482c1004a065c0ba82f30f95023e02485b3006637d40818f1f1e060454048808f004a18cc6c04091809216cc019800b0b4216bc7918df51d66040c78f8f0307de0fb4285842312da1edc3d787111e4a3604160904b1119023e01980490b6616bc79184931d6600dc1f98399072610342078d09031a05f444f898b0fca16e421885dc806f012401985b31bf6012401985b31e4200dc6c386dd1e1100de02480330b66013c48c80ff020639844638f31092601242d98033004a3c84005881f02fe3ca2019c0490b5e00cc01b806101fe040c0488ee11c423a2c7d78fa7004a124c04786ef0006207c3ae87210f8a3e7a048c03700c200cc02485af017208bc01b8061014200cc2d185a1012226146f28e03032e104462786470366037414880c103fa1784144821105fe049418f8e27020f1a744df40dd806e00cc0488e03045e03740ff81fd048e08043fd901103a5037601980c185823892048c22f006e018401982950182024447140c1852a08bc08180ff006e018401988df1d1202460128fe2806f00cc01b8d4f1c061e3c7124037806601242d980c1006e040c2d78091011e3ebc05ccf510d423eca047c033083a0a540478fe281233e9c7a686a11f55023e019841d213e1d748048727052a124c04790810222047c471408f852a237c24988691a5900de032805b19f500ce01b800b011e00cc0bf8de68067023c01b800b006605fc50a4033811e00dc02485af07ce00cc117808f012200dc024800b0926098c14a909f0eba1c9c562817f18ed023e019822f012200dc07f80490b5e023c4608e5101ba0a5484f85110eba1d6c72a90090fb202e4729408f80d200cc0488037009210440478c4b077a43b41d584b3084629846f88de1025e37ba047c069012200cc2088037009216bc0478c7104c63b2a047c0690066104401b81a3058231f403483cf011e0122048c0370066040c02488cf1bd223444a68069082231e40478ec6806f00cc1178065006e040c07f80490b5e168404884230f7a0eac1de810711da3a74633909f0eba3fa46b28e9f099211ea083c0330206104464781a3058232e2048c8d10066019401b8103009216bc08381131c6a10440484113820e00cc032803702060124089841118a60ef45618d530e2a091c70381ff058238da089c8d1006608bc03280370206427c3ac8fd9044a031417981131f7a16ec7dd4113852a041c0198065006e040c02485b30226104435f83bd191e009436e8c44820f2344019822f00ca00dc08180ff009216bc4768e9d133e427c3ae87590f523f643c483db044a3a8428582f302a23a7a048ccb71ec6023e1de808f21d900de005817f006600dc46f822f00ca03fc02485af01223a5c4778eab1d52041c09a8c6b077a023c7394135812201242d78033006e237c07f8e97045e23bc7558ea900ca040c10288ff0dd5041e02484c30b5e2af2048c033006e237c03280490b5e02443de90ed0822108c65884470a2618846234091806601942088033006e237c03280490206001c11080ff0b5e02441c983bd07760e541d38c93109a0f7436881a2812300cc01b88df00ca01242d7804f0756108c048808f164232c2048cf5b1586144c310893e811f00cc11780490206001c11080ff03460b0413e8135212a01342c69021073e114c048808f020d00de024803709720ef41d5842300662c8445f88d11586354438a82471c0a07fc1608e2e897300cc11788d118a223bc62d8c4d025e316201bc065006600dc5bc875d0bda22fa01bc411006701242d98007001600cc6f58a4f12fa019425c83b107260ef462a820500462b4c373875d0e0a2d1c01b82290f9e0dc225cc8d1164238aa019c103009200cc25c88f71dde098c63d44b9806603fc02485af0abe12e4751826318d112e6005817f009216bc019855f0b661e4c1c983bd195e32f4289849302d6198c06e8c9104021ca43af8981158e12e41cb4793809216bc019855f00ca0eb41d584b308462b0c3c98263210232bc2898ada8f273efc6e085130c4300943a7455f8066040c07f80490b5e3f1c74d8cb500ca0a541de83ab084623447db8ac31b7200940cb86e70dd23f8c46a8c430e221ce411487928067040c07f80490b5e18840198fc71d36019441340338c4203fc02485af0b4623747518205028e008c03286e715a6157c382875d052226cc0198b4712220ec406982291a7a0eb446d84b321f60a2246ec62101fe002c10287d102d6144c0bf8e948c43040c47b89c3106e3bba131d0ed0966))) (q (q (ReplayFast.packedGroup 6 0x5fc02a8fdf1d7242d486c829104023b240fe86470182013a052c43907560e0402285cd0c0e16b44a181810fc608fc336861913da13e40bf80550ce229b40a78027077e2e8411b8bdd0a422aac1f482f307e6155c05284b9120225cc70b8da3045a3f7c0be870b125e255c05986e8814b15d4112876d0eca1c343f085df0bba34941c3808304ce115c08e88170df6039437780a5014e26da0a7c43907560e0402285cd0c0e16b44a181810fc608fc33689ed09f212cc0bf805514da0f345ec858f08ce214c1f4818d0be617bc28582f50d02091c59b814f1f12348c76a8e1504620e4a0a7c36b193e171c4968d6f19f200840a745c7847e42a40108cc91a9a0e5c1c9c17d11121e8a1b5cda31276327211bc0e30842159c1f4404588720eac4f684f90b9a281c022842b07262e841f486c7046d011621c83ab13da13e446880450b26410c429404588720eac503894313da12cc0bf805507620604022836b1f260e2c3cd8fc913563f421b5c3ab07620daa2ddc8eb07150dae1b585c70bda16ec2f08e191f2e420411880830e1e1efa2f6cce5153e34922f0c5bb02fa38622e3cdef153e3b622ddc38b0f36401c54f89a51c790dae69c8f8d1c6e3bcc7e6849504621a9a022c439075627b427c84b302fe01541d881810b9a29b41f983e90a16149c29080e308ce0efc12f85f3048e011469c8d250c4e3502022c36b080a327c2028da51db20114010889f0ed90dae2dd836b0b8e0e343cd900708de3f222e3cf89212e368a1b5c36b0b8e3e242498f908b8f124441045bb993a32d43138cbc8b37460c02241e99fb2088a0c7c1e9031d0ebe85a822f045a34d21c8c3ab07220eba2bac231045e341a1d7c3ab08c2153c210439b887217341cd856b075d157e7d68f670abe3a8402d85750402244440a8a6d1b7d15d6536822d03f6091c02d82230eda275c6df455f845a016c15f8ab284eb422c13a8240881701a4205455b8412082c070411f80b63f9408f4541845a016c3af8a70829303fc15f8148894f0fe42ef43d5871e42dc3cc82911fb22eac16a42b583b242dc3ae84850f5244cc5a94297a0f230541d0407b802a07c203cc07b10de01e44c6407b80ea01ec45940dd973a0eb43de89e106fe16c4302829701ba179c15a8655054e19941ea890f0d5e129c32244ed80de078405a84410a9203440d7852e85b3040c3a6420f8b42185416c827b21f104c609880c8817b043c26482c11a1e12e405e810f0582000419885a3045e33c457380251a5e171c66940bd817a00042d280550022005c0328cf8817b02f40fd820f0402043c15c84b909920b0419880010b4a0e142da829d16ee0bcc687847b00aa01840328011198a00ec466447b845e1baa05ec10f03ee2b1c08782c119a60cc408782c1000202f467885a3051a0bcc12388c2817b043c15c80bd049a0a7205ec5a5000202f40088017099216d205ec10f03ee0abc198847b000a17443aa8595017a1502264c10f055e0cc400085a309da458410680150992156c14f81df0ea9156e5568949051914de146828f12c20b7c1ae82a8897312e468c453386be06e2276c0010b4a430a264d161041a11ea25cc1111a7d12d614e804e88f70014028804b017a09b434a432582062a94192877688d705442f182ff154910de368843684f316840708bc3049a07ec13c8bb8886f15d43de441d892641c2206c2c302810fde3da89c115b5036600080d887cf0bec41240d9899a0362069c0d301350f6e1fd8069072a4394100876d03f6091c142439580d20fec39a891086f3004c1404331857e043a172c18d0a9a2e02149c1030c2e11fc2bd864105ca19345e240918b4a168c0ce82c30121084637486f30ed2074e3cf914a837722a414541b3867e11aa0bac72902fa1af4458416786c2187a09ac21103f504a62d88a84812f025404b82291805047e0a78a571221044e2d185a115e90446160810f834200042d181bb218e0a2a06ec53703fd030621c8bc281231b1418990830c62195a047c3ff1189013e3bb908d055e0382024c615051e1a5c146832505be038201bc001000e002c207901310c600dc27682db20420ee421d84370fb6038a01bc00102ce0f9419840338002002c8098863215a156c27f843f01c5000e24e84bf08f9000600180490b6600cc00080ff1cb5000e005817f0006000401980490b66013c4dd891513be2c841de80370dba03fc4648c5d1aba124c010881e806f000401980490b662642001c001006601242d98908800300cc00080490b66023c005817f1bee377c6fc85ed0eda37f46f982c1025e29746ff4001811e00cc02485af0b6600040818ebb1d6e124c0488eb5000631bc1de83ab1586108c6b58063163a3af4757812f1d7d000e02485b3000200cc0488eb50b5e3aec0818eb70046000c25985332101000e0a38023004e01242d980010066024475a85af1d76040c75b8493174a023c08a8037075a1ef444a839307760e5421181b51ad6056c4738063123a245c001898311ea12d41fb83ff0e420a4c3c2810e81730eec25e83ac800300cc0008103009216cc05c8d85011e16cc2e38f06817301242d980330002040c048808f004a02e421187bd075612cc1de80c1190502e602485b30066040c79980b9025e3c1a05ccf2716ce1d3a048c8d1011d0006047800b02fe023c01980490b5e) (ReplayFast.packedGroup 6 0x10e401685cd008a27b41d583b1096623443918a6d020e047431381cb8052372208ec045070a11b401684390b9a0e0408e83e907e60eac4f683b108c2189c210858309c22f2c0bfc9d51d55053e0128e76823b0114236802d023a14bc2b389ec823b0114236802d087217341c08583075627b41d884e10c4e2f2c7558d43065638fa072c04508da00b421c85cd14da03941f485d313da159c29785cd07d2142c25981070a9a11d411f87bf120a0474179814f1b8a33541cb84050f45053e0128e6719e6150473b411d8f7e24143dc8fd90e7201940bc80651fb608940588396820f0bec85587790f721aec7ec8a530bed0396022846d005a10e453683f301ca160c2c785550a9e0eac4f683b109c212cc1c285cd07022e840e586d10c920ab4320829107161e6c80390ab020e27540878d9a820f399c753850d19e5039621c80e5075613e44f640e5870a10e42e683ab13da118411b40a785f62a5a022c4390b9a01141c2810710f20fa403683ab13da118427c80a70a9e08da053c0e5029e10e42e6810707d221e41d5846113da01b402280a7070a00b4468838108422e842c186d1015a2f2c327811c81cb053c21c810710f20eac4f685cd07d211841d8806d008a029c0168a6d07020fcc1c28421174203942c18555075e02b414881cb0c9219020a7c439020e0eac4f685cd07d21184016871309aa02b2083c107087205fc03687230b9a0e040a78bcb0b6202945458350829f041c016817f014e27b42b3852f0b1e10e403687230b9a053c1338a8b06a220b42828c2886a307c455c827484cf00b405389ed0ace14bc2c7843911a217341c08713031b06342d1882d0da20472111c23104cd053e01680a713da159c21c88d10b9a0e042f780a50da2193c389811c824310142cd411d8296053a083c02d02fe011405389ed08720eac1d8806d11a2173409081070bf217bc05286d10c9e1b34147814b0605041e08382230abe08b41338eef1f8e0bec2e48e32820f3cc4685811d0462041a133c405020d088e69d8d371a6a33fc34e822f0bb603120e5c5b5031b2e8432785ac829f0eac27c84e1204a05a4368814f0bdd05a6308828f051621643608656829f0ac40e583f082970a3c18c828a8243029c01689ed0ace14bc2c788d1087217345d086d10c1626b414782a110b20bd208ecf31080a342a083c7ff0715039672f8d8513aa3ada052c02d087217342f985ef073614e2022c0a7008901d629188ba808b10e42e6807507d200b41f689ed0ace1fac2a3858f0a1601b402a80450e2602947c48f8f1a463b5411882fb044a1db439e900b1c29029621c85cd07d227b42b383ab005a1c8c1ee85390d9e17cc1b09064808b10e42e6807507d200b41f689ed0ace1fac2a3806d00aa01147508e7d1d3633bc7268559100a08c417d8c67014a397a03ac9ed008a10e403a8e7d01820eaa03ac3f3005a10e42e683ab02fe1c4c26a818108c2030402a8f891f1e348c76a823105f601d2022c045014f029c258872308720eac0bf89ed07be03041d240a7805a10e42e680a707da0fa403685230a3a0eac4f684f9099a08dc23385e4814f029c4f640ad815a2e82053c4390756131c0a5844f16a501d611287650fc22e8429c87de808b00b421c8a6d008a01d4053887900aa01b41d589ed01823b546d08f8f1a46065c17d8231044a1db439e817302fa3852060c1210ae210f2056c5390d9e17cc1b0912e814f10e40b48075808a00b421c85cd14da0fb41f4805500da142c03a8ed51b423e3c691819705f608c48284075887217341f4802d07da27b42b387eb0a96151c2a6858f022a138453685d300da0154391855912520f7440280f70b5e192411f80751976311463c8c37196e065c118810680eb01d46df8d75072e361417d80a5840a1baa03ac23f00ea065c77a8cff1de20d4406a869d112101d605380a510f627f449c8a05140601d430d8d36814f26e44de89bf10ea186c06a8d36814b17542eb8a0b10fe286c0568b65138d011601684390b9a29b47e58db9008a0fa428583e71ddd011621c85cd1f1210ac5d083ab13da15c4090402d91a210e42e6838103020eac0bf89ed0762015425980450fc6029405980a7005a0dc4060876d0f3a40241c583f3080a0fa480b8cde805b039424885cd07021f8c30385ad0c320ec408e822f01821db43b2873d0f3a1d5c1c581d907e61014148810b07d233fc285802d051904764818eb7080a08c40be85ba81cb17341c087e309660ec41c687990f363f6480380c1046208bc2388d0a818319b427c85cd044a088c17982470be6119c4398236814f029c02283810b9a181c2d681810cda02cc052843907561f8c4f684f9096605fc02a83b114da35546fd83711c6638247f7848501820fa428585270a4242a40718021077e3152060c3ab12860ec41f9846117b210842aa90b5122622bc14889890c8102ce0c088d10872164c1c88852814f06041c085cd008a181c2d684b9014a1f8c11f866d08720eac4f684f914da029c1f9885307d2149c2908753031a038c22483bf0166222c2488cb51dde36e406a817d10c102ce116807909223cc2053c1810702173402286070b5a12e405287e308720eac1d88a6d014e0d441cb822d13aa39841988f08814f0e042e680450c0e16b40c088d108720eac1d880a507161e6438584b90fc6)) (q (ReplayFast.packedGroup 6 0x27722a7c54f1daa039c06e8edf1d6e221c777454f829a1604073454d8002420a216c0ff0c2a0afc2168a82829b3b9406e8ebd029a039a2a3c3751785150607587b088e3059c3bd41c580d20fec11690e7044a11c415a414d9db2221c77c40e781ba3b3475780e7038a05342a08ecb1d9e1444764869d0de237822a0c0691d8616bc75782f91d9231c45bc875d056e2b4c72244ef844a1dac33b414d9d863b340e280e7029a3b1a0e2c0dd01ce3b3c7578ecd09de071229dc06914cd13be760851100d23b241fc822f0b821d420e2cec31d8e3b042828ec881cf3b0c07380dd1d9a3abc0e290991d9601a4764840d1c8a104463882631bc107167578ecd01ba3b047618ec900d20fe411789ef0eda1f9444c85dd048e17e42c440e79d9a3b1c0e280e71d8507167668ec10c1a3b240e28ec2829b040c0a640038c1e16342c28531000505360e584cd0c1e053423f849b0a724562073c1cb099a183c05c83ad11fa1ef41cd811909de039a29cc56b073514d6308842f05ed149e1be9082856f03fc15b4521892212da286c0690f764272282c389089d13664839106856f1364161872d10ad050626c818902820c4415b907e879713441e5445381b2079a0e2c4cd07121aa40a6403f894600fc0e2839d0ace2d2a194c4a315761ecc19486c285f3005c87683bd05f20eaa0e5c1cb06ad06360c6845289ff0fec02e90e489ab12cc8b34337845e01a41fc833688e30a442b043378f820f541ec84850a162d4a163c4cf066e040435442a780d208420e8c10f208904fe09d8b37027d03767628eed0582037476284711dda074410584e91db907460fe8ec481bb3b1426a84711dda1a1400e85b30c0a2fc427f82c70a0a156c15381d11dba18fc32680dc8a0b3b1423883e309a913fe762847109aa00745f882a3061e07fc19f81aa89d307fc30880090471049e09382d688e33bb426a8ec508e211b476e8343858218441be811103fa2f243469025043a0d9c86382ef06860a2226aced309aa3bb225ad06309691386088902489ab3b1423884d3832a132e30882c1037512c60d680c883bb005c1de81dc8957001c0eec3ad0442134c0ee440d89b2103442b449d802a00a223ecac50e4a1c843cd87b50e0111c62388edc85a3401416843cb86a60bdc1618b3306260f2a1b8c3830fee436a1a1c6570d120d0a1abc37106ae02e434787bc8397133426384bd0b5e128c19481cb01c511c677481030c2e1b2c77644698206185c26786a9066d119e30b87cc88c318b48ac44578af61a2c16a41c7854616c43058c2f116a071c15f81e5063e0a32227c60f0d9508d61bf8234887b12741df44398a3e2e021e2c0e306ea15f20c6c3c5031910be36283110a020e6a216c6e505150dce1f788d710d5061e25e8186827b0dcc09e41c98c1e12040e4848287e30ffc118806903aa1d74375870d0f52020c0b683d887db1c748bd43e9a07642721f3c4b3084629821efc069044d0f2e18a9158873719543b8865c82b705840ad82e307350f0e4e2843b00de11dc1f543bf8c1e18d4291848084cb0c7c13240e788b6039a0d7c101099606bc05743af8c2e040c35a439b82021e921cbc4ff09f20bda1c9c5830b0a12aa1c8c51d09dd0e362e683ed07de10b403a40fd87764084455403b84ee1194045803b01f90e1e0be836c86e3128c304847c86d700dc1a8c01b05010cbe00c8280865701bc3d88449075503be00b83c301de0132194c5af0c1221c42aa854b0a7508de07183cb046d099e25e84cf098e0ef411b80e301e613a406142378036127c29a41d38c062d9453d41cb87720e7422c902c81e303c4067418d8786038a0c0c76d0e1a3f7a0bfc7b101fa45441b0913a823b0bec1e990491445041e2e88bb702b9039665680d51b650306037842e814b1eac0e9404585f608da016c5cd087200b402283ab0e261ef426a80a508ce30a42828ba0808b060402285cd087200b4072810713da03041f483ab08c211b44688a6d070210842c185550a9e138408e818d09c104762e684b3023a0e045e5860517421aec36886490c820a440bf81cb046e349c6d384691e3508de28a8778839733e411b88d51d6105fe179828e823b3a1408e8e46818310e44f683ab0b9a03041f4410793da142c0728045005a10e42e68a6d096605fc2ac8475200e099c0838d270396386a133cd6f19f21be411bce47004a35ba0e5c10702fa369c1308e8482ff0114236802d0ace14bc2c7858d087213841d58a6d02fe194c1e6802d008a11b42b38723022224a20bfc04508da00b42e684390da60154259850b2151039601685cd0872011423689ed0da6015407283ab076212cc53683810396189c854817f08ea0fa43df856709c208dc5e583291ca108de1338d5b1ad633142a0823684cf00946738e430a8239120e5c4390b9a142c1f4817f887200b42e6804508da27b436983ab07e603941d88a6d02fe015485d838b0396391411bc0251ad9072e0e580251ad60cbc66241cb9c860cbc673417f808a27b425983f30dfa00b42e6843908da1b4c02a80e507560ec453681cb02fe39442d887ad1c89072e21c838513da0eac2308c2482ff1bf485d80251af235b42d887ac823b145408340e5808a10e401685cd13da0eac1d884b311a21c8c53680e5023a142c28a83e907e61bf40e5817f11a21c8c014411d81ca) (ReplayFast.packedGroup 6 0xcae028850908760ebc613858f06550ad61fd8485056a2d4c148850b05aa0bcc3e343cd8dba0142149c29d09420a4a1cac2290c6d0d5e034806501b901ee109807a83031824028806f087613ac4e285a1098e0cac28e84a107d61554438415b930e0142091c3fb072a295c0c040d987f63fdc5584089a28e023a028c02d089e048c06c808900a20d5c74c4123879a03642d98089003a014430b810308ae085c1488123090a056c1ab8cb31c5e260c02f80dc88a7005414140d980a2036479f85051eb9036622983cd00a2036423485331d31114e1e6805108a6079c2e58f5d0002191c28745058a0a3d62299c62701b9143e8a2856c879b00b41e6844f80a2364402885811b6d0f3602883cd089d080e2878202899f46041e9444f8206113c7ae43cd80a211a408186170b020ebc0dd84b305560f3474c44cd85f645ea25ac4c90f5904f609e8460894f040c30b853688c30a2c0a582a906be0c0a21cc51705f61cda1eec35308c20bda1cdcc9f025638621abc60f099a0dfc1ab839b089d0dd605f811d848e145c08e4089899e268404442cd8206185c61782a30b620b5419e82cd06ce2efc55342c783e630c40fa415b86fe0ef416d80c300221194043915a827b0cf416683670605022608084cf011202e409e815b0a660582150c69d094d046e65f812b1c75014616383af097a185c08181bb00a2046c25a84390a8d046e081844f0c2e06ec1d784bd22ba0abc15c843702360da41508c2905aa0c7c45a86410b421284312411b889e2efc07082790c7a2f0c250837480a30b1c30b810303760abc15c837f00a240d408d856d0b69014630b82c7020606ec22782af05720aac1d784c7097a12cc23480690c3601445ce80e1053e1c6c5568bef1b4a3a0c70c8627025631ca028c2c7079e185c08181bb089e02fc324861b00d210dc1d784690c9e0f7474180510bd90f7625e81030c2e18cc37990ff0f561dbc206850b10b6407c1ec842307fe0f7400d874919d1193e163861702060ebc25e8469089e189c6d2805121fe1dbc206850b10b61954379901f0f56108c1ec83dd07fe006c669461b8c2e0b1c08181bb089e0abc15c83af098e12f4234864f173a038414f871b155a01a40818469089e186c2f680250cab008c624461b858e185c08181bb05560ebc2598469089e0f3c30d809f1c763a94324812b0e31193e1e782c7020611a422780bf0c92193c31388871cc9193e4438d8a826b038412681348c93040c234844f1b86189c75246339f261d2478c42c78206113c32782c71cea3664327863300d2009408186170c923dac3a48f0c8c6701a42348f6b0db218cc6cc464f88d2040c2278d991ee63b3419d8e748c6700943198e70829f053c6cd464d86b60b322f3c2530ab50f3609680be81b3133447e83ad01b21eb42f381cb00060f322f3c60f06fe03642d684cd075a22042f385eb0caa0c1c0fd46499e8e16cc0f346358b660be2319c3f91cea428436f8423076229441c5439b80021ef4261839a8c6300640144627875e1f0c259873083ab08bc0ea462586ea17ba274c2c109d1101e07f840688034514200457980ba220a255c001095510be306842e807f16bc01f426b86fe0742024c5790091023e02c808e82cf09ac0b3462180021d122c1c6110e55152e2c1854a881b126c3b3404fa0c6013a084c10302110ade15b840c8a870e0c86d4129870604a20b1c59502c510060878400837f06fc2a1403180c600c230fc0670a2e407a30dc3890421181e19d80be8a97152c0e68b528c0b3994643812b1bf917b663680211ad117968428c6086770bec19d4433886640b22f0c3971432131c3d845df81de038a2edc067017d15162a280be8bab144c05f4285845a0fec85b418180ce08b40c082848ba712444e845d1849e03822e4c0ed00950fde1fb88928b8f018c02b8d208b8345947f8838e8b77226411788e48b37000450840af815e11fa2c4c5cb0d8a217c2c443c58d6a12f426383c4841f1b1410782d486270b24189457d88ba112a2bac6c50c1a172c0a884bb8d22152c35c4427884e12ea2b8c6150e91157e16d855f208d158640f8485074a0fcc28d455f890a234a2a7c491091e38b208bc01b022e218a29ec05b19890246048908288170fcc24c40c183c211043004033881e030401943d580d208b41fd83d486e3005c1b842978582132c0fe8007060e0a5a0d1c2f10439053617c80e7800214f205fc14d081602fc07380dd00d2068a233c2010cf1053605f814d0686039a1cdc39b0bce16b21a1c581068507563ae876d03aa295c44c41a38582068c770440b817e0534073858106863aca14cc0ff099502fe05f8ee484cf0a544c140bf81ba02fc0a680e71dfe01a414c8ef308163bf423383bd04ce43b2233ceff0a223af463e82050fa237ba205ceff1de6144403485af0c160be40c88c7d0292394c1f3c02313b90a663e98103075e119c72980511bde12cc155812b18f9099e1f383aa817f3b940a680e7085a02fc06e82671d7a3bf46f782631d7a3be47298c7d0046102a133d099029902fe772854f029901460818467075e02e41be8017077a436c2e883ab009a014413b80bf04ce0a622a7cef3023702e408183af21fe1d9c08d42c78c260b1a0a6c14d01ce0b0406e80690a9e3ac40d18ed68a9f153c0ca814d0996039a2abc02100c6)))) (q (q (q (ReplayFast.packedGroup 6 0xb41de8135212a0da417f858d0a5a01220b9c4111891034e0b980d31f5620cc7d340d382e6034c2068299088a3dfc73c80a71da1119e8bd8fe7048e119a222c61106fa0b0414c8bc9021e07fc0fe8885204a094c10080bf085217a402f865705de038455486a505e620942538e90881b05cc0698f7d081a03fc15f82c5034207f41958201088a3ed47d185111f661f44712444581fe0afc0dd85a7095e10c40308ab2881b103405f8fb5014e3a3a206c5cd095e3a3c0128fb5014e047c67d417381a600b40b98611081a0a64160834309962f240ff81fd048e094c2f485eb017e2dac32b83ab05de0c1c07086a505e62094240417382e6034c7c684eb088a3f3c01686071d3d11160168fba83470bcc143417382e6111452481a3005a3a0c548824711f602fa0d1ca4900c6068c00080ff13ca0be42f641a3805a068c52480bf0a220bec5908031077a17b2222c173005a3e1401684a1088a00b474c81a383462a42250c0a7017d05ce06984a11f3605cc75684eb952203fc0d1c2bf066209340fe82f903450bc6178813e82e700b4031802502e512860168fc48903223c2508e8481a713ac069848089bf1d247d840d3825e137c7c6842d025e3a0c097898101a63e1226fc59b085a04bc87f81d310da2fa4211806109be3a7c01285711f91137e21684df1d323a940eac1d50f52151226fc0610c2a00943a484df1f8113ae0168481885a04bc2cd80610c2a3ec474780250e91044e362861302261202270c81f017d137e3f680be898f017466441138bc6154408944bd8a2e0bec277442785f6145427740a38c12028a018c05f0dda1cec0188178884b109421344af822e0d4223dc05f095d113e0348a2c881f015c1198d5687df16d40f343d193262a52168c02105a1045e000800b215a103c08b83ee826f145c1c3403b826e00ea1cdc6dd0736166c1cd84cb00762b1c10082550b9612f47d88fa308f60f4422744bd8736166c2658f2488f708bc53f83f9123619d21e8c3f1017d0e6e36e839b026e2b1c1008abf05820f4405f8357097a0bec78f847b1f9112f61e88fac88e3145c44d83f309050f4636e839b032a11c41e88b6b1efe3dd405f8f7d06130b04825830889430654184895087a311c41cd80ff085202fc250806704aa2afc56382b9058208047da8f25094e0f446548e25101a0e1c69744a79d160bec23d430987a60c243b686bb2012135459744a188e22afc1608fa28933251c7fc43d18002001c1e84483800e002c17d8065018a12640bb4471826e0e6a234d073214e031209bc255157e11042e68809147e04da1cdc6dd0735118630581ba8737132c7d5803b1e4a069c2148e25157e0afc05f8fb505f60e1c7d18461089e34bc248839b103e008c6544461958e0954676806b073611c2227cd2f132a3df221fc7b91fb21e2a1cdc79700d603a40098845012e19441cd443d8a9214aa21dc0e90026012a01dc03b14690e1e11683868237016c08d4203845e080c84f403b80de110412a81e1019a00ec0fd44338a5e01bc2c3843f22a50ea62c3859509be0ea2206c37f09c10dae21d806f078a0dac0bf43eb88760f141b5862087a3008c2b0432582020c921e6c51715622b2480543c585f2000401543c38a220f9a017c021005d0f06827800120f2225c44e88cb0e8d0ebe6f984911e010b3601182cc8347068c09f402f80ae00ba1a9cb53159a0d4a1cdc31d06050cae14e89ac864b134424142cd80b64064149c05b1219092e230828e83970bec23c41c99e760bec75e41c58b9a01b429f81c9087a01d20c3cfd907a5060661f80250bc905ce37980d282e31244493415b80c644d209ec51100422772095c9871b49048e1e780d38cc602fa05bc3f300ce1ba439c9039032e20940b983d102f6034c05b40b9802e0ef402890ed075615bc84a85950171046e1168224820f144451540f99e1216c47b440b989fa163407c405188d20142059d113145d014602883c10166040c30b80b90b66007410b80510866103435a40b9879a02cc081861700a202e40e58433094e1dbc08c813c816704ac083805102060dfc88c811b0166048c1258170824704ac028810306fe44640838987024502ce095810700a2040c1bf911901660a4c091410780a2040c1bf812b2232046c00a84b50a8628d408380551e8e346c7b78ecd1eba3dcc1928e0c825704ac195812b00a2261c1e2412b82b604ac081805110aa3c3468d81c5005a3d72095c15b1e8d046e08d815b0599048e7a38f5d1cea32541fa8d1a82370f0c0c083c5078606040818617075e06ec0c380bf09660aac00f854300aa18141cd811b1d3233c40918ddc8237040c30b81bb05560ebc259811b1c5e04ac659411b8206185c0dd82ab075e12cc443811a87370e6c74143c59e8e3d747868e0d1cea325403489f28787114c081805110aa06040ad8f471eba3c340e28d1a859b269c16643258a2e12545f2428382fa0432125c05100de10ec12583aa82e301441a982f707ba14741e185ff0841041e028801502060dfc88c8c010506185c35a83c5097a147c192810702e20c04326828b0536038410985c8874f145c17d871e852730048a2906316fa0382125c3a707d5061e081861700a206ec15c83af00d6061c125858f0a960a4a0c3c05100d612f426381870a82038a1f5c5e100a1092e125816703f5) (ReplayFast.packedGroup 6 0x1b848ac82378b0a159c29c42338b9a13ca0c8c5110321089e3ce87a9044d08663648218844f0fec2cc8ab084430f3c2e384c6843b05940f8421989761a620eec2570961075e25f8119086a097c300839e83ab167c8b491a483a7130c4f090ff01c50746288869d07fe08cc31d41c98a223fe20e3c02d1b1d06ee1ab8224834715cc4e241a188560daa0cfc01b078102ce1c280b2832301745f24187a28a13a20b9c20d038d058e0288236828b0144110413f80a2425209ec051075104d60288352825f0144255412d80a22f5208bc061089d00ce0198116825701440ee411f823a3c1a018c1cf006104761cd80868227163c0b140b7816e021c6be40b7816e044c0438f068227021c089811d075e3c04781802d1e0a018c6f98f09223a27dc7868025084618ac72b411d9be6172c51b8f0b09263c0c0168f051e1a0adc72b802509c1044e0438f03005a3c147878113023a3c041d784b71e110476787802d1e0a018c07e813d18fd044e0168f051e1e14440318df31e16124c4b688f50f6a1efc2118795022615641d58ff51e01044e4ba8c7e81fb16bc17c40d3879e175205ec3830b9a183c2d680bd077e1654204838c817b126c1cc838c81730e0c3048244816f01440438f0281630e0c84185cb0a52164c08986290bc5021e05c80b1006202dc04383431b0102e601880b1016e021c308812f05820df403080bd00022f240fe81ff204a221412382530bd22da405f8657165e13ec17784b3052e038414e86a505e60c7c11386450eda121439e9009144611bc48a40b78062160405c40b181a600c405b80b11e65034e05b80310173014479240b7816200c405b85811b0902de14c80b1006202e405b8f1500a23c4205cce5f00a2396a05bc0b10062160409782c11e3e3cd475b802d017204740ff40b1806202c405b84d31afd02f6160861102960a3c097830306be0d8412982190cf102de09782c1016e134c7888f1b005a07fc1ba8f12816f0a642698e58816300c46c580311e4a0dfc0168f2d017e02c473280b70b9607441558025025a2cec3f640b78a2602da058cf19032a0b1421682bf03420cac05840878062362c0188f2500623ccc0168087017d02de0e4819e810f00c40168f2d0a26021c2ab8c8681633c6479d8ebd01fa3ce2018c0310b0200c405880511b5d02c60188581006202c43e980511d1d02c60188061004a040c26586170206014426f404987aa08b415a4031816200c40248da9016e132c1c48db8816f00c46de80b1806202c405b80bd1f3a3eb408f833b1dbd02f605b80310162012405c80d302560a6405e412b910e3f22069c0b900c6009406982c1099607fc1c48247017e13347e540d38172181c7e740b99f76132c1c48fb6816f00c405b812f1f5502de01880b1009202e409780b71f7502e621680b9017b221c74d40b9885a3a4a05bc59b0b9618540588049110e0f6c0c8826b09720aac05f8063004a2b9c373809f0452165c10f80b6806300c402481950162132c05c8195099636da05ccdaf110e370a018c049032a132c02480b1025600c405e8063032a02e47478fb503a60afc0a240b9910e065405c81071d4a0afc54881fd048e034a05cc1951d5a0afc54880b903fa091c42780d38402034a05ec063032a00940b980bd09423ed205ec88714923f4a018c049032a132c02480b1025600c42168e8f110e3a92018c61500c606540128749017a3ec40ca80250c2a018c2e58ae704d60aac05f802500c61b9c2898597043e00c205ec2c1017904ae0248195016204fc09584cb1f8a3a6415f81bb0c1604d40a2c0fd017d04ae09f81450c22009409f8061032a04ac0a2c4a11f8904fe0ca813f085a132c74c413f8c2a01840ca80250e92132c7e0413589963f0a069c75d0eda075c0a283de816302c40168da900c200b4058811f1f56009430882c1110a0004069411f9d120a647d540bda0c202f484640b9857e0a6416281a106563f52058c049016200b40ca84cb1b5d02c605c8049026a01842e6802d032a02c40ea811f0042392415f8ab3045a04fa0a2c291034504fe63a837919f5047e1e783d1023e17f2058c135005a065426581d5091e02c423d8fb48163018409f82fb0a2a41cc83687b90162061a09fce91057e07fc0fe813f040205141ac8e2683ab065401684cb03a73a3c7d982bf08c104d60308195004a04d40b980a7005a3b9209ac02d032a132c7da40b9809204bc0168daf085a065483185cd005a0e040e98e4903aa00840e88c63055e02e409a8dd30eee124449841d5885a00b40e980610c2a06543a48e8a83a700b4097802500c218540ca84de82e71844095c2c101a503f624782fb087e41ca069c0d31881039e14882f30185034e14780bd852202f2061c22f11e502f617984668173281c00083790179021e3468331010d0126069877501a600b40248da11b3e02e40978da70a220c246b740b981a604ac024c3431b7a00b41ab802d00920d0c05c80c315220afc198824d03fa039c17c821c81cf030c54880ff057e0bc2061c3431ad102e608a8173010f02e41de868d21da039c84a80fd09fa021c06141739b9636dc1e18c48809343fc1a1802d06fe10b42cd81d310da2fa4211804903aa05cc02a80110036113a0eac42d1ac607546b3417382e6370a024d0ff0c2a074c436859b03760abc83185cb085a)) (q (ReplayFast.packedGroup 6 0x272c1c1837d163212b442440c98706003c1bf800d0196050c2b784da80bf0e0c2d5837f001a03a440680c903c6115426e403d87020e0c0d9837f1e960e0405f803d070606cc186837d06fe3cf40f5805f070606cc1bf813107f23d3a098c513070606cc1bf848b0922380a01ec1e504420d8401e813101d200340098270807b079411080e9001e16ac0068013051609c41b7836906fa0dfc006843b152609b4283803d1fda116c1e3427f87f23d82136c0e900261d2a098c43b049e03a400681311019088600785ab04420a2c13682e305c210ea136c33d00260ddc070831b06b50886074800d06320884201834101c1088617482e7087507960f281ea83f70c8c1ad41eb870606cc1bf8f4c83cb003c2d5828d05220a3c1c080bf070606cc006801303ca019c28981fb102208840f5830d00fe098428d840b1fc507ae07481e303d620320f1c00d03c508861c181b306fe3c0a0fdc0bb070606cc0f7c37f1ea507ae1c181b306fe0a4412385bb1e9d07961c181b307020dfc7a541e3868a0d1c06441b38b4a1eb408e41a986fe430c647407f804a0c3203cc08700f201fc088d1450c220b0462081fd0512001c00083fd03e901e603c8773010e01e46d780098546228c00481fe821f45140ef81fa81f708348a283d503fa2ab426482b902c9026e1068b7080ff36bc03cc08700f2043c15c81a900fe451425a8165155901fe03c80010b4606a4146810f0572021c8a283e9022216c433483010b660cc409f84ad0b1a16543588b9d04f200b407d83770636105c30e809b075201fa0d4c079021e0ae404385b10b660cc41f48111228a0a4414f81eb03c603840fd826d100206cc6b44079810e0fa408891450f5a09fc03c8291053e06a40d984071ad106ce1808dbd18920f7c6ac84f108f906a6043829f07c6156c08bc2b90cc101e6043807904520fa408883eb1b7a00b46db88ef1af501fe016822080f3021c1f4827f06021eb408883eb228a07d45f781ef000e0064256820901ea30a433481a90b4e01fc0ff8287001219440d980e10c3a00b42f783e7063a045c2219155098a08842788079199e299c666407f810e082461483e9022210dc03f41a9810e45141f4811104fe07bc33482090f5a07d400c80f517de12b4003830103520a2c14682b903ca0ddc18f861d027e16541ef83a90b1a10821d4c4ad09e201e4669413f921e453409f427f8222451430582a3030e09fc602863f2042154425441878e8626241d64111899604440c3800707510fae6e583e9877e021a187c2b9061d0ea615183a903e9088602882211b410f9e016841a87bf021c0c38da48443369c61f8d9f1ac2144411083e6861b363c1ed8d93061a36346ca81c71b2227642488d4a861b0f7c1868d8e87bf0c041ed8d931a960f7c6c78d990256098c2d980b687bf36641ed8d930926071c6c88d8f056e194c40f8d6c861b0c342d7910705f2366c0348d99056e0f6c6c9865313c90c360168d9084cb01441ed85811b5d064e0818609010e16c4151830d16ee1bfc132819287bb0afc617430186020f746cb8dad030e371a1eec11d1b2d0c060288dac82bb4514106815d23210bfe18082ff0ab50f6e0288d8e87ab083453143d18076021a1e1c05103ce3e921e0d0831c190bb6028812702390b163e9811c82c3090c0b042b3973a0b1407082b3058a156c0fe424385d20bb40f9415d9002090c0ae86f6877f166c31c43a985820c3c0ff831b208109fe2d9827e853300846c7427f84fe2fba0e8c22d03b221a43ae84850e1a0a641d240639cd60efc735806319d601741d485b31cae074473840639cd62e145c4801b0782018c6af8a8f00d214447388a2b101619dc17d8a1680c7018c17c866a8783006c7358b85171200041e08a8f1abe018e031851105a6407c8548489091a10921e0c01b151e357c33583bd164239121dfc53b1cd10ea628883a9101e39a21d4c05d05f239c41ff80d710a212cc44a8652873f0094735427186d209c43a5439b80ae3fa2192c9d31b350c8627f8176812f03a4009806b0a2e0bec04b4233891e01bc119417b914e44da056c1c5015905de3b6875d045a1f7408d4097812e05ec0bb836d0e7608a43d384988297052c1478143035a0c0a11ec23d0642416a056c5cd016a11040f0853f0a4602b205ec0df000202f20d7c6e1064a06bc8ac41098212127c24d85de833f006415285b102ca25e403d416f80d6232c0b7819e87330d1432f42a5842a0a921cac48f00ba27c21c6c511101d04061c1810122310d6e0358866852f018414b433585360d6c14542b1854616c430a83350562199c60286ff0d5a13dc341865a8433185410c421d803208721bac27d057a05940fa42198602172c10c436b8a2628a20d1c2a316ee30bc2d8860b116a099435b858d0f0105762ca815c834306840d183ea818f173405a81e109da1524063843285fb0bf4360435985362b3a0eac7b90f4e07521a9d0b30dce4524392870507290d0e249850c845708dc20c40a580ca0294387808e84370cf4181836906ce0c6c10d822a867f0cfc03d432b8612014427183dc86132d4c316813485e301442e2407b81c2059403d42ef857a1b3455442b5892227d214ec3a719d90a661f9900c852f019429e426f8a2225b2135c2570ba1097e00e826e849b12441f481c881bf173406f4245864a) (ReplayFast.packedGroup 6 0x4a042c003010a010a08ac0851ea2000c086cf3d02170cdc7a74085820600346458e03052a265479e8495010903e6001804304ce260c7818291003a115a079c11f00a23c0a031c0631ced03a602d8cf681cf00b41ca801281b3315c67183f51bb5034e2f381fe81970d741a381a480bf017c05cc0511c0e0f3c05c85db07f205548868750817301440698e0680bf380c1c4837f00be015402e80110032336202fc0511c0e0e241fc838500be2c6485e405f80a2381c3188cd900be144c6f040a380a2380a01fc47703ad000e05184a316a60bdc2b38371020602e43388051065200fc2988003182502e630484a300a2426406580d90172040c3d9847f0b02138a05cc10301720e4406c80cb0fee18242d784a30f6611fc12f83e10a460f94043839d08921ec206cc0cb029202e2065d099019301447aa40c5828e29cc85940598522381c4c180590b6216cc58c40598522381c4c18485021a016468b80c505462c62062c0231c0e1b9c38286ed0e4a1ba43b48637100a404c11483f300263fe40b6914880b3016414140c38c220bba05dc5cb0be502ae1798998813b01447b0806913ba01447b085131d910256081806f030a01446898f55016a142c76182fb1e9e016c11884ee8087010c7b1809d012a3dc40238f451ed20fe41268e0a812b02740238f4500863d8c0ca80951e1630047a8910701f20fe47b7814109b215d4739830d1d960bcc0cb851309c9011e765809d00ca3da404a8f0b0b660df40218f630a26204c3b6880b206a3dc417d80c50cfa19ec11486bb0bae011c4fa80d7090a12cc0998f6f060e0e8a04ec04d002502567b48f5100a200b47b1801301263d1404a8c93077a2c8476540959ea200b400980691ed208bc2088d571ce60c3428c8f6e8127014458a89d880bf0fec06c910d02a901360168f50808701447a8403d845e0d8a009c03d00263cfc0268f050b663d2c17c8042809b3d2c0098f3f009a024c7ad404d80263cfc7028263191a3d7441b804c802702ec7a5837f00263c140ca805f1cda027424e90c31eb601547028487012a01fa04ec0131e0a017c7368f4b032a323404687c880273d2c7ae82b71cda027400980dc81273d2c0288e050c1602ac2d7837d0b5a010c51080931e0902ae07e8f4a8127024c7ac409d9e9601447ab8c8d0faa381201ec03d1ead004e055860b1eba0adc736809d061a01fc0098f588177124470240ab815639b415b8f5c81573d6c702848f052a05ac2df884f0fe5004e0288f57032a1d2402a80570026345204ec195070a003468a81770f3a2b0c1d88b570715025602885d31ead023618b806100320232049cf57045e19c406e89cb06ae0bec234836d0216030a046ca8f0619017e7ae82b71e95013615b8e6c8097067407380ba808716cc1be8043206a3d7a021cc8d1eba3d2c15b8e051cda278c06e806505f60d4a01ec0511e95003600687968027004c0068010804f09fc7ab400d8026009c2d2837d070606cc01e81cf001a0d7c167821504862ba41528acf0876012c114808d095a2c6416f82eb031e0c34418883d108220ac41c884b00c20704199825d0dae13d410387630ec21ccc3718153061601fc8a4400d870606cc0f7800d009a017c02682570085013601e83830366003c1be804d0c622c62026c38106fa0e0c0d9803d001a024c03f804d1e823d5c45e8f60809b0c341bf837d00c23cf403f837f07023d2c7a7911d1c05010e2d2803d070606cc1be819f02ca01ec0f280cb04b212b458c883d1086087c41d400d8b4a00f41c181b306fa00340098027022a0274026819f043a059403d81e5019607d41828259064619a42568b19012a20f4421883b1096010c196825b030620aa026c09d0b52032402681b106960d3c09885f6809b02741c1800f06fe07ac055804d013a03242d480e901e609b42fb40f3801e16ac14740e986ba16a40ef85f681570274064800f21260aec0a1404d870606cc04e80c9061a003c2d5837f0b520e040268143068a0d2419e80ab0be211742258569079220fc41a80a9105102ae2d485f6809b027400980ab02ae13e402640aba1260e0c0d9830d0b560dfc2d483810d56136c2b380ab079209b41bd40ab908e20d405588288193003c07481ad03c6050c06484fd02750276006809d01d20774065c03d0b4a004c0b2807b03f607d204ec151007a0e0c2d585a5001a0e0400980f303d2067c0b2807b03ea0c8c0658237087a02720f4c5ab06fe16a41c082c90d9a19742fb85f106f615f20f2c03d0b4a004c0b2841f00f5032e0798151007a0e0c0d9838103ca067c06541e58b5616a416486cd0cba07942fb40f382a200f41c181b3061a16942d485ab0702096403d8361069a0d2c164865d03d207944e585ef108e20d4055882901e6180a0f4c3830702069a0a8c5ab0b521b140a8826d03d21a620a8c6c5007a0dfc2d285a9070208842c485f702a2178c225831f06f60c4c03d426d8b4a00f41c181b304b20cfa0f4c1e904430dfc2d483810d8a16242fb8569089507a62858383036616942d4803d061a018400785ab06fe0034009824704b21b1403d869107320b2432e84b3155218bc7a6867f045211d40f487b883d70d240f5814302ae1aaa0f5c34f069204ea098c37f001a0e04009813083cb0dfc00683810026135c098c44b0b1e117c22c83268197))) (q (q (ReplayFast.packedGroup 6 0x14c186806700ae325a033c053077a019c0a781891ee5019e7b680511ece019c03d8d1c80cf000403340578002015c68e806780a23d9c1a880670025015e2078f6c80a70004028830d0036005c00e8d1d192e0c947878e0f00ae0e6c374875d0e72014c148829500862ddc01682f31d9e272c805409780022652044c001209d019e0008a8f00ce383a03bc0010e91019e03385b30b5e3c3c7b688d90085019e2af83250ac1017e0168f5480b3000473b814f0046003464b403980be382201bc11d1e0500d639c873b03a900ce249857e801f0dbc1b3824115d5002e2bb85730f79001e08e8e568003003c0198103023a00248a2800700b20654000800b1db2139c6f7803505220a8c13e829f1dfa00e42498ee50f5a0f8c17681ff18fa076c128858b13061d2c14b4035800e065476c800107aa07cc63e82011dca0bb41d88a3d06ae016c01b8d02801f00cc081811d0012001c02c80ff0002003c01a807703ea08a403381111d523a9409d90351d5901de08180d30065019e08b803280730004003855b01c207c413481f8806b00cc0338103023a002402c80350b361b6c72080a700f100d603281030066047401a806707c6080417683b1147a002401c80010f5a01dc02c84930b361b6c66180790a2a0bec4d840779c7a28f46604067807200cc081811d001201642cd8fb505f614547d98e2509261dfc34e8fb0806b00cc081811d006a00cc081811d001201640ca80ff1d0600cc081811d001201640ca80011c323e5c24987ad0066040c08e800900b206540328c9f00460b4c28a859b1f350116011841c8073040c019811d006b0444328830e806700e47618077008a00e402c80ff1cd6380c0448f550a2a00d4009803300ce3d3a044c0770002003c8224077808a00e402c80ff0002003c7358e030b9a004c01a90351ea900d67a78065011e344c01a8c8b012e029c18640679a2605f4118836c808b00e402c81951e7900e602c81950002003c01c813100b2065401c8ec11c020114688817d02060004003851505f60e1c23c8f0116320a8c50e836c807300040338ecd025600b401c4067808a016407f806719d61c1c0328e71011201dc047c513011e0ffc38487a11ff102267388001005a004c0448e750256194a03dc8f902a101de0d0801280cf011402c80ff02060004007800b206a00b487f82f91396069c0098067088e22540bf85730c41019e186807f036a03dc0cb8261014e146c43e80771a39011e095807a808b002c023814d008a01640ca8f42808f01640ca8047008a3d0a023c037008e00e607f80391c89011e01b8013008a01640238c91006a3822023c04501fe39c2022c059032a03fc000800f000e01147348a17006e004c73a812b028a019c329816f008e40d40314045801604940a6812500b20654000800f1d8204540328f0106b23d1c812864b024e01140cd81c30d463d24450876c808b184402c81951d820004007866f0472196435d84b3008a04c2093c001000e0dd2092c059032a04947a38059032a04947608c89004624143d5806515a61db485990070e7604547808001024e2214009412780b206547008ec10206000400388e908e2010c7a482a302a9049601b801300b200e42898001001e049401a8c95024e198c39f86f5090640d464b4125806e00e47068125024f10540e94125806e004c02c85130002003c331873f0dea120c43240678002001c2b040358046019c00080070016051c373851b0e0a0fcc1d083a50762121401a8791018900e602c8001000e02fc7668de118e204bc1ab8023028e0ec437387050072080438b81f3008e0a44470407b878a0b6c09e9125208d0166092805902063d9202cc103024a03fc7378001000e002c02c8023191e04cc7a64059820604947638065024e08047b0877d023e03fc7378001000e05ac114823103ea2bac68b82a300b20a7c64780c300f505ae081816b1d8d049e08180ff1cde3d340938001000e002c0118c8f026704ac7a082351ec1049e00081031e9a049c08f8ec700ca03fc7378f6107121044099812b191d05ae000800f0fde40d47b34127800e000455c81f3053607c407f81031d8e39bc0328059191e200413980e10e2e030a092c1030002001c08e80091de620bc71b80650c860474100820d1972008c40186e71f1a1c144d983b1024e3eaa088c103023a001c38b820900020a8c0fa860b001245140c580e1024a2a0445a86a481a70474088827d053e034a088c103023a0004003864280130444160800882af28ac3ae415585620b1a0a9c1151e8505460168012829302b40094143822a3d040a0c0511e79045608a8f3c82770194213413380ca08bc0078001139204c208ac02d002608bc4778f49022a3d1a098d0351e91048e09882b7026639c401180690de6073c091413380a23d82098c05100d20adc09884111cdd04c615b822f00d22de46ab84110eba0c3480484d9112a135473b411586fe15341e781cf00d204542ea8a2a822b08bc0e7860d00d21db411282f3220e1b14411828f04f616d2056c02d1e79020e0c8805d9eaa01741fd8f4f015a0f6411881150fca1f9c38686f501060a4c0b68ec2822b01741fd83d90a161ff434d85e31ea502b67a783fb0f421e543f08b51046216e42ee40859e9e380c08a82d91eaa021479e8103015a080c0214115822a) (ReplayFast.packedGroup 6 0x1a7488982d50af60cf4181831f06362954118809580a200bc689408b8b66115a03ac075010f00bc0e24075807601ac00e85b3001e000c1c1860f01be420c0aa81af093e126c22b829f04d601d40718435018603840db80f080eb183c001819a80d700bc035801303c200ec05a851d08421194231852305b2110403785cd00ea16740664075805e01ac009803b0b9a0e0c5e58095008501ae01780511e9e00ec035802f028101ae01783cf01ba010c30b802f00a2344c11881a703ba017201dc06b012e00ec080807480d700ec30b800d005e0144035801b010e004c2d98155090a028c73585b3005e0144645806901f1021e01780511e06013c028802f0076004c30b806b00d205b403b406b807601ac03ac02f03bd01ae1c1814c809f00bc024c0511e9d00ee05a853f00ea01ac0f083f30a4619cc22083cf007600bc0bf808b019a1ec412384c105ee121408580ad1d9a133c1c7403b807602c40a5812680770e0c0a6860f001a013c01d804909a206b405740498092013c01d860f02060af40d9404f8c1e000c0cd8085001a013c0b14085897e126c17b404f8036183c035843501d6104c04c81a5049e033201fc00308d600fc29a403b8076091c05f802f07060f2c1ab8013010a45ec17982fb00b2083c81a403b870600340358011017e00bc01d8049014a034421183ef009e004c28b8058809f00bc00980850e9d00ee0d784d10dc216241888501030900be3e182b90fa6160430b80a5005e0f440438ac704aa00ec02780cf04ee066430185f50da21b3c2b5916c809f185c096403b8b9600bc043825507a203743e182af0fa6160430b814f0076064c0b388ad000a1b1c09a851f08a20b5415483690ef603bc084818c80770e0c81a802f07a203742da402f8f860abc15c87d30b02079c16a81ab005e099401d8ac701ba0bfc195402f8142078c02881e701f61f4c30b87c305720abc16a81ab05e616040cf83090a160bd45ce804f0656057c2e6882d025e22e40f28423048e0754412802f19d907962c081e483cf1f0c15c82af053e12920f2c0511dc907560288ca88333163c2c38531026900c6018830c832f15742b2867c8297185c2c882c309a2052a074c06501d105b604b8182825b04b40b64193812e021a0b0c4fd02c1034600280d0810b01440428182831f01440ea8f5282f3156c10e4049832e0122086c0150279042e00982d900b1037602483cb01ba07040e240dd8092000c162814100920b14028846d0026042c07940498092014406e810d1d8639ac032817908a6322a0bcc00300a23cf43048023031e3d3a086c0dd021a028402485b1000601441c18ad903ce05341ab81791da2392463a83f519f505e60bc8e8b053a3a420bcc19305f605e20c9cf7f19560fd4698417982f2008c6278c99079a30d20bcc51707da1bb4374861f22921cec3b4825b02f2226c2b18199089a092206ec10d009216c402883830026037474383c315b20bec7cf814d19420b34694410d809216c40c980490b620434024805107b63b0c735833b227e01620f1c5b10219064e009810d83ce064a024c0510092021c05b8003021a004a0c1c39f0619050e0a18f42825b0144271812c814b0c540db4049817e000c02881e300d6060c0f28ac7047e106c10081e9009210c470e8d291f3e05f420289548093182402880491bea3c840528d088093014402483371a5907a60288f791eea3c441f88d1e83cb000c0ef41e38006059c0efc013010b014423680f3010a3cf40248d1282cf2afc56382550a860ae40b38a87119907763f282a0833f161c2ca819e83b7007401441d7892220647614083891e020a0eac4d10dc210bc12241d3840a322a0e2c0511ea500060008320835300040d4408d800202320e1c0010939070600083dc836b000431841b38002092a0d8c001054d069e0008226829700040a54177800205da0d2c0010479068e0008334834300040d1419f80020bc20cdc0010455029600080a48163000405840af800202ba0cbc001038906560008350831f000410841898002132a0b9c00102e505a60008168830b00043c6418380020b920bfc0010501013e000804e82eb0004262416f8002160a0b6c00105b905ae000840082bb0004617402b800200aa0abc00116ed00a6000802882ab000410b414f80022eca0a6c001223105160008a8e827b000451a400d8002003209dc001104504ce0008c0082630004573401180020042092c001051903261868043004225a203dc02d1e99019e68984051e9d0166064805380be004c7b3805900a63c3c00e85b300f6325c7aa8ecf0ac2008c0928e7680a73d5402c805300be01640338f6680b301647a4412f80020cba093c001050201b40f080b50882022c29187b0822b00041bc40599eaa01447b380591d9d019e009806908da025c68e822d13962b0c1de8c9702ae2d1a02cce0f00b234740338f0f092221747b6406780020164033804301a60a8c617860b04360a32069c001002a034c014804281a7019c02c8f5480cf11b4069405980a23d9c08a8059005a019c009405980b2049615b8f72822b01447b384911c1d044604d815c82070d7410c40c386be030a065c35f019503fe15982c480f3099403c40f780020a1a073c70f02e9034e7aa8f6701ce347203dc2f91ea9019e40f8ece80af182c02140539d9e)) (q (ReplayFast.packedGroup 6 0x3a2025c0031ec9011e02380610c1601da023c00300c2182c2d7800506fa08bc010800f01fa323c01690350026041c02c40378026025c68d808f017d00d601b85af006900de00180651d8d00d60018e6f000a08bc007807715a601fc6478097008d00ce006807f013d00460e78005006a00140198059010e0042019c011045e18540028037092227640198012806f073c01ac0b902a100ce019830d00c21cbc0074033943e05c44e24011800600443058615008601641018e0680230044014c013003f00b40024011845e01a400787410009003e3ae876d03b20134112400980063d040a98ec0800b000c002811d00663cf40078d131e9a00240418043006a0bcc01581570522380c24882848013000c002802b023a00cc0078d13045a016c004801319160e04701801f00520a640378010806b000c002802b023a003c689823b006a00240e940358006001408e800f1a2600ac08d876d0f5200cc79e8f4d07f6072402e40338006001408e802b006a380c0198059001e344c09b83cf017d00d60018005023a380c0158033001e344c116805b0012004c64580290532008c0638e6a8067000c002802b023a003c6898f4d2132010c7018295092621a4761400f8006003c002811d1e9a3d3c0198f3d03ae380a019c003000a0474015800f1e9e08bc0348e03005205b40258f5280533f8c098829500ad003e0018005023a3d3c0018005023a003c79e801300da000c002811d005608bc04c8e02801f000c002811d001d001601980051a2606246974005800a00dc00281891c4a00a401a83fb049a00140c4807c806b017c002c003005200140098f4d07f6380c15a8ec28053000c01a8f3d03b6010c7a68e030926000c0ed8043003a3d34002801300523d3a01ac05f012a40dc0c48003000a10a40458fb51dca00d417d900b1c49017e0028084808303ec400829f021e0102019c033006e00cc002805f010b06247d1405f806606247d8803300be16cc08b8067a28a062c14f817880bf017c019818900cd01f61df8fb480cf3df41fc82b51dc9017e01981891c4900ce001800500263d347a78e0303ae3cf40ed80031e9a00140098f4f1c06075c79e80190086124c014c0030b660df481a805306ca3d4c148816e800b001476181891dc900160018033000a01f47a6400580660f3c00481db005206d4002807d19163cf46898e030922072c02f85cf08e6019c073407d8546055c01480050c1605740da81db0b6206240b98b41116a0c6c34381a10b9e0dca019c0a1000601f41e78009010a019424780331916028c02f8f5305a203040e34033879e00241df80a5189e32ac0198ca4814b02141df80a303123ed2051c48f00ca14542e182fb20e60b4c1da83b30efe41b43dc802100461b5434f8fd9100e0f4c0cb8339037d021604280a1808606247d94085810a3cf404ac1891ef902162d98085070202547018f4f006640d402c40958b66057c04a8079003a021430a81891f6a029c74780ff057e0a7c0b54085800601f67a680378312022a015c003006d0026001802b002604740048fa28057000c015811d022a043400a84c9022100ae03e8f3d00563c0c2d988851ea500ae01580431d86380c0018f4d11be3d3a015cec300fa3cf400b85af1c0600ac73581151a260744148819d1ea500ae001807d1e7a3d34761802b061a029c042407d9c0601f4761409980063d342488f530b9a11cc3f4875f08820764186829113020674735407d80063d34248807d0086070c7818099001a344c42e8f4e8133182c032830d1ea63d3c03b804b073d01f67a780030c320e147a683811ea6380c2e688850b6a08cc18680611d8600cc0698091030625a403e806d00cd00ce28a82fb00650256001811d003a04f2045c0031f55021e29081508073124401c4085a132014a03ac2530e0501ae0c080230bc9014673882b71ed5013e30a860b00b20e34021404d85220bcc0924049a106014a01fc02d00e100f626c88ef00b100ee0018f4c805f02fc0168ec2801f06540094003810e013c0018051005e003c18680610c1e012c0c180768007021c307802f001e02dc0288e0300063cf47a7830d00c216440c181b100261bcc2e680b10f3e1fd4094804d00b228cc24a869d0bf5000e00780b7007600bc2d98383003a004c22b861702aa021c84180590006066c24d829f007a05a415591590d2612cc017800f061a014476184391cd500f601786170006063a01dc00f016e16cc2e680da801f00bc024802f001e0144781802f00d6000c021803b007a00fc009810b016a01bc28580bd01d213bc17d8ecc807f00bc01d803d00d6000c021800f079e01a405f803f097a016201fc00f079e02fc017803b00d6000c2e5810300ea022c2928095079600fc04286c5036e00140898118812b346c64a820507e1022e017805108d63d4a03ac06b005e014400b803f1ea501ae007806b00ea0f3c05f802f02863c0203ac02f029201ae03a82310c2e003c017805108da101407981770e1a01ac8068e0280eb00ec04a406b805e0144761400f811600bc03a8015027a037401d806b0b66003c30b829f013203840768213031e200204cc02f00a2030c7a9408b805e01d400a813d01ba010c009803b00a2022c20d804f0132185c0d181030266172c0708213092e07b41cb8275086a0f1a04cc02f00b2) (q (ReplayFast.packedGroup 6 0x1c0088009001600342d980050256003c00f801300d200740b781db056e0a44021801500b2018c4f28023186631341b58c70802b002400385b30a4e0032008c0090016001c00e8005028a0c3400685b30256003c00f801300d20df40088c4d078200844f280588023002400580070022010c00685b3000a04ac007801f002600741be8493002a3244841816f00b20a441b240158006001c004800b0022010c007801d000a0514186800d0b66007c009837d00420d0c02440118012076c003400f8012002c01d8003000e0024005800d0b6604ac647801f002601a400e837d1ec2420c02c8e0702de076c15b829f02b2010c17e8e6f0d661a740a3892b0b7a2b5a003c003016e0034004800b023e37cc0078043092600440158089027a14640a28ac300aa02fc0038d05077a05f40628c7e802300240058f0300060024005801b1a0a016c00b8c7f001e010c6f9811f016e003428c8895000e12cc022400f8012002c00685af21320ab47878f090026003c00d8d05074e3aba007c0030012002c00685af055a004c08f8f091be602dc7818145005e023c682400d801a00240058f0c801b0014016800903b60024002800d0022442400740118006002c7b2400f900a001416b83b90776002c02c80050c6a00742d98003002614442428043011a2c742118e0d1ed61ef41c985530d3a0d940b081bd039a249408289a2801b000c1f980090016010c002808d002616cc006842307ae1e9c8038e0d1eca441c1378058801b002400280030f7a12cc1f9800b011a004c2d98f65220e035c02c400b8006003400581ff023a16cc1298066801b002c55f800c8017003c001811d0b66001415c80670006002a006c003000a002e08e801d007e0222004c0050006002400680110052002c0138025002a45140c48079057e061c030813f2042301400c8003186e33bc0bd87c8804f000c0138025002a016c0188db91c6603541db85031d360b2c7e440318006062465c40278006009400a802707620eb41d58139084600cc01880730462101454e802d173a32b420d80f5185241642dc88b701522802019c003076e3112018c015004a009c00c8003076e30da013c025002a009c019802d006100ce0018015004a009c03c83f902b6006461b4031804a005400180191a65009e001805b0242088c1188405048e17e41c587990e161da4040802d185a108c3f880e4804b01e400a80250033000c00c914503120ae415f813f00ce05942c285a1077e2e9c13c88b9053e07dc0f64025805a000c00a914503120afc0c3813f204230140138c6d198230e462c8cb3004a15e2013c061004e0b42005c009001a00a40fe8015006200540fe820b000a05d400580cb037100c610581ff048e01e4030818900ea0a7c07b82f322f600942f64029801e0032013c54f091e124406c401581360052008c009001a062470c8011005200540078003004e01a41e7806b000a2794018881b077e2daa018c003031245140c3813f20420efc6028f98802b451400a820d008100a600181891f1a06240e0809b004e3e5c64f8e1900521efc4ba800f00f100a60c488e91db1009e002802d03123e12008c00303123e32007c9870009003600781490006003c0048011036a010c013800d1c022c6476080031e8201a4289881f11ea01fc00284231cd218ac7a34027836a00640018c891e822c640028145061a008440f8ec08023000c7a18d111e8238040478ec0801f00a4004800f00060044029802700860a8c0da813b05e600c401c8004806302cc034848b071e144c3cc8ec919ee3f641494027800a18643c380931d91004600180530062000c0088013000a01a470381331ec2009c0198d17083608c401a82a30276439c17981ba806b000c7b08d1704622c5425685c1114a293421185f9211602ea019c019036a051406440118006004c002837f00d206a47b2809109b2009c737801100e100c6001807a801f00240148003001e00c40198cd9000a06d458c806911e100ce034898f000900c6288838d03222ac402184850f4e013c15183550ff202ac092400f8006003c58c800f0086000c70383cf1ec2009c34e91150f321e6c3eb87d90bb216dc311400f800601a40da82a31a2e055c1fd82f31ec20a4c87380048013000c08e8eaf0006047c08e8f011e12002400983af10310026016802a800300140168009002600040078d19013a00c40284009802601a40044001805a004c0078033056e1844738809d00fe008c0008ac319220ef47a14033801e3daa018c09700fd0046001809f0066008c64740098006003c7b080090022003c7044011800a0f3c0e785d509220fda007c011001200c401b801f002600140e7800f006a0c3405f8b210246198c1de898118bd00d60078037003e004c002822f039e00f405f400f806e007c0098005039e003a018c037003e004c00281cf056e003e0078031012e225468d84b3017e0ffc588400f806e00140078043006a011c3ae8e0d04c63fa464a4047801e010c117909f1c1900de0018005001e010c01a822f1c0e000c7b282b71cde00dc43b83bd158601fa01bc003191e39bc4138e06801f003c01ac061009a00c2007c5af000a00dc095822f0c16003c80482b7006a0df40988653005a40d444a801309aa016201bc005039e011c018804b1c1a00b401b404d812e) (ReplayFast.packedGroup 0 0x300020012001c00700060472003c1cf000b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32272 : (runProg 6 (evenMask 217) (s32272,get4 s32272 0) p32272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h21 h50 h51 h52 h57 h67 h74 h77 h85 h89 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s32272 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3864,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,Z5281,Z989,Z989⟩,⟨Z1937,Z6560,Z1937,Z1937⟩,⟨(R u119 Z2876 119),(R (R Z7217 u19 19) u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z270 u2 2),Z4789,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u89 Z1292 89),Z5658,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2134,(R Z6797 u35 35),Z2134,Z2134⟩,⟨Z3134,Z7359,Z3134,Z3134⟩⟩,⟨⟨(R u65 Z447 65),Z4988,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1505 89),(R Z5994 u35 35),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2280 112),(R (R Z6941 u77 77) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3341,(R Z7491 u19 19),Z3341,Z3341⟩⟩,⟨⟨Z678,Z5143,Z678,Z678⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6236 u77 77),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),(R Z7086 u35 35),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3589,Z7741,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5312,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1976 u118 118),(R Z6634 u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2965,(R (R (R Z7260 u35 35) u74 74) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z300,Z4854,Z300,Z300⟩,⟨(R u89 Z1340 89),Z5758,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2168,(R Z6848 u35 35),Z2168,Z2168⟩,⟨Z3165,Z7382,Z3165,Z3165⟩⟩,⟨⟨Z522,Z5039,Z522,Z522⟩,⟨(R u96 Z1556 96),(R Z6052 u19 19),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2329,Z6993,Z2329,Z2329⟩,⟨Z3412,(R (R Z7534 u35 35) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z740,Z5184,Z740,Z740⟩,⟨Z1761,Z6292,Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z7130,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3661,(R Z7773 u35 35),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z183,Z4488,Z183,Z183⟩,⟨(R (R Z1145 u85 85) u118 118),Z5436,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u119 Z2019 119),(R Z6739 u35 35),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2995,(R (R Z7292 u59 59) u74 74),Z2995,Z2995⟩⟩,⟨⟨Z336,Z4881,Z336,Z336⟩,⟨(R u89 Z1401 89),Z5816,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2219,(R Z6881 u59 59),Z2219,Z2219⟩,⟨(R Z3235 u55 55),(R (R Z7413 u19 19) u77 77),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z563 u67 67),Z5068,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1601 96),(R Z6112 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),(R Z7034 u59 59),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3451,(R Z7590 u19 19),Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5224,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1853,(R Z6338 u77 77),Z1853,Z1853⟩,⟨(R u52 (R u51 Z2638 51) 52),(R Z7164 u118 118),(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩,⟨Z3708,(R (R Z7810 u59 59) u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4753,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1215 32),Z5504,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z6769,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u52 Z3067 52),(R Z7315 u118 118),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨Z374,Z4922,Z374,Z374⟩,⟨(R u96 Z1444 96),Z5883,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2239,(R (R Z6912 u74 74) u118 118),Z2239,Z2239⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7456 u35 35) u77 77) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z617 u74 74),Z5105,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1645 96),(R Z6170 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z7058,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3512,(R (R Z7613 u19 19) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z923,Z5260,Z923,Z923⟩,⟨Z1905,(R Z6410 u19 19),Z1905,Z1905⟩,⟨(R u119 Z2821 119),(R (R (R Z7189 u19 19) u74 74) u77 77),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3870,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1016,Z5287,Z1016,Z1016⟩,⟨Z1951,Z6568,Z1951,Z1951⟩,⟨(R u113 Z2927 113),(R (R (R Z7222 u19 19) u74 74) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z283,Z4805,Z283,Z283⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5720,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2139,(R Z6808 u19 19),Z2139,Z2139⟩,⟨Z3146,(R Z7363 u35 35),Z3146,Z3146⟩⟩,⟨⟨Z475,Z5007,Z475,Z475⟩,⟨(R u32 Z1521 32),Z6018,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R Z6950 u35 35),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3372,(R (R Z7496 u19 19) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z695,Z5147,Z695,Z695⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6243 u19 19),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z7092,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3615,(R Z7749 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z146,Z4032,Z146,Z146⟩,⟨Z1095,Z5345,Z1095,Z1095⟩,⟨(R (R Z2002 u35 35) u55 55),(R (R Z6684 u59 59) u118 118),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z2978,(R Z7265 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z308,Z4862,Z308,Z308⟩,⟨(R Z1359 u74 74),Z5783,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2184 u74 74),(R (R Z6854 u35 35) u59 59),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3182,(R Z7395 u59 59),Z3182,Z3182⟩⟩,⟨⟨(R Z534 u9 9),Z5053,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1560 96),Z6074,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2338,(R Z7001 u35 35),Z2338,Z2338⟩,⟨Z3420,(R Z7541 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z748,Z5190,Z748,Z748⟩,⟨(R Z1812 u115 115),(R (R Z6298 u19 19) u77 77),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2516 113),(R Z7138 u35 35),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3668,(R Z7779 u35 35),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z187,Z4656,Z187,Z187⟩,⟨(R (R Z1173 u19 19) u55 55),Z5459,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R u119 Z2023 119),(R Z6746 u59 59),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3031,(R (R Z7298 u35 35) u77 77),Z3031,Z3031⟩⟩,⟨⟨(R Z347 u67 67),Z4897,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1405,Z5857,Z1405,Z1405⟩,⟨Z2227,Z6891,Z2227,Z2227⟩,⟨(R u119 Z3252 119),(R (R (R Z7418 u19 19) u77 77) u118 118),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z569,Z5072,Z569,Z569⟩,⟨(R u96 Z1605 96),Z6130,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),(R Z7039 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3456,(R Z7596 u19 19),Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5236,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1866,(R Z6346 u77 77),Z1866,Z1866⟩,⟨(R u52 Z2648 52),Z7171,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3719,(R (R Z7825 u59 59) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4758,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1229 96),Z5511,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),(R Z6774 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3100 u116 116),(R Z7322 u19 19),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z380,Z4932,Z380,Z380⟩,⟨(R u96 Z1451 96),(R Z5946 u59 59),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6918,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3321,(R Z7461 u77 77),Z3321,Z3321⟩⟩,⟨⟨Z626,Z5116,Z626,Z626⟩,⟨(R u96 Z1649 96),(R Z6180 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),(R Z7066 u59 59),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3521,(R (R Z7624 u19 19) u118 118),Z3521,Z3521⟩⟩,⟨⟨Z927,Z5264,Z927,Z927⟩,⟨Z1918,(R Z6420 u19 19),Z1918,Z1918⟩,⟨(R u119 Z2828 119),(R (R Z7195 u74 74) u77 77),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3874,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1023,Z5298,Z1023,Z1023⟩,⟨Z1959,(R (R Z6594 u35 35) u59 59),Z1959,Z1959⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7248 u35 35) u74 74),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z289,Z4811,Z289,Z289⟩,⟨Z1307,Z5724,Z1307,Z1307⟩,⟨Z2145,(R (R Z6813 u19 19) u118 118),Z2145,Z2145⟩,⟨Z3153,(R Z7369 u35 35),Z3153,Z3153⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5017,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),(R Z6036 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,(R Z6961 u19 19),Z2312,Z2312⟩,⟨Z3384,(R Z7522 u35 35),Z3384,Z3384⟩⟩,⟨⟨(R Z721 u77 77),Z5161,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1749,Z6262,Z1749,Z1749⟩,⟨(R u112 Z2479 112),(R Z7099 u19 19),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3619,(R Z7760 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z159,Z4164,Z159,Z159⟩,⟨(R u21 Z1105 21),Z5381,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u119 Z2009 119),(R Z6712 u59 59),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2987,(R Z7271 u74 74),Z2987,Z2987⟩⟩,⟨⟨Z317,Z4868,Z317,Z317⟩,⟨(R u89 Z1390 89),Z5799,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2188 u74 74),Z6860,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3205 u118 118),(R Z7401 u77 77),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z544,Z5060,Z544,Z544⟩,⟨(R u32 Z1576 32),Z6090,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2345 u77 77),(R Z7008 u35 35),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3434,(R Z7547 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z769,Z5203,Z769,Z769⟩,⟨Z1818,(R (R Z6314 u35 35) u77 77),Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R Z7144 u35 35),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3680,(R (R (R Z7789 u35 35) u59 59) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4736,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1191,Z5477,Z1191,Z1191⟩,⟨(R u48 Z2039 48),(R Z6756 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3041,(R Z7304 u77 77),Z3041,Z3041⟩⟩,⟨⟨(R Z352 u67 67),Z4906,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),Z5864,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2231,(R Z6896 u118 118),Z2231,Z2231⟩,⟨Z3264,(R (R Z7444 u35 35) u77 77),Z3264,Z3264⟩⟩,⟨⟨Z588,Z5083,Z588,Z588⟩,⟨(R u32 Z1627 32),Z6140,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2386 112),(R Z7045 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3463,(R (R Z7602 u19 19) u35 35),Z3463,Z3463⟩⟩,⟨⟨Z894,Z5243,Z894,Z894⟩,⟨Z1873,(R Z6366 u35 35),Z1873,Z1873⟩,⟨Z2748,(R (R Z7175 u19 19) u74 74),Z2748,Z2748⟩,⟨Z3741,(R (R Z7846 u59 59) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4763,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1238 96),Z5583,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6780 u19 19) u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3105,(R (R Z7327 u19 19) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z389,Z4940,Z389,Z389⟩,⟨(R u96 Z1458 96),Z5958,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),(R Z6930 u59 59),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3326,(R Z7471 u77 77),Z3326,Z3326⟩⟩,⟨⟨Z634,Z5125,Z634,Z634⟩,⟨(R u96 Z1653 96),(R (R Z6198 u35 35) u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),(R (R Z7073 u35 35) u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3528,(R Z7631 u19 19),Z3528,Z3528⟩⟩,⟨⟨(R Z932 u81 81),Z5270,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1923,(R Z6440 u19 19),Z1923,Z1923⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7201 u74 74) u77 77),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u116 116),Z5306,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1972,(R Z6610 u118 118),Z1972,Z1972⟩,⟨Z2946,(R (R Z7255 u59 59) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z296,Z4831,Z296,Z296⟩,⟨Z1333,Z5744,Z1333,Z1333⟩,⟨Z2162,(R Z6839 u35 35),Z2162,Z2162⟩,⟨Z3157,(R Z7375 u59 59),Z3157,Z3157⟩⟩,⟨⟨Z518,Z5026,Z518,Z518⟩,⟨(R u96 Z1546 96),(R Z6044 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2318,(R (R Z6966 u19 19) u118 118),Z2318,Z2318⟩,⟨Z3394,(R Z7529 u59 59),Z3394,Z3394⟩⟩,⟨⟨Z736,Z5173,Z736,Z736⟩,⟨Z1755,Z6284,Z1755,Z1755⟩,⟨(R u112 Z2483 112),(R (R Z7105 u19 19) u59 59),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3635,Z7767,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4288,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1138,Z5422,Z1138,Z1138⟩,⟨(R u119 Z2015 119),(R Z6729 u59 59),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2991,(R (R Z7284 u74 74) u118 118),Z2991,Z2991⟩⟩,⟨⟨Z323,Z4873,Z323,Z323⟩,⟨(R u89 Z1397 89),Z5811,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2212 u59 59),(R Z6867 u59 59),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3210 u118 118),(R (R Z7406 u77 77) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z557,Z5064,Z557,Z557⟩,⟨(R u32 Z1580 32),(R Z6102 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R Z7020 u59 59),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3445,(R Z7564 u59 59),Z3445,Z3445⟩⟩,⟨⟨(R Z774 u77 77),Z5215,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1845,(R Z6322 u77 77),Z1845,Z1845⟩,⟨(R u52 (R u51 Z2634 51) 52),(R Z7153 u118 118),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩,⟨Z3701,Z7800,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4744,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1195 u85 85),Z5491,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2058 112),(R (R Z6762 u59 59) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3049 u115 115),Z7310,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z357,Z4912,Z357,Z357⟩,⟨(R u32 Z1430 32),Z5869,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2235,(R (R Z6904 u19 19) u74 74),Z2235,Z2235⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7451 u59 59) u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z612 u74 74),Z5095,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1632 32),Z6160,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),(R (R Z7051 u59 59) u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3491,(R (R Z7607 u19 19) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5253,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6384 u118 118),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7183 u74 74) u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3760⟩⟩,⟨⟨⟨Z263,Z4774,Z263,Z263⟩,⟨(R u96 Z1245 96),Z5635,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2113,(R Z6786 u77 77),Z2113,Z2113⟩,⟨Z3121,(R Z7353 u35 35),Z3121,Z3121⟩⟩,⟨⟨Z403,Z4957,Z403,Z403⟩,⟨Z1482,(R Z5970 u77 77),Z1482,Z1482⟩,⟨(R u112 Z2273 112),(R Z6936 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3333,(R (R (R Z7481 u59 59) u77 77) u118 118),Z3333,Z3333⟩⟩,⟨⟨(R Z644 u9 9),Z5133,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1657 96),(R Z6224 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),(R Z7079 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3564,(R (R Z7736 u35 35) u118 118),Z3564,Z3564⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5275,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1930,(R Z6534 u35 35),Z1930,Z1930⟩,⟨Z2840,(R Z7208 u74 74),Z2840,Z2840⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3866,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z1001,Z5282,Z1001,Z1001⟩,⟨Z1942,(R Z6562 u59 59),Z1942,Z1942⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R (R Z7218 u19 19) u35 35) u74 74),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R Z272 u2 2),Z4799,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u89 Z1293 89),Z5704,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2135,Z6799,Z2135,Z2135⟩,⟨Z3135,(R Z7360 u59 59),Z3135,Z3135⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4989,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5998,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2281 112),(R (R Z6944 u59 59) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3351,(R (R Z7492 u19 19) u35 35),Z3351,Z3351⟩⟩,⟨⟨Z679,Z5144,Z679,Z679⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6238,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),Z7087,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3596,(R Z7743 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5318,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1977,Z6642,Z1977,Z1977⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7262 u35 35) u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z302,Z4857,Z302,Z302⟩,⟨(R u89 Z1342 89),Z5760,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2170,(R Z6849 u35 35),Z2170,Z2170⟩,⟨Z3167,(R Z7389 u118 118),Z3167,Z3167⟩⟩,⟨⟨Z529,Z5040,Z529,Z529⟩,⟨(R u96 Z1557 96),Z6062,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,Z6994,Z2332,Z2332⟩,⟨Z3415,(R Z7536 u35 35),Z3415,Z3415⟩⟩,⟨⟨Z741,Z5185,Z741,Z741⟩,⟨Z1762,(R Z6294 u77 77),Z1762,Z1762⟩,⟨(R u113 Z2508 113),(R Z7132 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3663,(R (R Z7774 u35 35) u59 59),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z184,Z4528,Z184,Z184⟩,⟨(R (R Z1146 u85 85) u118 118),Z5440,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u119 Z2020 119),Z6740,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2996,(R Z7293 u77 77),Z2996,Z2996⟩⟩,⟨⟨Z340,Z4884,Z340,Z340⟩,⟨(R u89 Z1402 89),Z5834,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2223,(R Z6883 u59 59),Z2223,Z2223⟩,⟨(R (R Z3236 u55 55) u59 59),(R (R (R Z7414 u19 19) u35 35) u77 77),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨(R Z564 u67 67),Z5069,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1602 96),Z6114,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),Z7035,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,(R (R Z7592 u19 19) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5230,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1857,(R Z6340 u77 77),Z1857,Z1857⟩,⟨(R u52 Z2645 52),(R (R Z7165 u59 59) u118 118),(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3710,(R Z7815 u59 59),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4754,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1216 32),Z5505,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),(R Z6770 u35 35),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3075 u59 59),Z7317,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z377,Z4926,Z377,Z377⟩,⟨(R u96 Z1445 96),(R Z5887 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2240,(R Z6914 u74 74),Z2240,Z2240⟩,⟨Z3317,(R (R Z7458 u35 35) u77 77),Z3317,Z3317⟩⟩,⟨⟨Z620,Z5106,Z620,Z620⟩,⟨(R u96 Z1646 96),(R (R Z6174 u74 74) u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z7060,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3514,(R Z7615 u19 19),Z3514,Z3514⟩⟩,⟨⟨Z924,Z5261,Z924,Z924⟩,⟨Z1906,(R (R Z6414 u19 19) u35 35),Z1906,Z1906⟩,⟨(R u119 Z2822 119),(R (R Z7192 u74 74) u77 77),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3871,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1017,Z5290,Z1017,Z1017⟩,⟨Z1954,(R Z6572 u35 35),Z1954,Z1954⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7224 u19 19) u74 74),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z286,Z4806,Z286,Z286⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5721,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2141,(R (R Z6809 u19 19) u35 35),Z2141,Z2141⟩,⟨Z3147,(R (R Z7365 u35 35) u118 118),Z3147,Z3147⟩⟩,⟨⟨Z478,Z5014,Z478,Z478⟩,⟨(R u32 Z1522 32),Z6028,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z6952,Z2295,Z2295⟩,⟨Z3375,(R Z7498 u19 19),Z3375,Z3375⟩⟩,⟨⟨Z697,Z5150,Z697,Z697⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6244 u19 19),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z7093 u59 59),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3616,Z7751,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z147,Z4096,Z147,Z147⟩,⟨(R u21 Z1099 21),Z5357,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2004,(R Z6686 u118 118),Z2004,Z2004⟩,⟨Z2979,(R (R Z7267 u74 74) u118 118),Z2979,Z2979⟩⟩,⟨⟨Z309,Z4863,Z309,Z309⟩,⟨Z1360,Z5785,Z1360,Z1360⟩,⟨(R Z2185 u74 74),(R Z6855 u35 35),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3184,Z7396,Z3184,Z3184⟩⟩,⟨⟨(R Z536 u9 9),Z5054,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1573 32),Z6076,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,(R Z7002 u35 35),Z2342,Z2342⟩,⟨Z3424,Z7543,Z3424,Z3424⟩⟩,⟨⟨Z749,Z5196,Z749,Z749⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6300 u19 19) u77 77),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2518 113),(R (R Z7140 u35 35) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3670,(R (R Z7780 u35 35) u59 59),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4664,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1180,Z5470,Z1180,Z1180⟩,⟨Z2025,(R (R Z6749 u74 74) u77 77),Z2025,Z2025⟩,⟨Z3032,(R Z7299 u77 77),Z3032,Z3032⟩⟩,⟨⟨(R Z348 u67 67),Z4900,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1406,Z5859,Z1406,Z1406⟩,⟨Z2228,(R Z6892 u35 35),Z2228,Z2228⟩,⟨(R u119 Z3254 119),(R (R Z7420 u19 19) u77 77),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z573,Z5075,Z573,Z573⟩,⟨(R u96 Z1606 96),Z6132,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),(R (R Z7040 u19 19) u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3458,(R (R Z7597 u19 19) u35 35),Z3458,Z3458⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5237,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1869 u116 116),(R Z6348 u77 77),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7172 u59 59),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3724,(R Z7826 u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),Z5514,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z6776,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3101,(R (R Z7323 u19 19) u35 35),Z3101,Z3101⟩⟩,⟨⟨Z383,Z4933,Z383,Z383⟩,⟨(R u96 Z1452 96),Z5950,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),(R Z6919 u19 19),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3322,(R Z7465 u77 77),Z3322,Z3322⟩⟩,⟨⟨Z627,Z5120,Z627,Z627⟩,⟨(R u96 Z1650 96),(R (R Z6182 u19 19) u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),(R Z7068 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3522,(R (R (R Z7625 u19 19) u59 59) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z929,Z5265,Z929,Z929⟩,⟨Z1919,(R Z6422 u19 19),Z1919,Z1919⟩,⟨(R u119 Z2829 119),(R (R (R Z7197 u74 74) u77 77) u118 118),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z5303,Z1027,Z1027⟩,⟨Z1963,(R (R Z6596 u35 35) u59 59),Z1963,Z1963⟩,⟨(R u113 Z2936 113),(R Z7249 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z292,Z4816,Z292,Z292⟩,⟨Z1326,Z5733,Z1326,Z1326⟩,⟨Z2146,(R Z6815 u19 19),Z2146,Z2146⟩,⟨Z3154,Z7370,Z3154,Z3154⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5019,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),Z6038,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,(R (R Z6962 u19 19) u35 35),Z2313,Z2313⟩,⟨Z3385,Z7523,Z3385,Z3385⟩⟩,⟨⟨(R Z723 u74 74),Z5163,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1750,Z6266,Z1750,Z1750⟩,⟨(R u112 Z2480 112),(R Z7100 u19 19),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3620,(R (R Z7761 u59 59) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4212,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1114,Z5387,Z1114,Z1114⟩,⟨Z2010,(R Z6718 u19 19),Z2010,Z2010⟩,⟨Z2988,(R (R Z7273 u74 74) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z318,Z4869,Z318,Z318⟩,⟨Z1394,Z5807,Z1394,Z1394⟩,⟨Z2189,(R Z6861 u59 59),Z2189,Z2189⟩,⟨(R Z3206 u118 118),(R (R Z7402 u35 35) u77 77),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z545,Z5061,Z545,Z545⟩,⟨(R u32 Z1577 32),(R Z6094 u59 59),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2346 u77 77),Z7009,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3437,(R Z7550 u59 59),Z3437,Z3437⟩⟩,⟨⟨(R Z771 u77 77),Z5211,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1831,(R (R Z6316 u35 35) u77 77),Z1831,Z1831⟩,⟨(R u113 Z2558 113),Z7145,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3688,(R (R Z7794 u35 35) u59 59),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4741,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u119 Z1192 119),Z5478,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2045 48),(R Z6757 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3044,(R (R Z7305 u59 59) u77 77),Z3044,Z3044⟩⟩,⟨⟨Z353,Z4908,Z353,Z353⟩,⟨(R u32 Z1420 32),Z5865,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,(R Z6899 u59 59),Z2232,Z2232⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7445 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z590,Z5089,Z590,Z590⟩,⟨(R u32 Z1628 32),Z6142,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),(R Z7046 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3464,(R (R (R Z7603 u19 19) u35 35) u59 59),Z3464,Z3464⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5245,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6370,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2749,(R (R Z7179 u35 35) u74 74),Z2749,Z2749⟩,⟨Z3756,(R (R Z7848 u59 59) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z247,Z4766,Z247,Z247⟩,⟨(R u96 Z1241 96),Z5603,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6783 u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3108,(R Z7329 u19 19),Z3108,Z3108⟩⟩,⟨⟨Z392,Z4942,Z392,Z392⟩,⟨Z1466,(R Z5962 u74 74),Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z6931,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3327,(R (R Z7472 u59 59) u77 77),Z3327,Z3327⟩⟩,⟨⟨(R Z639 u9 9),Z5127,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1654 96),(R Z6202 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),(R Z7074 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3533,(R (R Z7632 u19 19) u59 59),Z3533,Z3533⟩⟩,⟨⟨(R Z933 u81 81),Z5271,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1924,(R (R Z6442 u19 19) u59 59),Z1924,Z1924⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7202 u19 19) u74 74),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1040 u116 116),Z5308,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1973 u118 118),Z6618,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2958,(R Z7256 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z297,Z4839,Z297,Z297⟩,⟨(R u89 Z1335 89),Z5745,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2164,Z6841,Z2164,Z2164⟩,⟨Z3158,(R Z7378 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z519,Z5028,Z519,Z519⟩,⟨(R u96 Z1547 96),Z6046,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2319,(R (R Z6969 u19 19) u59 59),Z2319,Z2319⟩,⟨Z3395,Z7530,Z3395,Z3395⟩⟩,⟨⟨Z737,Z5175,Z737,Z737⟩,⟨Z1756,(R Z6286 u59 59),Z1756,Z1756⟩,⟨(R u112 Z2484 112),(R Z7106 u19 19),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3637,(R Z7768 u59 59),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z179,Z4344,Z179,Z179⟩,⟨(R Z1142 u85 85),Z5427,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2016,Z6734,Z2016,Z2016⟩,⟨Z2992,(R (R (R Z7285 u59 59) u74 74) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z326,Z4874,Z326,Z326⟩,⟨(R u89 Z1398 89),Z5813,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R (R Z2214 u35 35) u59 59),Z6868,(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨Z3211,(R Z7408 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R Z559 u67 67),Z5065,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1582 32),(R Z6104 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z7021,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3446,(R Z7566 u59 59),Z3446,Z3446⟩⟩,⟨⟨Z775,Z5217,Z775,Z775⟩,⟨Z1846,(R Z6324 u77 77),Z1846,Z1846⟩,⟨(R u52 (R u51 Z2635 51) 52),Z7155,(R u52 (R u51 Z2635 51) 52),(R u52 (R u51 Z2635 51) 52)⟩,⟨Z3703,(R Z7801 u59 59),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4746,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1203 32),Z5492,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2061 112),(R Z6763 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3050 u115 115),(R Z7311 u35 35),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z359,Z4914,Z359,Z359⟩,⟨(R u32 Z1431 32),Z5870,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,(R (R Z6908 u35 35) u74 74),Z2236,Z2236⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7452 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z613 u74 74),Z5098,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1642 32),(R Z6162 u59 59),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),(R Z7053 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3493,(R Z7609 u19 19),Z3493,Z3493⟩⟩,⟨⟨Z920,Z5256,Z920,Z920⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6396 u59 59),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7185 u74 74),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3762⟩⟩,⟨⟨⟨Z267,Z4775,Z267,Z267⟩,⟨(R u89 Z1281 89),Z5636,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2125,(R (R Z6788 u77 77) u118 118),Z2125,Z2125⟩,⟨(R (R Z3130 u53 53) u57 57),Z7354,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z404,Z4959,Z404,Z404⟩,⟨(R u21 Z1486 21),Z5974,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2274 112),(R (R Z6937 u35 35) u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3335,(R (R Z7482 u77 77) u118 118),Z3335,Z3335⟩⟩,⟨⟨Z671,Z5140,Z671,Z671⟩,⟨(R u96 Z1658 96),(R Z6230 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),(R (R Z7080 u59 59) u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3566,(R Z7738 u35 35),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5277,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1931,Z6538,Z1931,Z1931⟩,⟨(R u52 Z2852 52),(R (R Z7210 u74 74) u118 118),(R u52 Z2852 52),(R u52 Z2852 52)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z1005 52),Z5283,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1943,(R Z6564 u59 59),Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R (R Z7219 u19 19) u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z276,Z4802,Z276,Z276⟩,⟨(R u89 Z1296 89),Z5706,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2136,Z6803,Z2136,Z2136⟩,⟨Z3139,Z7361,Z3139,Z3139⟩⟩,⟨⟨Z471,Z4992,Z471,Z471⟩,⟨Z1519,Z6002,Z1519,Z1519⟩,⟨(R u112 Z2285 112),(R Z6946 u19 19),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3352,(R Z7493 u19 19),Z3352,Z3352⟩⟩,⟨⟨Z680,Z5145,Z680,Z680⟩,⟨Z1712,(R Z6241 u19 19),Z1712,Z1712⟩,⟨(R u112 Z2473 112),Z7088,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3613,(R Z7746 u59 59),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5324,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1981,(R Z6648 u59 59),Z1981,Z1981⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7263 u35 35) u59 59) u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z305,Z4858,Z305,Z305⟩,⟨Z1348,Z5781,Z1348,Z1348⟩,⟨Z2176,(R (R Z6851 u35 35) u118 118),Z2176,Z2176⟩,⟨Z3180,(R (R Z7390 u59 59) u118 118),Z3180,Z3180⟩⟩,⟨⟨Z530,Z5049,Z530,Z530⟩,⟨(R u96 Z1558 96),(R Z6066 u35 35),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,(R Z6999 u59 59),Z2333,Z2333⟩,⟨Z3417,(R (R Z7537 u35 35) u59 59),Z3417,Z3417⟩⟩,⟨⟨Z745,Z5186,Z745,Z745⟩,⟨Z1763,(R Z6295 u77 77),Z1763,Z1763⟩,⟨(R u113 Z2509 113),(R Z7135 u59 59),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3665,(R Z7775 u35 35),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z185,Z4536,Z185,Z185⟩,⟨(R Z1147 u118 118),Z5441,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2021,Z6741,Z2021,Z2021⟩,⟨Z2997,(R (R Z7294 u19 19) u77 77),Z2997,Z2997⟩⟩,⟨⟨Z342,Z4887,Z342,Z342⟩,⟨Z1403,Z5844,Z1403,Z1403⟩,⟨Z2224,(R Z6886 u77 77),Z2224,Z2224⟩,⟨(R u119 Z3248 119),(R (R Z7415 u19 19) u77 77),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z565,Z5070,Z565,Z565⟩,⟨(R u96 Z1603 96),(R Z6118 u19 19),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),(R Z7037 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3454,(R Z7594 u19 19),Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5231,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1859,(R (R Z6342 u59 59) u77 77),Z1859,Z1859⟩,⟨(R u52 Z2646 52),(R Z7166 u118 118),(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3715,(R Z7817 u59 59),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4755,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1218 32),Z5506,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),Z6771,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3081,(R Z7318 u59 59),Z3081,Z3081⟩⟩,⟨⟨Z378,Z4927,Z378,Z378⟩,⟨(R u96 Z1446 96),(R Z5895 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2241,(R (R Z6915 u59 59) u74 74),Z2241,Z2241⟩,⟨Z3318,(R (R (R Z7459 u35 35) u59 59) u77 77),Z3318,Z3318⟩⟩,⟨⟨Z621,Z5107,Z621,Z621⟩,⟨(R u96 Z1647 96),(R (R Z6176 u74 74) u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),Z7061,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3517,(R (R Z7616 u19 19) u59 59),Z3517,Z3517⟩⟩,⟨⟨Z925,Z5262,Z925,Z925⟩,⟨Z1911,(R (R Z6416 u19 19) u35 35),Z1911,Z1911⟩,⟨(R u119 Z2823 119),(R (R (R Z7193 u35 35) u74 74) u77 77),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3872,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,Z5293,Z1018,Z1018⟩,⟨Z1955,(R Z6574 u35 35),Z1955,Z1955⟩,⟨(R u113 Z2930 113),(R (R (R Z7225 u19 19) u59 59) u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z287,Z4807,Z287,Z287⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5722,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2142,(R Z6810 u19 19),Z2142,Z2142⟩,⟨Z3151,(R Z7367 u35 35),Z3151,Z3151⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5015,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z6030,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2305,Z6956,Z2305,Z2305⟩,⟨Z3378,(R (R Z7499 u19 19) u59 59),Z3378,Z3378⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5158,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6254,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R Z7097 u19 19),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3617,(R Z7752 u59 59),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z150,Z4124,Z150,Z150⟩,⟨(R u21 Z1101 21),Z5363,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u119 Z2006 119),(R Z6688 u118 118),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2984,(R Z7269 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z310,Z4865,Z310,Z310⟩,⟨(R (R Z1381 u19 19) u25 25),Z5786,(R (R Z1381 u19 19) u25 25),(R (R Z1381 u19 19) u25 25)⟩,⟨(R Z2186 u74 74),Z6856,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3190,(R Z7397 u59 59),Z3190,Z3190⟩⟩,⟨⟨(R Z538 u9 9),Z5057,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1574 32),(R Z6082 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2343 u77 77),(R (R Z7004 u35 35) u118 118),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3427,(R Z7544 u59 59),Z3427,Z3427⟩⟩,⟨⟨Z767,Z5198,Z767,Z767⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6310 u77 77),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7142 u35 35),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3672,(R Z7781 u35 35),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4720,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u119 Z1181 119),Z5474,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2032 48),(R (R Z6751 u19 19) u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3035,(R Z7300 u77 77),Z3035,Z3035⟩⟩,⟨⟨(R Z349 u67 67),Z4903,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1411,Z5860,Z1411,Z1411⟩,⟨Z2229,Z6893,Z2229,Z2229⟩,⟨(R u119 Z3255 119),(R (R (R Z7421 u19 19) u59 59) u77 77),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z580,Z5077,Z580,Z580⟩,⟨(R u96 Z1607 96),(R Z6134 u35 35),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),(R Z7043 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3460,(R (R Z7598 u19 19) u35 35),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5240,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1870 u116 116),(R Z6350 u19 19),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7173 u74 74) u77 77),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3733,(R Z7830 u59 59),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4760,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1235 96),Z5537,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,(R Z6777 u59 59),Z2083,Z2083⟩,⟨(R Z3103 u116 116),(R Z7324 u19 19),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z385,Z4935,Z385,Z385⟩,⟨(R u96 Z1456 96),Z5954,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),(R Z6923 u35 35),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3323,(R (R Z7466 u59 59) u77 77),Z3323,Z3323⟩⟩,⟨⟨Z628,Z5122,Z628,Z628⟩,⟨(R u96 Z1651 96),(R (R Z6184 u19 19) u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),(R (R Z7069 u19 19) u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3524,(R (R Z7626 u19 19) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R Z930 u81 81),Z5266,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1920,(R (R Z6430 u19 19) u118 118),Z1920,Z1920⟩,⟨(R u119 Z2833 119),(R (R Z7199 u74 74) u77 77),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z5304,Z1029,Z1029⟩,⟨Z1968,(R Z6600 u35 35),Z1968,Z1968⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7250 u74 74),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z294,Z4817,Z294,Z294⟩,⟨Z1327,Z5738,Z1327,Z1327⟩,⟨Z2156,(R (R Z6816 u19 19) u59 59),Z2156,Z2156⟩,⟨Z3155,(R Z7372 u118 118),Z3155,Z3155⟩⟩,⟨⟨Z512,Z5020,Z512,Z512⟩,⟨(R u32 Z1534 32),Z6040,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2314,(R Z6963 u19 19),Z2314,Z2314⟩,⟨Z3388,Z7524,Z3388,Z3388⟩⟩,⟨⟨Z724,Z5164,Z724,Z724⟩,⟨Z1752,(R Z6274 u118 118),Z1752,Z1752⟩,⟨(R u112 Z2481 112),(R (R Z7102 u19 19) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3632,(R Z7762 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4236,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1121,Z5389,Z1121,Z1121⟩,⟨(R u119 Z2013 119),(R Z6722 u35 35),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2989,(R Z7275 u74 74),Z2989,Z2989⟩⟩,⟨⟨Z320,Z4871,Z320,Z320⟩,⟨Z1395,Z5809,Z1395,Z1395⟩,⟨Z2193,(R Z6864 u118 118),Z2193,Z2193⟩,⟨Z3207,(R Z7403 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z548,Z5062,Z548,Z548⟩,⟨(R u32 Z1578 32),Z6098,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2347 u77 77),(R Z7017 u118 118),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3439,Z7551,Z3439,Z3439⟩⟩,⟨⟨(R Z772 u77 77),Z5213,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1833,(R Z6318 u77 77),Z1833,Z1833⟩,⟨(R (R Z2574 u116 116) u118 118),(R Z7147 u118 118),(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩,⟨Z3697,(R (R Z7796 u35 35) u59 59),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z194,Z4742,Z194,Z194⟩,⟨(R u119 Z1193 119),Z5479,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2048 48),(R (R Z6759 u74 74) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3046 u115 115),(R Z7306 u77 77),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z354,Z4910,Z354,Z354⟩,⟨(R u32 Z1425 32),Z5866,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2233,Z6900,Z2233,Z2233⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7446 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z591,Z5093,Z591,Z591⟩,⟨(R u32 Z1629 32),(R Z6150 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),(R (R Z7048 u74 74) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3465,(R (R Z7604 u19 19) u35 35),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5247,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1893 u33 33),Z6374,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2750,(R Z7180 u74 74),Z2750,Z2750⟩,⟨Z3758,(R Z7852 u59 59),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z261,Z4769,Z261,Z261⟩,⟨(R u96 Z1242 96),Z5618,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6784 u35 35) u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R (R Z7330 u19 19) u59 59),Z3109,Z3109⟩⟩,⟨⟨Z400,Z4946,Z400,Z400⟩,⟨Z1476,(R Z5964 u74 74),Z1476,Z1476⟩,⟨(R u48 Z2261 48),(R Z6932 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3328,(R Z7473 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R Z640 u9 9),Z5128,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1655 96),(R Z6206 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),(R Z7075 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3542,(R Z7733 u35 35),Z3542,Z3542⟩⟩,⟨⟨(R Z934 u81 81),Z5272,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1925,(R Z6446 u19 19),Z1925,Z1925⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7206 u35 35) u74 74),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u116 116),Z5309,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1974 u118 118),(R Z6624 u59 59),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2959,(R (R Z7257 u35 35) u74 74),Z2959,Z2959⟩⟩,⟨⟨Z298,Z4849,Z298,Z298⟩,⟨(R u89 Z1337 89),Z5746,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2165,(R Z6843 u118 118),Z2165,Z2165⟩,⟨Z3163,Z7380,Z3163,Z3163⟩⟩,⟨⟨Z520,Z5036,Z520,Z520⟩,⟨(R u96 Z1548 96),Z6048,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,(R Z6970 u19 19),Z2326,Z2326⟩,⟨Z3397,(R Z7531 u35 35),Z3397,Z3397⟩⟩,⟨⟨Z738,Z5176,Z738,Z738⟩,⟨Z1759,(R Z6288 u59 59),Z1759,Z1759⟩,⟨(R u112 Z2485 112),(R Z7128 u35 35),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3639,(R Z7769 u35 35),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z181,Z4396,Z181,Z181⟩,⟨(R (R Z1143 u85 85) u118 118),Z5429,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u119 Z2017 119),(R Z6735 u19 19),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2993,(R (R Z7290 u59 59) u74 74),Z2993,Z2993⟩⟩,⟨⟨Z329,Z4875,Z329,Z329⟩,⟨(R u89 Z1399 89),Z5814,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2217,(R Z6875 u118 118),Z2217,Z2217⟩,⟨(R (R Z3232 u55 55) u59 59),(R (R Z7409 u59 59) u77 77),(R (R Z3232 u55 55) u59 59),(R (R Z3232 u55 55) u59 59)⟩⟩,⟨⟨(R Z560 u67 67),Z5066,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1599 96),Z6106,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),(R Z7028 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3447,(R (R Z7588 u19 19) u35 35),Z3447,Z3447⟩⟩,⟨⟨Z777,Z5219,Z777,Z777⟩,⟨Z1848,(R (R Z6330 u77 77) u118 118),Z1848,Z1848⟩,⟨(R u52 (R u51 Z2636 51) 52),(R Z7156 u59 59),(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩,⟨Z3704,Z7802,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4749,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1206 32),Z5499,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),Z6765,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3051 u115 115),Z7312,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z366,Z4916,Z366,Z366⟩,⟨(R u32 Z1432 32),Z5871,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2237,(R Z6909 u74 74),Z2237,Z2237⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7453 u35 35) u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z614 u74 74),Z5100,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1643 96),Z6166,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z7054,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3495,(R (R Z7610 u19 19) u59 59),Z3495,Z3495⟩⟩,⟨⟨Z921,Z5258,Z921,Z921⟩,⟨Z1899,Z6398,Z1899,Z1899⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7186 u59 59) u74 74),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3763⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4779,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u89 Z1283 89),Z5637,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2130,(R (R Z6791 u59 59) u77 77),Z2130,Z2130⟩,⟨(R (R Z3131 u53 53) u57 57),Z7355,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z405,Z4981,Z405,Z405⟩,⟨(R Z1489 u25 25),(R Z5978 u19 19),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2275 112),(R Z6938 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3337,(R (R Z7486 u59 59) u77 77),Z3337,Z3337⟩⟩,⟨⟨Z676,Z5141,Z676,Z676⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6232 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2458 48),(R Z7082 u19 19),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3572,(R (R Z7739 u35 35) u59 59),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5278,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1932,Z6542,Z1932,Z1932⟩,⟨(R u52 Z2853 52),(R (R Z7213 u59 59) u74 74),(R u52 Z2853 52),(R u52 Z2853 52)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3869,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1010 u19 19),Z5284,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1950,Z6566,Z1950,Z1950⟩,⟨(R u113 Z2924 113),(R (R Z7220 u19 19) u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z277,Z4804,Z277,Z277⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5712,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2138,(R Z6804 u59 59),Z2138,Z2138⟩,⟨Z3141,(R Z7362 u35 35),Z3141,Z3141⟩⟩,⟨⟨Z472,Z5002,Z472,Z472⟩,⟨(R u32 Z1520 32),(R Z6010 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6949,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3359,(R Z7494 u19 19),Z3359,Z3359⟩⟩,⟨⟨Z694,Z5146,Z694,Z694⟩,⟨Z1723,(R Z6242 u19 19),Z1723,Z1723⟩,⟨(R u112 Z2474 112),(R Z7090 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3614,Z7747,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5342,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1992,Z6652,Z1992,Z1992⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7264 u35 35) u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z307,Z4861,Z307,Z307⟩,⟨Z1351,Z5782,Z1351,Z1351⟩,⟨Z2179,(R Z6853 u35 35),Z2179,Z2179⟩,⟨Z3181,(R Z7391 u118 118),Z3181,Z3181⟩⟩,⟨⟨Z531,Z5051,Z531,Z531⟩,⟨(R u96 Z1559 96),Z6070,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2335,Z7000,Z2335,Z2335⟩,⟨Z3418,Z7539,Z3418,Z3418⟩⟩,⟨⟨Z747,Z5189,Z747,Z747⟩,⟨Z1796,(R Z6296 u77 77),Z1796,Z1796⟩,⟨(R u113 Z2515 113),Z7136,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3666,(R (R Z7777 u35 35) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z186,Z4632,Z186,Z186⟩,⟨Z1148,Z5455,Z1148,Z1148⟩,⟨(R u119 Z2022 119),Z6745,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2998,(R Z7297 u77 77),Z2998,Z2998⟩⟩,⟨⟨Z346,Z4896,Z346,Z346⟩,⟨Z1404,Z5849,Z1404,Z1404⟩,⟨Z2226,Z6887,Z2226,Z2226⟩,⟨(R u119 Z3251 119),(R (R Z7416 u19 19) u77 77),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z567,Z5071,Z567,Z567⟩,⟨(R u96 Z1604 96),(R Z6120 u19 19),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R (R Z7038 u74 74) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3455,(R (R Z7595 u19 19) u59 59),Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5233,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1865 u116 116),(R (R Z6344 u59 59) u77 77),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 Z2647 52),(R Z7170 u59 59),(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3716,(R Z7824 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4757,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1221 32),Z5508,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z6772,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3082,Z7319,Z3082,Z3082⟩⟩,⟨⟨Z379,Z4930,Z379,Z379⟩,⟨(R u96 Z1450 96),(R Z5934 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),(R Z6917 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3319,(R (R Z7460 u35 35) u77 77),Z3319,Z3319⟩⟩,⟨⟨Z622,Z5108,Z622,Z622⟩,⟨(R u96 Z1648 96),(R Z6178 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),(R Z7063 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3519,(R Z7617 u19 19),Z3519,Z3519⟩⟩,⟨⟨Z926,Z5263,Z926,Z926⟩,⟨Z1912,(R Z6418 u19 19),Z1912,Z1912⟩,⟨(R u119 Z2827 119),(R (R Z7194 u74 74) u77 77),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1021,Z5296,Z1021,Z1021⟩,⟨Z1957,(R (R Z6582 u35 35) u118 118),Z1957,Z1957⟩,⟨(R u113 Z2933 113),(R (R Z7226 u19 19) u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z288,Z4808,Z288,Z288⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5723,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2144,(R Z6811 u19 19),Z2144,Z2144⟩,⟨Z3152,(R (R Z7368 u35 35) u59 59),Z3152,Z3152⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5016,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),(R Z6034 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2311,(R Z6957 u59 59),Z2311,Z2311⟩,⟨Z3380,(R Z7500 u19 19),Z3380,Z3380⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5160,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6258 u35 35),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R (R Z7098 u19 19) u35 35),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3618,Z7753,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z158,Z4148,Z158,Z158⟩,⟨(R u21 Z1102 21),Z5368,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2007,Z6708,Z2007,Z2007⟩,⟨Z2985,(R (R Z7270 u59 59) u74 74),Z2985,Z2985⟩⟩,⟨⟨Z314,Z4867,Z314,Z314⟩,⟨(R u89 Z1388 89),Z5798,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2187 u74 74),(R Z6858 u118 118),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3203,(R (R Z7398 u19 19) u77 77),Z3203,Z3203⟩⟩,⟨⟨Z542,Z5058,Z542,Z542⟩,⟨(R u32 Z1575 32),(R Z6084 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2344 u77 77),(R (R Z7007 u35 35) u59 59),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3433,Z7545,Z3433,Z3433⟩⟩,⟨⟨Z768,Z5202,Z768,Z768⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6312 u77 77),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2556 113),(R (R Z7143 u35 35) u59 59),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3677,(R (R Z7788 u35 35) u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4733,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u119 Z1184 119),Z5476,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2035 48),(R (R Z6755 u35 35) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3037,(R (R Z7302 u77 77) u118 118),Z3037,Z3037⟩⟩,⟨⟨(R Z351 u67 67),Z4904,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1413,Z5863,Z1413,Z1413⟩,⟨Z2230,Z6894,Z2230,Z2230⟩,⟨Z3260,(R (R Z7422 u19 19) u77 77),Z3260,Z3260⟩⟩,⟨⟨Z581,Z5078,Z581,Z581⟩,⟨(R u96 Z1608 96),Z6138,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),(R (R Z7044 u35 35) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3462,(R (R (R Z7600 u19 19) u35 35) u118 118),Z3462,Z3462⟩⟩,⟨⟨Z883,Z5242,Z883,Z883⟩,⟨Z1871,Z6362,Z1871,Z1871⟩,⟨(R u113 Z2724 113),(R Z7174 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3735,(R Z7832 u59 59),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1236 96),Z5582,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6779 u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3104 u116 116),(R Z7325 u19 19),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z386,Z4939,Z386,Z386⟩,⟨(R u96 Z1457 96),Z5956,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6925,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3325,(R (R Z7469 u77 77) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z632,Z5124,Z632,Z632⟩,⟨(R u96 Z1652 96),(R Z6194 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),(R Z7072 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3525,(R (R Z7630 u19 19) u59 59),Z3525,Z3525⟩⟩,⟨⟨(R Z931 u81 81),Z5267,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1922,(R (R Z6432 u19 19) u118 118),Z1922,Z1922⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R (R Z7200 u59 59) u74 74) u77 77),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1036,Z5305,Z1036,Z1036⟩,⟨(R Z1971 u118 118),Z6604,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z7252 u74 74) u118 118),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z295,Z4828,Z295,Z295⟩,⟨(R Z1329 u25 25),Z5743,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2159,(R Z6817 u19 19),Z2159,Z2159⟩,⟨Z3156,Z7374,Z3156,Z3156⟩⟩,⟨⟨Z517,Z5022,Z517,Z517⟩,⟨(R u32 Z1535 32),(R Z6042 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2315,(R Z6964 u19 19),Z2315,Z2315⟩,⟨Z3393,(R Z7526 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z735,Z5172,Z735,Z735⟩,⟨Z1754,Z6282,Z1754,Z1754⟩,⟨(R u112 Z2482 112),(R Z7104 u19 19),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3633,(R Z7766 u59 59),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4240,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1133,Z5414,Z1133,Z1133⟩,⟨Z2014,Z6724,Z2014,Z2014⟩,⟨Z2990,(R (R Z7276 u59 59) u74 74),Z2990,Z2990⟩⟩,⟨⟨Z322,Z4872,Z322,Z322⟩,⟨Z1396,Z5810,Z1396,Z1396⟩,⟨Z2202,Z6866,Z2202,Z2202⟩,⟨(R Z3208 u118 118),(R Z7404 u77 77),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z550,Z5063,Z550,Z550⟩,⟨(R u32 Z1579 32),Z6100,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),Z7019,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3443,(R Z7558 u118 118),Z3443,Z3443⟩⟩,⟨⟨(R Z773 u77 77),Z5214,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u52 Z1834 52),(R Z6320 u77 77),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 (R u51 Z2633 51) 52),(R Z7150 u59 59),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩,⟨Z3699,(R Z7798 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4743,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u119 Z1194 119),Z5480,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2050 48),(R Z6761 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3047 u115 115),(R Z7307 u19 19),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z356,Z4911,Z356,Z356⟩,⟨(R u32 Z1426 32),Z5867,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2234,(R Z6903 u74 74),Z2234,Z2234⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7448 u77 77) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z600,Z5094,Z600,Z600⟩,⟨(R u32 Z1631 32),Z6158,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2389 112),(R Z7050 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3488,(R Z7605 u19 19),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5248,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6382 u118 118),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2754,(R Z7181 u74 74),Z2754,Z2754⟩,Z3759⟩⟩,⟨⟨⟨Z262,Z4773,Z262,Z262⟩,⟨(R u96 Z1244 96),Z5624,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,(R Z6785 u77 77),Z2110,Z2110⟩,⟨Z3115,(R Z7331 u19 19),Z3115,Z3115⟩⟩,⟨⟨Z401,Z4953,Z401,Z401⟩,⟨(R u21 Z1481 21),Z5966,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2269 112),(R (R Z6933 u19 19) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3331,(R (R Z7480 u77 77) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R Z643 u9 9),Z5131,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1656 96),(R (R Z6215 u74 74) u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),(R (R Z7077 u77 77) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3543,(R Z7734 u35 35),Z3543,Z3543⟩⟩,⟨⟨Z967,Z5274,Z967,Z967⟩,⟨Z1927,(R Z6448 u19 19),Z1927,Z1927⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7207 u74 74),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3881,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u21 Z1044 21),Z5310,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1975 u118 118),Z6628,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2962,(R (R Z7258 u35 35) u74 74),Z2962,Z2962⟩⟩,⟨⟨Z299,Z4850,Z299,Z299⟩,⟨(R u89 Z1338 89),Z5749,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2167,(R Z6846 u59 59),Z2167,Z2167⟩,⟨Z3164,(R Z7381 u59 59),Z3164,Z3164⟩⟩,⟨⟨Z521,Z5037,Z521,Z521⟩,⟨(R u96 Z1549 96),(R Z6050 u19 19),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,(R Z6992 u35 35),Z2327,Z2327⟩,⟨Z3399,(R Z7532 u35 35),Z3399,Z3399⟩⟩,⟨⟨Z739,Z5183,Z739,Z739⟩,⟨Z1760,Z6290,Z1760,Z1760⟩,⟨(R u112 Z2487 112),Z7129,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3641,(R (R Z7771 u35 35) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z182,Z4404,Z182,Z182⟩,⟨(R (R Z1144 u85 85) u118 118),Z5430,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2018,Z6738,Z2018,Z2018⟩,⟨Z2994,(R Z7291 u74 74),Z2994,Z2994⟩⟩,⟨⟨Z330,Z4876,Z330,Z330⟩,⟨(R u89 Z1400 89),Z5815,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2218,(R (R Z6876 u59 59) u118 118),Z2218,Z2218⟩,⟨(R (R Z3233 u55 55) u59 59),(R Z7410 u77 77),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨(R Z562 u67 67),Z5067,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1600 96),(R Z6110 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),(R (R Z7029 u59 59) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3449,(R Z7589 u19 19),Z3449,Z3449⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5220,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1851,(R (R Z6332 u77 77) u118 118),Z1851,Z1851⟩,⟨(R u52 (R u51 Z2637 51) 52),Z7157,(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩,⟨Z3706,(R Z7809 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4751,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1209 32),Z5501,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),(R Z6766 u19 19),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3052,Z7313,Z3052,Z3052⟩⟩,⟨⟨Z372,Z4921,Z372,Z372⟩,⟨(R u96 Z1440 96),Z5872,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2238,(R Z6910 u74 74),Z2238,Z2238⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7454 u35 35) u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z616,Z5104,Z616,Z616⟩,⟨(R u96 Z1644 96),Z6168,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R Z7055 u19 19),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3496,(R Z7611 u19 19),Z3496,Z3496⟩⟩,⟨⟨Z922,Z5259,Z922,Z922⟩,⟨Z1901,Z6400,Z1901,Z1901⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7188 u74 74) u77 77),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3764⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4782,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u89 Z1286 89),Z5649,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2133,(R Z6793 u19 19),Z2133,Z2133⟩,⟨Z3133,(R Z7357 u118 118),Z3133,Z3133⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4984,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1499 89),Z5990,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2279 112),(R Z6939 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3339,(R (R Z7488 u59 59) u77 77),Z3339,Z3339⟩⟩,⟨⟨Z677,Z5142,Z677,Z677⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6234 u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2466 48),Z7085,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3578,(R Z7740 u35 35),Z3578,Z3578⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5280,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1934,(R Z6550 u118 118),Z1934,Z1934⟩,⟨(R Z2864 u55 55),(R Z7214 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32272 ok32272)
