import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s35028 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3457393) (lf 2113542) (lf 2113542)) (node (lf 100617059377319) (lf 7896161325630509187124) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710789) (lf 1108000967859552338) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 1107993268392067092) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093893) (lf 8043699229632225706000) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670225) (lf 9372081013107238862932) (lf 3288670225) (lf 3288670225)) (node (lf 133604958691475) (lf 7453232278088559411208) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130745) (lf 7231871359099246788634) (lf 16712130745) (lf 16712130745))) (node (node (lf 47830433718279) (lf 7822230220953321111580) (lf 47830433718279) (lf 47830433718279)) (node (lf 16711622809) (lf 1157516373229092878) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978075) (lf 7748380185467472363532) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326211) (lf 7748542329347709157414) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025429) (lf 9297996769550045495326) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564849) (lf 1157536165243994138) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 9224119712466432475150) (lf 14967038111) (lf 14967038111)) (lf 3326259))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 12416524455) (lf 7896125297933001785398) (lf 12416524455) (lf 12416524455)) (node (lf 130305886871693) (lf 8707493781512778776584) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 7748326147769501958166) (lf 1974385) (lf 1974385))) (node (node (lf 43433863667727) (lf 8043492068447412797464) (lf 43433863667727) (lf 43433863667727)) (node (lf 29140480991253) (lf 137449759055994) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818709) (lf 7748542312855034740744) (lf 5704818709) (lf 5704818709)) (node (lf 138005018534075) (lf 9224254827052323602458) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 819742003801809042) (lf 9371783744745506291740) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094124085) (lf 141297310679060) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066955) (lf 9076707888363561631756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440913) (lf 1062960569982206002) (lf 3440913) (lf 3440913))) (node (node (lf 52228882915343) (lf 9150666011339979096094) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857270853) (lf 1157540563961659428) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 8707809036785230168078) (lf 1826977) (lf 1826977)) (lf 3227973))) (node (node (node (lf 110510650499205) (lf 5829855753602429288464) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 8043699252721969889338) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712335) (lf 747672307484491784) (lf 1712335) (lf 1712335)) (node (lf 204517216518196) (lf 8707610882799672016918) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 9346855575561) (lf 9298077831044803428376) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258007) (lf 1062938031873163272) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856315822102) (lf 9224011624975863758860) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1153060609606910140) (lf 9224119724561060380708) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 84628054252200188107194376) (lf 6862945487022662680606) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 129753177489428) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1125977980355641358) (lf 8389369947) (lf 8389369947)) (node (lf 3195163) (lf 9076861041537218084932) (lf 3195163) (lf 3195163))) (node (node (lf 270367) (lf 9298077842039919706156) (lf 270367) (lf 270367)) (node (lf 1753294) (lf 1157554857747251238) (lf 1753294) (lf 1753294)) (node (lf 15906676901) (lf 747682203089190932) (lf 15906676901) (lf 15906676901)) (lf 3490125))) (node (node (node (lf 13624369291) (lf 9150296708473952649232) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 9298113888429124780108) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 6125012661583527231496) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672215) (lf 9076707893861119770646) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14161207443) (lf 8043492070646436053020) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 1157532865769537548) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 693631311784656908) (lf 5973385241) (lf 5973385241)) (node (lf 2105473) (lf 8707809048879858073636) (lf 2105473) (lf 2105473))) (node (node (lf 120407194837147) (lf 9150395795362336374814) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 1157536164975558678) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 8707556835206096961550) (lf 16980353181) (lf 16980353181)) (lf 3326245)) (node (node (lf 95119098552453) (lf 8855256909476329340980) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 1157536168062566468) (lf 1663051) (lf 1663051)) (node (lf 136354744303784) (lf 91262820859924) (lf 136354744303784) (lf 136354744303784)) (lf 3318163)))) (node (node (node (node (lf 9799024772) (lf 3178869) (lf 9799024772) (lf 9799024772)) (node (lf 12215238823) (lf 9298113875234985246772) (lf 12215238823) (lf 12215238823)) (node (lf 59928820162629) (lf 1157560360003092588) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135039063399366828) (lf 1107996566926999572) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7526974222789667537028) (lf 8043735258429244735504) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702673) (lf 9298239996915272777818) (lf 11879702673) (lf 11879702673)) (node (lf 1089990970954121427) (lf 9224119709167897591816) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827377979451) (lf 9076545766473557393434) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47832447049751) (lf 6863008536317934354460) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576115739) (lf 909805195020738574) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626341195803) (lf 882782497342373900) (lf 67626341195803) (lf 67626341195803)) (node (lf 3514795) (lf 8707809049979369701414) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280084) (lf 8043699237328807100446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548465) (lf 1062938033081122842) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 1062927584633176078) (lf 778333) (lf 778333)) (lf 3506491))) (node (node (node (lf 22541129293831) (lf 3391869) (lf 22541129293831) (lf 22541129293831)) (node (lf 11342749833) (lf 7822347328837284118582) (lf 11342749833) (lf 11342749833)) (node (lf 8707854109071898132676) (lf 6051171642093026263048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974509) (lf 6125057705276382412822) (lf 1974509) (lf 1974509))) (node (node (lf 9961593105864873598982) (lf 7527046284777389129752) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3557072917) (lf 88519813005320) (lf 3557072917) (lf 3557072917)) (node (lf 990910679573217476) (lf 9224317867551502254088) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1135045111048782010) (lf 8707809043382299934746) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 963870386419851410) (lf 8043699236229295472668) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074925) (lf 141298250317844) (lf 4094074925) (lf 4094074925)) (node (lf 138003407855819) (lf 9224317869750525509644) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178773) (lf 1108000964973576242) (lf 3178773) (lf 3178773))) (node (node (lf 86441664234464075638292494) (lf 7822230227550390878248) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117111747322053) (lf 1157560355171254308) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 9224480000436622770190) (lf 1810593) (lf 1810593)) (lf 3424585))) (node (node (node (lf 900803498022609028) (lf 5829873768000938803216) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11068532865974057410572) (lf 7896161328929044070458) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13893197967) (lf 945830694041583624) (lf 13893197967) (lf 13893197967)) (node (lf 69827109511255) (lf 909809593067388950) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907356971112272592904) (lf 9298275989428408090648) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107859607) (lf 725157614727577612) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038163) (lf 882782497342128140) (lf 14967038163) (lf 14967038163)) (node (lf 2089087) (lf 1062939679261081636) (lf 2089087) (lf 2089087))) (node (node (lf 972878685320454280) (lf 8043555122140730982430) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341815) (lf 141304022384660) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 7231799294908138962958) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 9076743951245441122378) (lf 3375389) (lf 3375389))) (node (node (lf 1319071) (lf 9372026947921477763116) (lf 1319071) (lf 1319071)) (node (lf 12101460473106039078920) (lf 107762944606258) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175112393) (lf 945840589646282772) (lf 16175112393) (lf 16175112393)) (lf 3162451))) (node (node (node (lf 42333143965709) (lf 8043564121643404345360) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226791) (lf 9150666036628746534988) (lf 12819226791) (lf 12819226791)) (node (lf 14027432081) (lf 7748326140072920563720) (lf 14027432081) (lf 14027432081)) (node (lf 140204310421687) (lf 9076861016248450646038) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 46731190542357) (lf 9371657643955939688476) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 1157540562351046668) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 9076491715581447454732) (lf 14564384969) (lf 14564384969)) (node (lf 1056881) (lf 9224434976534976888868) (lf 1056881) (lf 1056881))) (node (node (lf 120409073885339) (lf 8043600158137004769310) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 1157554856673509398) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 7231862345302922264590) (lf 6376087583) (lf 6376087583)) (lf 3457321)) (node (node (lf 810742502202318980) (lf 7822257255745224917044) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 181424653697099) (lf 1157554859760517188) (lf 181424653697099) (lf 181424653697099)) (node (lf 68727060930605) (lf 1062940778772611092) (lf 68727060930605) (lf 68727060930605)) (lf 3473761)))) (node (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 9298276004821570879540) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 5239505895649074839560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114734799) (lf 1126015363751493652) (lf 17114734799) (lf 17114734799))) (node (node (lf 7527046286980976582788) (lf 6862891440528599253016) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686377) (lf 9372081032898448162936) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970954113170) (lf 1062924286098292744) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1702428837122097210) (lf 945840589646479386) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10256777044238889312262) (lf 7527109337371195686940) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11585104751533025091610) (lf 945844441963970574) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072629275) (lf 1107962482066341900) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178765) (lf 9224434977634488516646) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228684) (lf 9298086841542593069086) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515681) (lf 1157560354500165658) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 7748515294555805351950) (lf 761937) (lf 761937)) (lf 3408193))) (node (node (node (lf 40134925950983) (lf 3506557) (lf 40134925950983) (lf 40134925950983)) (node (lf 11745468555) (lf 9150548930943806783542) (lf 11745468555) (lf 11745468555)) (node (lf 8707854107422429315212) (lf 7453124191697502322696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 7748371183765775745046) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198713999) (lf 8043591147639215128600) (lf 113811198713999) (lf 113811198713999)) (node (lf 12349513892) (lf 738678858701897736) (lf 12349513892) (lf 12349513892)) (node (lf 120960574963908) (lf 6051171644292049518604) (lf 120960574963908) (lf 120960574963908)) (node (lf 8389615709) (lf 9224434971037418749978) (lf 8389615709) (lf 8389615709))) (node (node (lf 48929945346069) (lf 8043735265026314502172) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107757) (lf 107756703195156) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 738668406630416398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 1126035154961088562) (lf 3211543) (lf 3211543))) (node (node (lf 122606218076303) (lf 9298077839840896450600) (lf 122606218076303) (lf 122606218076303)) (node (lf 954875284611965060) (lf 141298384650278) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1712289) (lf 82466727706644) (lf 1712289) (lf 1712289)) (lf 3162443))) (node (node (node (lf 9597722763) (lf 7600761199080276983824) (lf 9597722763) (lf 9597722763)) (node (lf 12684992677) (lf 9150566947541339553850) (lf 12684992677) (lf 12684992677)) (node (lf 7583965263) (lf 6124994647185017716744) (lf 7583965263) (lf 7583965263)) (node (lf 66528440148023) (lf 1125982378402398230) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 79724190736521) (lf 6420178592157042720796) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 1157507577001721868) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577716439) (lf 1107962482066096140) (lf 16577716439) (lf 16577716439)) (node (lf 14093889002893577470014) (lf 7748515306650433257508) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 50031738724379) (lf 9150368773764572102686) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 747686058896179222) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 9076473702282449567758) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 9224480033421971603530) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 9297996778346138517550) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 115459526115378) (lf 13490495625) (lf 13490495625)) (node (lf 15369576617) (lf 747687700647411732) (lf 15369576617) (lf 15369576617)) (lf 3293523))) (node (node (node (lf 1207006484530069517) (lf 7896017190651223769104) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1433743) (lf 9372081008709192351820) (lf 1433743) (lf 1433743)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (node (lf 1144050661371822262) (lf 738675004639838234) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1243039678521868309) (lf 6862963500321660567580) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416639145) (lf 1125988426924900364) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 7231862344203410636812) (lf 16711885013) (lf 16711885013)) (node (lf 2105585) (lf 945847186716246054) (lf 2105585) (lf 2105585))) (node (node (lf 6862900449933387776138) (lf 7379535385880762466334) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 516145) (lf 738678859909857306) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 9076536752677232869390) (lf 8523604047) (lf 8523604047)) (lf 3457325)) (node (node (lf 1026919682631049348) (lf 7822338320538517733428) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119860593524939) (lf 945866983227408458) (lf 119860593524939) (lf 119860593524939)) (node (lf 1639371844329504812) (lf 111055640870932) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3178861)))) (node (node (node (node (lf 1006706695) (lf 3473785) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 8043618185729653817398) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871749) (lf 6124949611188743929864) (lf 130305886871749) (lf 130305886871749)) (node (lf 17047617742) (lf 6125012669280108625942) (lf 17047617742) (lf 17047617742))) (node (node (lf 25840603766799) (lf 6641539518842936737816) (lf 25840603766799) (lf 25840603766799)) (node (lf 168229171789875) (lf 88521021857818) (lf 168229171789875) (lf 168229171789875)) (node (lf 46734814781461) (lf 7748515291257270468616) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067229371) (lf 7453367395972985421850) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 118209782161559) (lf 8043618171436002656284) (lf 118209782161559) (lf 118209782161559)) (node (lf 16845889723) (lf 1157560353694859278) (lf 16845889723) (lf 16845889723)) (node (lf 121510733439131) (lf 8707745985290935238668) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326221) (lf 1062957271447273522) (lf 3326221) (lf 3326221))) (node (node (lf 17044242358287) (lf 8855419026968287068190) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105505) (lf 882795697723179044) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 7748542316153569624078) (lf 1827037) (lf 1827037)) (lf 3522881))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (node (lf 11678351498) (lf 9372062982216054931510) (lf 11678351498) (lf 11678351498)) (node (lf 12322848423588720623630) (lf 9224011622776840503304) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 8120868917) (lf 747680004871340054) (lf 8120868917) (lf 8120868917))) (node (node (lf 927837190414786698) (lf 7527109335172172431384) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 31339772796967) (lf 1157532865501102088) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 7453124193896525578252) (lf 65426915254295) (lf 65426915254295)) (node (lf 114852675792889672121417788) (lf 7453232293481722200100) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48929945329673) (lf 9298140883638609985564) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107357) (lf 111055640731668) (lf 12685107357) (lf 12685107357)) (node (lf 9224362949183415074970) (lf 909805195020632078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424537) (lf 9224281871739832057924) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627843104918) (lf 8855247897879028072492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14430101705) (lf 1157536166049300518) (lf 14430101705) (lf 14430101705)) (node (lf 1941733) (lf 1062931982679457812) (lf 1941733) (lf 1941733)) (lf 3293515))) (node (node (node (lf 10403045515) (lf 6641539514444890226704) (lf 10403045515) (lf 10403045515)) (node (lf 15906349229) (lf 9372081006510169096264) (lf 15906349229) (lf 15906349229)) (node (lf 7583965257) (lf 7748308125674411048968) (lf 7583965257) (lf 7583965257)) (node (lf 7986667575) (lf 9076680872263355498518) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674638256168252850316) (lf 7526983236581629083676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107986675685179542) (lf 1157515273583230988) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973401673) (lf 7748308127873434304524) (lf 5973401673) (lf 5973401673)) (node (lf 17114816759) (lf 7748542328248197529636) (lf 17114816759) (lf 17114816759))) (node (node (lf 1270064576834273307) (lf 7600869293167915466782) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341855) (lf 141297310908438) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 693632411296284686) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 9224480052113669275756) (lf 3178789) (lf 3178789))) (node (node (lf 160531650773029) (lf 7527091336166825705524) (lf 160531650773029) (lf 160531650773029)) (node (lf 14564270217) (lf 141303753916466) (lf 14564270217) (lf 14564270217)) (node (lf 16711753897) (lf 945846087204503572) (lf 16711753897) (lf 16711753897)) (lf 3359063))) (node (node (node (lf 95117487743109) (lf 8043600150440423374864) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719377) (lf 8855419056655101018196) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 7748371176069194350600) (lf 185823505596499) (lf 185823505596499)) (node (lf 2039929) (lf 8707601877799440515098) (lf 2039929) (lf 2039929))) (node (node (lf 17044108140551) (lf 6862972507520915324956) (lf 17044108140551) (lf 17044108140551)) (node (lf 12416622745) (lf 725162012908371982) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 9224110704167666089996) (lf 16711884953) (lf 16711884953)) (node (lf 3227907) (lf 7748515307749944885286) (lf 3227907) (lf 3227907))) (node (node (lf 8043618171440365453450) (lf 7896044219945569435678) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1056817) (lf 88521021210650) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 7453232281387094294542) (lf 14967070927) (lf 14967070927)) (lf 3195187)) (node (node (lf 2751782919) (lf 9298077846437966217268) (lf 2751782919) (lf 2751782919)) (node (lf 1679437) (lf 1126010968322555978) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 137447141163028) (lf 139104396091597) (lf 139104396091597)) (lf 3285391))))) (node (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 100067236446375) (lf 8043735278220454035508) (lf 100067236446375) (lf 100067236446375)) (node (lf 42336231399437) (lf 1157560358258262098) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 1126007667169984532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 9150503874056812068880) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703057) (lf 9150666042126304673878) (lf 7583703057) (lf 7583703057)) (node (lf 133605361377491) (lf 7748380183268449107976) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315055288) (lf 7453232287984164061210) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 47832447000599) (lf 8043591149838238384156) (lf 47832447000599) (lf 47832447000599)) (node (lf 9150418326558640242840) (lf 88520215904270) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232909905995) (lf 8707610877302113878028) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 8707773021182350671910) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069845) (lf 9371783745845017919518) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564833) (lf 945844442769276954) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 882783596854001678) (lf 17114587343) (lf 17114587343)) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3244411) (lf 2617434119) (lf 2617434119)) (node (lf 11342766217) (lf 8043699250522946633782) (lf 11342766217) (lf 11342766217)) (node (lf 114912724033677) (lf 9224002615577585745928) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577380161132188794928) (lf 8707556839604143472662) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 9961448981879765196806) (lf 9150296712871999160344) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3557187621) (lf 725156514947497992) (lf 3557187621) (lf 3557187621)) (node (lf 102762089264516544363790356) (lf 9076707886164538376200) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144052860663513306) (lf 7748542322750639390746) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 963857191877664914) (lf 8043681221830785957916) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094124077) (lf 88521021014036) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356819) (lf 9224281840953506480140) (lf 138003676356819) (lf 138003676356819)) (node (lf 3457297) (lf 1107996566926999602) (lf 3457297) (lf 3457297))) (node (node (lf 52231030431771) (lf 9298239963929923944478) (lf 52231030431771) (lf 52231030431771)) (node (lf 178125984563269) (lf 1062939682818326564) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810649) (lf 9076743918260092289038) (lf 1810649) (lf 1810649)) (lf 3260741))) (node (node (node (lf 110511187435657) (lf 6641512492847125954576) (lf 110511187435657) (lf 110511187435657)) (node (lf 59927477723173) (lf 9150503897146556252218) (lf 59927477723173) (lf 59927477723173)) (node (lf 14966972619) (lf 74770146295816) (lf 14966972619) (lf 14966972619)) (node (lf 204517484953652) (lf 9076545764274534137878) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 44531361898509) (lf 7896161310237346398232) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633159703) (lf 1157560353292206088) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384979) (lf 738667307118788620) (lf 14564384979) (lf 14564384979)) (node (lf 1153060609606779068) (lf 882795691481907236) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 972865490711134344) (lf 8043537107742221467678) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16980091053) (lf 141303082745876) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 6051207674188580175886) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 9224434994127162933316) (lf 3244315) (lf 3244315))) (node (node (lf 270365) (lf 8043735273822407524396) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 1157560355305472038) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 84665750994964) (lf 15369543845) (lf 15369543845)) (lf 3359055))) (node (node (node (lf 1663115) (lf 9297870661063897497616) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 9298122895628379537484) (lf 11879702695) (lf 11879702695)) (node (lf 14027448465) (lf 693629112761401352) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 9224281846451064619030) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161240211) (lf 8855148809891132719132) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 909815644810723340) (lf 8120639543) (lf 8120639543)) (node (lf 5973286937) (lf 7231817308207136849932) (lf 5973286937) (lf 5973286937)) (node (lf 1056895) (lf 9076743930354720194596) (lf 1056895) (lf 1056895))) (node (node (lf 102814874558611) (lf 9297969747952281223198) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292319) (lf 945844442500841494) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 9224065669270903930894) (lf 6376087639) (lf 6376087639)) (lf 3211559)) (node (node (lf 125905692598437) (lf 9297978767246163886132) (lf 125905692598437) (lf 125905692598437)) (node (lf 50033081294923) (lf 945863684692525124) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549610152) (lf 882796790993436692) (lf 136355549610152) (lf 136355549610152)) (lf 3375457)))) (node (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 9150566944242804670516) (lf 1384489) (lf 1384489)) (node (lf 59929625468997) (lf 1126029660020228204) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080994217999302828) (lf 1126010965704917012) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7527046280383705464964) (lf 9372080975723843518480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686313) (lf 9298276025712291807322) (lf 11879686313) (lf 11879686313)) (node (lf 981902380739747986) (lf 882780298319118344) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727731871803) (lf 9224119719063502241818) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10256632915856673923078) (lf 7896026204447548293148) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 67624193450035) (lf 909815644944941070) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626072694859) (lf 909804095509250060) (lf 67626072694859) (lf 67626072694859)) (node (lf 3547567) (lf 9076743931454231822374) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280076) (lf 9298077834343338311710) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 1157554856941944858) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 1107963581577969678) (lf 778329) (lf 778329)) (lf 3522875))) (node (node (node (lf 40133315338247) (lf 3416479) (lf 40133315338247) (lf 40133315338247)) (node (lf 12416524425) (lf 8043708257722201391158) (lf 12416524425) (lf 12416524425)) (node (lf 8117504253868195217548) (lf 6124958618387998687240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974481) (lf 738672805616582678) (lf 1974481) (lf 1974481))) (node (node (lf 96216999387275) (lf 7527055291976643887128) (lf 96216999387275) (lf 96216999387275)) (node (lf 103366442524836) (lf 141296371138568) (lf 103366442524836) (lf 103366442524836)) (node (lf 990910679573217476) (lf 9076861008551869251592) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144052310303523002) (lf 9076743924857162055706) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1253401) (lf 9298077833243826683932) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 141298384551956) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 9076861010750892507148) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 1126015363751493682) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614550798350) (lf 9150395800859894513704) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 112713432342661) (lf 1125990077601628196) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105561) (lf 693636807732150292) (lf 2105561) (lf 2105561)) (lf 3457353))) (node (node (node (lf 900812294115631236) (lf 6641530507245635469328) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 90673421238059478307602444) (lf 8043735281518988918842) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1827023) (lf 1107960283042840584) (lf 1827023) (lf 1827023)) (node (lf 69827109511223) (lf 945838390623223830) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849072140) (lf 9372080980121890029592) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 88520081440780) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650899) (lf 909804095509004300) (lf 16577650899) (lf 16577650899)) (node (lf 69827243728991) (lf 1107975676205875236) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1269787) (lf 6641611579735509680158) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 725164212468531222) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 7453160223793056235534) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 9224317903835385970762) (lf 3391773) (lf 3391773))) (node (node (lf 1319069) (lf 9372080991117006307372) (lf 1319069) (lf 1319069)) (node (lf 14027399365) (lf 141300398063666) (lf 14027399365) (lf 14027399365)) (node (lf 16175112361) (lf 1062934181702746132) (lf 16175112361) (lf 16175112361)) (lf 3195219))) (node (node (node (lf 42334217707533) (lf 7379508356586416799760) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745419407) (lf 9298239989218691383372) (lf 11745419407) (lf 11745419407)) (node (lf 16174948553) (lf 8707556831907562078216) (lf 16174948553) (lf 16174948553)) (node (lf 135805995245751) (lf 9224434968838395494422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 46732801155093) (lf 6641584557038233780252) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639529) (lf 1062938032141598732) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 9224065668171392303116) (lf 16711885015) (lf 16711885015)) (node (lf 2105599) (lf 9224480012531250675748) (lf 2105599) (lf 2105599))) (node (node (lf 102815008776339) (lf 8855256897381701435422) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325151) (lf 1157560354231730198) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 7453223274187839537166) (lf 6376054863) (lf 6376054863)) (lf 3506473)) (node (node (lf 1026919682631073957) (lf 8043618184630142189620) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 181425459003467) (lf 1157560357318737988) (lf 181425459003467) (lf 181425459003467)) (node (lf 62129722466349) (lf 1107976775717404692) (lf 62129722466349) (lf 62129722466349)) (lf 3490145)))) (node (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 10920724719606218145800) (lf 9372062981116543303732) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912724082885) (lf 630578715964833800) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734767) (lf 1108015258624950292) (lf 17114734767) (lf 17114734767))) (node (node (lf 1171471) (lf 7526974227183351070744) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 88519813898248) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 1107960283043086344) (lf 1744981) (lf 1744981)) (node (lf 1702429936633724986) (lf 1062934181702942746) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10256777044239291965446) (lf 7600896313666168111132) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685107355) (lf 1062938032275816462) (lf 12685107355) (lf 12685107355)) (node (lf 104576584825608357357895706) (lf 1125976880844259340) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 9224480013630762303526) (lf 3244301) (lf 3244301))) (node (node (lf 990895282853224602) (lf 7896161313535881281566) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105529) (lf 1125988427864424474) (lf 2105529) (lf 2105529)) (node (lf 1056857) (lf 8707745986390446866446) (lf 1056857) (lf 1056857)) (lf 3440961))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550774923) (lf 8855419040162426601526) (lf 12550774923) (lf 12550774923)) (node (lf 8707854109071898083468) (lf 7748272096877392019464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846315731) (lf 8707601875600417259542) (lf 16846315731) (lf 16846315731))) (node (node (lf 113811198828687) (lf 9297969744653746339864) (lf 113811198828687) (lf 113811198828687)) (node (lf 12617949348) (lf 747686057956655112) (lf 12617949348) (lf 12617949348)) (node (lf 120960776315076) (lf 6124958620587021942796) (lf 120960776315076) (lf 120960776315076)) (node (lf 68727732019261) (lf 9224480007033692536858) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31337759301641) (lf 8043744272225569259548) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107741) (lf 107762944606228) (lf 8389107741) (lf 8389107741)) (node (lf 8191345281055680184474) (lf 747675606019375118) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277079) (lf 7748542345840383574084) (lf 3277079) (lf 3277079))) (node (node (lf 105014031999119) (lf 9372080988917983051816) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026932878649892996) (lf 882796797234806822) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9445732885817342951584) (lf 882787994900283412) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195211))) (node (node (node (lf 10403029131) (lf 7822122127965194256400) (lf 10403029131) (lf 10403029131)) (node (lf 11611185293) (lf 9298140900131284402234) (lf 11611185293) (lf 11611185293)) (node (lf 5436465169) (lf 675614714251886600) (lf 5436465169) (lf 5436465169)) (node (lf 8523800663) (lf 7453367393773962166294) (lf 8523800663) (lf 8523800663))) (node (node (lf 97316511015053) (lf 6641539521041959993372) (lf 97316511015053) (lf 97316511015053)) (node (lf 855785096552431766) (lf 725164211797442572) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14967038103) (lf 1125976880844013580) (lf 14967038103) (lf 14967038103)) (node (lf 115457138711704186634616894) (lf 8707745998485074772004) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50031738740763) (lf 9297942726354516951070) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 747680010172940310) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 9224047654872394416142) (lf 16980353243) (lf 16980353243)) (node (lf 3359007) (lf 9076861049233799479378) (lf 3359007) (lf 3359007))) (node (node (lf 29140078370853) (lf 9371783754641110941742) (lf 29140078370853) (lf 29140078370853)) (node (lf 1712329) (lf 141301337702450) (lf 1712329) (lf 1712329)) (node (lf 16712081609) (lf 90163309215764) (lf 16712081609) (lf 16712081609)) (lf 3342675))) (node (node (node (lf 1207006484530167821) (lf 8043591143241168617488) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 105015105872015) (lf 8043744303011894837332) (lf 105015105872015) (lf 105015105872015)) (node (lf 1522266157846528083) (lf 738665109035188232) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1117028513516011702) (lf 7231862351899992031258) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1243039680132481045) (lf 8043555121041219354652) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416639129) (lf 1157562552583929868) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 7453223273088327909388) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 1062940778772709414) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 7527109338470707314718) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 499769) (lf 1157515274522755098) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 9224110705267177717774) (lf 6375989279) (lf 6375989279)) (lf 3506477)) (node (node (lf 1368103) (lf 7896125296833490157620) (lf 1368103) (lf 1368103)) (node (lf 113263389532298) (lf 1157540566511796298) (lf 113263389532298) (lf 113263389532298)) (node (lf 1639378441399271468) (lf 115454224252948) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3244397)))) (node (node (node (node (lf 1543577607) (lf 3506553) (lf 1543577607) (lf 1543577607)) (node (lf 11342766245) (lf 9297996782744185028662) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 630578717978099720) (lf 112713566560397) (lf 112713566560397)) (node (lf 17047617710) (lf 693636809342795798) (lf 17047617710) (lf 17047617710))) (node (node (lf 43432789811215) (lf 6862900447727854010392) (lf 43432789811215) (lf 43432789811215)) (node (lf 168229171806259) (lf 141301337702433) (lf 168229171806259) (lf 168229171806259)) (node (lf 5704933397) (lf 8707745983091911983112) (lf 5704933397) (lf 5704933397)) (node (lf 139105067032763) (lf 7748515301152875118618) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 118208171532435) (lf 8855274910680699322396) (lf 118208171532435) (lf 118208171532435)) (node (lf 138001528610971) (lf 1125988427059118094) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139083) (lf 9076680866765797359628) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211535) (lf 1107993268392067122) (lf 3211535) (lf 3211535))) (node (node (lf 34636696870935) (lf 9150566932148176764958) (lf 34636696870935) (lf 34636696870935)) (node (lf 9445588753034933305504) (lf 1157532867380150308) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 8707773007988211138574) (lf 1827033) (lf 1827033)) (lf 3547567))) (node (node (node (lf 9740061028098951421958) (lf 3506559) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12483657866) (lf 9372080996614564446262) (lf 12483657866) (lf 12483657866)) (node (lf 1504253957957607438) (lf 675614712372822024) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 8389304373) (lf 7231871356900223533078) (lf 8389304373) (lf 8389304373))) (node (node (lf 927837191354318991) (lf 8043618169236979400728) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 34638307680295) (lf 909815644542287880) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470487) (lf 7748272099076415275020) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067180253) (lf 7748380198661611896868) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 84626873552489231146975240) (lf 9371927859933582409756) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091067) (lf 111061479538708) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 945833992576466958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473689) (lf 8707809066472044118084) (lf 3473689) (lf 3473689))) (node (node (lf 8191210140627843104910) (lf 8043618180232095678508) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14362984648) (lf 945847192018108454) (lf 14362984648) (lf 14362984648)) (node (lf 1876165) (lf 1107967979624251412) (lf 1876165) (lf 1876165)) (lf 3342667))) (node (node (node (lf 1171595) (lf 6862900443329807499280) (lf 1171595) (lf 1171595)) (node (lf 15906218125) (lf 7896161338824648720460) (lf 15906218125) (lf 15906218125)) (node (lf 5436416017) (lf 8707538817509052563464) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672243) (lf 9224254824853300346902) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7674638256168252850312) (lf 7600770212876601507868) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9076653869361651826838) (lf 747686058225090572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 8707538819708075819020) (lf 8120901719) (lf 8120901719)) (node (lf 17114816735) (lf 8707773020082839044132) (lf 17114816735) (lf 17114816735))) (node (node (lf 1270064576834289691) (lf 7822230222052832739358) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325111) (lf 882794047717539862) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 7231817309306648477710) (lf 14832803997) (lf 14832803997)) (lf 3227941)) (node (node (lf 160532187643941) (lf 7822239241346715402292) (lf 160532187643941) (lf 160532187643941)) (node (lf 1646729) (lf 137449758998578) (lf 1646729) (lf 1646729)) (node (lf 136355549839560) (lf 1062939679260966932) (lf 136355549839560) (lf 136355549839560)) (lf 3424599))) (node (node (node (lf 112710479126669) (lf 7527109330774125920272) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288703017) (lf 9150566961834990714964) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 9076536749378697986056) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147481) (lf 9076536759274302636058) (lf 8121147481) (lf 8121147481))) (node (node (lf 30238650343447) (lf 8043564128240474112028) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 725164211931660302) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 747674507313201164) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 8707745999584586399782) (lf 3260675) (lf 3260675))) (node (node (lf 8043618172539877081226) (lf 8043618172535514284062) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96718788214909369626001440) (lf 141297579343898) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 7748380186566983991310) (lf 17114587355) (lf 17114587355)) (lf 3227955)) (node (node (lf 3691372583) (lf 9371864822732938641460) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921925) (lf 1157562556744679498) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091565) (lf 909834881834975252) (lf 139104396091565) (lf 139104396091565)) (lf 3375473))))) (node (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 11678318759) (lf 8855392017465150701620) (lf 11678318759) (lf 11678318759)) (node (lf 59929625469003) (lf 1126015366369067090) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104127393965) (lf 945866977925742612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552966797) (lf 9298077826646756917264) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 9298276023513268551766) (lf 11879702701) (lf 11879702701)) (node (lf 120410953375891) (lf 8707610875103090622472) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 7748380193164053757978) (lf 2056315) (lf 2056315))) (node (node (lf 30238650327047) (lf 8855247889082935050268) (lf 30238650327047) (lf 30238650327047)) (node (lf 1531963) (lf 882794047180668942) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 9076545758776975998988) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 9076707902657212792870) (lf 3449251) (lf 3449251))) (node (node (lf 33537051025421) (lf 8043681222930297585694) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105535) (lf 1157540563290570778) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 909805195020877838) (lf 14966972575) (lf 14966972575)) (lf 3522871))) (node (node (node (lf 1122313) (lf 3277179) (lf 1122313) (lf 1122313)) (node (lf 11879653541) (lf 9150503894947532996662) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 639585915219591176) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657395039200477232) (lf 9076491721079005593622) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 9961593097067841052678) (lf 9297870665461944008728) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 3557187605) (lf 1157502079175065608) (lf 3557187605) (lf 3557187605)) (node (lf 119311307530437) (lf 9224281838754483224584) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144052860663513274) (lf 8707773014585280905242) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 963870386017198226) (lf 7600977378459460927516) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094124061) (lf 141297579147284) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066907) (lf 8707809035685718540300) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490065) (lf 1126010965704917042) (lf 3490065) (lf 3490065))) (node (node (lf 34636696838159) (lf 9298275992726942973982) (lf 34636696838159) (lf 34636696838159)) (node (lf 178126521434181) (lf 1157554857613033508) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810641) (lf 9224317870850037137422) (lf 1810641) (lf 1810641)) (lf 3293509))) (node (node (node (lf 110512261243017) (lf 7526956208386795044880) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403915789) (lf 9298077849736501100602) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695947) (lf 882780298318872584) (lf 1695947) (lf 1695947)) (node (lf 2023543) (lf 9224119716864478986262) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398537) (lf 8043735262827291246616) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407855638) (lf 1125988426656464904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577667287) (lf 747674506507747340) (lf 16577667287) (lf 16577667287)) (node (lf 9445872513899808129212) (lf 909817289648783396) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 972878685320454294) (lf 6862963501421172195358) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091037) (lf 135250735710228) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 6124994650483552600078) (lf 8389369941) (lf 8389369941)) (node (lf 3277083) (lf 9224480030123436720196) (lf 3277083) (lf 3277083))) (node (node (lf 270361) (lf 8855419034664868462636) (lf 270361) (lf 270361)) (node (lf 1477229061188648968) (lf 1125991177113255974) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 974887) (lf 882790193923571732) (lf 974887) (lf 974887)) (lf 3457359))) (node (node (node (lf 1155085) (lf 6641584550441164013584) (lf 1155085) (lf 1155085)) (node (lf 1450159) (lf 8855419052257054507084) (lf 1450159) (lf 1450159)) (node (lf 14027432137) (lf 7231817306008113594376) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 8707809041183276679190) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 115459056910483) (lf 9150296715071022415900) (lf 115459056910483) (lf 115459056910483)) (node (lf 3825639449) (lf 1157536164304470028) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 7748326142271943819276) (lf 8120901657) (lf 8120901657)) (node (lf 1056893) (lf 9224317882944665042980) (lf 1056893) (lf 1056893))) (node (node (lf 120407060603027) (lf 6863008537417445982238) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325175) (lf 1157540563022135318) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 6125057700878335901710) (lf 6376087631) (lf 6376087631)) (lf 3309863)) (node (node (lf 99517145063557) (lf 9371765743541136310324) (lf 99517145063557) (lf 99517145063557)) (node (lf 1486237360290627659) (lf 1157540566109143108) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1941613) (lf 909818389160312852) (lf 1941613) (lf 1941613)) (lf 3408225)))) (node (node (node (node (lf 11074084997) (lf 3309941) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 9298140896832749518900) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551661581) (lf 1157562559026380908) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399170220) (lf 1062964968028782612) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7527046286980976582794) (lf 5829873772398985314328) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 9372063014101892137072) (lf 11879686289) (lf 11879686289)) (node (lf 1089988771796639890) (lf 909801896485994504) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827243499579) (lf 882790193923768346) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10256777031044749778950) (lf 8043600157037493141532) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 67624193450011) (lf 909805198712061966) (lf 67624193450011) (lf 67624193450011)) (node (lf 50033349713947) (lf 945832893065084940) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 9224317884044176670758) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736230924) (lf 8043708244528061857822) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105533) (lf 1107974029354909722) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 1125977980355887118) (lf 778321) (lf 778321)) (lf 3350935))) (node (node (node (lf 22541666164743) (lf 3441021) (lf 22541666164743) (lf 22541666164743)) (node (lf 6789194545579406164104) (lf 8043735279319965663286) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8707800064226900869260) (lf 639585917232857096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974449) (lf 7231862349700968775702) (lf 1974449) (lf 1974449))) (node (node (lf 113809185431691) (lf 6715425574329711493144) (lf 113809185431691) (lf 113809185431691)) (node (lf 103366442524836) (lf 725162012505718792) (lf 103366442524836) (lf 103366442524836)) (node (lf 120960776315090) (lf 9224479997138087886856) (lf 120960776315090) (lf 120960776315090)) (node (lf 2072701) (lf 9224317877447106904090) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 8043708243428550230044) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 10804936724) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855771) (lf 675618010907705358) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293461) (lf 1108015258624950322) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614550765582) (lf 9297969753449839362088) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111478853765) (lf 1157562554194542628) (lf 117111478853765) (lf 117111478853765)) (node (lf 1777825) (lf 738672804676943892) (lf 1777825) (lf 1777825)) (lf 3490121))) (node (node (node (lf 900812294652502148) (lf 6862891436130552741904) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879686309) (lf 8043744288718243676218) (lf 11879686309) (lf 11879686309)) (node (lf 14966972559) (lf 1125974681820758024) (lf 14966972559) (lf 14966972559)) (node (lf 8121147479) (lf 1062931982679687190) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907429036952849072136) (lf 6198817663272125448220) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 105015642742935) (lf 141296639574028) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134423) (lf 945832893064839180) (lf 14430134423) (lf 14430134423)) (node (lf 69827243728959) (lf 1125990074983792676) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 32437673631771) (lf 6862972508620426952734) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 738678859641421846) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 7748308128972945932302) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 9076861044835752968266) (lf 3440925) (lf 3440925))) (node (node (lf 1319065) (lf 8043591159733843034158) (lf 1319065) (lf 1319065)) (node (lf 14564270277) (lf 111061479538738) (lf 14564270277) (lf 14564270277)) (node (lf 16711983305) (lf 1107970178647539732) (lf 16711983305) (lf 16711983305)) (lf 3227987))) (node (node (node (lf 42334217805837) (lf 7527082309176361648144) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433767) (lf 9298276018015710412876) (lf 1433767) (lf 1433767)) (node (lf 14027399313) (lf 9076491713382424199176) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 9224480004834669281302) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46732801187861) (lf 6862945485923151052828) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639513) (lf 1157554856002420748) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 6125057699778824273932) (lf 14564384921) (lf 14564384921)) (node (lf 2105597) (lf 882796790993535014) (lf 2105597) (lf 2105597))) (node (node (lf 120407194820755) (lf 9150404802561591132190) (lf 120407194820755) (lf 120407194820755)) (node (lf 516157) (lf 1125988427595989014) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 7748371179367729233934) (lf 8523604055) (lf 8523604055)) (lf 3522857)) (node (node (lf 1026915284316102788) (lf 7822320306140008218676) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 181425459019851) (lf 1126007669787672644) (lf 181425459019851) (lf 181425459019851)) (node (lf 68726792233005) (lf 1125991174495322132) (lf 68726792233005) (lf 68726792233005)) (lf 3514795)))) (node (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 10920724719606218129416) (lf 9372080995515052818484) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114912724082829) (lf 5534653800828964536328) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174932143) (lf 1126029657402867732) (lf 16174932143) (lf 16174932143))) (node (node (lf 17043571204103) (lf 8043483061248158040088) (lf 17043571204103) (lf 17043571204103)) (node (lf 1378133375436881971) (lf 88520082333708) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 6241820755) (lf 1125974681821003784) (lf 6241820755) (lf 6241820755)) (node (lf 140204713140467) (lf 1107970178647736346) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 100615582834835) (lf 7822257242551085383708) (lf 100615582834835) (lf 100615582834835)) (node (lf 16845873339) (lf 1157554856136638478) (lf 16845873339) (lf 16845873339)) (node (lf 121510733439179) (lf 7453367388276404027404) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260685) (lf 909834881834975282) (lf 3260685) (lf 3260685))) (node (node (lf 990895282853224588) (lf 8043735266125826129950) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1450145) (lf 747687708901818404) (lf 1450145) (lf 1450145)) (node (lf 1056849) (lf 9076680867865308987406) (lf 1056849) (lf 1056849)) (lf 3473729))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550791307) (lf 9298140897932261146678) (lf 12550791307) (lf 12550791307)) (node (lf 1695823) (lf 8707502788712033533960) (lf 1695823) (lf 1695823)) (node (lf 8389599317) (lf 9076536757075279380502) (lf 8389599317) (lf 8389599317))) (node (node (lf 783713206245908618) (lf 7527091320773662916632) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103366442524836) (lf 88519813251080) (lf 103366442524836) (lf 103366442524836)) (node (lf 1761367) (lf 639588116256112652) (lf 1761367) (lf 1761367)) (node (lf 8389501021) (lf 747687701452734500) (lf 8389501021) (lf 8389501021))) (node (node (lf 48929945346057) (lf 8855419025868775440412) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107381) (lf 107760797122580) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 78068681179150) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375385) (lf 8707773037675025088580) (lf 3375385) (lf 3375385))) (node (node (lf 7010483411371519295630) (lf 7527082324569524437036) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1026937276696404100) (lf 1157532867514368038) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1990885) (lf 909809593067159572) (lf 1990885) (lf 1990885)) (lf 3244363))) (node (node (node (lf 1155211) (lf 8043483056850111528976) (lf 1155211) (lf 1155211)) (node (lf 15906218149) (lf 9371927876426256826426) (lf 15906218149) (lf 15906218149)) (node (lf 5436448841) (lf 7231799291609604079624) (lf 5436448841) (lf 5436448841)) (node (lf 8523800631) (lf 7748515298953851863062) (lf 8523800631) (lf 8523800631))) (node (node (lf 6493974569610265067656) (lf 6862900449926877265948) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1107989974287311014) (lf 1157509776025010188) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577650839) (lf 6051207673089068548108) (lf 16577650839) (lf 16577650839)) (node (lf 14093889002893577273406) (lf 9076680879959936892964) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1270046982769180699) (lf 6862999530218191224862) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228243487) (lf 1157516373765963798) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 6051225688587089690638) (lf 14832853149) (lf 14832853149)) (node (lf 3440927) (lf 9224435001823744327762) (lf 3440927) (lf 3440927))) (node (node (lf 1315079681447624741) (lf 8043708253324154880046) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14027399305) (lf 129753177489458) (lf 14027399305) (lf 14027399305)) (node (lf 16712081577) (lf 882795691481792532) (lf 16712081577) (lf 16712081577)) (lf 3391829))) (node (node (node (lf 95117487743115) (lf 9297969740255699828752) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819226791) (lf 9150548947436481200212) (lf 12819226791) (lf 12819226791)) (node (lf 185823237144659) (lf 7231862342004387381256) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144050661371592886) (lf 7453223280784909303834) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1243039680132513813) (lf 9297933718055750565916) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16711622839) (lf 88520215658510) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 7748371178268217606156) (lf 16711885001) (lf 16711885001)) (node (lf 3187075) (lf 1125991174495420454) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539944263826) (lf 7600896314765679738910) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 499761) (lf 747686059164614682) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 747675606824828942) (lf 8523603999) (lf 8523603999)) (lf 3522861)) (node (node (lf 30239321546759) (lf 8855355988668131672116) (lf 30239321546759) (lf 30239321546759)) (node (lf 119860459298954) (lf 1157554860163170378) (lf 119860459298954) (lf 119860459298954)) (node (lf 139104396091621) (lf 129749620244500) (lf 139104396091621) (lf 139104396091621)) (lf 3309933)))) (node (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 11879653543) (lf 7896107283534492270646) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629963) (lf 7231754255613330292744) (lf 130306960629963) (lf 130306960629963)) (node (lf 16107815086) (lf 7231817313704694988822) (lf 16107815086) (lf 16107815086))) (node (node (lf 43433863553039) (lf 7526983234382605828120) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 141303753916449) (lf 1482805) (lf 1482805)) (node (lf 5973385237) (lf 9076680864566774104072) (lf 5973385237) (lf 5973385237)) (node (lf 140204578857179) (lf 8707745992987516633114) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 118209782145171) (lf 9150422815860589019164) (lf 118209782145171) (lf 118209782145171)) (node (lf 16845856923) (lf 1157562552718147598) (lf 16845856923) (lf 16845856923)) (node (lf 121510733373595) (lf 9224254819355742208012) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 1126007667169984562) (lf 3244303) (lf 3244303))) (node (node (lf 52228882915351) (lf 9298140884738121613342) (lf 52228882915351) (lf 52228882915351)) (node (lf 1613893) (lf 909817295487451172) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 9076707889463073259534) (lf 1827025) (lf 1827025)) (lf 3178821))) (node (node (node (lf 9740205152083120300038) (lf 3539327) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12483674250) (lf 8043681238323460374586) (lf 12483674250) (lf 12483674250)) (node (lf 14027448523) (lf 693629111150739464) (lf 14027448523) (lf 14027448523)) (node (lf 204517485248596) (lf 7453232285785140805654) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 927837191354310794) (lf 7822338305145354944536) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 30239992635415) (lf 945844441561317384) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 8707502790911056789516) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067180221) (lf 8707610890496253411364) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84628054252200188107210772) (lf 9298275991627431346204) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 115459526115348) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 1062927584632930318) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 9076743947946906239044) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627843072142) (lf 8043699245025388494892) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1687752) (lf 1157540564095877158) (lf 1687752) (lf 1687752)) (node (lf 1876133) (lf 1125982378402168852) (lf 1876133) (lf 1876133)) (lf 3391821))) (node (node (node (lf 13624270987) (lf 7526983229984559317008) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 8043735291414593568844) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965201) (lf 9224047651573859532808) (lf 7583965201) (lf 7583965201)) (node (lf 136905775538391) (lf 7748542320551616135190) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7674638256168252833928) (lf 7822131141761518780444) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974220062870) (lf 88520081686540) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401625) (lf 6051225687487578062860) (lf 5973401625) (lf 5973401625)) (node (lf 17114816703) (lf 9076707901557701165092) (lf 17114816703) (lf 17114816703))) (node (node (lf 87421711769747) (lf 8043591150937750011934) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325103) (lf 1157532866440626198) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 7453178238191565750286) (lf 16980353229) (lf 16980353229)) (lf 3260709)) (node (node (lf 160532187676709) (lf 7896026217641687826484) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027399365) (lf 141304022384690) (lf 14027399365) (lf 14027399365)) (node (lf 136355549839528) (lf 1107975676205760532) (lf 136355549839528) (lf 136355549839528)) (lf 3539287))) (node (node (node (lf 112711552868493) (lf 8043618164838932889616) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 9298140914424935563348) (lf 3288702993) (lf 3288702993)) (node (lf 118211795902611) (lf 747672308289945608) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147449) (lf 9224110711864247484442) (lf 8121147449) (lf 8121147449))) (node (node (lf 47830836387863) (lf 6862999529118679597084) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 738678859104550926) (lf 12416524441) (lf 12416524441)) (node (lf 51133398278219) (lf 7231871351402665394188) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 9076680881059448520742) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 8855274911780210950174) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 882794047985975322) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 8707610878401625505806) (lf 14967038159) (lf 14967038159)) (lf 3277107)) (node (node (lf 3691307015) (lf 7822347327737772490804) (lf 3691307015) (lf 3691307015)) (node (lf 59928820162635) (lf 1062964971585765458) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057627309) (lf 945863679390810132) (lf 132507057627309) (lf 132507057627309)) (lf 3408241))))) (node (node (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 12215189671) (lf 9150539922645040398388) (lf 12215189671) (lf 12215189671)) (node (lf 59928551710733) (lf 1157562557281550418) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399366860) (lf 1062960569982205972) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 6346382602072256233604) (lf 8043708236831480463376) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702697) (lf 9372081014206750490710) (lf 11879702697) (lf 11879702697)) (node (lf 133605092909203) (lf 9076545756577952743432) (lf 133605092909203) (lf 133605092909203)) (node (lf 69827377979483) (lf 8707610884998695272474) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47830836371463) (lf 9297969746852769595420) (lf 47830836371463) (lf 47830836371463)) (node (lf 67624059232283) (lf 1157532865903755278) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232909840411) (lf 9224119711366920847372) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 9224281855247157641254) (lf 3482023) (lf 3482023))) (node (node (lf 85835946946058649289785356) (lf 7822338308443889827870) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548473) (lf 1062934181702803482) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 945833992576712718) (lf 17114587295) (lf 17114587295)) (lf 3359035))) (node (node (node (lf 13745036271623) (lf 3375485) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416524453) (lf 9298077847537477845046) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 5534662808028219293704) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577380161132188794928) (lf 9224065673668950442006) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 9961593105863934074886) (lf 6641584554839210524696) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 33538661720085) (lf 725157614459142152) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785989) (lf 8707809033486695284744) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144052860663316666) (lf 9076707896060143026202) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 963870386419859607) (lf 7822338307344378200092) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107771) (lf 90170758299668) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356811) (lf 9076743917160580661260) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522833) (lf 1062964968028782642) (lf 3522833) (lf 3522833))) (node (node (lf 86440483642843358226989070) (lf 9372080983420424912926) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 178126521466949) (lf 1107975676205760545) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105565) (lf 9076861011850404134926) (lf 2105565) (lf 2105565)) (lf 3342661))) (node (node (node (lf 756688309946753156) (lf 7822104113566684741648) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 59927477723149) (lf 8043708259921224646714) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197967) (lf 909801896485748744) (lf 13893197967) (lf 13893197967)) (node (lf 8523817079) (lf 882787994900512790) (lf 8523817079) (lf 8523817079))) (node (node (lf 82208726765350394861289480) (lf 9150666008041444212760) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93696104730989123407757334) (lf 1157562552315494408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384919) (lf 76969169551372) (lf 14564384919) (lf 14564384919)) (node (lf 1153060608667254972) (lf 945846087204618276) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 7969822190145161576584) (lf 7527046288075924013086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564735) (lf 137449758998548) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 675618012786769934) (lf 6241820701) (lf 6241820701)) (node (lf 3293467) (lf 8707809069770579001418) (lf 3293467) (lf 3293467))) (node (node (lf 270353) (lf 9298140892434703007788) (lf 270353) (lf 270353)) (node (lf 1477229061658451976) (lf 1157562554328760358) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16712081637) (lf 909811792090447892) (lf 16712081637) (lf 16712081637)) (lf 3539279))) (node (node (node (lf 24740957921293) (lf 7527046280379342618640) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702695) (lf 9298140910026889052236) (lf 11879702695) (lf 11879702695)) (node (lf 16174948557) (lf 7453178234893030866952) (lf 16174948557) (lf 16174948557)) (node (lf 140204310421719) (lf 9224317875248083648534) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 29139004497941) (lf 9297870667660967264284) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 945844441829752844) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 8707556834106585333772) (lf 14564384981) (lf 14564384981)) (node (lf 1056889) (lf 9076861023945032040484) (lf 1056889) (lf 1056889))) (node (node (lf 102814874558603) (lf 7527091324072197799966) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819226783) (lf 1062938032812687382) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 738668407570071566) (lf 8523604059) (lf 8523604059)) (lf 3424553)) (node (node (lf 99517413499013) (lf 7527109350565335220276) (lf 99517413499013) (lf 99517413499013)) (node (lf 1486237360290627659) (lf 1062957275004371012) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727060930637) (lf 945847186716147732) (lf 68727060930637) (lf 68727060930637)) (lf 3440993)))) (node (node (node (node (lf 13221568645) (lf 3342709) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 9372026952319524274228) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 1157562559697469558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 1108000964973576212) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7527046286980775231620) (lf 6198808653873847435288) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879653521) (lf 9372081028500401651824) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970819895442) (lf 945830694041829384) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1702429936701104218) (lf 909811792090644506) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10256777044239291973655) (lf 7379535384781250838556) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 67623924949019) (lf 1157536164438687758) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694811) (lf 1062926485121548300) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211529) (lf 9076861025044543668262) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 9150512888952648220702) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515697) (lf 1107970179386490906) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 7453367389375915655182) (lf 761945) (lf 761945)) (lf 3375425))) (node (node (node (lf 40133852209159) (lf 3473789) (lf 40133852209159) (lf 40133852209159)) (node (lf 12550791341) (lf 8043744286519220420662) (lf 12550791341) (lf 12550791341)) (node (lf 8707854109071898132620) (lf 7231763262812585050120) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846348531) (lf 7453223278585886048278) (lf 16846348531) (lf 16846348531))) (node (node (lf 113810124972175) (lf 7822230218754297856024) (lf 113810124972175) (lf 113810124972175)) (node (lf 12617973941) (lf 725164211529007112) (lf 12617973941) (lf 12617973941)) (node (lf 118761551708356) (lf 639588114242846732) (lf 118761551708356) (lf 118761551708356)) (node (lf 8389615725) (lf 9076861018447473901594) (lf 8389615725) (lf 8389615725))) (node (node (lf 31337759301653) (lf 7896161312436369653788) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 17247387668) (lf 4094009373) (lf 4094009373)) (node (lf 138003407790235) (lf 693632409685622798) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326229) (lf 1126029657402867762) (lf 3326229) (lf 3326229))) (node (node (lf 87421577519247) (lf 8043618178033072422952) (lf 87421577519247) (lf 87421577519247)) (node (lf 1026937276964864197) (lf 91270270042150) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105553) (lf 747680004065902612) (lf 2105553) (lf 2105553)) (lf 3539273))) (node (node (node (lf 900812294652559497) (lf 7526974222785304559632) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686285) (lf 8855419042361449857082) (lf 11879686285) (lf 11879686285)) (node (lf 1695887) (lf 5682272789415183171592) (lf 1695887) (lf 1695887)) (node (lf 8121147447) (lf 1107967979624480790) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429036952849055752) (lf 6346391615862070296604) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802505322663) (lf 725162012774154252) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 1062926485121302540) (lf 135804116164759) (lf 135804116164759)) (node (lf 14093889002893577470046) (lf 7453367401470543560740) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 50029859676187) (lf 8043564129339985739806) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 747680004065992726) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 8707538820807587446798) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 9224434997425697816650) (lf 3473693) (lf 3473693))) (node (node (lf 1319057) (lf 8043618181331607306286) (lf 1319057) (lf 1319057)) (node (lf 1646789) (lf 141300800766002) (lf 1646789) (lf 1646789)) (node (lf 16711983273) (lf 1125984577425457172) (lf 16711983273) (lf 16711983273)) (lf 3277139))) (node (node (node (lf 1207006483456327693) (lf 7822230214356251344912) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1564847) (lf 9372062994310682837068) (lf 1564847) (lf 1564847)) (node (lf 16174948497) (lf 9224065665972369047560) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371822294) (lf 6125057707475405668378) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1243022086335823893) (lf 8043537106642709839900) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416639157) (lf 1107974028415385612) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 738667308058443788) (lf 14564368585) (lf 14564368585)) (node (lf 2105593) (lf 909818389160411174) (lf 2105593) (lf 2105593))) (node (node (lf 120409073868947) (lf 9297978755151535980574) (lf 120409073868947) (lf 120409073868947)) (node (lf 516153) (lf 1157562553255018518) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 8707601871202370748430) (lf 6376054815) (lf 6376054815)) (lf 3391789)) (node (node (lf 1026919682362613892) (lf 8043681235024925491252) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 120410416455883) (lf 1157562556342026308) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441600868428) (lf 107756703334420) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3539297)))) (node (node (node (node (lf 882795696314450053) (lf 3449251) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 97318121824421) (lf 7896044233139708969014) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793849541) (lf 6051162634893771505672) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114456239) (lf 6051225692985136201750) (lf 17114456239) (lf 17114456239))) (node (node (lf 43431850270727) (lf 9297861658262689251352) (lf 43431850270727) (lf 43431850270727)) (node (lf 168228903354419) (lf 88520216551438) (lf 168228903354419) (lf 168228903354419)) (node (lf 5704933445) (lf 7453367386077380771848) (lf 5704933445) (lf 5704933445)) (node (lf 139105067229403) (lf 1125984577425653786) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 118207768879251) (lf 7896044218846057807900) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325083) (lf 1107974028549603342) (lf 12819325083) (lf 12819325083)) (node (lf 138003542139091) (lf 7748515293456293724172) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293453) (lf 945863679390810162) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 8043744273325080887326) (lf 1302559) (lf 1302559)) (node (lf 2105521) (lf 90170758414372) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 9224254820455253835790) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506497))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 12483674284) (lf 9298276005921082507318) (lf 12483674284) (lf 12483674284)) (node (lf 52232104534031) (lf 9076437670186895654920) (lf 52232104534031) (lf 52232104534031)) (node (lf 8389599285) (lf 9224110709665224228886) (lf 8389599285) (lf 8389599285))) (node (node (lf 927828394321764490) (lf 7896026202248525037592) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1499191) (lf 882794046778015752) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 7231763265011608305676) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389500989) (lf 7231871364596804927524) (lf 8389500989) (lf 8389500989))) (node (node (lf 31337759285257) (lf 9150566931048665137180) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107373) (lf 141300398063636) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 882783596853755918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408153) (lf 9076707919149887209540) (lf 3408153) (lf 3408153))) (node (node (lf 8191075032088930599054) (lf 7822230229749414133804) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1026937276964839556) (lf 909818394999078950) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1982692) (lf 945838390622994452) (lf 1982692) (lf 1982692)) (lf 3260747))) (node (node (node (lf 13624254603) (lf 6346391609265000529936) (lf 13624254603) (lf 13624254603)) (node (lf 12684992653) (lf 9298276008120105762874) (lf 12684992653) (lf 12684992653)) (node (lf 5436448785) (lf 7453160220494521352200) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 8707745990788493377558) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674566190327676371080) (lf 7379409283991684235292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974287310998) (lf 738678858970333196) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076798002144061571222) (lf 6124994649384040972300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093889002893308837950) (lf 9224254832549881741348) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1270064574955225115) (lf 7527082316872943042590) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341871) (lf 88520752775190) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 6125012664882062114830) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 9224480037820018114642) (lf 3490079) (lf 3490079))) (node (node (lf 1315079681447624741) (lf 7379517383576880857140) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1777865) (lf 141303082745906) (lf 1777865) (lf 1777865)) (node (lf 16174882985) (lf 909817289648668692) (lf 16174882985) (lf 16174882985)) (lf 3473749))) (node (node (node (lf 112709673787531) (lf 7896026197850478526480) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745419407) (lf 9298122900026426048596) (lf 11745419407) (lf 11745419407)) (node (lf 185823505580115) (lf 7453223270889304653832) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144050111280234678) (lf 7748371185964799000602) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1237015) (lf 6715398554930970476572) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 141296773791758) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 8707601870102859120652) (lf 14564270233) (lf 14564270233)) (node (lf 3195139) (lf 7453367402570055188518) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539944263818) (lf 7822257243650597011486) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 466993) (lf 1157516374034399258) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 7231871352502177021966) (lf 14967070935) (lf 14967070935)) (lf 3162419)) (node (node (lf 3691323431) (lf 9150503893848021368884) (lf 3691323431) (lf 3691323431)) (node (lf 119860593516682) (lf 1157560357721391178) (lf 119860593516682) (lf 119860593516682)) (node (lf 132507057823917) (lf 135247849472020) (lf 132507057823917) (lf 132507057823917)) (lf 3342701)))) (node (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 101716168335497) (lf 7822338321638029361206) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793849485) (lf 7748263089678137262088) (lf 121509793849485) (lf 121509793849485)) (node (lf 17047339182) (lf 7453178242589612261398) (lf 17047339182) (lf 17047339182))) (node (node (lf 43432789794823) (lf 7822131139562495524888) (lf 43432789794823) (lf 43432789794823)) (node (lf 3825639475) (lf 141304022384673) (lf 3825639475) (lf 3825639475)) (node (lf 6241820741) (lf 9224254817156718952456) (lf 6241820741) (lf 6241820741)) (node (lf 140204578857147) (lf 9076680874462378754074) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 118209782210711) (lf 9297996768450533867548) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004373065261210) (lf 88520752545812) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139035) (lf 7748542315054057996300) (lf 138003542139035) (lf 138003542139035)) (node (lf 3375377) (lf 945866977925742642) (lf 3375377) (lf 3375377))) (node (node (lf 34636696870927) (lf 9371927861033094037534) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463857270853) (lf 945846092506480676) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105567) (lf 9224281842053018107918) (lf 2105567) (lf 2105567)) (lf 3195205))) (node (node (node (lf 9740205152083657170950) (lf 5756068777307456864272) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1417261) (lf 7822338323837052616762) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 738665108095533064) (lf 14027448523) (lf 14027448523)) (node (lf 204517485248564) (lf 7748380190965030502422) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 1187857) (lf 8043699234030272217112) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 1157540562082611208) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 9076437672385918910476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609606910172) (lf 9076545771971115532324) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 84628054252200188107210760) (lf 9372080982320913285148) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 141301337702420) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 1107963581577723918) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 9224317900536851087428) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 9150503889449974857772) (lf 1318945) (lf 1318945)) (node (lf 1753288) (lf 1062940782329954342) (lf 1753288) (lf 1753288)) (node (lf 15906676933) (lf 738675003700232212) (lf 15906676933) (lf 15906676933)) (lf 3457357))) (node (node (node (lf 1269899) (lf 8043492064049366286352) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 9150539935839179931724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448525) (lf 6051225685288554807304) (lf 14027448525) (lf 14027448525)) (node (lf 136905775538359) (lf 8707773012386257649686) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10403111059) (lf 7895918118056491204636) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 882794047046451212) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 6125012663782550487052) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099733975230) (lf 9224281854147646013476) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102815008792731) (lf 8855247890182446678046) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 909815645481811990) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 7748326143371455447054) (lf 14832738461) (lf 14832738461)) (lf 3309861)) (node (node (lf 99517413531813) (lf 8043600170231632674868) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495625) (lf 909834887673495620) (lf 13490495625) (lf 13490495625)) (node (lf 131956697792680) (lf 1125990074983677972) (lf 131956697792680) (lf 131956697792680)) (lf 3391835))) (node (node (node (lf 95118293049477) (lf 7822338300747308433424) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703085) (lf 9298276022413756923988) (lf 7583703085) (lf 7583703085)) (node (lf 120410819158163) (lf 7231871349203642138632) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710259286072) (lf 747682203894595610) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 30238247673863) (lf 7527082315773431414812) (lf 30238247673863) (lf 30238247673863)) (node (lf 16711622825) (lf 747686058359308302) (lf 16711622825) (lf 16711622825)) (node (lf 51133398278171) (lf 7453232280287582666764) (lf 51133398278171) (lf 51133398278171)) (node (lf 3318163) (lf 9224254833649393369126) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 9150422816960100646942) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 909815645750247450) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 9076545759876487626766) (lf 17114587351) (lf 17114587351)) (lf 3309875)) (node (node (lf 10846928735012546469894) (lf 9298086853637220974644) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 51132458688581) (lf 1157554860700041298) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127590605) (lf 1062957271447273492) (lf 139104127590605) (lf 139104127590605)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p35028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c963f68724a0970a0c22e80caa0631bbc375866e92431bb43758393070a0b5c4904a3b80a640c2490c92114752a1e13580bc94ab133409149c98de21bb44e489fa9277003c82349218dda1bac8258921150d1d463f687509243040c5b548e994aa24ec490815311d129568378983029e2952838c3a9086541be0a8814d133d3e6e1878f9a8e9700d43a5506d87a201224e4c60d13922bb23a5c1c302821d2c0c4506b80c60022834c05b0011419e5c080df16c141962e183b4a0470164811506387260e341575061838a153407390568ed3200c3b45053838a414a547c0df1ff91e4e1bd813f0f261ce640b8738951b1e4c1bd4a0f87260e3415786f10dd6283c37686eb0de22a3c37786371519417e2dd85daa0bb0abc0f850038de2400a82dc1c50282033c41bc739102e1c823c2c5bd0bb51c2e40e82c70e161e123c1c8370f0541662d583990726002c0a44fd78386053c2b48fd703151cf63f6873ca0af0ccc0c650558b2e1c8e39c88170fcd1c1e38387228ea720dc3a9505382821d2c0c6505188ea413e7cc82969f0b1bbc37584d50cdd272637886ed0dd627247c28a8ea07b2f5c6048393070a40f2826cbeb08022fda825c6ef0dda1bac5488651150d3e162f589ca93931bc437589c897b32f647c28bc29393179c2f689c8a0930e4c1c682aaa08f0f7c1d95045874e410e80d81da9f77088c2ee4a6f84d608123b7c70b0e4d189e13f85e90662092c3138fbb0edd27ee37586ef14de1bb45388393071a18dc15789faa08316bc1cc83970122023c02880daa07f16f437886ef0436177281ecbc105aa0afc4f2503b8746406c0ec474b8e9620ac39b48018e0e200281cc075001140de005825ea06b015412f50338de21bbc2ed503181c60022817c8190f57200c3d5502d80220022815c00b001128e651c83c8a053074415a4a39873a12ca3b6c70b0ed9279637586ef14721bb451d8393071a18dc15789e4a04f08a40f6502583be0ad2041c0830011408e06f800897e714445f95021850611743134829905620a280ed01d074d407e37786f10bb940763d3870303b9406e3af87a58fc21e9280cc70b0e7d405e2d38399071a065280ac38d070a2c6418f501380b205ea808c4790f9f00043e787f90df5403e37886eb0c311c3640f870ca01b13341e0500b81c60164004500985520772803c50b08ed401614581df045923d68028327064623d2802c8f10662247a801c6eb0c35064e0e5819302cf059c0b18008a003072c0c94fff8b2e1b4c41a87e282ef072c2aa81769ffb014c00441778af216ca0bac177000e05d2570cadf15c20e6a7fdc3a90aae10aa594cb29164e0e6a3c8c79106f53fe623083cd0b653fbe7f7837a9fef014c0434ff58c5e19ba7c9c70b0fdd205610082d28e633e4c39847058e0a20527ebc5970e9620ac3f241879fae061a3f5c82b0edd1f5641587d48e131c243f585969fe70cc42a485ed049610443b987c18fda1f027f8c771100620ba7f7c78f106b20dc41a4fed90421cc27f5c20904593fa6772850d1dbd3f9e23b815b0f9a1d0e40887429fcb16ec1da4fd39fa61cc256cc28b067a077c56bcad915ae0e6a7f1c3a909512eae5d58bad07353f8631785b69fbf077c7eec33d05593f6e2dc85b69fb317042e18428836b07240da4fd78ea20dec38487968dbb1b7430d4fd58b7616da0a3c1cd028d3f4e41087b29fa311dc7e7c3eb1f9b1ed43e64fcb90221c727e4c5bd0b6d1e1e41b87869f8f1b6433b4fc58db218627e1c3f907d51b5e37186d69f8320ac3a54fbf8dd218947dec37b1002200c3ca4fbb90561ff27dcc7cd104720444114fb7879e0eea7dac05504a6021a3ecc8370fb13ece3fd87c3906e1f0a3e8c4770dff1f4432186ff10191fc640f87f08deb1bd43f885ee9f63132c33947338ff21cca7d7c00b08653e561cb838d002a004c12f4f8f9ef21d0a5d4c0511f211bf600086ff0df92c660f986f10dda1bac2d3859f163218bc3518f8f0c3211142994b198b8a2c623a0c19902b602a43a0871b90421c6a58cc59f070a0e6437586f11632186c1c686ed0b6a09c40dd86a30c3207cc1c982d50b5e169c5ec85bd0b7216ec22282ad17523024214853305463ea47ca8f8a9f530384266812896331bc437586190de21bb437584351f521a8c319861b04e217146018b91163211140108bf71f5b14347d5cf7b07d91be637c80009f5311142d3859f0a662dee31985b68f6b20443da479d8f3a207c3bb4761979e14345bd47038e061d827d3cf730f913da60008f6903b91ca640f872882b305fc0ac4fa58c6e18d47d1c2991f3211da7d0c7e10fa13e7e3fc87ce9f3b0f3c2ed4f9b88f20a6c7ccc7d10fc21dfa7cbc49717d53e5615f8f849f2720843bc4f91802600227c7c6ef0dd60e4c1c2866f0ce2133c1694f8d82fe03d27c5c6f10dda27644f085e713c53e262d585a7002a12ca7c3c009046607c27c2c2bd16d53e0e15f829a9f031ddc3acc81f0eb13dfe15182988e23207c388477d8ff21df27bec3eb1ef700043da8f7990221be27bbcf7507451ee63f087b89eeb1ec47b9c81f0f393dc637786eb099619ba7b7c05101a202e27b6c1db1ed700047b4c759103e1bca7b3c245080e3d960bf80729ec701440044f618bd617b45444f5f8b8a2fda3b1c8210ec53d7637886eb04da186a7adc4b508e5) (ReplayFast.packedGroup 6 0x438e16090a8a1c3006437e50df8582437637e877f052d436e35685f2a1b30bc416b50d79002189286ac2a5052d29662e18a58a1a711a406d50d18d2a16da36dc6db0c31433e31d85f2842f085c10250cd9ee60e7a865c7e50eed432620083a2a18f030403850c5880212641d350c384160762860c2b7041142fe40890bd87da42ee25a90b9886a0f0285bc50d077a0efc21a84b507da3f3440850b5877a1f3421a87b507d942ce00d86fca1633e843af50af87860e8a856c44f077942ae1509056a153126c1529050a14f0f0c852c4350779428e24c882aa143006406086f90e2601c2843c2a320af0a5c7c0cf8103b93e460298f909faf0a8400c8f689ee30a7411f81f095ef125c23a4aab8e1220ea52cc01503e120ae23a88219f4e0e9a40fc63b05311cc63988110902f101c1f4481580222a3a408c50d08f1202e311880990021f8a401c4e315ed061e0e181868ff3116c5554723838a1c8a3f9c5431fad189e37286268fdf018484347ed89c23dc23f0c6e514b11eb60e190568f370bc440a467f8dce19fa0c5c1c3031506260e18188831b070c0c646d38dc61b4a36ac6e30da91b3e37186ce8da31b8c36840c7838e031a064c1c70191033e0e380ce8197071c0654141838a050209ec1c5027904ee0e2813a827f071409f46b98dca1ae2311c6e90c451e2e3cd878a8eeb1e6c3ba478d8fda1eb23abc7ed0ead07063c681c08f031e343c0472f8f1a1cba38cc78d0e311d1e3f087468e5b1f8439647178fc21c5a3e2c8030f891efe40187be8ee3200c3b847db902e1f6a3d4c8170f511f7e41587de8f7b20ac3de47e98ff2202a3a2c7f90e891cae3fc872a8fcf20443f9471390221c4a387c8210e1d1f9640f88088b2f1fbc2cb47e38fd2165a3cbc7e70b2d1e563f285968e031f8c2cb437b8f2e0dea379c79506f50006379800083831c0400041a9838206a20d5c1c10355069e0e081a6819b071c06641ad838206b2552c07f15492a060e78a80a0fb004c83e5065802a4192825c1c7209524fe2a1893ea0431ba4810500585ee40127fdc4651ff53ed60088fb49fbf0bdc7ef40dd839e037206bc1cf01ad03560e780d481b7073c06d40d9839e03620c8c1cb032106f60e481bc837307240dc4149839a05220a1c1cd028505160e681448d8f1bb436346838dde1a0a0dbc1c9036d06ee0e481ba8dbf1bac36f46c58dda1b12361c6ed0d851b0637686c08d7f1bb435f509380aa424a445c1cd11153e4e03183f68ecf205c3b3479986f6165c7c98798a13f157c214478f8f1e0dea84ec37b0f361e6284dc1af016d426622783c0a12f0144068808aa0e70164839509580be05c220dc41b04bd0e661cc85ab072605240934a8780b62a1a566c05b1599424e12d823a8df71bec000509184d60822847c6af0bdd423658c8727863a1bb43758726a117016c05e50898182029a37bc6f70001075e15181d6a10f14ac1fb48258ff22092842c3990b3e0e140dd80df0379420e150849b2089420603c825e97e742045f98b84a103143c2858b80a0ff169c2cf85371437038c29849e59436411c37689e514361a2451a507b8de21bb45078a890d12293a83cc22f0c1141de28883eca02f416480b4bd9a0ee2d545ec82c1176141de5ec82bf05862d62839c1af0179417e5e08c09057e2f5a50dc6ed13ca28643438a1aa08f1a3434583aca0631bb44fd8a450d0e290280fc9bb0d12271a434caf3080e3032050cf8f10be02844344f8f813602744a74a6594ce29942f489bc9ef3066400f871d815200047bc871c9ee3070c07482e902812bde0a083c70e7f41ec39f4aab806a09f4033905a954b0d040ca4a9188ca15442d946258dd21892540c46d01b10bee37682fb0d0506560e5819494b30ccc35c47538ea61cd250ac00f0b76411a445c11905e6222a4e5c5bf076d24fe0e1832502a20622490c1c3065e019c0c648cb80023e3c0aa472385da13942cb87230279222e27681448e4f18bc35243ad8dda1bac2d583ad0b4e12cc54086ef15220e4c1c689ca875b1c9c1d6805b12410eb637686eb0dde2a441cc85af0b56169c1cb8393071a003c0098015032a037415a8149127e222c50a88cb01ce2aac31c803515020eb452c492180121bb437586ef15220e642d58393071a2bdc1ef814911962a942d585a7095a120423e80e12062248257bc5bb20652b661d883b50b7e10ba566c26b04791e1637886ef079e417a393c7270f0a0f3c83b49b3854628523c2c6ef0e4e1bc483c42eb85d60852393c6ed0dd61bbc37883990b5e0e5c393888b01b60f6c3c247278e4e0f6c393800d017e08a402547278dda1bac3778a910b56169c1c9838d136601943938a59079e12cc552ca81139718e457b49c98c623dc2393c6eb0dda0e641c985ab0292232c3778a91141e00d43939073155526ce37586ed07320e4c2d58149119607442d3838d032a2b3449f80e901ce2a0450a84b30b8626cc03389cb03be407a4d9c39d0dda1bac3778a91141e0e4c1c28aa50e4e00cc52c89b307522b644e44af7855e2852566cacd1556030457b507d8836015c044472789ca117414181c7006a033c1e4872720f71e6c3d750738dda1bac2d585a7073a128483950798bb616ec83bc6ed0dd61bbc54885ab0b4e0e4c1c682b50966285431c8a80a0eb2e941548b42a0e712cc540506f900a)) (q (ReplayFast.packedGroup 6 0x37c80082d50112049c0218398814f071c02a80090d0a1d0453281930b763d748e485b523aa0e4c1c2920f014e0b544f2905f17b203845f984db209a283c32591ce814f16d47ae81c700aa002490786eb0de212d4342874114ca064c2dd861b04e247242d3838d13923e145f984db2002022405f80a723aa16bc2d585a70b3e2c542008b06814f1bc4375861b04c2186421a83ed0f661edc38d8f9f014e11e400f8b648327071c02a86f10dd6186c117808f03260022532c5af2392169c8ea86cc94c747548ee8c0c8fff481c5344741a392169c2cf907f1ffa14da393c5e9136d1b362dd842889b71bb44fd8a670d1240c20e3c6eb0b6a1bb40e386a5068f0c742d386eb0dda16d435191c90b3e14cc58c86a5060a13ec378861b04c2186421a8393070a3d74138872716ee2c040dd82d50e823ea45aa43298de21bb453241c7838e16ec57041c7a3aa0e341cb85bd04be47242d785a7085e1bac3788619086a1bbc3768393070a071c6068bab15e609141f489c1137e47e43d841c7a39247542d785a7085e27ec37886eb0c3210d42dd81c70d5e1a1c5f483e51eba1ec45e08f730b8a0e9c604849723d9071e8e491d50b5e169c21789fb071a0e5c12f86f10dd6186c30c86ef0dda1b842cf839314d62704536827f04e2036444281c708ba0ab431289f9100e1ffc1738329213a1c141a386cd0cfe136c5314ae1872e0e4c1c6838515da101c570840115db47545f4840315d9483e37786eb0b56167c1c9838501c6037c26b82d30ce1483602a808aa12f002c84b4ae5881a2b92905c75903b5482631b86352089481e37786ed14da17a44df520580b608e2901c50d08ed48063828796a3ff0f0c1d24b8ba3aa13ec285851117fe2e2c0718490a3fb125c1d251fb8efa0a5a8fcc63723ef1d640ee4f9b8a1e3e6a2f8c7e70be1283e50785e707591d0600f8740a3eb25e44b281031135260e3438982a3e7018c11d51f180c608f28f7c0470ba201228f6c9c917fd47ae35b8798a3d3098430d51e784a600440f651e587f224ec8ee51e38c8a1b4a8f0c62f09ad477e00682190099476600691d8a3bb2fec2008beea3b712d423c51d9843207b28eac78523a9475e15481daa3ab472437886ed0b5e169c2dc86090c0e474e12d842aa36346c45f2849b166d1c9e4e485a70b3e14c43938532a3a30c748494193800a169c1c68192a39f1bbc3768a8b0d1229428e6cf73074946ae8d58622a3970f042418f92a09f11d4151904ea3931bc437584450c31471e3bf829aa3873e843d291c2a38b125c23951c3892e0e948e0d15f08e546fe12d8055047146f620190a2a37717042db51b980820372837d02120de412a8dbc8010e9d46d62858478a367017c18e823ca363125c2508b3ea35f2f644f2467589aa19d28d6c50b224946ae4008838a3530864102498b80ae10841f9435393f61a1c1f54347868e0d641a9898b144e02cc08f81bca34f071c3f187970e0e1ce40668377028146962a78536a34700541d951a18442081a8cfc3670375467602282fd0291466e27784e707752c1e5828b070b654666319852d01c6123a8cbc0bd016e0a2406e50c184c243028cac12b0099464e1b082d6a3231ed41f4518f87860efa8c6c8290f21462e20083a707d6124c27d848ea3130adc10351878436081a8c2c01f214d460e37d874502ad460619e8285073545fe00c90a695d32ba4573839a970b2e145c1839a9f6710ec7d986248dbb09d436e517d892e190a8bdc2bf052d45e620384011a1145de203840119f945d62009167892e449e8b387a10f6a0fa421a9127078145ce0008f7322a913ce2798144a2e300740e04fef9fde1b528b7c7b507d543b687690c4a2db13ec23b516b897a42928b4c3c32245438e25e90e2a2cf0e7c1e183bf224f12d489351658b7a08a41ed85dea2c70e7c8b0c47522bf0f0c8aec4b5077d456e10d8204a14b0b048734feb879e4292101cfeb0405440e1ef9102a25b133480683bf08c244b28abd15707d545663d283a6a2af1ec47b983a6a2ab10041d3512d877e44b41eb8516a14f1be489187b5214d454e3ce8298a2a30a6c8a7c77d0df50246048800301194536319848f091a130c28b514b888244228a4c6ab0d460cec36351478c2a178a8a2c2f50d05450e1c882d6a28311041e983bca27f0b0414d50f7840a175c30e42dd886a43dc1de42d985ba0dfc16c513d8b760f3c1d9513ba1da0e9a89cc01f038144de3d287b90746429e85383e88a4708ac34145178a2e148c2d95135803e1bf2899c3db193144c600983b2a25f00141db512d8c661242895c221040944a67b983a2a24f11d43e687c90f6a3dcc1f490a7073d44967e78478a24743b41d142c984420b24103512180361bea133c3ed1f9a11da10ec381071e099c10e82d70405447e133821d040944760b981cb031e16ca88dc49b08e944667e683eca22f17441035115858243ba889c7cf08e9444638c87a6a21f0f041df8435078644367bb83e8a2170bb43cc510987960ef2883c3cf0779441610881d8a207003c7f251018eae0dea87fc7570f1143f61e783bea1f716ec0098fe50766139c2ab85b2a1f313ac34150f78786432287ac01918fd43ce20090c921e33dd41f450ef85460a5a876cf73000143ae160829683d308640f450e980320702873c12d0036439608887330df5) (ReplayFast.packedGroup 6 0x23fa482d1d50b5e169c4e2842e91ff194c0e386f107260e344da82b5120a179c47f49b5802200547c48ae1124d023601e89bd011a27243e1c647181d023631b86350ca603dc2cf8385037206f402c80af0012169c29887c30efe26d40bc80810b4e0e340ca801100fe02324dac03d060a0a645ee47c3807a1cb407a8b48815f03dc2cf838503720e4c1c6815d01c60abc2d585a7095a18d431b890080fb03dc2d58393028a18d407b859f070a06e40de807d23aa16bc2d3842f038e16ac05790630f86005457084b30e911f0e8ea85af0b4e10bc02c803d038e0024805816d10d216ac2d384ad0e9318dc4f841e583ca17720b6c6ed0dd605b40b586a6815f01f48ea85af0b4e10bc3298397071a097c046c6f107260e3431b82b5011a26e42f689f4811b179c2f489b480fb15340be80f70b3e0e140dc814b137a01940c587490e9e1f0c38386350c6e03dc2cf8385037206f402c865323aa1bc42d785a707260e3403e808d0852004c04380af077a0ea415787278e4e2812046c0930de216ac2d38393071a023c0468013002202bc25982b513fa28142b88451087501f607b859f070a06e40de80590ca600f437885ab0b4e0e4c1c6807d13860024009801109660ad44f885e71409270e07b859f070a06e40de80590dda1bac2d585a707260e34002816d02d6038c04486a7055e12b40688b49115e04b4563407d80ca024c37885ab0b4e0e4c1c6807d138e038c4e182af095a412c50249c78b5e169c8ea89c5975210a24e1c5ab0b4e0e4c1c680e3055e12b443749bd8b5e169c8ea86530c4e1d063c284288ca7475401e8c0d0086194c5bd8bfe8ca7194c8ea89bd174a11c402186f10dde16ac2d38393071a403c5eb82ad0546176c3c283b917d212a424b8a008ca747544de8ba50e82302437786eb07260e345eb82ad0546194c3268a12937b47543a08c09137a12f45b4903f23aa1d04604803d181a071c37785af0b4e0e4c1c28bc105aa417c81e8b190c92205406f842f144a017c5708015001126f68ea8bd70e8240fc82f90a916851d0601e91d509b63032313ca0f13f50ca637886ed065226f44e385e713890ca611f86f10dda3d84194403d80861bc437785db0bba0f6c1cb8393007a3d74116435387821e8421a9190807b189c81f803d06a61abc2d785a723aa1e1421481c7080227ec37786ed0e810d4e3c285c5176900f681f86270b5e169c8ea87850852010c37886ef0bb60f6c2ee8685038e1bb42d5859f007a2fac4e486af0a6212a45f2850b14ce2a245458a7d0bd618e44e39005141900f60e3878500861bc437785db0bba082c1e185af0b4e47542148627207e1a14376859f0802270c01e8bc313921abc29883531779270e2d785a723aa1e1421480430de21bbc2ed83db0d0a071c376859f158627243578531157e0d4e2858a66807b1004864801d0f3e1e8438787b5007e00f41a986f10dde1bb45358a6d05da139422e82830cfe189440088188c4f288c51981d1038e47545ff850b0b4e1a142cf85310f0a2fa42d784290de21bb42d584a9092e297453e8a7908060fec570862704a6270a519c1c723aa2ffc28585a70d0a167c298878517d2010c37886ef0bba082c37685ab174a28cc3af81db0952125c53e863714f528ce0e3850b0f720fb421a900e944747544e48c090b8a2f0481f91d5174a1e1402186f10dde176c5f483c30bba082c51181db0ebe1e941d284a11685288e8ea907493cb47545ff840117c91ece1f6843523b60f023a0c64714d91b3615e82968ceb1e941d241c79eba071a26dc0431fc1071e0e3844f201d0d1e02c909a838f2ee40e38bfb211a3d7a0e3cbb9068e2c3c26d8bb900421bc437581c70c350e6626a82d4838f010c5e785a70d0a167c29880f717721bc437782610cea0adc0e3829b0ef21d8c1cc41c7860a411c1878b8120ce017c0bc81c7001119d67af85e38dde1bac33a44db979e1a145dc802100861bc437786eb0b4e167c1c9838516c20b4c15e83470a622794182829b0ef21d8c30d8261073307fc10585dc868f27247af41c7810247545fa86ed20f6136c50785eb203e3e5403f8ae517c102068ea85af0b4e0204217419394a6053449c40438dde1bac1c983850b6a4724021819317ee19c47c28f5d05a5064e7ae91c9008617145dc40a7899a1242021c6f10dd6186c8e481c71eba09c402180a7068e064c5e38b1d0026008453190a717dd029e0538043038e015437886eb0c3210d48e485b523aa1bb41cb8393071a0e14352823b181a2eac11f85bb14c62fbc1f487b10eb23dcc3f881dd219e0e9a0c9d1c923aa16bc2d386cd0325029e0e38055239216bc2d380a68087071c02a91c90b5e169c02180a79fb2004412981930475010e7ae81c70dd61bc430c85b50dde0e5c1c98385008600140059059045a029c7c282d507320492053c3971eba0e4c0e38043001608b437886eb0c321bbc05383998772178a053c043000a16ec53286851eba47242da86ef0dd616ac2d3859f07260e341c2866f05b612cc15a848d0a622f640538b8b0a163e2c5d082a317a5029e1c68393056a475437886ed144628d451989df0bce41d2021ca650d0a071c7ae85b50dde1bac1c9838503261d04053866f00860b6c8d74043877e16d437586ef0cde1bc430d8271038e015400490851eba169c1c9838d070a))) (q (q (ReplayFast.packedGroup 6 0x78650488b301d2241a0e3c14f123d05b64e889d30d0e273a0afc7a51019051e7d0880c811b42c423b407da0860e92021c219040d00f68e491d50b5e169c3a0808d007a23fc046803d0f0a2fbc0b68147007a02345e3865300fa2dbc0e380430de21bbc37585dd0bb60f6c1058ac7219200743cf87630b8a303c2f182b723d207fa0a3c16d011a00f43c28bef028e01f45b780430de21bbc2d3838d0bb60f6c81f815f047e136c54790012081057e046803d00861bc437785dd207e082c81d8bac828f023401e81470f0a2fba0a3c1c7011a00f40a380430de21bbc5a481e1086a0fa43d88f7302be0e8a0f0c07d007a02345b783c1201a12d48518c0682db010c37886ef02bf0f0c2ed4147811a00f40e391d514c6004c434408d828e057c4a4808c82bf47542d785a7085e004c214408d828e023400985ab0b4e12ac0088653038e1bc437690492362057c2008b3717960a9450285e71411057e37786ed14c21d2452f408d828e010c8ea86f10dde0e5c1c6808d04be07842ee408d828e05b432986270006071c021815f011a09142db823b063a1a841948393070a2dcc2868ba087271bc437787fe870b051c001823b063a40540e383850a1a40fc5bb408d8ca6189c37789bf011a0e1602185b70c5e191c601408d8ca61bbc4df8627028e000c0e380430b6e08ec317831d0d420ca4286808c82bf0e5c1c9838d070a2ba40a380030ca6071c02185b704760c74350815f15a905b60e3878515c1057e2868328828f051c0af8008828f01f40e38653008647542d785ab0b4e051c21783ad15a205b420380e3096e12b41db44b780fa2c845b286530c4e1bbc2d585a709562d748518499096a297c4e1864916d50eb60a391d50b5e169c21781c700861bb437585ab0b3e0e4c1c680e101be14cc58c86a7060a12b415783b715c23d745d886ef165612dc15289f6828f1bb437585a70b3e051c1d680e101be14cc58c86a7060a12e47ae8bb08973169c07080df0b3e14cc0e38f5d096f16ac2d384ad0dda2ef45bb8b2b0a1a126c7d28a7c875b01f402185ab0b4e0e4c1c6838516b205b451d8b65164216dc3178f5d05ae12b41578bd909360a944ed416d80fa2c647ae8b54828f051c03e80430b6e18bc0b68b6b1eba17145aa416d929216ac2d3859f07260e3406f8b190a6612b4157816d075a3d745de43ad87260e3415781c70dde14343b08b2509360a94503416d8dde29ec31d8a0a828f071c37786ed0b56169c2cf8393071a25240a380df0a66400425682af151624f453f8a1101da2c942868b3e828f010c2db862f075a01f437786ed07260e144de8b6b05ae2a1432b8a3680fb01f425b86ef0dda03dc0a3816d137a2a1225bc14702da194c325807d01ee010c37886ef0bce1f0c54144058aea0d647ff41478c9601f407b8653007a010c2d5839323ca051c5638405025a2d22202c6f10dde1bb4202416d8c9601f407b8653007a010c37886ef0dda16ac1c9816d23ca051c5638b49025a101646385e7119105b6329864b141e12dc32b84b9097a19142b681c7080a101c1fe807d01ee00f437786e1072e0e4c1c6838512922ba44f28a9b0e1220ec0b682d712da1b3e1ac86d4896f12d401e86cf096e27144e48949181d271660389c318051b3e01e84b5138a194c3258a0f0ada071c20283fd0dc21c2441d86ce938b2a7c4e18a9c8c9747542d785a70e82192a4e1c6ef0dd63fd24dec0430f8716ac2cf894923c216da0b6c59f070a06f40dc816d1751192e32587850f860f0c01e8bef07b62b1c00d91228f87010c819464b80fa03dc02186ef07260e142db862f05ae28947ae8bd889b7194c01e8af3048a2eb211ac497105501f603e823509b600f48ea86ed0b5e16ac2d38393071a301c3c2842909522fbc531849714c218dc15789f080fb1e141c2839301ee0b5c11a807d137a194c8ea85af0b4e10a432586472099192e2d385ab095203dc2cf84d70c96300c7cb898714b6042450f464b8c92192c5104235937a00f44e482350c661f0a4dcc2b7136b12d4854494980862dea482c8350da923fe3c28a628c7324a44c4814d148108d602185b682c3038c296817282bf010c37686eb0b4e167c02f85b70c6614cc353823520050576467894902a22512046c647172102061518a0c80fb03dc37686eb0b3e0e140de81b900b201f4046815d02be05843538009007a1bb42d3838d0102405c31c8a63118206545a4812d00162b1a31cc5a7071a004c0ca408d8f0a0232057c0d100910236046807d01ee167c1c281b9037a016401e91d50dda16bc2d585a7072610a4057800901c605b40a28b490956298c46080e914c1079618e823a815f16ac1c980f7028a16bc2d391d5085201f402186f10dde1bb405788c111fe18e40f289f88c731bb42d585a7096618e453048ff8dda0e5c1c9838d070a23fc594904913f20a8c59748ff8dda0e4c1c680e7112f0aac4fc40af8b560e4c07b81450ca6071c376838d08022b8459b801100162e6c55c812d17960abc15088b2811b01f407b859f070a06e40de80590ca600f40e391d50dda16bc2d585a707261e14214892b14c61004570816d0012051459b800b112e04b455c407d80fa0ccc046407d80fa023607b859f070a06e437686eb011a02bc0af81610d4d02be07b859f070a06f405781b900b2002448286350c6e) (ReplayFast.packedGroup 6 0xbb4272867f1026206440e8783100242747fc86d71ffe05342b9856f033a21544968933058a09e430b866d11ed3ffe0e781c910be2c7413c89990c26253a7fcc1cf03923fd40a6885f163a114c4cc861113193fd60e781cb10aa2c7422989350c2224b27ecc5a907161a1436281c903963ee435889389f7305342a6899c903707240e581cd1142053444a46d78dce0bb427292010cfd05b60e781c9037e072c0e6897b10fa294c48c88bb14a21b942a682ed09ca19fc40c881b10022c745278611148e15cc2298708819316a41c586850d8a073c0e481bf0396073447486e31f2a3e2c4bd887d14a6246445d85750a9a1b5c141828104f2293c4d7816d0baa175c30a8a51147a291c272803508b6026c3f191a70e0e05fc06446d7839624642d4838b0d0a1b14529854d066607244bd857506b2073445d81cf10fa1b8c0df8fb9213a20f436b8fd9149e191c52885d3147a116c27187989fb306fc84e8807039e2c7443e4fb9839225ec2ba81cd1176073c43e86e3037e0ba417689af14a21754527845d0bb2189451e880509c61c227d2c0cd0e0e1bca163c783058d3e5e07d82e1220206b27cac1c903961a3434483289f1707240e58687038f071c4c04f89839e072c1c5839504be015400980889f0b2dfc569840717113e0600385290ffe12242ab8f6189de0e4a076c0ed074d3d7e142825e9ebb0ef41e08c0f878612d45834c0d880243c48624c09892e126c6ea4c0787b642da08fc11f0b0316040dc456b89b215ac2cb4a61810a2982146c28d01b9106620c83f4980709c411e4bff877e11841e04bfb8c5e1aaa5fbc551085d2fd637d872b0efa2fce07a8bef82a20a625f5c3a50f463e7c5e945878b0e1b7a5f4c00d20d12f960028163011d2f861508bdd83ba2f6614c8bd7847e0c1411d4bd3893211da5e7c4cb07812f2e395875c978f11dc7dc869083570d3418890ff03552f0e13891b297830f3c2dd85de977b00140444bb9848a07621ccc39103920e0c0e681210732048a5dac30505312ec6136861c975b002c0244bab892e2c048e24ba98d5e1f425d2c2bd21512e862d885a91faa16dc2dc8432973716b42d484ad075d2e460e781c9016d11260e781c904e2112405d4b8b962214ac57d4b818416011a5bbc3c300912dce35784a10552190a5b7c5c517752dae22283f296d3084481d4b659f020a625b0c27101692d765568211169929560e481cd01c229525accbb7157644145ce4b5583920734029812316952d2610585e096871ce45464b3f8cea1dfa551c1cf039a082c019804f15452cde07480e700f91c3e38786f6965f108402b860d0d360fd254dc46315350bde17b82ef040d2cae39687a50dfa03cc017c02f07492c96008825d03e106560b8855503292c861ed83bc963b0a0c22e8624906f0bb4272813f106e033258cc3fb07fe1e5a58ac58703792c3e287847689df13bc27383be960f11d4580cfa70749017602e844907e50b36166820895e71cbc3d34aed88da036a572c56120012b8610c800d0b7a456c0f791d9007b081c1b082ef00792b562e181ee950300345408ad185e6081a563c0551587094c11d4a81808e2a048ef41e989d2135a021c1e905de010a118c21b0b7a000c0f6823122b52afe10d82f5040d2a761298a9c957309542e0860a953f16f47f04a9d847208ec2f18a3495370a2405880d89523125c4a44a8984a609542194a858d8e1a9a541c33b047529fe2c18a7d86ca1b7a53dc4311f2629e61de83c1141f15dc5074a6384aa17043074a358022094c8f38a3514c607c2535c6af0c8529a6130823894cb08ec11c81ed03e228dc19a8a6494c70cd45314a6586ba298e14382b294c3157c0ca4a3b8e5e03d251bc1f105ee07b251ac2530022479c17b81f0867b003410c833c9467155c1c9433d83da0cf40f745a589aa0492218c06307e510b621885a5085907a600681e8944b0ce4043441b8832106a01fc12d007d288e2858a0c93a7274c5664a1f847a0cdc11c429184c60a441024a1384da08e2508c2230409283e274839a941b0fb47e6847893f710ac30549f9862a08ea4e8c20513a208f24fac417079a0e4a4f2c06323e2274e10289d184720d6c17889c6939308f411c89c785160cdc15949c589420e924e1c21b0bc126fe23b872f0fa526f65a68aad1353073c0e6800d0432011a4b6c1cf039224f24a4c8ff074d24f613580b491ff3e9c23b48eb8c12182c19f88c98aba1b0a463c26d041122ce36c866e90d304ac15b81248fff14a41fa47c388020fa23cfc28d21011e1602880d10016425c044834120011d8606e80d7051248123a4d1450cbe3f6a3a0c66522891bc6273847b09ad133e07084cf0c621232377c7eb04911bb62bf83650cda1b7a375c41907e51b8614980dc89f313e40a246578ba216da329c4d50781030e3ab8709018606aa325c8a7135203a447546498b7a07aa313c4252261178e02a823906ba08ea2d9c6290c3916be2a88557091d16ae0478089051a036a213c5b9084e169e314860a8b3f015c20f83f28153007c38d8fed015242ec089451784420b2c103403d807a460226dc03d225912e601e90fa896f00f488e43b7807a45321d6c03d0a2d0e6e01e8a9082ef00f40bb4397807a3fe21c9c03d0b650ace01e839a85630acc1c382b0871b1c0c0ec438589f63e4a194c1931339)) (q (ReplayFast.packedGroup 6 0x293c21d8193066615340e688bb05b6294427282ed0ece073c43e80c5037e1b3c47485750daa20ec41e8709213a114c13c8939948e18544e746cf839e21f40e4897b037e184c30889cf148e09e42b984530f3110162ba86ce860f073406488bb05b629443b381cb1232073c43e81c912f606fc1c585a9149a068e14184e505da0ccc20281a3034206741bd87250e7a0c1a202c3330a9a117414184e505da1e642cb819f03361dbc825817f0e450b6e3b380c9039a22ec0e58919039e21f40e4897b018a16b41c881bf071616a416d82e905c226bc50c85d50ad6293c474845d0d8e1a0c2ec81930c8a28f42a684e308091d9e06481c912f6072c1c585a90dca293216dc0c915562a5c16d81cd1176072c48c81cf10fa07244bd80c5037e0e2c2d4839506f61e445468725126e20a43b38a3d127226bc01986c70326174c2a687e1042a293c0e8845d0bd2033c4dd806504bd24e60648aab152e0b6c49c4aab839225ec0e5835906a223a42b58a18952f072c0648919039225ec1c585a90666293636381929273073445d81cb1232073c43e81bf06f624dc2ec8a3c926f1cf439284e30fb90b6e0e7887d05020a0c4d785d5149d032606281cf039206fc0e5881b01920534192885f05b6162c2c984dd09c613944cb898513361b4433088e911ee245c84e82810506250c2eb8998922f072417485d9128523de2d68391107a1da636986450d0519862d683910cc21a0a368c1c903960d241a789690cc715ac47442db839203240a681cf10be0c9440d80c5072206fc0e5838b05b6250c019828105d2198c47486d113321ba422e87c7069225a42b5899b0ed2416c06780e70e4225743b3902905d51da61748281006607240e5838b072a0194033817f02ba050412f873b03a21da417547c785d20a04019837b0a021c943e346d1839e072442f81bf0c22184c4c680bb129e114c7c7834b152e3e92331c81b05d2073c0e4814d10be0a040198325037e1b8c1a78501213a0dec0bf883d0e4a033c2c686d485b70724064814d039e217c40d80c5037e072c1c585a90da20b6c1b782e105da25a44cd85d5133211742b588e90ae2191433289970ada1b4c41d87090d8e3ee22b8c5ad228915ae2d6866322890b6e064814d0da2072440d81cb0ae20dc41a58349069e253c4b488e90402184c4cc843b103a3ee416d856b130920761c8838305a915ae334865685b7073c0e4885f0c2e263416d873b10022c7216dc1cf0392217c22d8035072206fc1c187dd027e1dbc07b856b05b619b44cb45718192053436881cf0392217c06281bf03960e2c2d4881d04f20a0c4a789990bae18543098985131a23a4542845b0ae21b1436a8fb915552076064814d0da2073c0e4885f064a206c0df8a8d06f61ce439287dd130a20742ec899a903b03240a681c91036073c42f81bf0da20c94546873906f61c943ee89850bae266484e8833071616a436380c9029a03140e481cb1f7226743f086370bd225747ef815c8fbb00d422d87db82821f1e0bf80ce8da3072437486e7133217544cd46b38ba216dc31984a88a0300cc1408b43028103260e580c9087624e225fc6470da510ee2d4838b0d8d03260e481cb11c20d340e7885510361ab419380c9126e0bb427284bf0d4e10ec13c828311f6184c49a443b8d5a1a9c17686e50396073c42a81c911c206fc84e87c7100e3fd47df89350c2224b42b9809b087512fe0e581c9018a16841c18c0b097e1b7c47481c9039623842ba86e5039e21540df8501126a0a0c22e86b50f3114060e481cb11c215d437281cf10aa06fc36a883b107a427413c86b511f61c2430a8453125912fe37281cb039e215406281c9037e191433f8813103a20d484e8279050623ec49a86130da223a2064c6ad1036032435380c51816072c0e78855039212fc49a85e70bd218e44798501158a00d401989230bb223ba280c1cf0b6216a40e685010bb20f7c7d780468a03073c1c58395039a013c0248229206d12fe0e581cf10aa07342ea85d311de05b60278033158903262d683910d0607240e588e1103603140e686630cc2243409380fb0db22db2062c5a10392072c1c181cd0d0a032436f816d0cc6198409380c5097e0c3c40d8501029a24cc486810916ad14060e481cd024e25a44cb810316ad12fe0e481cd024e16a41c586850d8a25ec5298a4d143204243578b66818b1a142d083830dbe19142d4838b0d8a07240df81cd0a02143c28488191122071c37280c5029e23dc8fa897909ba1e5c3ed84be818b1b940e481cd024e073c0df81cb11aa2134484891701f60b841a884dd097e2d9c3ee87d90d6640643c78701018a04fa40cc1c903963ffa0b6c0c90b520e2c34286c50392072c0b688191fff054c0a8868b11cd206634285a107061b7c32281cf03963f6440c88f7029e213422e8453123618444894819903222427fcc1cf0392216c141897c9fb307240e5897f029e24720e3c1c90396071a47bc1cf0392216c22e845312fa18444ba48918392072c0e68891029e226a40cc5090a0206fc36b4307a09605fc09e42c5839e06fc0e581cd123224e449b8855112a24d4183830d0dca0bb4141845d213a201c357862282db1a142d0838301921b7c32285a907161b140e481cb02da0c3c183830d1fb20b143c1c937029a266a162c81b0c8a073c0df81cb0dce) (q (ReplayFast.packedGroup 6 0x2552175c30703250806100868b0d12267a100c98312f5064e0e481cb02ea03145c98b890d5e07240e58175018a2e4c2d4838b0d8a02740b6899d13021a3419289a7032608041858b78840307240e7820110c5064e0e681c9114a0b84176896f0ad6269204ec0c50392072c0ba81cf071616a404e86c517260bac3b3899d1302218c34689a70c26184437a819312a51d9e0e4809d018a072c0ba8b930c771abc5c442eb92fa266434589a2813b0c1c04e81c9071616a4175863b0deb0724308843b13210bae36c81c90b5a0e441c5868305d618444c78637055e256216dc3e90dea1ec204ec0c50392072c0ba82db060e10d40e781c90ece184c05d8afb0876218c04e8952832702ec0c947678b520e2c0e4863b8d8e268a1a8c05117210b6e35686a7086a03140e481cb02ea16b41c881cf0db22e345bc868305b62bec05d861304ee2dd440e82bf12d50b6e1c881c907160b6c175861312a218dc157894a85d70e440e4838b134218dc157895e85b70e440e781c9071602744308637055e21620b6c0c50392072c0ba81cf11aa2384424816d11c610ec473868b17261a9c309861105b505b60e581c902da10ec47342db91a202ec46d8193813a2bea0b6c6210392072c47088d502ea03145c485ad07221ab434585e91726233c35386d90d5216d434188e50c6e234c064cfdf0bb903160e781c903960314064816d02a60544424819311c60a0c22e82db05d623a41a7835085d70b6c0e580c902da054c0e781c902a221240c988e308ba1ba40df838b0b52138458e88050e12150417544e1839607240e6888d09ba139446f866111c90b6e0e580c902da05440a981c9071616a416d832705d71b1c47342db82da03240a981510392072c2b388e90aca236c30b88d106960734446856311be198447282ed039e21240c988e30403117414181bf1f7d064e064816d02a2054c0e481cb0326159c2b288e90c22236a0c9c0c902da054c0a88201032607240e5843b11ce150437281cf1092073444680c50b5a0e440df87090f2e1dac3d482db11ae00d41e4839d05d623942ea8683009e2b1436c86a685d707240e585ad0b5218d425988dc85b707240e5843b11ce073c42481cd111a0e441c585d30bae2394466863700660a04175902911a508060e481cd0396223427184e511ae174c472419382da0724064815302a2072c21d88e7064e1b940e78849039a223406281bf0b1a114c22d88db11ae184430a85d311d22344472834f04f20bb47f7416d819203140e781c9037e072c1c585a9112205b446a885b032608047ec82ed05b6163422e845312fa25d430886150d8e23a44a681c706ae09e41998fee85b7032444882011fb2139417681930392072c0b688d50a86073c42d80c5037e138447485670e12165c41d876f20320b6c36a83710fba1b3c4b880330bae2502270c193019222441008fd909ca07240e5816d11aa150c0df863b0b2e40643b782ed039e216c27089750f5a184c21d894d038e09e404e86350fba032c4bb876712e11eb60e4816d0326032444882011fb213940e588d50a8606fc31d8709100a25f47fc86248d9f40643b787da8c7705b40e480c90aca25d4270c61105b705b47fc81c912fa032444882011fb2072c46a8543039e216c062843b163a071c40287fd0e4a20a43f086350c6e179c2f4897712aa25cc31d815c8403064c0e4816d0192072c367820105b6158c2b389790cc223a20c9c1c902da0e2c2d486e5032508060e4816d0192224427084e312ee25c43b385d31ff207244be86cf039e216c2ec89410066033c39282008ecf07240e7885b039623542d885a900ca01a483889728d9f07240e7885b0cfb117422d897d0ba625c216dc0c90392072c0b688d50a86073c42d8891037e1c243ca859710621dac7e0876f20320b6c4be85d50ba625044b8828105d21f7216dc0c90392072c0b688d50a86073c42d8891018a0e2c2d885a90c420a0c36381c70fc2179c2f4897302ba0b6c4bb863b12aa0b9483087dd00ca41c44b8463b8392073c42d8391071618ec03280cf00660ad40ef89408c770e2c2d885a9072a097c21985bd03be0ea42ef42db8392073c42d81cb11aa0e2c1ca80e90c761eb44aa806504be07440ef894100660ba410a41938d8e26020b6c1cf039603240a7884d02da246c22e828303920b6c47481930ad203141a8c6d521ae20e2183c38b0b522a120b6c1c903960b6c47486e30326073c064814f109a15a444880c5039a10ec36a81c70d4e20ec41e854118160c1c7ec85d50ba605b44764307839e072c42681bf05da139438486b708a6427448982790c2a23e216dc193039e072c064814f109a15a406285ad072207240df82db1236184c308843b11f2244c05d8307038e09e404c845316262c6c37286d9162e1a0c7ec867b0cfa47aa16dc1cb0192053c44880c50b5a0e440e481cd05b63f642b586611212049c07d8b6d0db21a0a16dc1cf0396053c426845d05061ba42b48891037e139416d830783960e2c2d485410d8e247a16dc709040320143124193839e072c064814f109a224406281c906e20d640cf819b06aa0d4447488f91212184c2b5891b1fb2117441b802700661bf44768765040207fc5e286d9103903260e481cb019225ec1838a4f03260d641aa88e90c26273a0c9c1cb019224640e4897b060e) (ReplayFast.packedGroup 6 0xe543198b850c5e2e342d686830f5a1f6c0e781cd01ee0b0416b90a91462285c4858877116e28bc50e82ed0cf60c942a1874a8fb716c42d483cf08551eb62d885a908561e2e25a90fc818706243c585b50c66030c1e78b9a81870e442d681890392072c0ba876b16fe1e2c317868307060e2c1ca8633170a1a1454c81cf037e16a40e68b7d0952100c3b38a3f14ba21fc4938987117a297c192856909fa1394061478b9fb602023b5c1c9039605d404081890ed60fd41f880070f161aac37ac6170de91e2e2d685a10722073c0e481cb07160e541c181cd0c6618bc5bc8b85171a1e2c0908b4b09ae0b0425e8a21121601a443b478b87060e2c1c88395170a2de40e481cd056e0b5c09184b521522c8a3c4c0810d5217fc355476b81021dac0c445ff8bfe43423b5cf9323e247cc30286170d4d1d9e2508b228deb16e43148fdb0c761a5430346b78db22fea20cc78b106506260e481cb02ea062420c8b748c8f098431d4189810216841c181890dbe09b431d4419831207240e581750b8a2e320c4c0810392072c0ba8b930832191c0c48b7e8c8f0e441c5839507061ada20cc1c9039605d4323826d16ea09c457d80210102424c569838b0b5210645bf86c31fb616d43b382550c12185432986f48ecf2de41c881cf0392072c1c58b71055a0a8c37c895d10e6240c3da809b00d20fa237acb4b16ea0e440e781c907062de416982bd10f228ac04d89688833020403191f307ea106412a86030392072c0ba8b7d16e216b41c8838b0b520e541c185b70c622e142548b79055a125c1518a028d8b073c0e4898d110e02644ea46478392072c0ba8b93010208f411b825500b62bec8f88b7f07220e2c1ca83830c8e1ade2858b850d6b18c47ed46478392072c0ba8b710722073c1c58b79055a0a8c4ae88730132273231dc6290c35179e31884cb092115be141845d1f7a0c2a280c629010110ee56980c1155d0c2e1418622860f0a0c22e880a848f139488541e780ae10841fa41ab82422d2a064c0c115f503160e781cd0452011a04ec0270df902060f380c90392072c0ba80c5031205b40e7838b0b5208fc0488ad30102019c4948911013a1a1434586c51255027604e80c90392072c0ba80c5031205b40e7823f01222b4c0408067125215a44888b89048e0e2c2d48b9303562a1404d82370c2e2492040c1c9039605d406280c9039e06240b6887b110202040e7838b0b521a1434586c5110902060e481cb02ea0314040838b0b5215ba0f3c0810392072c0ba80c5171206245bf816d013a073c1838b711f6a2b4c0f38b930d521ab42f987f50e2e1ee41f48071086a073c0e4809b15f6016c05b41e78392072c0ba80c5031205b404080c9060e2dc40f385a907161a14362830b138226c40f185b6861707240e58175018a18ea0f3c0c50392072c0ba8189039e3ed456980c9010205b41c585a9039a14040f3830b117222fc21d856f97261b1c354430b861600cc0068aae83cf082c0e781cb039a213c422886700e2039c389886d0df2079c01682308a0303140e481cb02ea2c8a21dc38b0b520734342868b0d8a2302185c20b039e07340198230860f032404081c9039605d40628b89031205b404e8a99039e06fc1c585a9039a074436386a917261abc2f98a451256221446089c10fea1fdc1a683251f121e943818b7d074640240ec84e305d21402175c26d040908c60238aae8193072c2d885a9031210bc2148013039e0154043823f039205d40628b891f6a2dc4040816d07161b1c3548b930d5e17cc3fb870320122c8a040c1c9039605d4062818902da2dfc5c48391039e0e2c2d885a9072a0e0c064862f0c621b145c98b79170a1abc2858a67085e3ed45b882ad010103260e481cb02ea03140c48b7f02da02742d68391071616c42d4839507062e341758685150a18cc34a8683170a0324217830b04620c1c5338543125508c65c486b504610c2e2b4856f224908c65c486b716f20e0c1c58391072a2e142d681cf039616a4185823115a63ed40488b71055a3e241518b7d0952125c4f8430b8722073c1c588830c6e0abc43642318462290c0d5809b07d202547bd423195320e440df838b0cf618dc06185c513ce2dd4156826d046208f2061c34d01850c1e0b68a99039e06fc0e585b10b520c1c569842f148a24ac5368885069a0c9433d80c381861e24188430796f20e440e781cb07163ed402a8b71055a08f460182a30c2e2bec4ff809b10e90bae0e481cb02ea03145c6818902da2e242d685a10722073c1c585b10b520e0c3628b930dbe1a0c35782eb14e210bc7da8b7116f20ab44d942eb8392072c0ba80c517121abc175868d0c8e295a175c1c9039605d40628b890d5e191c5454193847e08ea0c4c4451f2505b65bf8b89039e072c1fc8f85080202447da8f8916f9027621d809c8193015411e826d061502760b680c905d6064c04e81c9039605d40628b890b5a0e4436c8b8d0d5216d43198683064a18840e781c9039a17742ed85e7060e266c451896110c2150c0738b1d236e06222f3c39107160ab410d830b8b8a2dd2183c1cf03920734183899d10c622944b18b1d01ce20143a8893e860f16b40e485a90bce18dc31a89571fc6256a064c2eb0326027431081c9039605d40628b890b5a0e4436c843b13021aa42f485b5128a1a0c4bf86370192))))) (q (q (q (ReplayFast.packedGroup 6 0x206c0a6885f0346092c0c2836f061a0d2c368862709ca0bec1948fb90fc220b441788330e721c1c19281410d9e04fc0bf84531ef2031a192c0c3027a05340e481cf10be206c0d1824b030a0dbc04085e5061a0bec7dc83290fc220c449b8985105e200401989430bae40843ee42fb818604f440d814d0346092c0c286d10c4e13940e481cb069e23a41a5894f039e217c19280810bca06fc30987dd08ba0bec0ae8605131201a42a58411100a1c943e087090196103c21b8617131910460e781c92042217a17dc45d00ce09243f587fd0c45092e0e781c9018604f40a6885f0102072c37486e50fba26742fc85fb131202440348a948347073c0e480c3027a053442f82790506253c3ee8613039e0724061813d029a217c14187dd0102072c13e815d0bfa262403485fb06521a9c100909315e106160e480c3027a0534192881b037e072c1c585a9030a162c26e84e509c6265c31389850cc2245c474909d11ee1a143618f94830b0724061813d029a206c04085e50396061417082ed05ca25a4313895d0ad623a40c683291f723e543f08831034615b44cb86650ae1068e0e781c9018604f40a6885f037e1c2422e85010fb906362d6838b0b520bec5fd86c2830b073c0e480c3027a053442f8325103602042f281bf03961bcc84e879106f61dc43df880110663f0449b81850f8e06340d187991f72152c31c85f90ade1f720d1c0c3027a05340e481cf10be0c9404085e50b12188c3ee81a306521ae410086110c263e3c4c641a3839e0724061813d029a217c192881b010217940e585fb0bf205744c480670496248459b8410831b06fc09e83250f22061437988010e0e073c0e480c3029a217c04085e50396032c033806902ba18e42fe830b0fb906160e781c9018604f40a6885f064a02042f281cb08ae117431c87dd0bfa057403386ee827b073445d80810b5a04f417082ed03121d24313413d81020e2c2d481a314a61b0c0e688bb0b5a04f40748a4b096612b42df8b7a827b073c43e818d137609f40c281cd1176030c0df813d0b26163c27289210c4e1d44555837a827b0e2c2d481a314a61b0c0e7887d031a26ec033827d039a22ec06185ad0392072c3fc8a3d027a16442a5854720b618e4525803307521acc4d7413d839e21f40e688bb031a26ec3fc8a3d00ce09f40c281c912f6030c0df892120a61d343a880330e7226bc09e85d90336189c373837a8347068c3138635149618dc4f581cd11760bb43a781cf10fa06344dd806704fa061406180810bca16b41c8838b0b520ad425981d10752092c51e89370ee5068e0e7887d031a26ec13e81a3149e1b940c281cd1176030c0df8aab0baa174c4d78a3d05d224dc1bd474f839e21f40c689bb04fa068c5278067039a22ec0e58a4101221d3c31385d50ba62a8c4d7474f839e21f422b818d1376019c13e85ad07220e2c2d486370c6a27ac52582b5096607441ce8ff2831b073c43e839107160634194874f05020a0c4d78a4f0baa189c31b902513d51d3e0c68329039e21f40e4897b0102068c52785fd1482115c034874f0e0e032c04c809b12711d3e0e7887d0102063419481a3149e17f45208069039a22ec1c8838b0e9e418415789ea834715343728185039e21f40e688bb039225ec06180810bca06fc0e581a308ba189c5559021100a201c4008725213a1f6c17089af031217642b58a3d11d2138c2ba87e2831b06140e7887d039a22ec04085fb0c0a293c52080690a96202c3a7818d103a039c4f5481d87220e2c157480b839e21f422e828301021794195c8010c45061606181cf10fa073445d808106ea0cbc0c2832b066626ec4f58a530bf6293c40580331fbe26ba405c1cf10fa117404085e5019e1c9440286228fe7072c0e788551232030c040827d050623cc2fd87dd8392072c49a814d13311f6e01982e9019e061484e46278186189c5284329818607240e583288f130d3c36947838b5a0e441c585a901d2039c15784ad13d11d9e12a82368e973e3439480008dff053448146278392072c3c14189818607240e58a1912ca053c48440c383121adc061442585461bfc23a40c38392072c0ba808101862b4c0c481cf084a18cc3548627012218042db4627884a06243198788884b0e442d680810d0607240e58175171a030c569838b072a0e0c5c2874b0fb62d2c25e84250ece189c5be47678392072c0ba808101862b4c0f38b7f153216b42d481cd073a1d9c2548a5b118629d44c98a4914e624bc1fd84e5064a1fca212c383071607240e5817507220e545c2874b0fb62d2c5c684bd0102030c56983f9084a2df43b3882a8fb707240e5817501862b4c04081cf039a03dc09382b70f5a1f6c043823f04ba2dc48438b788fb7001c5aa47ad8392073400281228ed7015c1fa474b87060e2c0e481cb02ea0e441ca8b850392072c0ba808101862b4c3138b7d0ece303c1c885ad01021a0c33dc5b90c52176a313c5bf079e189a061c1c9039605d404081890b5a16841c8838b0b6216a41ca8383039a01943b580c3085616fc3c486330c5e2de45c287ad0fb619ec26b874b076a00140908b23056e42a23a5c5ad0b5212b233dc1c9039605d43b58189018616c42d4806508561e2431985ad0fb6073433d8b4b024600142568ad88cf707240e58175031201943b580c30f122de41c1838b0722) (ReplayFast.packedGroup 6 0x30c063814f039205444a080c30136031c0a881cd0392053c44d81cf10b600cc140897f010217942d6839103961a0c33e80cb019e0194033806902ba25cc3028ba1038e196c32f865d0c5e08048fa812716d9032e0e481cf10b616b433e81cd113600cc14085a90e421c9439c87a9100a1fb4311897712fa174c4b884e31471031e04d80c3010217940e781cb030a031c0658891109a04ec0a0845d08b6246c2e9890e8283073c0e5884d11da00cc1408141019904ee0e781cb109a23b4019828105d2072446a83910bca06fc1c58199033e18a448d86e9204215bc40288070e7a1db409d821503a20a9c15a88fc833b13541df4141839e072c42688ed00660a040e488d50ad216b40df85a9039a1c84392876f0f522014311891b0ba6013c4878a9309c60f242cb839d0a7a12cc48a40cb8136032c32280c3010207240e58153033a23340a0862911c505060e481cd0396030c04d8153111a073c424803305020ba404085e5037e1ba422e90210ff6201440388350e4a1db406680cf042a084c01086fb0df21cac389814109c223a4346878882831cf41748709028214fc29e8f8d03a601ca063c0c30136061404085e5018e17640d181cf039206fc0e58891109a235448d890f0ad21ba4141845d2042138c01a88050e4a1e3438480cd079214fc29e80952275068e04d80c3010217940e781c9039607340a98849111a238c46b845d2042138c01a88050f1a0f1a0cec09b018607240e585670ac623a433088de830b07240e58fd902a62392065c5ad07221a0a063c1cb018e175448e40c78136030c0e481cb02a61754472409b8186073c0e580c71232215404d8281050623bc3ee81a3018e026c06181cb1232073c42a82830fba032c14088ef04f223ec1bb81c911c2073444a838309ca061409f80f701f61e6c4864185818e026c3f983290396073c42a827d11e60204061891905061f742fe89290a92115c1ba8379039223842f281bf0e6e1ce441487970d7215cc0c2892c831b06640d09055027d032e0e581cf10aa0a0447781cd112a00d42eb8922813707240e580c711c2073444a81cf10aa246406183910716032c0ce81990132026c47d892d0c2e077c1b98323064223cc481818d0c4e13940d6813f0066409447741ad8396031c0ce81c911c2073c42a809911f6026c49686171232030c47481ad03420d34482873483bf07240e580c3018e032c0ce88e1039e215404c88fb013624b430b88e90dc606b40d0819912320d340e688950b5a0e440df81df05ca189c162878f106a1da2172c4e505da1e4a0efc1ad0396031c0e488e1039e21540ce80c30342032c48c834d039a22540df8033006a23bc49185d90c4e1b9c176878f106a092c36a82e511d106b6065838b0b5206b20cec0cb071616a40ce81ad8d0a1b0a0cec1cb018e24640e68895039e21540ce80250066009c47786fd0ebe06b4191832111e60764481900503be2b3457e41ad839a072c06388950196073c42a819d006623bc01a89230bb2189c17686e712320724470834d037e0dec3ab824b035a0b9634a8656835b072c0638919039223841a681cd112a030c1c881bf070623a45fd8575035a3e5c07b82e484970e2c2d486c2833b16b41c8819d064a072c0e780c710aa092c0e488e1039a22541c88383106e03dc07d82e585ae24320cec1cb039e031c42a824b019a1c7c41a872512320724470834d039a2254061864505ca189c41b80fb01fa067448689330da619b447442e58196072c0638919039223841a68081037e0b14172837b06460c8447989030c02063432d85b685cb072c0638919018602040e486e90dc62a843ee88e90d2a17d42db42c5839a072c063889505c20b9448689030ad60632065c24b0396031c48c80c3039223841a681cf10aa0ca416285890a92151431c893105f6032c47486a7061a1014066871f06de20d48f14405839a072c44a81cf10aa00d4013892322460ea45f6436f8396031c48c8329064e1b940e488e1069a073444a85ad072206fc392837b05da0c963418626861b031c0e581c911c2073c42a809b125a026447d80c3019623a416282fb0496246404085e50c2a10148d587dc8197072c0e480c711c2073c42a80cb125a0c3404c861711f50c3606381cb019624b419482c50392162448c83270dca092c470834d039a22540e78855037e3e5c486856b0c4e0bb4379837b0e0e1d5c06681ad006a03f449183b91265032e0e580c706520b142a289310392030c2a486390b12246419386e5049623841a681cd112a073c42a81bf01363e5c486856b0c4e0bb437987070f8a0334065803500ca248c7fd83e108710bee3588328858b072c063891906520c9c372824b039223841a681cd112a073c42a80c3037e0bec34488e9030a24b404d85731f2e091c486856b0c4d061634285a1070607240e580c30652031c48c868911d21b7c0408185058a196c7ed42fb8396031c48c83270dca0724470834d039a225406180810bca16b41c881bf0d72209c4198835213a0b84176890d0c4e15ac47485750ed1092e0e580c712320724470834d039a22540e78855018602042f281bf0b2a164422b845d08a618e43ee892d0bfa17e419488f5030a1ae4419909d05d20bb447781a38baa189a0c2c0c30392072c344813d8c2223a2063c0c3010217940e781c9027a)) (q (ReplayFast.packedGroup 6 0xdbe1f9836d94f20fda1b5c4451eb90d661fc83f486af03d4804835582fa08fc047434f87f245a21a6c24f04ca08e21a5c44514f50cae3e78476848f0714123432980a612da192c1c510050c860e286d6861b0864540430b86ba28d2183c3cb13e90c064e8820885f7001c5f242e5851a1d82170c9e50411085e1318216815f002c05740a781c2029a162c5770de10ad602d896c854f016c49e42838b7a270a140c62f1f8d09f631788b284f309b430f424b8a9a1f8208fc363023d08561a08a608403016c60141e58b822c920efc36b0b0d074e1b58b14838f26a457041bf89d61d020d6c46f0dc1068e02f81e4833f0c0427c418d89ee46720c4c5c3234506162ad8aa482bb0bf40a2414180c60fd209ec3a707f21034658876b22aa35aa09dc6290bb9033e29d85990a71033616882088197154c36140c786761a6436140c388c6036c81580d881373f6c36340818392072c04085e50186026c065815102a6033c47480cd018e16242c6856511b604ec47383270d7220bc40081cb039e072442486110616238a09dc1c90396030c06788e90136032c0a98151010203340638507039e212412586950bfe16dc46c860102ba024403591f315c503361c585a90d0a1b0c40c40c78392072c06180cf11d2031c04d80cb02a207340a9888d09ca073c42486e7010217940df813b06da0d2c468813d019a239c35c88310e12117430988e2819b020406386e70186026c065815102a607240e681cb111a139409d836d019e23a409e81850eea0dc40e788490bca06fc06687e31002062446c818d028205720c6c06b0491062606685e50392072c0c4413d8392072c1c585a90a8214fc47388d90bfe1b0a09dc1c90396030c063809b019605440e68153111a13940e788490dce02042f2813b100e04f40ae832304fa06142c885410a7e239c46c81898bf2188c4714185906617940e481bf0396165c35c80cd11cd04f60e581cf039221240df813d0b2e115c22e88d90bfa238a09ec1c90396061209dc0c70186026c0658151039207340e58153111a0bb40e788490dce02040df813d02ba04ec0c2c5410a7e239c30288d88277030c0e581c90136032c0a981bf018e1b9c0a881cf1092073444682ed027a057427280810bca04ec47381418bf60c1c471413d864609f484e413b818e030c04d80cb02a207240e681cb02a6223417684e5039e212437380810bca06fc19386b9213a20c4141827d0e12238c0ae84570bfa2362067c0c70186026c0658151039207340e58153111a0bb427281cf10921b9c04085e5037e1a342b3834f019e239c2a083270d7220c44198709213a115c22e827d11b2238c2fe815c819f032c1a7809b0ace1a3406380c302a207240e681cb02a6223417681cf10921b9c04081bf019e14fc46c85f90c0a238c0ae828306463fba067c0810186026c065815102a603341a785670d1a031c0e481cd0396223427286e7037e1c0441a84be819b072c0e781c91092115c22e88d90bf2238a065c1cf0396026c06180cb029e2134448838b0b5204ec2a0853f0a7a13fc0e389150d860334019813d11d9033604080c30136032c0a781cb039e2134067891b08ba0a0c063889105da13942f280cd033204fc195873a827b072c48881cf109a00d4013890f2246195c1d4863317c503360e781cb109a117414180cd0e4a2014810413b839e072c04d80c30196053c42680cf123615a4063889109ca1b9c04085e5037e0c1a067c1cf0396026c06180cb029e21342b480c711220bb427286e7010207240df8189027a23b409d85970e121dbc418818511e209f406789110bf205040e388f50d0e1e6447483550c2623e20c2c1cb07220e2c2fd81c70c6e409447e40cf839e072c426827d00d6033c01a85d7121d05060c485e5039617f42fc88f50d72071a09dc09b0186032c0a781cb039e2134063889105da1b9c04081c908ae114c48889130bfa23c4308827d11d20d6409d8140827b0204061809b029e06240e781cb109a15a4063889105da139437381c9037e061422b84531222244c2fc81c7031a1a1c09e418d829e072c0e7884d037e22442b48189030a115c48885f9038e17f447a8033050217940a086b9033620b439c813e8313072c2a0853f038e17e4488418580660a040c685970ede03320a0c1cf039621342f281bf0b22115c48885fd0bf223d40e3909d10661ae2065c1c9039e216c06180810396032c7fc827d04f205744a685fd12e6115c30981408197026c0e481cb11aa150c0e7885b018e030c44882ed0dce02042f281bf019623a409d814108ae1174229897312fa25d42fe85f90c2a05740e3894d065e1ae41ab918c8283030c04d81c9039623a409d856711aa150c063889109ca1b9c04085e50b5a16841c881bf071616a41c181cd0e1220c43f081c70d862fec35586330f061c8c07b82d709ae47d209dc38b0b521a143618f8a8197026c0e481cb11aa150c0e7885b018e030c44884e50dce02042f281bf019618a4183897c8197030c04d8081039216342f280cb0c4618a44be40cb839215944ba8509039623542a185e5071616a43fe88290fc2071c36185ff0de9031e04d80c3010217940e781c9037e072c0e680c7029e150c0a8885b113625fc06585d90baa25c433e897d1ff2138c3749021100a24dc38482e10ace198c0c440cb8136) (q (ReplayFast.packedGroup 6 0x1e043f482970c86190415b86af0cf2184c6b9413d9a620a942da83c91ae61abc321880d101e1e943c0813d053214ac1878d548a9b030c2a686610b29198e11f830523e5198669d86611b3216e41548da10802411410582ea8cc32c442e3465f8f4e17fe38187810bfd188e13683008b3f0f0c580458da2aa10043d38623208915361b58595073a12bc31c854d0b1a1e9c3d187030f023e7c3f481db0c82082c10382b708ea0a5c3268d470b3e362a2c6c6390b720e9c1d2840506f60f0c263859f05920efc34184b5140e109469e8da70c9e42a22a6c6390b7215343d387a30e061e047cf87e903b6077423a8643041608fc25a8207077e0adc2e482970e4e36222a6c54d0b1918e615182a91a69153615483a7074a0f0c1df84b508ea1f24394854d01e6002c11191948c6f0a8c2ff454d8e520aa4079854d025a30d2313c8ff0749188e3c085fa8c271b6433846118a1a0faa302c3051efd18063af877f0bff17ec0ed4425854611d421287c90eb23dcc0ee85ed074d17ee1059189052d17e613680cc8beb3dcc2a683a68bab1f243e987590b971e045f045958b9635ac6b6839d1a6212bc2ca8d67054a16e416484c70b3e35bc6b886830802281c32690a28b2b34c42dc8d6f0802428c25a85948b972bf42e3c05706e1167e0ce82d1222d165e111804c8b2b350c69883bf052a0f5c6148143025a22bc1528d668b27173c338458f86b20e9a2c5c6af178d161e1368a10898f0f5c26383be8ae719e432044bf8f0243ba1bcc54f0aae0fd2061c0c306f212fc2c3443f83821f4c4084379818615cc1bc843f0b1617142da8aff0b26163c6a245939af216e46be840122aa1e843d387b503820fa400d8435164230aa2c5cd7f0b72162a2c7d00d01c213340538441089612342a78f608b1736742da8da7080245543d087a70f6a150c6a8900d014e10d427d83e4887f10fc2c585c5096a0efc1e183a50f461fa42c782a91a65164628683ec8b1f1934320458b887e12d46bf8d9d0b720a546d38c370802084482282a91a7d10fe21f85c50b15163669c91551a79162e6bc8d7b08ea1f247b991550a0d10fe6ce8da308ea1f247b991550b72369a1bcc0c306f210fc25fc5c5097d11ce2508af4887f10fc58b8473092e11146d1859f0992130c1c94379818616341bc84b50b8a11ca2bdc2a322f511ce21f8057162e11142cf83f707760f5c2e483930af618621bcc58d08e6171421f8057162e11141bc859f07ee369c29085290726162c6d4447380ae17146d1844507ee0fcc27d83f9104211ca2c6c05715fe0dc22c5c6bf0986466c3578a768b130384696443f80ae10fc20a83f28b0f128469f4575847e29a22b9c0c31aca159e2e28d70818716e406145458a9e0e4a267c7a70acd117622e83c089630f0c0ce429587b60efa061c0c30a8a0a5424b84b1092612846998d3d0ae234ec2678d2c8ae310042a3c023214d12c62508d3886eb14347be4295896201541ba82950a8e36846c484cb0ae20a8c26585b51efe14e414b83051a9e0adc11e845d201915c63bf856f8f4a159e8c783a48a8f45543d387810f421ed420085430ace16d45818d871a8e132c80684cf014e03842a3844b09b646922a1c02303810a5614a8d7c86eb0dd42a18d89054615b46a7819d07860f6c03e8211186915b6011856ba29e14e22a1d1550f463e7c3d38781080211dc27d850b0a1a150c2b3c2a3208a15260fb82968a8716d46c685431ab114e615186cc86eb14e41ba44b19af2366c2a48d990996361415184b1077d15266c282a3096206746a582bd052e421c3bf87770f4a1f942a483a689630f0c1ed807d042230c2257c4b10b4612ba2a6c2a90eb21f9480485498bda45f22a2cd6b1ade13742a28d6d09960d4e200835322a9151e2da80e3091a12442a784fb0a4a0f9421a83bb23360f4c1c9454588023f442da84fb0a1614346b98d550a871b6418e86aa852b16d48aa87a70f461e043f485431b021b646ba82a30c86190435686790d4a19c418282b70529150e5b98d328a771fa43ae4539892e35e46be91550f4e1e8c3c08f9f1aea0a8c14b8475056e12d414044059b0a10046c4437b9a9610046a74375892e35e46c08d7d066f142c8aa840122de1e82061c4b706ea1014151853900ae16d406186d908ae0dec1e483370a36111459086c707e63f1461983f90b96171c10889ab241226b2061c4b7080a030c1ba853900ae0a8c29d84a1088a2bd453d453b888a0fcc59083f9074e41143d182110fd230d45358c3886eb0dd46c3453986ea35ea284d14f1efd141e2dc8d7c8a030c1427cc261047913ae2da86190b8e19c2270c4b5056e19e433944dd894234c225fc4a11a650f2636c83c8896f125c1b540c380ae0d342109093131646fc0f3825b01860d740b7831f0c2a0cec306433783ce0cda1bdd093131646fc12d8615165d0cde02b85b506f60fd20b4c29b0d260adc36486768187108484991bf03ce096c19b80c306ba05a418f4385886a0e1222ec6170ced116e11f90aa88af095c4fc4453883e0e4a21cc535010110de1518410828f051c3204411861e143c7d1440586ea35b21e5c4a11a750f2602b83c8866f0e2419b83390187015c1f980c301210f2629487ff03ce0dee20f914886f311144c5437787e60fdc1fc84fb12910dd62228bce86b313ec1ac4371888a) (ReplayFast.packedGroup 6 0xbee003825305f62b0a471c4990b9616ba46fce710b823a4a46ec22314dd236e1528298909f128442748d78b7a3b1a40ec199000e1bec4658745060a055c11e84fb1039235606f8e8491a7444403948d19cca037c75448cd8dfa202a461c2a10f11230672580df1d2122fe6db80df1b9122ee78487c11b4122e61228f68916f16ec68b48b39ac21f0474348a58b7237d2451c4a110f9226e2dc8f26912b34ec3e08de6912333840718d0c910f34bc3e08dc0910716f476148819d6a1f046b3487d85521d2a43dc7291f1921e674980df1c9921de206913a90eb34d43e08de090db091480448678e521dda0c8c1910672218e1a0823a9077001c41d486185ea0b4a1e4c0070791216e73787c11aa921662069122909f0a947c6484d99621f04676483da2da0fd241dc26d107308e40f18204906f037c6e0483589363e32419c2b7118d022e151808a8ceb19d4405458f8932172c2ea87a70b1e2f4a1e4c26d079208e4102828b04bd20c638d80a48e8f056c3a3877e8d1b128434648278dfa180240ec3f71037098421a8f788d1b0a943464819800a001c210898b0c1b096c84991bf0c2a1832405c2a30f11201e89d86fb0ebe0fe43958356900b0a840ed480385423da23c4c75f0efe1e22400c50105351ffe15087988b971c0c2e547c1800e1f023fed0a9057e3b523fdc2a10c011fe61548f688fe71dfc3af8be08d7f1afc136912a8fdb07043e9849708ed1fae6d880df1b851f8e24b913a8fc3126489d47dd9b5a1f6e06f8dbe85970b2c10447938f2639c23e3cdcb01be36e23e2c12b01e51f0615a879b84d6274c84847998e061e043c44797892e0dda3c9c0df1c55189e2508dd28b5716ec2dc8ed2884b125c2124165892e189a042c26d047901ee00280070ed60fcc042846301b616ac1c4816500f51e3616882068f13001c5ee4775857e3542045c75f03b9021600280070eea022c044834101091d5e154849b0ead1e0e15280f28eeb0014003876b02ca02223b9c065018636423b7c20b0ced1da60e08bf50fa611da3b0c00523dd1d6e85891d68eaf03cc5e591d68ea300b4079415d81a200140ae474f892e1d26286832a8e83126c195415d815e0574025473d85521284079873595e60e9a392c4a1227517c62f887a086cf001c1b34357800a001c154835686cf03447b780b706ce06e2391c49906ef001c1bb4085a0020214391407ba00201ec391c5550ed51c86043808b0abe400238fc57923491c2689b875e8c272c841118205040e06fc30947078f4a3e8437fd16107491bd619a823a8de713341df46f180463dea20ac057082a0e4c21e83f28dd312d414a46e38802429a370c3f707e615dc2a885348daf110c20a46d5810e434c04746d3800a0f6c02646d18396073c04346cf8efe3dfa366c4e709651b262868fd08d57142c5d4469583ba171e2f987e70eb516563c0854882ef07e40e0413d9f3211d2061c2b1018605dc09e424fa29e0a620bbc39d08e6124c2da83cb0b8e0dec34a821d049e0efc1e08bff052a1224246817701b615e4003800507360222127c39d0796171c26e85b506f61a54355847309261b242da848f099218e41bd80550602093c134823b060a0a643bb87590b2a082c103914505ae184c1c383bd07a60edc1c98519063d1b2623986b1800e188a127c24f0d920dfc35846c9847e095c127905705660adc13482088d7f001c1e4826d069a082411e845386b60aca20ac41508a51ace11182068d6308fc12b905705660adc8d046ab894234d21e5c49707951a1e1ad86868d4716d435146a78d4e1aac469815112b91aae0a986fe8d4f23f44f5814f12a90f661ec83be8c1b1834047833b15c91a8e26184ef09191a5607084cd083d1a3659f82988d0f0d741044103852e040c079421f843e0aca2cdc5990b3612ca33ec6d90d45087e165821f040d16be3d383a48b1b0bcc0a240fd915e03f44ad441f891a107c2484405828622ba1aac367037904f62dc80c30a9a0e742da813d0b8e0d543d387030f020dec202859504160814103863903ba08fc33e858d17fe10a42ab8551091116361bd914506c2133416b838f0c260ef459083d30b1a036c2d7855f000e0014043467d847e18e4102837b0b8e16d433e83c1052a2ffc34380910d130a2406d468782ee12242ad84b28cfb08fc1bd8207228a08141b084cd05ae0e3c30983bd164217241e9858d01b602442ad8561141227c4502886f0bda41ba309c3b9228d165631c81da883f153c2594405873a16d42028415083e12cc2c683c107de12222c6c4cd09920e4c58b8af9222a2c0a202c05716d50dee26183d7077d0d562e383a7074a0fe41e183bf077a1334222840506f61a1c16083c30c72163433b85950c260d5432180f3000619f409580390b2e30d2343cda722aa36721aac6390b1a19dc2ca861306aa190c07980090cfa00e40058c348b8f16d426583bf078217342e8866f06a7185c102413d95fa34c46b7813d1ae2359c15285c71ad645541a987a7099a1e048758d428cfb0a5c82b877f0bda456222bc05508ad19de0ed866da3f61d721aac007000a184c2c680f506aa415a2cac80d101e1e943c085948ccb154c35f466182fa023a309c72b0e5a1e8c3bf8595874e0a5c202458d9a7a34d42c68d38879309b450f413d9ace16d469882a5027a35ac8aa87a70f46)))) (q (q (ReplayFast.packedGroup 6 0x22564c58612912303dc0724613831615bc44880230c262532448c56f03162534309801b11210f56068815d01120f5450c4891910e038c73f858718c5221e7788587191d184e25082a90dfa00047b4913b0ebe1ca41fc80f506ae01b444843c98e061e0431b43338416482a0c5ca530666062c1e44507890a11f450143c994a2052c07b83c90b02141a1e4c80b216629443e085b90b0e30d2199ca530316294419980e311650cce0c5856f0b7222ea0c5ca531016062c52883c90665102e09680f2879329440a580f70792160415181d11a66128447380c319650f2640590b3119a07441588999101e1e9c2f282a3073a03dc00387c1036a0f242058065081a09142169087020a255a205c1d11342030c250915519710f263e081d10bca102c03283c8881707444d080c316e62b246608c110c2628fa199c56f21660ccc6bd89ab14923c02199c7c10b0e30ca0c5c56f14a2062c44a80e3110d062e405872d1332203c3d382a30cea12841d380f501e6190c22a840d08160ccc0c54a5380462332528c01f1199293e0a58972949b1cac0794a4ba26e1fea524c401226d1bd600382f705563f7437a41b5839206d41348300948f0fe41d1466187f21982522c01f0df61d140cc8007047608e4182826102b63de41f1918494870984051474d840e081415b874c948311141e0444d89a211341e044ed89da057251fc3c117fe16d42218f80947b14bc0f34a398802461251acbbb06e128c670289ab1a7515be2dc856e945f25fc3f94a2b860a424c6764a2588060e9a510c0c3109928762a985328e8f1d1c14d4a19831e0e4a50bc97f0ff5172e15285ca8adf16f42b749ff8a1a27d688c88e893d314344f449eb8a1a07044f4c7d30f7642fa4f3cfcd17a5279628689d5a2322f4a2e5c0f301fe0a5a2b7c49713023d744e8856f13aa172c2278d888b97001c2e5844f1add27566ed89991be9274e0be80f493a3007c3d049cf892e26024e6c4d11387112c1e049c18a5e0fd210fc263043d26ee24b898113330a8c3cc499185523e323d0c49713050dde22283768e4712644c7456f93761c8c4cc856f01ee1e823f3c49913051e8623880e51382100486287a10f461f9c7cf8bd309f6142c4c8816b1b1927060b58d84843f09a410f49bb9332265e24c899691a710340bf88d3074d26ce3e987a722760e941fc83c307ea0efc27d8f5a8e471c8c4cc49b1804644ea2f8c5f1074d26be003801f03321bec89d874507f20fd41f984fb086a056c280c5011ef126b61a186a4873f100428686110f621edc7b98f9f23820e7a4d5c0071311269e1b88df08a4f1004893451b91ba36121b6c007175e0db46ba44158dae149c28d8414903729ec40d8300933345d44cc49a5818632d24d1c99f1eb926860618cae933f11146f8499d972e0dc476249998ade26624cdc01f224526666f88b2d14f6111c24b8d35132f44e44c0499389320a9408149918b6a0c740d186a9047e436a4c7c44f1eb90426084829a8f531d140ad474d84c202a22b7d1750add05ae1008271089e05ac845418b831604b4098874d0f520f1a081d0a3074e1e9c397878102051b5e1fb86d707e926360cc8fe68adf16f42b78797054a25f44bf877f052e0adc15e88c71d71262e07b8974931311241b64987888e112453d4985800e11141b883f30b5216c40e581cf1f6a10ca4c1c1c113031f4c3d386fe92ff1264383497d8932001c471c8e30baa4582391c4450e4501ee36b807a8f2f11143cb456f8ade25ee48d8971800e25c22b7c497084a12d42b7880a92f3001c3d28fa112ef0e9c1ac847692eb052c0724973800e426413b9091089e047c05e4581800e113c100909904e202f41af858090031bf437b877f100202a24b8cb2706e125be25a901086f3001c1bc496d83b22f5c14d44c587ae13141df496b848a42821bcc3791ec10f6626283d892d3001c1bc84ef09550db602e844706d9259676380e11c55258e72380e11e2d258672680e11e4d22ce2dc88b292bf16e47904959893611da4aac40111d9254e72480df1d1d06e61af81b892a3391c06f8e8c9183230407180e11c35253e6f980e11b6125366f980e31b85252e78f80e31d1d25165f886bf1e01250e4a180e301c2385a4a1ce7701be38c24a0cb270d7d24fe76880e11c5916ae2de85aa927b38b406f8e72927338bc06f8e74926f038c06f8e54926b36cc0708dfc926736bc0708de6906f20dc6d749319d36038470e492f9e76038c74e492d8b7616e46ff47d79bce038c6e046bf8d7e0f223d5c7ab0fad24ae2de85b911fd24a62dc8dda924b3b640708e2e924716f4486491d9242037c48e49218b7a38ba48fced901c639d248ec5bd1ce9246e2de8dd691eb16e446848f391e6038447a49199232038c0708e1e92333a8c06f8e5c922f070c0e280ee922b056c27d8488921716e448549139c0a03846da49119c0a038c6e3490f944a1c82486cdad01c23762485ce0d01c236e2482c5b9120924260718dd8920b16f46ed49039c1a038c6e548d191a2038c0708e2291ff3b840708e3291fb3b840718e788ceb128433a48fb9f42180220cc419062123e62dc85bd1db522fe47b88bf01c236aa47bc14b01c622fa47ac5b91e8d23ce2dc8e5e91e316e470348ef9b8e037c6da48ed8a1a3f3c474c4972405239e20687358e6a3e32472c7170ebd) (ReplayFast.packedGroup 6 0x1341ce84a1054a24ac0e88999101619d415887a7101e1cb41e181b5074e190448b8f8d01e603d41df896901ca11542a5840f0dce1394083811b0f7a256c0d087948613013447942c785da04fc20787bf0e7506360c680cc80f7163c16389ab00f61e5c0268309124624cc4668587003230ec0708c48824f0b4426a81270339163e16389ab00f601343cb8309004216f4466890c8b1311e47d383a28613162451842c780f60b1c0e8891a858f01ec026891303c726ec6eb4131889e09c484c811b211501ee2f2839d0262078c4c284a1054a239c0a5804d000e0e7415882c70b1e03944b484c70c1a0c242c3895b00f60de4397878101ea053414c407b93562e7c03d8cf48c1b2e5475d8ced08221054760458f935603847148b4d19aa161c1bd807b80f629ea2a6c00714690c264d58007039229ec1808443233d063616884d5033a110c8cf8127840e063409341b5874e0e941fc83c3036a05020f1c131009a001c25082a511ce153418480e10b1e0de43c090d505320adc182823b1586078c1038cfe8b1f20ec7804309907638f2163c2a5094201344cc880b0f4e203c39683a70c82190c07984e505da17b480490ab0eba193c3be867f1efe204c18482c68a9b04c42f2804d0a9a163c1bc87ff1d722e7435f458f8bca25122a6c5e501c238f45af86be826316f409844dd80420702098c131000e1374010860d1356128415282b111ce1534083858f1961183626e801d0042052c09880e5000e128415288e70c1a25fc3f98d6b19e631dc068c0d1052a045c3b0460d9b32328468f829507b6045c05744dd89ba04c437e81c106f2230c283c007173e0dc226ec4a1009a23344c1892486f312644c041318b7a03840a5804d026200840fe81f921aa1ddc3ac88050b02350a098c4a1026200047b98378826311c402688cd1249013630685bd009a001c0988dd106cf2c9c31141318c1a16f4026800702623ad45cb8622826318342de836701c6013400381311cde2dc431141318c1a04c426e85bd06ce013425082a505621cd4283801f109a030c3e08ebd14561bd2283c36703822fd43d383a50786141c1df460d89ba16f4026892910ea008c26e85bd06ce038c0268005000e220476481c10f4e189c1d383a507f2100c1e1860d19dd220615e8023103913762de804d0bca222c26e89411ba113764458131080216f402691851102222c098840109b9222e2b888758b7a01344bd804d0b7a008c2b7885b857a20768a790d48adf001c4ce436f857a43721b3c04d06ce16f4494856f009a16f41b7802306ce1b8c5cf800706e2375a1b3c04d0ade03dc072814b0b7a0d9c2dc88fc86cf15bc02685bd103a0dbc15e83670f3b128486a879d22a92076026856f11ad183630683bc903716f46e94819857a45423cdcd8701c6356237ac29901c61dfc3c0872d0dfa133c079847d01f203fc4ad811f13b5137625090a7074e1e9c397879a88ff1284152915322a90de6003913b074a0fe41e183f5036b12141df41318b7a04c41b780e3009a16d40038eb91cde37445ca89ab14f6359421a8443087a007c4d781991ef20de437c86f7103a09843a18fed01d208f40868305096a2452098c5bd02620dbc071804d000e1f040da885b1ade35ac6b38afd1a62206437a8a7b09ba32c40c88443087a0a940bf8379120106d63e0881b09420ac400f80e3009a15bc07b8007036a21d448f8ec503320a945fa895b08fe257243ac4a10562007c071804d000e26bc73c88df16e220641528a7b060233740c88443087a2a6c1bc886f227620e603489009037038c02680071bae2c9c40d8dbe826316f40984409800e20e2098c36f01c6013443a84a10262216c3e08d67054a239c51041318942038c026801f025e3b144d78e70825f0a94250913b0df60704204872b0efa1fa43d380f3052e19041d2812f026204b4160867f205e0f1a43ac5e5009a25023cdc7810b951e1600d86e286df0dbc3c2856f01ee1e6c6bd880782d616023cdc56f009a3aec2e08a391e111e1641d804d0ade184e0038555973e188a1b7c04d0ade16f41b3c007173e0dc476c43578552128439a418b8dfa201a0aec12d149a4482083c9ab018632ea026c18b0c26041c011804d020e008c45d818b06de429c20088a4820f22ec44a86130296062c0e880f70b6a0014003810706ae0aa4250804d00361cd44d28a4f19f631f4068879b07f21e1404485990b4615542ad836702ba0ee4244473588061cd23cdc4a10552001439e904502562e021abc6131176062c69a8a4f1bc10136250887d09420aa400286fd0382000489d875f0f4e1ca41fc91d7074a03cc1ab820b078604ac096804c86df34d44d58df0820f22ec0e882b10c26052c0c5800710ea0aa4250836d1356041c43e89a486db36147778bcd0f35041e07b800713560db458181b506de110c21e837912b6041408380f913b6280444588ae9177184c0c5801f22721e9c4a68957117628e4452495780021ca437e875f000a0aa4250887d23ae44ec1d280f3041608441fc83c302560d5c026c04d1835253600f86130dfa1d7c37b8199031625346f0874d0416076411f8a45129a22ee0c588ba929b007c30980010e521bf43af86f722721e9c0cc818b000a0aa425091d7074a03cc10583c3025604b43a6804d18f922ee0038b2d134d22ce3e18f7522a9)) (q (ReplayFast.packedGroup 6 0x1204200812f214e007c00d8d7b0e76320a27cc0f701ca052c01184f90dc6252a27cc023057a13e23cec79d1b3113e60168005000e1bf43b2877f05360a5c182829d03de082c27c81fe8deb2e0c01e8e848cf32af401e8c8289032fc401e8f00867b03dc02685071db2100485386790d7e006c46e8c78815f0a541ed80ae833f067c2f0404d805a15bc02642f7867a46a410c91d9040e07bc142836105ee0aca026c02d009a03840028481121a36d458f8401007a24cc3df86f518751efe00e90a68deb1cfc14a4481805a01340718481025e1bd401687608deb379439a85478b8a3822240cdd70802429c00f80231a6225cc6e8404d805a15bc02641278706450a026c0e3024e01344608e711d1e04bc20085471cfd0136070812701c601344a18919025e100470c910f099606d62e28e24809b049c39b804d025e06d4240840101c600b400285470de906d607181b50b8a3a0a026c1270e6e247c026848185821e72093c0e1005a049c24087611c91120639b8127005a120409787610f7b3c8c3b9c5c51ddd12060718ec51d9617142008eb5214e25cc00f8d66824f00b40938737090204bc3b9876101c2171471e4773805a03843b08e608903049c01687611249049e0168481024e1d86271873f890e16da093c12f005a16dc2438295024d1cee2278b20825f086c1754127824e04ba240c0e101c600b42c085b7090e12041df83c109c60a541eb844b1ad6050c63b84a1036e0664096889e8e6f00b439ac6310b6d1bd65c68e89007b456c10d81ef007a07b2306c2a514d5049e00d8023190103360728e0f12e6194c066860d024d00fe00d803e8ddf2a7412986d08b1f31a406f8c5889db357c06f8d4c84ef113c13b861c82d73a1478080df02d6100471f91851af50b7616e87c2826304c440340af89da02ba0c6c58f031a194a35fce3100463aea33cce31003e35b2330c2e91e51189e09380cd0b1e194c306c585233d17d608e88c68adf16dc2438a4089c71004887447f805a3f82174c40105d10db671282bd1d110ba60a58181221d06d675380e31e91060626a84cb01c9013677180e31cf500be0108876805b0134017802d0fd600bc026802d129e125c7ae899f005e0134016894f020f125c7ae843513fd00b6016802f009a041c2dc8878820f00bc026802d1182126423881b503a20e7415884af055217d43e4837912fe11d4381880d096a40248be83bf047e172439340d18932449a016c02f000e034424c802d020e11fc7ae8983088a07cc1b6858700323232016c0d1093206d402682a90ade0de44bf89830e5e1c0c40680f501e63e34804864103020ba4016827b09ca04fc377873688ff034424c847f036a00bc00381070c1a138c15485f50ade239c3e484c717a607e427d8baf0dae33ea306c499036a00bc77785f50ade07e4000458f8ca6049c05980cc8317135484c40d188fe03840da81d1005e0e7444d84a10552131c15884af11ce34340c580d11de2221c1648587165605243af88af005a475a068c0e1004200743b980d1191d15be0da852fa3ae1c0c1bc44e3800e07044d9418b8942062a23fc02f009a11fc2dc8e4c88ff00bc0268b57000e11fc0da802f009a0aa425084010dc61cf4822812b005a082c3698c5288ff0dc472441b5836a00bc40d41b5805e01340da847f0f26170472680df11bd11fe0da802f009a11fc24c84e30b823d7421a81a113ca3c82271c04d005e06d423f84991eba10d427189e51d89138e026802f036a068423fc9650b8225821b5c40319a906d6017804d000e0dac06f81b511822de41b891751d1d06d62de802f036a041c2b741b5805e01340da436b805e01341b585bd0f250dae017804d094206d4083836b124106d62de896480f700844c1402f80f606d401785bd0fb6013423f41b5836a0134017807b08ff26ec45f41b5809a01ec2de8dac80f7001c03d8a2f005e013447a839d036a038425780df00f60a8425081d1056200bc33a87ff0786203c1df819d0c820474755864f13b506d6250807b005e013440587ff0f4a203c8aa83a716e624641fc81b5028238842978e6686ef001c222837107ee2d2c2958b6280f700bc026807b09320de44bf8781101a0a9486a8641056e19e41bb84e301be103c327847e89c716e42de8e3286ef01ec24c852706ed11fe2de8e7a881f16d426a867286ef01ec24c8f5d005e0134222891c80f700bc02685bd128500be1bb89bb005e0134485837700f629244054377805e01ec1bb895512090f1e26a828086ef00bc0268922861312647ae843513c900be2dc802e83c70014003909304b6078a017c07b009a00bc15084a10cea1e6440587a7101e1cb459583a70c8203cc1fd84e505da0f1c39f813e805f01ec02684a1054a1cd40a8802f11fe0c2469280e119b50c26002800704a62b0c0f1c30505321dfc39687a501ea19841d34151854a1284200847f22aa455c3d381511475041e24c839e80f70c2424b83770612041c03d85b51c0e46ec0f14309820e01ec026890a858f128415282990efe1ddc39687a516561f947c680f301ea0e941d386410306138c22a82c6820f041c03d83790ffe068447c402f92fe20341bc87810e5e126402682a522fa1904208876901e603d414c82ed09ca05441258bd3105a1f2439c8f73005e04fa0d0c49906d5041e03d83090296) (q (ReplayFast.packedGroup 6 0xe144aa8df1005a052c0c6c007073e06344794385819a0e146f080cd0fd6008c1a780cd0fd637c451c81311a690e1606687eb0f8234d400f8a39069e37c2066c02d0b6e0e143188487019a01342b7909909c634e4704801f229e44521c2c58b019a0e140a5802d0b6e03dc003839f026219ac46b8d991e02007c0cc82bd1001235e2b88a391af519ae463826d024e19ac33482050c36175c1df458b805a16dc0668385009a001c46b86310b160b04843823f0b8a08e413687d691af03341c288f51222261c46b8d3a91eb03341c28a39026234ea2c5ce0f01c63732066c385019a24cc2c588df122503361c2858b122600b4066864511e711142ca83c08beb383c0708dba819b15bc066458b805a16dc1c2804d0dc6138c52484870ebe1dfc2c58933019a19142cac5f5024d162e00381fd03f225b2066c8f7019912de00f81990b161bea1c2c3850b8a16544aa84b7110d0cf6003833c910f221c6f24595870a17142ca48e79a5a037c69748df930e001c1b8834f00422bd22cac385009a165425e84248b2b133c41b4127800e188c09388c6870b165446f8955110238220adcf79070a056a46fc595112a237c01188e7069e3822473c8df0b2a100440581311a7d237e2ca88df1c122254003898911ae34fa46fcdeb112a10043e091851a7d230e01182bd05d1165602688c3092e0a8c21284b5077e0f0c1d2807d0b2a1e9a469c021069d230e01685b70c5e0134461858911a6125c15186af12f220348be48d7803e0d3a469cde5099f125c26748c3892e133c6f645898a161622267c04d054610942ff84b5099d1ea600f81990f521bea2c4c40107cb162421a83e50f621edc7b98f9f0746457c23c4589877a0f041e184b50b1122ee06f818c913f113c53782770bae0ef244dce9501be393a44acdcd01be36ea2c5c733022501ee73d80df1c69013603d804d034201ec2c5897090eb2bfc54e8cb28b17162c03d459f95662a7460c42e59aae037c6a241519a8a43a4628407b80f601340a882e510ea227c44d859f000e22ec06f88949177001c58f8622914b30ec06f8c3c913f013403d815110ea1004172889b01a220da44dc04d00f605444aa8875825e21d2443c007110d21d6172802d000e379471e849901be3a0c43a8cff176e2a7243ac02d000a21d2172d17505c922565918622911712f4808413d897a04f489f42e5825e0b92443cb3b0c450b961728de485ef26a417b42e58b3e04bc43c844f132e35e20a8c04d02a20b946eb89550fb90b9602684990a4e01ec0038b9d0c463ae20a8c151009a12642938879089e265c6b5407b80f6162c1724881800e2d141b8487989323d7243bce5101be3a5a43ac8e71ee2234a3dfc4fb0281162e2f2839d13090e7e2228371078216dc37085a10b5a4782172c04d05ca0e7c2c588ef08021efc06f85c51b9a194c227880b1a5d1efe172839f009a01ec2c588ef080200b440987bf1875162e2c5859f880203422c5c49906f23d742c580df089e13746ae458b889e13746a5439f85ca01ec0268955073e167c6f88e0b0a1e0c3c24b858a8b3f0e7c0168fe10a8d0e7e24c839f103621d424c802d0b8a21dc7918f25033a167c58748779cc62c3c40987d322e2315a43ac81b09320e7c016884d8b8a3f84791483b89620e92416c44f1b39206e1bc878121aa07f40e042e580f6013401186e305c91e160988d8c8cf30a7407945078c5e3c92226c0230fcd0b96011802d000a001c17286ef092e21dc66542e58b8a12647ae80f708e200b4003839d095e11347918bcd1026131454e81310882323417281431a16361409680c1108d113615e83790f0243521eac44d000a001c1ec83d4890344e43e941818b8a3c8a03dc07b12e2060219ec6e10781060603d8151809a375c200839d1812449a03dc15100f6013424c81811eba10d460689388303008c026818121da3b120c0c04d00460af40c090ed1dbe0a9435790d5219645f20c0c02d21da3f8476e84bd215101ee03d8151800e0dc41a7844900422bf203dc04d09320e7c7ae844f00f635aa026c04d005a05440c08481067a00143c24481890201342834481830201340168005090206040a8804d005a001440d86790f0b24cc59e803c8cf300b400280f70f0a204c33c481b83020544026802d121a3aec3c28c790b1f2c841ed8223040a18542ef4181830201342c7418183020544026802d117e244407b84010dea204c3df8c48902708a40cfc3db033e1b4a37ac9091ced06060a58151009a262c48984010f7e171462482950302383a27cc51107d50ba6187915082a30134003833d05d20544283854d088a0dc410d83c116c604741034151805a013419e82e902a200144a1812f0dea037c71f448189023b620a8c04d02960394002802d05d2204c240815109f1204e0a5804d05d20cf44928ebb09c61b8c4b9811d1ada081c00c822318f10ba602682e90b1f001c2228371069e2c8400e8abc85d30cf402682e91232100440584ed089e2c843df858e9017008485342e985d201342e2880b0cc23c7a405c14b01ca1714098880b004207f43ce480b805a001c3718bf11e922a740ce8d1f100f0f0c42c42e9867a01344a1892505d21f6e2e28ee289f32f4401e8ef0867b013419e84f90f87001c1b8834f0892007c588434f800e11141de834f07e513e6016800509f2) (ReplayFast.packedGroup 6 0x2fca1acc15102060dac1ac8151005a16dc3178103092e3d742608e63087a110c22344c1854617ac474435982a200b42db862f02060dac1ac44378fb213021b5c497086d0d660038e45092e0a8c2ff87d30f4e23a423b83a706b2398a0a8c02d0b6e18bc081815101be067427683c3099e0dac1e18497054601f410883db18dd133e6e084cf1d1505460a885af06d70dac4be88ef0a16125c15184770bd71e643e945af9b7a0bee15083790e061e04402829703ea07020a8c2fb02a216bc150866306f116be6d78497054625e42ff877f101a1f4c14c917d0d1611da17dc15112fa36bc477850b092e0a8c47d847682a3391450b8dbc82070134016810301be06741e181510b6e18bc17d85af061e17ac016868d167a11fc48645eb8d1a38322d7c02d1dca301423f8f5485f700b44a188d1170611fa0a8c103033a0f0c329843502a200b42db862f088a0bea2c5cd41092e13742d744cf89320a941bc83a50f021e8c14c8f9f0fd22f4c345917c85f7037c02684cf0b1617ac17d849904cd0bee01682fb167611fc6eb45eb805a16544f28edf17f211fa2cac2fb1c15162e02680df099e00b42c585eb0b2a24e45bf847e8bd7037c01687dd164611fa2c5c81b1b9d133e24b858b0bd62c3c20887cd0f6a0a9426745eb85f63d3a2c5cea51d62162c3e345958932162e2858bea899f385483b8e068207040c718802d009a39945b1847f800a001c12a8a64820725d40814447935601340038e6b16da354c262849709ba0e4c3e9841d1079040e23f815102060dae0d089ab11a6239a081c58b088e0de40728781099e0dac0038e2f054a0a64182810286d712642858bd30f923dcc2ca82a5074e078c1b54595805a00140038255047607c451b8313055d133e026802d1c66397c267881318b5111e01687dd11de204c2858497088e22922c5c02d1c6e204c6de8c5d0b0345c41bc44cf8932142c223c47722e21f4a0a8c47f099e05440ce83c3088e16047868933061e1a322c0c1b50ca5152600c8c8882cb143c0b2444782a2194c0ce843501be133c23f874d106e3a2c1ed8c610a923a0c2238d570adf00643f345498a1627520a8c4cf08fe00b47148e3f1c8a204c4ba815085f7125c58088e882a320dc17d8e3d135605441bc42fb906e126470c850b17a61f247b983a707f2100c17d8cd6899f13b44ba84ce88730e0c2d4838b063e10e228bc39306021074131826902820acc2a982590c1d13b606f8626899f00b400284cf12862d8c01e44cf88fe13b401681a1099d13b6016839d099e12bc24c84ed099e145c35885a9071616845af8531055e142c1528a0289db2db427644cf963e133a276c005007a38da267c005007a1f720dac435088a06d2243c50d1e0d06d60da849913ca3c1c133c2a5082106d66f68de50a1e27d20adc3c32399040e12a823a819b126443c808f8a1610d4133404d805a023c2b780cd009a023c0038371088a21e45e8408f809a056c0818eef03021cdc047415b805a1d84047c103011e01340668f1f1dde21e41bc844f09ba3612047c08f12aa013477885c50cc1040e026802d000e040c4638623023a138c5e6404d805a056c02680cd054216dc3cc84870f4e0efc1e189c4831b0c3c89f801f229d056e066804d054206340ad89870cc60de40038371069e15340108b1082b706340ad81b5009a0334150879905ba3d242e28f0085bb1e9c3dd82dc836b0634066808f0296039402682a1005a13540ce84e307863f840da8f4b061e0a643bb87e516e506d602680cd0542023c24c837900fa10443c085491e0d0636047814b005a063404784cf0296039431380070b2a188c2718bf0811f00b4047856f09d9023e04780e101c611c40da894b118228e42c0879a836b023c07080e3019a0134150858b0cd60b640da836d20ae0a5c3bf87a5047e01340e8802d000e16dc11c848707820efc1588615078627842f583a2836b06d470c466b805a1cd4047436d85820db22c5c08f01c215c6016810289db023c2c585710cd613b2331c7030f02077433182988cd70d3c011854c89db162c04789870ae21d3446984ec8b17023c479808f005a16dc45d866a8ae3023c0d080cc82d70af41608f0a811f023c2b8816b1e3e28e4098879a8b1319b4402416b819a15c407b80e5009a0a84047802d000a001c0b58bf1020604c478082bd21560a5c11f82450eee08e411d8d1f0eb209bc1328167062620142e286d50566082c7a483db0d0217820b5c0cd011e15c407b802d1472040c098816b057a1e72047c08f0ae1040e33585b6811f03341bc8879086a023c2278499116644e46c2408f819a126402682a1099e040c1fc840d08020de41508005000e1cbc381878101ea077414b817d047e0af40478cfe8ae315c42c4858a8e9b235471f458b92321004098816b101613b22c4c5711232100402680cd149623022b8c0cd009a00b424c815b12a6100486290a30f4616243f488771fc2226c32682a90c81056e0668379009a1ffc066c007019a2cb41b880cd02b62cb4238894f000e37c42b883858c4637820adc0cd005a001c1c2814b02b6162c4a78de701ee15c41cf8df08b170e14066815b1bc2255446f8df082b70e14066804d0f82162c4a78d3b147237c4003801f03321be437b80010e9a1d0c3ac820b03b208fc11c823b04c20c140ad458b819a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ff43118f0886cf00b4026803f000e1a442aa802d009a00fc34880070cda0d9a34dc2a121b917d61fc913686cf00145fe803d1dc102a612d909303ce108434d860e80f702bc01f8367015201ec2e281311102368c7a4880b069e100c18290931a4d0d9e054804d015e00fc0f1c5c51ea505ae2e285f48153078c03d8367009a00fc78480af02d6052c07b802d000e04c41cf8d7b1e02007c0cc90a70dee02a42018261237e3402348cbbb1e1211fc75d45f59dc6300423f8f5283c700fc0f187d68aef42cc3bf407b807e02bc2fa807b06cf00fc0f1c007167a188a03dc5c5126500fe057803f03c60d9c03d82bd0cce1714098869080f70d9c4be836703c600fc05785c500f60de443c84dd086a35c44c389e51db9107617882d486cf26ec0f180af007e17146ee41e3807e02bc1b3841d03c625f48718ebe83c710744be841d06ce00fc2bb804d1d7a1264152837903c61cbc7c68cec883b0d9c20e80af007e37442d78dea883b0d9c0988d33106e1e5c44390b713d6006420e4691932e35c2093c0f7024d19d625e82c10df64044399877d0226054c89f43678cea0d9a2cac30f161e1f4c3c085948ceb0de43c0883321a90d9e226803f000e0d9a2e5c2c1097a41422d7c4970a3a445213bc62904ed15de71480df1cdd113624b83c91301067e24c83f307ee0fe427d819e807f00fc057802d073a11342db45478b8a34aa226c00706e211144c28383071616842d683c107ee095426b91f301be1a8418f425d833202a20cfc82117a500fe0cf803f089a00fc057825d0a8d0e862e28f4c84bb00fc05783a10b8a00b43148497224e0fe4201860b04ba33421d0c5c5009a384a01fc12f009a00b401f8bb708fe3c0a172c01b025a044201fc2e5093204bc057819f01ee0b642d785cb058212f41d08475086a1f4c3c08297053a07940168577007e100c1ea8c188b9700b401f83d5190d0b960cf812f05c9167e2018d0285cb02bc0168deb097a0f54620801b03821f4c57b419f825e02bc0cf804d02063d342e28f02833f067c24c812f015e0134016800505ca040c2cf850d0d921d245e98403003a1f4c3c085cb22f60a740f8825307aa30822e5c04d005a0f54655459f833e02bc09782e5009a17140818eaf01be39a2172c499005a001400382e50d92100c2cf847f04aa1b4456d459f809a00b400280070dde340a172c499005a001c1bc83d50262449c172840321d2167a2bbc49907d21ec43db8f731f3e458a1d0c499073a0ef41e083c3096a13a426b84750b3215dc3e484ab1ee628a451683e307410f5640982950452045c369419f815e04bc026819f0b9638220cfc04d033e143485b83d50b9717146f481038c52040a1eacdeb07aa15c600e8358883b0f6c62043d587b6312a0cfc8950b8a20da081c02d073a0014003847f04aa16a42d886d113f502be08180af0b961f0a057c10301ee02bc072814b005a172c33a83d5123e0a8420e8f01057a0a5c3bb8759100a082c108819f19410f5633a85cb020603dc05780e5083a15c415083d50f111a3668084a103c50f5607b86fd226e42cc011801f07f2100c6418bbb1a020f546bd46138ebe1dfc5ee457181ee3aec35f885a883b00b42e585710cea040c05786130ff61bf400f80070b6e107458886228cf30fe485345718cea172c08180af009a3b8415085711e120dbe011836e8ae3040c07b85708ceb172c026802d0cea3d1c5f8847e8ceb172c0978675005a17fe00285fe8ceb01340818f09004601340168005000e1bbc2c78d248cdb0954509466b857a199e15082970f020de2330c25b084d101607b8025025a10122e5c1030b9602ba2ffc47f04aa0e2c1c8905c8b9712641bc872f0f02172c0e045af809a21e41bc81c1089e0dda01fc499005a0014096803f2242082c395867903dd00fe00d912100023e7c386847522be00fa170c3d914f6110c21e800705c102be08180f712ea02ba2cac8330535163e20190a6815f02bc0268903005a2cf423f86f502062cf400381310c4634ec3eb856b803e15aa28bcf690efe2f62170c2e10a2e0e1c10f451d8f0226021bbc023003e35f21a7c023103102be08180f701ca147405789ab069d02be057802d0f42008c1bb858b892e023e0478f5c883b113c84c86290cce18621cdc007083a0ef41e083f707e613441cd451d8206133e00d87a0815f131401685b70c5e03dc02680071c2a2d1c24b8f5d083a382c4c091270382100c00f801b19a635040578c4c869f001c1a7441d887a110c1c9841d0a3a0fd2260c403224d0d3e1a78371003e2bd2223c50b06b307041ac4377988e163c6f24359a0221eec85e41b5892e1bfa0a8c25d11d60792081c359036a06741e18653086a13b40a88103005a16dc3178377088a19d4702907705461e643dd437787863c3470882a1094201f410883db19510d660da819d078613b406f8151020622fc3a682a1094201f410883db18d106d60a88103009a00b40038e651fc2399c15181b502960c3c7bf877f0eee1dec3ac882303ba08fc1ac839f1cb90d6628891370d220fe4356860e836b05440da83771cb906d60a8804d1cca040c45f84a105461e640f187a7144a33620a8c103005a16dc317815106b2194c0ce84ed06d60f0c0da8447135625f42c5444783a20ac41ce84af0296033c2ca82a109320de4501872f0f02) (ReplayFast.packedGroup 6 0x64e2de8295032619742db468d80b604c4004453ba3ae14ec320467597de11da15ac26f0569195632a86638cc614342878f388cc73cfc2888f328cab3a8474d850b1d310a46148861a8c1f183c73e8e770a1639d2307cfe90a22143c76c460b802a2b522ffcf031dee103467f4487890e3c3474285111e01121e243850f0a163a0a243c4871d1516be2e086088b471abc73c459580be218c0b845738ae63be424d8de28ae7128424b8de689d3135c27483bc85270a4c06c455588961b6a2a5c5b90c52182c30383430ab21b0a28ec5bb1fc1141e20183ea89c3125c58344cf8af20e4a25dc3b50766139c519447f9f964222061c0650185116e02b86d68443016c110439f926e24c2186c38f0619060e02d8182870b170423f413b8b7204ea1a6c05506990c96007906c864301844e0431180be1a320bdc4fb02f50b861308766859742445378acd03060d6c86c42b584ca0aca0e2ca1d0d49070e1e18a46830709ac15a82cb0305064e11483db0bc1059618281931ed100f62de803c821f043c44f8165097a0b0425b8587038642a4612416582ca043c44f81c505c227443a78d9c85c3071424b82e0838b043c0b2801f00360714537821b0446113463d41c5986e11340e381c4853f015454e415384aa3d6209ecf6b2209043e24b816501ee0b642388311097a0b042d7813d215211d441584b7060a1f2c3e487d31fda3dcc3c08385074a0a5c22a829f064219d41e1814b01ee006c1df83bd064a15f408784d702a6168c273853314590c86031898723e6359412a85bd10ea10346be4311892e01ec18889830046007c00d8ebf1afe2fa46434311892e0a8c190839f1e0a255447487491e1e1f2400d85b90fca321c2b98310873f125c28e8538870b008c33a4333892e0c82197c5b91fc10596083816486230a541ed84b50bc20ccc408416586220cbc1c281651fc216f42c384cf18ed05961c28fe10b7a3ae415e864502ca375a1c2c44d092e260415187030f0244e40ee85391efe08fc6bc83050697016c11d433d892e0a8c320847509c20a5a0c1ca6f04d6060c4e4432f9fc211147e285c907790c8603182a30cc60c663e987a712ed0c461888319092e0c843bf832f1e0e09b4463915b056e43bc76f432f857a435470543219f4211d425a82952166329218cc497088a052c23880631f2610c437084fb07f20eec23b83c3219a1f22188c3110b7a0cbc18c431186420c44197c4970b290c4624b830f0a1e2c3c18887d30f020a6c15e8d79089e42641de84b507862eaa18cc497131e0c62190c471029603dc031839e86330c3c58783110fa61e0414d82bd06d63592188c30f0a1e2632184c3f70d3a1862110c2b504d62b345378239063208844e342738d5a08fc30741e784aa068a0e2cc7b11ba35c20e1c01b0ce906863c3831081e3070c0e280f083070b3c139820882cb126415290a91326435425d877f0eee1cb43d287e501ea03cc1d286410a961154190412780460af434d4103854a3742054c655053501ee238807a811f1714737407b82ca00fc03d81e7015203dc07281a1020612641bc81270f7a0704011808f1de9040e01681a30bfe08fc1bc87030262265c8048d668153079c01f8103029602a40c1833d088a060e098818306122f341bc81c100421ac4777418386123612054c1e7093201ec01f802d073a12bc2ff83790e5e060c4c380a9065e07041a580211d6a264467d434b8bfe0d2c4c88add0d610d2e5cb86b0865f359c4c88cb4830700b41bc87030e5e0ac434284990b6e013400383091d8a0aa48eb90091f1a03d413d823f065e060c124823b0ee21a6441786b91411040e0f3834b007e079c24c807b07c2040c3c98385011e21da1c2c3790e0621e401685b7000e402411f823b04721a6430a860885c3070489d87d307f21efc23b41e782ca00fc0038df7165a17141c2407b82ca00fc0268f2d03ce041c03d41e7809a01ec0268df509323a4c06f8e4d097a079c0478f2e83cf126423a87c90eb22f540168007034608fc80490a31d92100c54e8d0e82cb00b47f0803f02ca16dc170814b08b612642ff80e5033a0de41e1872f074a1e8c7cf8bd3161e13ec28685071d9a079c1548f8d1a25116e01f845b092e268a22dc03f005a3f842c58df885c3059401f855505c200b422d85ff06f21c0c3978879093211147778ec50552475c079820b042204ac3698c8c869721e401f844512a50b8601f816508b600b42aa84ed06960b843f3468d84b219b6189823a85c31f0400f801b1b0a2c0c1708c2c869700fc7248b57069515560168165007e116c2ff84991fc219b4047855501261e12336c3e105620e742578499007e001c43b87930a16470c154875f03ba280c11f80cf02de08ea2aac9971b19116e0168fe11bf2125c7ae808f133d059601f804d08b63bcc0b28023009a07041bc8df482cb01340168fe11e5e393406f819d1d260f0c0b2445b807e01345ea86b086670ccc3e4416b8a162f4a057c01d185901ee0038bd506e23c8201fc07b02d60a84057803f06ce171422d454d8c52177a22dc131000e368c01086fd0a2d05ae016804d015e00fc0b5836780f60d9c150854d007e04c422d8d7b226a1e222a6c07b06ce013401f80070aaa116c3a6854d0cda3c0232ac6550d2519b615083570d19116e00388c704da0adc22d82388aab)) (q (ReplayFast.packedGroup 6 0x2ccc04080150b863e1a0a7c1c903961f4c3c0829b060a086c2de8171000607ba064c14f019108c600c9010829f00dc06f81c9039a04844dc812281930e2c1c882af0b5216b425680370b42073c0e6814f054a126c43788af01922dc4199853301020c1414c877f0eee3e843ac847503b612d410580330f5a08c2199c1cf03960734199844916fa2bec192907d087503260e7886f039624042d885a9039a3ed4569806700d226dc4f88a8904aa0c942178aaf089203220a7c037054a053a141c3cf20c9053e1c58391055e16a42d684ad093605360e481cb1202256c0a7814d1f4500de1c881cf0392072c1c58395039a17f414182b70242001c00280df007e2e0c59e8be3064a0abc55e82a5054e2c442548ae70daa3ed41198037173d12a60e781cb018205fc42542838506106e5f185ad0722073c0e5838b0b5207342548b3d055e435415284a10efe240443788af0f4a0e9c1d28069078600d45738bad15790a0e59e85fd083616b41c8868321aa1ddc3ac83cf0b760a0c2f08b9f0416475a21cc5a1087117f62fe8b6f180117f61cc803f17c617ee1e7819c8a6b001400185a10392072c2d4808102e214ca276c4030e49106e0e481cd09da13540914367979a0a9459d4309957604b459d42ab8c663f6a119c1cf0396001c5de40a1839e072405086c4845b2cac3af42038b4207240e585a902e605c418e853081db0e441ca820280e70e441c5839507061b6a01bc1cf03920a9c01583f901c2037c01b8bc917a22c0c5bc81d500320dd45e6403787220e2c15580e1039e0724153802b047e00dc0ea80ed167a2c4415080190dfa01ca076c1cf03920a9c07080df047e03b457d8fd7164507561c58395083503b62d085a90a6603b45858fd7167503b61fc850d03aa0a8407641d5839e07344588f69004e21ca076caf501d700641ba40738efe1d7c2fd81d4806f08fc5828fd7166500ae1fc85b10b520e7454486e1005601ec01b80e1007e2f4201bc23f009200dc075844900e503ae1ca8391045a073c1c582ab01da2ab45a88b5d16ae2c7c5b480eb054200d443240ed80f603b459e8b2d01c6112411940ed81da2ad455982a100463da2076c12d0e7903ae0e581cd0422441444788a70ebe1e940764037839e0724153823f00e600dc5568af916ae00644018b1e806f073c0e482a703e608fc0e581cd06122ad4859801b0ebe07048918f6922762cb40ec87a701da03ac01b883e861308cc0718366846708cc553801b10062bd2119c01f027a200c591413d803e073c0e481cd0332266c37e8f690ebe0a840ec8aa9007200dc420407380f60e440e481cb071607345588b9f169a2bf40718b2705562dc409690e9033222643d380ed1119012600281cf039a0f6c024402b8dc2018c1ce85b10b522a2411f83f90b4207240e5838b072a0e0c0e6802b00e604f40408173045e08cc090906b0016097c30185fd0c3616dc34f86d684670c140e781c90012002c05a823302ae0b1c57f802315f10b1e010801f16a108ce1c8838b072a0e0c5ca8afd16e22d345938ad7004206640bf88ca83572bd40cfd0090942067a09ec6e100c604f4004419fa0360e9a0abc1cf039a448c00083c30eb2430c027413d80561b841f7839d0b6216a4544838b072a002c12f86030bfa16dc09e822f0c3904f603185a10392072c2d4838302e20c2430c85350c621b7a039c39d0b6216a4544802b0dc2018c004813d164e073c0e482a715fa002c1c1838b072a0e4456b825f0c061b2411f83f9035613ec1f7807316e21fbc0cf8b9e80e7073c0e5817f00e61c5438987450df2055c04a809f10a106ae5938b970716179403181c903960e0c0408173060a0c7c5b88b7b173e043c163413d873a16c42d48a8907160e5401586e100c60024005825f0bfa180c0e4823f07f2072c09e83ef010205cc182822f040a082410582b703b21d7c3ae87170efa0a6c56e8b2d1eca2de209ec06307ee073c0e482a7047e073409e823308e21fbc5c58b2316f20a847b490ab003e0adc0d5423380c607240e5823302e208bc50842339646067c5c1413d80c60fdc2d685a1072216a40a5813d0a6a3f843418fba827b018c1fb85b7072207241c181cd0c62120c09182d70d65020e00e813c805708fc1ce85b10b522a24370823309f60fbc041838b072a097c30185fd00560fe45d083bd07860e8c1e087a3239612d47cf8479157900ae03183f90dfe1c2c37a802b0ebe076410585df17420f0c891801923962c42385c06317211bfe1c8838b072a0e0c56b90a108922bf237ac19f15ea4284565402b8e2e1e9437e83a3003200ac0388ac881071b8403180828ddf073c0e481cd224600043ac910503b22bfc5a880370072066442046e1873a1afe2d885a90d7d08ce040823301061b8233ec62f0cf91b861ce85b10b522a241ce801720d51b6e58890a115d11b5e33486de8d930e742d885a907c21afe8e984288d6313ec18280808d433e843dc87b28d3b1c2c33f469b8e52102a349c4f522890a3e14780dc86c716f481341b789ce15641c9412586c604940db45138f2a1f7c28941ed8b8207b22b0c5610d8d11be10282d2852711bc1494691822a0022229c0210df90cc6177845282130424808424b893626fc7c642498936475c8048f8d01ea190c13d833104923fc412542678936099a166c2750599) (ReplayFast.packedGroup 6 0x13ec024817281f3073c0e481390352100c082805f07c2075401381cb01f208b407d885d11b2019c0f68946845b073c0e581cd1126211403388a903db08bc10440ff804e07240e680fe83cb009c0f68b0322721eea082c05f006e0e441c182d3020a009c5d786f103d903e602f8027039207344b388b501f21be43da81e503db2f6c1f581c9039613ec285817301c62f42082c027039207341a78bc503ca07b41f587bb038203fe07f8105113907b60e481cb09f6142c0b980e31775079601381c9039a0a6c4b388b50efe03e437e41a98272017c0138bc9026e06a45d981d5060a0d3a0eac5a10392072c2d48081143605c20d4c26d026e2f7c0e781c9054e2c145f68139179200dc2d083910b520e0c10482b705ae06a42988be30102142c18286a1238d06a6013801f01c6132c21c83c109f6053621a8faa827f11fc37c413987060e2c18f85a10b52020429b8137888a10c204ec1d5179100ae071802a812b002c09b81588067073c0e585b10b523ed42158a62804f0e2c0138391055d00ae0e481cb0139009e01b802716b604e43628af9005600cc567840d16ce02542e0813f04aa07c209fc0370b5a16a40068b1f09662ab4060813e812b00dc5a6803700662b3c0158139004e16b40e585a9163e12cc1548839027d00ce013802b00660fe401b813916b6073c0e5805701222c7c0d38159047e2d3455682a9045a4022019c3f9006e2d6c0e781cb16be100c2008acf16ce096c048402b806e1b1457c8139004e2d6c2d681c90b6216a40158b1f096604fc0a683a7085210ac3d381e5169a0aa44ad8095038100ae09c8037004e2d6c2d685a9039a2c7c259813f029a0e9c01587a70e0606a456780570da2069c0058b4d155a0aa48eb8033115d06a601b8b1f027216b42d48027096604fc3628af9039203040e082c7012a07b44de414d839607344f8892701ce22f209cc037004e2d6c2508b1e826f00ac3684027806e08c401b8b1f035200dc5ab8037039e07341768037163e0c640138b630392072c09b8acf09522d2c37e80e30efe0a641829094826f00dc58f802506320534249802716c6073c00090dd0dfa1ca43ac87e50efe1e0c14c813702720c141a4808108f6069c5a691d70c822d74019869d0ca221c20d3c1cb039e3ed20a6c037163e069c5ab86c5054a2be48818aad029a073c0e581cd108603a44254319806e073c0e6801905db0c9455641a7806e069c118c6c515f106a61528b56834f00dc58f813f039e07341928aad029b0304567801303dd0276295806102e5009e01b8b1f0b5a16a4238849b095a027409f81a7093600dc0e781cb00320304567907d0026009c5a580011fee1d6411f90091f6a2d3209fc1cf03960734437885301ce211a04ec037013a2d5a013c14b08e200dc2d081cf0b5207345af85330a1a1d2444480271189027601b85a90b5a11c42568b1f0936073c0e481cd054a256c43788af029a04fc5a6809d0a7600cc0d3d103155904fe01b8b1f093616a42d68471095a073415288af029a073c43781c912b6182c83285d9140e027627282ed054a126c04e87d30f02070486a8299004e0d2409f8753034d027627282ed08ea11dc2b184fb035202043aa83050e720a6409f809d0efd07b6154895a81d700dc5be8b050f522d6a050c25503d9013e01b85ad0b4216ec87e8fe116f6135a01dc70f007500de0508445006e013c55a80a108922c0c00c81cf039610c41fc80eb179241f456e80c10462037c596800116f21c440bf806e846300dc0758bc9014210c4031800907560ef2075c03714aa2f44050806307ee13ec0278ab508922c0c00c81c9039a08c44b78122809f028403180eb009e284a075c03701d62f24118839881d7073c0e68324809f00dc05081cf039a013c5cb800d20d608c41928bc8809f028403180370b5a0e2c2d4839503a203ac0ac825f009e2f2400789cb20d60384256404f8142018c01b81d101d60fcc596823f039e07240e6823102460ee452a804f17a2082c24c838d063108c601b80e103ab01ec5e84159839e072c005808881d700ac0ea8bc8814300dc5e686c51606028456e80550392073452a8bd101d6048c0048203096a002c5bc8ab50a1a08c2075c03714aa2f443628b03039e028456e8bcd039a037c119807b16f20fe45e4832501d62ad2050c037179a16840e781c9039616a405080df01c22cb45bc8bd10a6605fc286808110aa23841828159012a1b1458140a1806e02845bc805f14aa080a050c0a10b4216a40a58a550a65028601b8bcd039e07240e6843916f2180c5d782a702462c0c25a8a5517a2143440887cd0f6a09b405086c9886a1642362c1cf0392016c5b0460383e60e620acc6fb0e8a05622fec3f92245170e7ed825e8b130e2c1ca826d17622dec11e82370bee40d201bca55006d10ee1508588887307240e5805f02e50cce1088f6c829f3f8421c412184be08e2064cb3305422e6201bc0370b5a073c0e485a9095a03240a78b2302420ccc1cc89a915520a0c5998497130243a41538af48667001403d81ef166504861c58391055e2c9c151814d092e2ccc090800503df0f3c7f24121839a0a8c0e4812102460adc0df81ee829f0e2c1c882af0392073406f83990242048c15b84b5037e053c59382a3089a2ccc0f7c677079e16ec5a4414f829e11d423c849709f6))) (q (q (ReplayFast.packedGroup 6 0x124013801f08e20204182806d00c62f22034c0691609017601985ad0b4207242d88adf00ba01cc03586bf01320014044832916f9026601381cf03963fdc3688b7d00a20412044cadf004e01cc0358199160a014402e8bdf00660fe40e781c9001602dc55b8435003602167bd83e680e716c42d4803300ba10a456f84710b4214cc029820302de424a035c47100d9017656f805d08e201ac036c1cb039223840e688a10b5a16a459984ab01d22652035cbc9004e1124582801f00ba020418280638dfa1dfc084405d80660fbc02e835116090176019804987de009c00f9011096a0f02019c02700660124031832116fa0174582806d15be015c3b583f309f610d4035406d80920174582803300c60c840348b7c80bb0174031406980d201b2031c0490066009c3628b05003e018c042831d01c602045f18b3309f61d02033c7d312b1018e02486c5160a018c56f80270392072c5be819900ce2364034c17f1665019e01380490066019c3628b0516fa066400f8bdf00c62b7c2d081cf039216a42038be70dee1c6c036806901460294130843507c6217c299861d0c6617dc2db406d804e007c37d874500d9019e024806315be019c0248033004e1b140d18b0503322df2031c049179200cc0138391039e07240e581cd04660244031801100161b140428b331fba032455b8b0516fa04b40cc889880c7073c0e580550111012601980490642009c0a084310d8a13ec294843500c62c4457d810f1605018e0138063003e01ac0e087d307060e2c1c88395170a2f4c591406b8a021ea2024c027039e072c035807300922b4c5bf80910d8a096c57d816d230901260398033072207240e5838b072a0e0c02f808502c208cc02440858392072c02f8161040501ce035803300e6100c5bf81c90396017c0b08099040501ce362807280cf019c07f407380d600cc04280c500e62c8a062c027006601ac042801f0e4901ce013801f00ca07240e5805f03460c740b0823f02e214d4850807b157a031403940858392072c57d805f063a05840b8807b162101ae0f280850df21d0c36280e7080601ac085872515e9042e2018027039e07240e581cd0332019c46c80ff214205fc12a8b41155221640068b7681cf009c59d8b0b02fe01b60cc81550d62039a035c1c10f4e01ac23983a680d7009c0e481cb0332019c46c90a102fe2aa40ab8b2680cf073c0e481cb00d62364033885c80d7073c0e481cb00da01ac4244073973e01cc0ab8abc81db100c89d4085810a07940138033039e072c36280ed1f6a2b8c56481c10f521eec3d3850d15ce18cc7ed85b7005a07b2076c08503ca0e441c58395070603b456b86fd0efe3dfc56e40ed8d8a02140f281cf0396024412d823f026e03b45858afd162610040d540ed80aa073c0e5809102b208fc11981e5004e00cc01b8391070606643d480010dee13ec3ac8fed010203b411782d7056e11bc31784b70216082c25a830903b21244286841b172d04de02a81cf0396024412d8159047e1b14013839103920e2c1ca8383039a04dc0cc80010eb20b1c09e8b9d15622ca4200812d113904f6013822d15762ad4200813c845b00dc88286ef08022eda09bc03716162bf45898aa708021bba042c1e50066073c0e5830500021d643628085045a2b2457f809100aa3ed411f8159026d08b604080010eb207043d387bb0b4216a40a585330c66073c0e5822d046208cc048805504b608fc0ac82c723162d62163cac1174644145df4231845a02042d085a9029614cc319838b072a2b6c11882610b8608da118c633004e17147bc8aef086a132c7e286d90776174c337422d839e072c7da8adb0b8a2a7c57741eda3162baa042c305010207043d387bb0b4216a40a585330c66073c0e580851f6a2b8c13691bb0b6e2bac204918a810b0c1404081c10f7616842d4814b0a6613ec0428ae307da10d42c4408580aa02120f2c6c5004e007c00d802315fe2a9c58589a915fa07b402a81e5159107b6013801f00462bfc00d8aa702b22b244d48afd03cb0d5c57a41a98036007c55341a78a223df209cc5110f5104de57e9105154d04160cc8b0481ff073c0e481cb128e233c034885681f747dc3d840e7803e06648c140338392072c09c805f035200cc182817101c6027601f809c806704e401980e70056009c5e681cf03920d3c5db82a71616007c37e877f01f30d9c14c40e781ce04e402f81370405039e09c81a90066039c01385a10b52038c0b7807b0a6202748f8834f04da2eea073c05f0392072c0a0817301c6026603d8bf0809301ec5744033827203e41f081a9004e073c0e48049080200cc04c8add069e0a6c56d877f054e1bf400f8ac88133073c0e58091034e096c11f8ba317aa42ac5a040338272017c0ea81a9004e073c0e582b70066024412d80ed17aa0af45df4033804e0e440e781c9071616a41ca838315ba2bac15e8adb054e2b24361801f00661bf43678ad68093017c1f081d5039e072408282a703ca012415b80ff0dfa1dfc14c80ed1592009c0e481cb013203ec46c80e7159503b60e781cb0122069c04a822f01d901260e781c9009102660e681cf108a072444e809904da22aa07cc139035203e415b81cf0392100c024c105054e009c024801f00be45440f24049839e0724153805f004e072c581829b0efe1ee485983eb154e) (ReplayFast.packedGroup 6 0x1354318839887bb10f488443b789920ece25380928763126c15487d0875b10047bb83ea8757118423680b687371ab47cf877d0c5e1b6433e86a509f60c1440f8476839716ec1df81cb07790e660708a41014d0e5e2c280b306a906ae00981aa872b1ccc0864393854643721c8c015007908ce2258232871f10d41a840b188c602c21c6c2250111012e111804a8717006406088310ded0e26002838589960e0e248848d07822ffc2bc854f09de024a082c6310996107a02bc0570209050619a8140860313d434142ef8b7607360078295220624ec59084e70aae15f40e68092855b125c27082a3074a26043d187810fd20a5c06cc6510c8102ae278827c80ef197c4e24069852e219c205404b840a0f7c0079103142a01a40258469001202ac03b80d8851f100c88640b181621a22064c44501910a1e17782d506fa0ab2050c05f04aa028411d823903e228dc1438300816b02d414780bc86e31d7c0ed4369881a091434a41bd82e606f40bc43298c3a0ca430c418580be466429681a3063a06140bc43678996133473040818b6a0204248436385122bb21afc4511f650d461e883bc81b30a2406c43318d820d0c541432986d21b7a18cc4a706420ee418c4325857e4372190c3b1075e00142da848e8633122424585b5225d0bfe2dd8f9d17820bfc87c90fc86170bfc04443099ebe46ca183c5bb075d06f61af81bc81971194049409b81361a5c0654301866a0d7404442ed80be04f2147c463051d06ce02d81b3035e02cc11e8a1f063d0b1e2dc854c858b13441e042b598fa0a8c63842b39c9e0a8c71a42a78afa15fc30f429f87ae024a119c4410125049609281ba8463302476884a11bb108b61548cc6843f08b4250821e845b3cec24d8dfe843f37fc24b8e0c84070aa41518df483db0f6c0ce407587120e3c157404780ea011a053d00d014e133406284c70af207245ff851901250796189859483ab073c63982a5187d073e15182a91885073622f83dd0765072e2be83b308be05520e4c48d0e3e12420dbc00b00e616f411483d5207206a20d5c5bb0766108c05241a987b6012a0b8ce8302df1714753416d9d02171474f41619dc6171475d41598b6a029c266808082af185c2c94027804e0ad20aac0270975053e01381b68283009c198403d804e00f209ec0270c4504de013839a822b009c1c2410b804e0a7a084c027043d0416013841481ff009c22d40f9804e0dc2075c027141d03a6013830a81cf009c18340c9804e29ea063c0270601031601384da814b009c25c409d804e0eda04cc0270759025601383968127009c1c94089804e0aca040c027078215e45ff848d0d461512034c6b30b2e045417984f280cb01640d8919680c7002c7fe404f804e153c25584cb17fe133c1e0403b82460bcc0a4403787a21bca013c03700be009a019c8e5218d009e01380370392072c27d8173006e038c01980050b5a16a425681ee805718cc7ea4027804e1e2c0194027806e013c0158033039e009c0e68065064a0224034803b010204b40314081a1ca009a034d01117a100ee15b8037009e00ac22480650102073401981cf064a02240e5907d004e404415e8ae717760304103820b00d204b401d4069809e00dc015806280cb00cc0e781cd064a01a2027c04f00c9018e0198027039e0734031832500362aa2044d011157901963628033006e017c0ea8305039a073c19280650dfa1dfc04480f91799022601981cd039e0c9404487b507da10d48838032811301a437c4081a0222c42031d011167900de0198037002a004c00183830b420e2c2d4804f063e020429b91f123e63d7c22286ea809f013c019403780660e2c1c180370102013c18f403780c600cc01b90fd058a07ba036c50b07d5018e01985bb0e6a053a030cfd30225012626590fc806b18a4304403380c600d403080330392072c036817307de0ef41e18063089200cc0e481cb006a01840b983ef164201942fe804880db018c01a802b013a012201ac06300660e2c1c18035084202245d0806d0c660c7c04083ef09060eea036c089006a00dc2d685a100da135c1df408980c600cc224804907f20f0c1ed8065224502167bc90c1096d00d60318449006601241fc85b10b5210cc02b809500ca00d43928b22806b012403185a90b6200cc2198057012a112403283f922460f0c37b8fed0df23f2c89d8027010a024c57a8199077a022421a80350149024e03184490092009c0968089033211ca044c3c3004e4574086408580660fe403180490b6216a42198057012a1124032913b09422aa2039c00d06c501b603185b9006610845d08631029d01ae063860880c716a402480630b6200cc215842907f2073c0e590931f6a01a41828725164e14245964069804e073c0e48023003601941538ab280cb06a401340638b6216a4019842b0092015404a40498092009c0e781c90046007c5d982a71609012602484fb01020c1437e877f1666236c5e44049804e018c56f8049160a014401980650d7e1b440058ab700360d4421a8bdf07f20212032c04908922c12024c06500922f8c0158b7d012603ac18280810a522f241878bec80cb009c00f803307f23df45ef406380922f8c2d485b100660194215802b16fa1124034405d85463da2024c5a90b6200cc02e806508561124582805d0b5216c401980650856)) (q (ReplayFast.packedGroup 6 0x44e0168882822344644ac40bf8d6e0a0413e831b10c1021e11c8087017e290a080c50d12b103fe2de802d127a00e476140b1805a02c46f740d38b6a0712058c02d0162380406984d5007236ca069c0d3005a001c07c8dfb000a1a3469b84451bc600841e0843501fe380c2858faa81ff00b41df80b11c0203ae2e6827c81a700b401c8934816300b422285c51bc5023607284c7095e16f415885b9005a16d400280070f321f4c40780b1011a045c34883bf07820a542e686570b9205242078207070e034c79e8ef9057e0442069c49b01a6190c50285e903b902c63cc880f0fa600b40038f3b04ce034c124886717c102363cc880f0fa603942de82b1005a001c058875f0eba1df414c90d5060a0c3c15b823b047a0a140698f3f011a115c37e81fd1df20b241348088811b001c11e823b050a08fc25785b90b7a00b42da825f03220d0c0468657040e192c77c82112265034e3ae877d0ebe1cb424d80cf8cea03d2046c02d0b6a0efc1de811b0c2e1a9c35284fb011a3cfa058c02d000e076c0ee886d041608fc369823b0472033c1df83bd096a02c4043911b1a2d033e36984af005a17342e480cf1a2e126c3938642819f001c11c823b06ba00b404380b106c6034c1e080eb023a0c0c04489f906720cec32a80cf03c2282c31a8a02810f0014003890e8073055c0b380e301ee00b42da80070072173432b83db010e03fc25a84c907720a8c843823f0202319411d84b706de06e46178a8718fd040600d90dc81ff03fc016815702ce00e41ed85b50b9a195c04383d701ee050c2de82b10546044c16c88ad13ba040486e41138b6a00b40ab80390b9a195c043816721de0f6c843823f0ef203fc1e080e308e203dc2dc8005000e081c102826106c202c416b83870e42044c671825d059632da089c0f7005a0914497825d0596364a07fc3c1005a055c0b3803907b616d42e68657010e038c339866f06ca0d4c07b82d3070e03fc088c02d0b720a8c33b821119360a8c0168005000e421c33b823f048a084460e8721016208e207fc5b9005a00140038efb210e08fc122823919fa02c43904087856e0af416082071f623bf201cc15701c603dc01683bf077a132c21a8039056e0b040d282091d3e09841658f791b2900e60ab8167005a0efc25a8145054611f424284c3077a16f415880e308e243bc3bc8fed010e24b46228dc5166a2cc400d81110226421c33b8133026a00e40cd827b04861e444f789ed0faa14f42514087a1de1ddc3ac87791fda16e40168005000e42ac11f82e5193621b411c8c1d0162483407f808708be427a0a2c157077e11f424284cb0986059c2de82b108e203dc016858705b20694012802d0546276c4ef89d7028a137c29e84a30f560f120d2c2bd089105161518025077e12d407b802d21de10ec85589db13ae1de4105827b093a3fb436983c5025605143d7811105be1db4011821282cf16f40168dd502ce3adc15e90d50efe06941df84cb03af171476a41a587b642cc63a4167805a16f46ea82a50b6a161c63a801b02ce0efc32b8207056e43720b3c12d003612d42658ed505821cc486a416387e63b3a0abc02d02ce16f40b182b7057a3adc10482070ba20ef42da82c102ae3b520b3c16702c60af415b81a50d660a5415184b50bd615cc23a41a582c60af401681a5088a31fa0d2c01b1199059e0b182c1057a0adc01685b51df23cf410382090b9e174433886170779058e07b85b9005a001400383f702ce3cec15190ef0ef21ddc3ac81a51932421c0ed823f048a084445b8ef9047208ec165826304c2364436a825d02c63a6a0d2c02d21de1ddc3ac87790ec63fb40038587052a3be425a8023022204ac369820b03ae15d40ff416787ee16e4016816708c6118487787770fca1d643bf8fa10f721de47f682a3005a00140038b351642161c14a84351bc612d4011905108f2044408984950ad204ac07c868d0da637ec69b820b07d206940eb85ed07fa090c12082470c7d059e01683f7112203dc2dc8005000e11a415190ef0efe1ddc39687590fca102c622908703b608fc1228211047208ec66481671bc5102e151849b2156102c321823f0d5e068c64f41678596098c0b386d488d3080c64d8dff093601a2231cdff08c326d414a445b803e43721fbc5bd005a3b441fb8c751baa08c4152806887ef00b42de8295096a42a46ea41c5939a1b640e286b687e7001c07c40eb877a001c1e083f701d60fca228c07b11a110ce28a8092871b089c1c644198d16106435c409b8aa6026a1b6c36d086501962ce80648597016c165436d81ee0db2046c49b0119029e07080a681431704050429184c60a4217bc00d05ed0f562de83d4818b038406243898c620e220acc0e102b1045608a8008889700140e5444985823bf2222c0070279110612291048873101c2858f7c8843104c24d84a11e2d08b6210822d19dd10de6cd8d93080632f2219ce19057e38920d0c1a10f1d10c621b8700885335ec6ab8d751a8a043c6bb44238a4a024a005c00b1ec5108615282a319850ec63d28fa1036909ce1d88273011b0234804441f8b8203a684980e9237d106e20183e483970f3c0e5418580be06140044415880e431a0f5c1eb1b6e128472a41eb8936125c6d9407580ea07aa209cdf3092e37ba204cdd9054637ca1f7c5bd16f50f9e209809287bf) (q (ReplayFast.packedGroup 6 0xc2c2d9404b80d2012c1c8817080d33a64025817100d2071c10d8c6714de35742b78dc6809706fc1148e7502e2012c633806921fa17e425a8e1f1b8e0aa488d849b0d361f220dfce75045216ec0b8806921fa0f3c25a8dc7023a082c10381bf0bc108a673a82291d310a4e1e182c6845301a40b883b10ebe1dfc31b8e8e8447088c1ed82c68353125c151870706e1064e1638693027505c60c9816f035205c470f8e831cea319c74781b785460eea0b8c1710bf6064a0d4c2ef03273a0c1dc8171032639d474c806900f63a3c6e382a1093219ac33383791c3e0adc39787c50b4902b60068229164206dc8b281a9015a0a4a1dcce991d06319c00e87a100d10ed612a9141157216bc03bc55d085501a674780771cea01a474c816f802a072a034c0771cea16f475183b51c3e05bc74182f7230e319c15b8dc7054a01a20b7cea302de01dc7e48e74876b16f426680a7098e0f0431883b51d06086c8c3915b228a18542ee43b5814e05be318816e80ef3a8c03b84cb1d4e1714741858705460ed463340779d460a5463382a321fa3a641dc8ea707be387c1dd8e83077e0ecc1e1807712210eee10882bd0ced0ee61dc8ea280d3128403443b9852a319c15185c51d0642646ae80190772437c70f43b9938642641bd8295059a06ec09443b5899a387c00d90de876718c41c2438189f60d4a1b9d17f18bd0d4e26680e109150cee15f82bd1cc1091e6be838b1a0506560ca9012824b091c77b4123824a048a185c58306150bce03d804d007e3c9a172d0fd220e050e25a8435144504a626680e1007503760a4814305e63ea205ec30f053102ee172812880a3113c856861d0c3e11ac0ef86df017a02ec1c08b2100a20372172c4a5079a0d4c35183ae82530f741b982e508860cea01dc03b02510ea6071837508ca0ea41e6842309150e6e4e98178872b328c0968e0886eb15442ab848a86cb166c245434589ce0eca190c3650992130c1a2843d07720edc172832086cb442426484c3068a0d921b9c3dd06cb0b941f84363805a1cfa1aec55f03790d4e002802d07690d1620b83e686770c640494289a046016483980b7051246e2196c25514b1074e3dd81d2853f2ffc14f83be8637387400f8d5a861719a453e43038b8a365217ec5c51b450bd62de810a85cf171479442e58a4210ca171c5c51e790b7e16184b685a7171474042cb8b8a3a12145c21103b5032e1de83c109a6032a142c3cf215906fe0df82f506020efa13ec4010be509ee2e883bc84d30a2c1854257854a1022124cec51cea3b640878e2e848f3bfc2858ef8828f125c0a38af6810300b40404159848e16e412b82691842092468182a3042219dc15e81588493095c151882703e609a461080190491056e24b815a84d309a42c38d0284d309a41b785871a0605660ac85bb1a3109a6151825682b309a40ac8295184105660ac8d25092e095c10883bf078601f41518d0e84d3336c26a854682b3056466d42678dda29fc1e042638936444a0adc4770f92056c85a425f805a132c04042578b7a16e467b42499a06227c65e42478b72343a109c2e30d39082610283fb16321e543828829041219fc1b982e70d72190a104c6410c7a0cb435c42058dca1b9c31e41eb805a16d40f0c6f903821ed40e9c7a72315071612b8055047506e6206824500662ee20cdc5b90b4d064622e820882cf0f0c0b1c435077505161e684c3077d04ce0cc812d072a4482098c0190ed102c6058808d80460232058c0b11a8a007461340b18042007c058411da3ae42c488d41178e9207e408940ff85fa2b4207ec0fd1e56144478f40fd8a1a143c79240f98032209a058c01918a1023600f801b1855021e1a2856080af0adc3b7402d8b7600b201cc2c1096d00b6046805701c211c40988087005a00e42228e3b004216f4466893e811b00b42de80b11da200e44b1839f126e023449a40b181f211142de802d01623adc07e81328163015c07c80b102960236150808c81f302c40988087005a111401c81450042254407f82a101f2037c08b81eb0f321f4c40786fb0b8a401c321811d0736396a07cc0ff005a00e44a882a10262021c22281450042001c07c849b0f321f4c40789590c861bec2e2865507363a7a0abc4b52235051671d80df1d0104d674e80df1cad00e601c8056826700b40b1411d9cb2037c74f411b8fca190208bc02d000e03e472941138eb6256207ec02d0b7a27a485b917107b631d204fc40706e9021e0168057007216f46a48d6901c2037c1518d5b011a02c202bc02d00ae258c0988d83003e044c78b80e31d1a06646f780070df21bf47e5875f0b723c64804886d047e3424043823a80af03f4238842101ca027c23a84b517fe131c02b409f805a04c46c187d3038200842228eec80af044c05882a903a20ac42388421095e00b407e8e8d013e001c4ac8b0f09f6143478e8f1500ae110c1fa8d09012605fc2af890081fb11c408981d1026200b40a580df12a202c4257842105620aa408b8475096a12f41df8f1b0b9a12d42da866f0ce6074c07e84f70b19045e01681311b06052c2408950813f11c408981d1013e02c4257842105620aa44fe409f88e2108401681311b060f0425a84750fa6027c0a5913912a1027e01681311b060f0425a84751f3e11c408981d1016212bc15880e50552046c37d809f12b5) (ReplayFast.packedGroup 6 0x288c6b18eb118de09dc675417182e20b6e0478051113e053c2c3844d1d263564631813d05d6015410581b919c109de200896a829f053c7ed40cb811e39cc02580cb044745d473c40cb80a2125c4c081c104ee088c6aa801918bd023e028808f05b639dc2fc8e211d22227c0658d5e85b7023c028844507650b56151882685a7099c30d42c980aa40aa12cc01f03c1088615182eb00ae231a065c2a3226a180204cc2330195023e0288099011e012c1108ea102e23a74357813d05d601541058ce3080e0c2a0b8c17100a108860288099011e012c11082590802231c133813d04da0bac02a8a490c36082c3af87f50c422ee42f786af19d5096674982a3027a0bac02a820b19ce076c20187088443014404c8170839f0b0422d409d87f2066a04cc08f00a2012c04c8e9b013a161c7548c690442357c09e82eb00aa082c0dc8ce4829f18a488f826d038e1b74895823704b2022204ece9105463aac1118c69013a38842bb9114813b18a436e911f0b720b242638683011204ec35e820b0c0e076c1fc870881330dec062863316f600b404084c9228209b4463809d013244ac16b814f0d0e1aa2047ce771ce6012c0478e7d00a2073c2d18e790802231c136826704f2186c21a862105b5073e028808f02e33f6c0adc171118d023e028804b055608846aa8e731cf210042c3837280a3012c0ad808f0392014474583cf0a1642d44ac8dc080a307240ad805100923a120e4c15b0096023c0e48e810b163a2a0e4c15b1cde3a04025808f1d16014474286b51d0e1abc73f82a305a6057e8aa815f0c85023e028815b011e1474740408f82b601443178e6f0096023c24b8e7f065e3a1c8aa87a70f461e047cf82d4811f056c028808f1d0906ce122808282b7056c02881b30a3a073c0e44333803a0cca0e7c04b0bf60bbc19a850b05de0cf40e78c6306de313a19ec01d04220ccc08982a31b850cd674b8e27036e31ba0e4ce710bf6385c01182bd103a36fa0d9c15b00a2012473b85fb05de388463481b71d21056e0ad81c900a2012c19a8e731d423a34151833d1c3a14e41dd81b30efd0cf626a818b052a356c6328021066506ce7d081b282872c840a18294836706cc632433582b607240288335067a162c025433d9d2e0a8c149801d004631bc0f68e2686731f3c803433588e2012c30783e507f210042018e7919ba0a1e12d819a839301440e48e9b1ce60a1c746431f85420a5a143c631014e132c70e8295057a3194108843b1b89090e02683b28393012c0ad8287039239dc7568ea908023a4415186af0d2a0da411f8ce500aa08e41388242861709142e381d883930a1c0ad8051061618c405384cb052a07247498e2318d60af4108843b1b950c2e73c81c98c62132c02681c8850f01442dc85b70c623a4473b82a3030e090e6af8021052507260e48bce82b70144121828702b63a34151830b003a008c63281ed1c390c2e1998c65052a13541b78e1c85ab1fa419e415b80a2090c1438051065e18bc342804b1fc203ac24b864502b610048aa87a70f461e047cf87e9067a26c470d415b892e2e1c711802302b626c400081c10a0613f47b987e50fa608248fe84d908e90ae61518293054f07e40fe867685273db40fb90dc850f39cc025862f1fb639e42008fe101d6385c24b89b0848701441218e771fc23a4415180eb06de3882075c4d501d60672121c051011f097c5bd4051811e014412182ef18c1090e04780511cfe0f3c73782a3215a355c00c85091ed20c1411f823b02db000c0e5408f80a2171473d808f1d2a00746e682a10665023e1778c6c80d30b1c291867a80a305b4047804b00d2014473d8eb30a163a2474a828718da08441218eaf0802420c6e64287852a2c8425a84351419090e285801d0106070411f87bb1f86066a028c08f00d211c402585c5090e3a2c1218d57213209c4153805084870d6400c8c61052a0f6c25a90b5236906ce14a84b52369061e22782710b6501a604781b31cf63aac0258eb31d122e3c0348eaf08023a5435782a306d21a54674823f0482090c02a85e3066208ec18f8387066a0ce4483818705aa278a0c3c2a305720aec0fb8187094241120c9c04d03a501a674480691d2a0a8c1b781931c4906ce2e28e85011e06cc1498e6f009601a4743840105b239fc263900d099a4514119828706ea0a8c4fb864d13e50b4e2508dc083671714742804b011e39bc1698e8708023a2c0d98e7f0d5e0a8c34a8369047e337c2f18055066208ec4f18335063d06ce73782d31d0e013402584011d1639fc1b6900d1f5213342c281b303760a7c1be837f0d5e0a8c1ba86c1112d0b4e73f8193054638641b691150efe19dc84387a5055b082c11f81c3858e070c0cd4193a01a3ea40c98585233e0ab2165c305047e08da156cfa903be18ea0c9d00d03663ea2034cfdb00d20d8420e81928527038416c41bf803a448a0d4c4cd0731023e0df808f1cf63a2474f84971d2a05de0d481771301023e169804b037e0a4c04785c51d0e100424b8e7f074e10943d38659097d0a4e04785c51cfe08a615681a904160a4a0e3c6290b721a7c34c90790c7506fe02581bf1d123a7c7558633055603147578e25009a008c0f041bf85a606fc025808f038e01342e28e851cfe18cc062836d21de1e040e941c78b8a3a1a0dfc2ab059505c613680698c76))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc0418c92836b00848768df6820b068c18e810502ff18bc36c89ad02fd06061ff82088203032401280510c5216e402f831d2366068c188826f04d215541e983d70126147c35d8179042a181a019c0c9004a0144019852d0bce0602019c0c91b0a03240198f1f0b7216ec064802500a2257c78a8497063a17140178f231a16115c0bf403381922132012c02506b6009406480330202078c0da801d0382112c4f48d90836b078c22581b51b2107d60a68b2082030094064803303c600b4010844b020217140fa83c1086a092c7f08f3c849700847d6410183821f4c78b81011bdd07d601084b506d210fc72a84d505c5078e03d802d007e013e7f082e6806700cc00281cb005a3f8402e403380f600fc78f402580660324012804f04220074319802b0556029c0f186fd0ebe07d412588051b05092e37e875f03c220146c441f59a6e078469e41e39a72352c6c282a10775013e01280330192013c0f98c310c6600ac15580a7185e30d405881e0809f00cc0158025006618cc064804f1a6e360c150836f014e3522086c5c51b15013e0868025006618cc06481f3009e0aac05382c905b20ac431c842d059e078c0f08401004627643ba8d4683c7353c21b836c821b009401986330192013c0fa41058b8a3cb2012c02500660324086802b00421bf43af80330556009431985c50156078c0f08e01062a3272055c63309960414055848c83c7384c18a8caa821b18cc01085c503c6066437d8733070612d426583950219078e31980a71b6a315c0e3c2a9066500960e380250066032431981e3009e008437d877d0c66171429c8fdb1faa39a40f08e5883c718cc053404f85de013a0e3c025006603240108633014e15ac0e381db84be16da0e3cdb505aa3982027c5e709960f64027848c804b00cc0158025004200cc31980c903b6078c0e086f90e26029c1558295096a132c12581d31ece071a125ce4d05be3cb20f1c0c90066076c0108633055616dc6f781eb1be9076e31980a7052a12d42658e4905be3c8a0e3cc8b059234220bfc6d90c5e1adc35285530d8d01762e28f36806705fc02e803300aa40ac6c381b3852230ca0bfc05d0066015481580210dfa1d940bf82110106171411f82390476098418281ff056e06cc1a78f791e5210d436c862f09d616da0d9c1651c960f1c794417f82ca323a02ec17f00ba00cc06481b300aa40ac0e3895506e630bc1488d82838f30d46c4801d02c906d66038c2e836701548158d8518620a8c10885c503b636743af862f1faa0ec46c7417f8066033e2dc80cf0b6d0176019830300ba03be00981ca80bb008437d8f9f00023dcc064805c819f071c849405d80ba01540b2405d836a3c52019c0cf06ae03bc0198da100ba0bbc619405d836632ea019c0ef06ae033c06485bb05de05fc0198d0d0522307a019c021048a078c203803300ba323a0f1c083194105fe7f081e281df0d5c067824b01920bbc1e780ef003a42dc61840ef8df63e7c077817f197103be37d8f9f0dfa1dfc3af80ee84970d5c06780c900421bec7cf86fd0efe1d7c2dd80ef02fe3f8412540ef85de16ec0bf8fe101de11041d04373879e42da1abc0cb019d05fe3c58810819716fc7f080ca81df32342bd8ca2819f032406780ef02fe345c7998d911e76008400087111ece37f20bfc17f1a2a32dc181c02113d505fe0bf8d8f1b26101c30887b10e223d9c69b417f80421bec7cf817f0a1a027c78c82a308f212d414a8333193505fe0108f35048a3da41518f1481df033c0778d9100423c5c15190dd057e0cbc79e40ef8bca033c0778cb702b2114c3bf8fe11a1215ec68d40ef819e03bc2dc8fe1060503be06780c9004227ac229877f00423c546fd80010e5205fc15080ef06de43748bd812b1ca60adc2d28f3684d30b1c134867a8497171469041f58b8a3672067c0c9019e00840fa8d3b19760d5c6cc41f5804203241258cb5197232bc150850d17a61f243e987590f0207d2125c24b080623b2125c0211b0a34e415084991f1a1cac396875d0efe07d60ed81f5052d088e154824a819f032437e800103821d7c7b980cf044633346868d1f054220147b4820b047e0b740e18d248447032411183571be61024149422391463812067c0cf0fd908160e08222819f032437d8f9f00021ca437e877f0a1a08146658d0b09320a84067420589fe141428686fb1f3e00047b986fd101a1dfc24b83a7074a115443e8af7040a2ce46f884d9021e15ec218437185420a4a1b6c0230e490da615e84b680670914019844086b700b45bd433d857e0e4a19ac07b12790c8e0108c2886370dfc0dd43158422475a16ac2a10649059637e877f054605947bf42cf8b8a34fa148c2a3066509e6011888a83430c8c0d0421d84da0874463912b05ae0df41ad823d206a08da047c02d20550146028808f0307072c0b8c0030279034e154815c819718a417f408f811e032c02881831ce617e418d82d51d19023e028808f01a605c4025844d0b163a5a111c7bb0a0d034e02880cb0c5e023c23885b70db209b446380d3052244ac1678315011105c6047804b02e2162c73e4171811e012c111832f0197032c028817104f10b6e00c835884f3227c6ad8e8d0b0e319413bc2a301f105c604782db00a2012c0b88587113e04f413688c705d6015413382790c3610d42eb83bf096a) (ReplayFast.packedGroup 6 0xec07180ad02c6064a056c00d015a00220c9c0f701621bec3be818584aa017c11d8305227e0a641528dea81873c446be80c3051a3a1a061c3770dfa058c78782c101571dfc86a8de8807700ec05582ab018a2dec12f821c815700ec01580c5055602ac3198b7b005a092c77681e11de502ae01d82ab0056031431980ab1c523af475b81931ac902ae1f0803b005603141558185039218cc5bd802d03be02ac06141df805a38ec72082a303a607ac38180b103ba0b241228cd6818700ec5bd802d055600ac31980c31dfa3c3c12c8d7e818700ec5bd82ab00560b0406184b7096a070a061cd7d1aee030c84382451965070e5bd802d0c660e0a0dec5410831057e1ce842082ab0cd44a14135894a0eda099c0190265040e228813481b700b47f0403383a200ca052c49b04e500ee167803b05de0f3c37980b10092024c87e84b501223bd47228c891e2642946f6409380920bfa048c3cf0de616ec22583e10c5218ac87e84c309920d14052809302aa0c1c5fb855f000606f48838051086a14447d5403b820613341df83c3078210d426382cf0466036c01d8d811aee3594151828f1966198469980911af9036e75a8ef51dda0a3c67d86611bc23bcc15480918942036a01dc103099a0f0421a8295059e00ec7768c7d00323eac13483808077040c26683c1086a0a5416783e1007601440488eff1d82322427182a3003207e478840918a220c3c83b8fab0f6e00643be8f7f18e100ee26680e1098e0f041198375035218c414a8bff0a320d4c01d84930ab6152c0ef809081b71abc0af409180be00240bc8017060a0d3406d8091047e08bc30d862104123adc75e84010be1040e16781031aee070c26586310b6e1ad414a8d7d016207aa0e1c2cf1aea35941518d451afe0b0488a90870cee1dfc11f820b0f4a070c5248d7c82070b3c0818ef51c8a3b0400f86fb0efa44540b28f13000e0eca081c2cf07c2040c26582950162058c0288511099642e47d541638c62038c1c24103859e0f840b1810300a20c3c09c8e291c7609041048f7f047e1dfc2fa819a8207017c16f82d31c523afc00f82c102064372169c05f05a60a54058816485a7132416984c900be038c0de817d05aa017c6d782a302ca128407a80b10e56018c3d18a2519ad0b7e75b8e3b05ab007c0b24163859e0f8471c8eb51dda058c0288511227204e43dd830509f2141c2008cfb21263bca0b1ceed0496038c02f80010e520b7c134848b09f614947d582d502c509a60008f73092644ec8aa83f904d10b7e26482df05a7146416942df8992038c0de8de102fa0aa425080f485ab0f4c1eb827885a7130c11980930c560ca2167c267099a0efc2fc82ad84da0bac46385d705a50a5e02681e084cf111413688c70766099c31d821c832744e40c9428d861e04e2144c0e300120a24264852506c90a260498201002d09065a98e45169e390c720851108021abc1d683eb22ae137c3d887b7093e1fc4412827d0bde1a3c12084590c4a1b2c4044095899a00dc0a283a90252161404a42798126038c28c848b0ab606f2138c4cd052a0dec07089c3059a048c0dd80dc812b025428c831884d3152c779424b9aea007c71c420fa296038c2dd83cf21fa441c0e584c9076e08cc00183af0a320d72100c05301c616640c78519037902e6346844f215a016c138861d017208e4235804100f20a320c2c0e3030906561d5820e830f0c74028417f8b8a393a08bc44b009f00fc6fe4033840200cc0c3802d16f6013a019c17f030e065401980c9022e2f0c028411781ee01ec08b417f830e065403d817f089625420bfc44b00f605fa10acfe11e3506560c3802d019206542e28b7b1fc23d220cac187005a032403d85c508963f8479b40b380b22c8400580b303ca0652107c1af051108360d0837083f307043d38f69055a3db20c3c03300b6002402d8271089e061c0fc42018066016c138820104720c1411f820985462d920fcc239143e1e7c05c41e3803a008c62b41178a1a05fc2dd8fe1022e36c413c8df682ff37bc08bc50d0936045a019c17f01920094028803301be038c0f18d871a76049c6a641e382fe032401280510066037c002807b03c6072c69b81271a91078e03d80050396360a0bfc0c9004a014401981e302fe038c027c02d009d078e064802500a200cc0bf807b0042112c6f781a3047e1fe20bfc0211199043602f8008806705fc08680330b8a0bbc2dd8fe1052230da0dac1f71ed906860fe81f90875067e00e8c3282ff05fc086803301920094028819f034608fc84382b7057a0afc6a483c71b29067e01980c9004a01440d0819f034606148e8823f1a76368415081b4833f068c0c2823f197634ec201819e834300cc064802500a211c40d08053145e068c8e8823f1a7a18e40dac3cb080240720d0c47105f632bc0d18403047e18e41e5901c82ff043401980c9004a01446c78685030a36645868b091a720a8424c817f0ebe1dfc40281dd041e08340d0417f8f4a3e841d383a508ea05fc23b41a1852e0a6415d81a082f7065c0bd417f8ac614fc26c84550a25043601980c9004a0144082c0210203017c0b24087865e05fa019c0c9004a0144019810103460c74043817f0219021e04381a3063a04140bf82e6810f0c7402f86330a5a1aa40438178820b068c11f831d020a05fc2e281b51e36)) (q (ReplayFast.packedGroup 6 0x13344e18036812701cc046802b007617146a88da71b2a02b426683bf080230dc1e181be80e7030c01583ef00e600ac1f086290126107c1da40918d5e289a039c03b0046023401585c51b52369c35782f5197e101c0e087bb0fee0fa41f580730be6159413f835e811b00ac1f780c30119013631881a9005646ec26583b3073a013408183c11cd610d4050408d812a00ec015808d014e026c04840a7807600ac04a808d007600840e087bb0056171404884cd201a270c21a80371f560fa47a28f410a22101c74f88151a3502462e2809d1cb1023604680210c5219e455c408d804207043dd86fd0fea1714048840107d2023421a84c9099a39b40b183288123171401081c11cd2133417a80910119025601580950c623f2204ac095005600ec05385c5013a3c6a06ec331144d029e2de836f053a0d3c18280a704aa08ec00181f0814f00841b7829d0b8a0d3c37c8713014e0c1405680dd0006017c09a8e9f061e3d1206ecac7047608f411f8251004e089c3058d1b082a3272053cf41013b005409a40958186025401d8021005602742da85c10b8a0a5c796409d8056042c04a803b004217140904095807600ac04e85bd06de0a741a7830f0042070404a85c5000607c416e8152813b00ec015834f060a2b1c01085c5012a017c2c78ce8812b00842e2834f060a2b1c11d8255214e1004048c4031a5500ae048803b006600ac5bd85c504be35c2015c09100562dec01d803304be075c04882ab0076008406280330c66025401d809116f6031415583e10056008401680330c66070c25a80a700a2027407640a7a2720da40e98ec8813b008414b4095852e38ca048c0950d6a024204ac091012a026e80684c701c213342dc862904660dd40cd854b0c0e0d0c04d8352812b025401d809d0b8a354204ec091012a00ec01085c50c52024c71a82b303f2396204ac0950076008c04886290126171478d8ecb03f20aa46fb40958076024404a82bd0b8a059c6b883db05461dbc1634095807644d43bf82bd0b8a025486a8ddc812b15b401d4037a01a1bcc07084cd006e051404a812301ba0c6c0a4409181220f8404e81510c6201240538e47048639320a8c09d012200ec0bf84cd0de6403487e83c3086a171479690f31e350276048803b03e60f8404e84cb0c62012414a80a701620ecc1e080e3086a014405081c11cd60b7472d409d812200ec04e82bf02a206246b841518076027415f809102a200ec04e82b7032640347d48435032e00840fd871c832700ec010809d057e024415981b4813b024404e803b0ace00ec2e281899aa2369c26686f305460a5487e83c3186e3654864901b0515027601d8091013a17140a8ce351dce1334379900d21fa0f0c21a90f31da9027601d802107250246061809100760a54177809d06c60af416182c91d963cc47968d110d5e45e40fb830a813b024401d8b21052a0bbc21a83630b8a0b24011809d1e36048668884ed1bed027686e81c1045a1eec40b82031dcd024601d8023013a0af41618f311e5a024401d80230dc63c6a04ec12102a20dec8a080f700760f840b3818900a212dc89a84b50efe027477585391e61062602f8288813b0dec8a080f700760f841e089c3086a062402885430139062602f827882430f3c17f90fd026a441c31684c90356000c30a8a1f024104d617f81ef21fa18ac09a41698d5e09f2048c09105fd059e6c58c37036e35c20a8c5c5007504a62c282cd037503b68cc8129092603b40ac4129a332080436640c38c62076a050c51120ee0c3c3db877d104a05a2039c6af080e17ba01dc03b025e01ca046c7bb0f4e0fa40b383a280e700ec2de8b7b00760234039816f1dd90236039803b015a02342008d7522fe31f2046c08d007601cc0568d7518fa3bd471c8019201a02840e084351cfe02763dd9076811b00ec056808d0dc601cc7798073007616f4314809d02a233ea04ec03b015a02342c74073807604bc01d85bd16f600ec04e8073015a05bc87a8d7680e700ec039809d03821eec09480c30b7a1bcc80683cf086a205c0858cfc82c71884847412981861bcc80680a1079e10d474090771dfd030e0b78e3a813b00ec056809d01621bcc80683c3086a43cc01d80ad013a02c480684350de60f0c26380e1099a028406180191afa36046ab841f20ee32cc3d884032251030e0568c8504aa030a050d00d086a131c07084cd015a2054119851906ea0d4c094854b032e091c642409d8dc61bec3be81c10f7601cc01d80a102c607043d387bb083e09540e4809d1c8a341c3798403215d027604e84f882c739047888e87201a10d483b40a181c602846be8d4504aa133480684c70187066c1ba82328143017c0508255062208ec182831705320a741c68648814302b47208c85201a131c40a84350252340c0cb838a80e701cc01d85bd07c202842f28163018601241e7818905060bfc2ab8467021610ba0b1c16300e600ec056808d02de069440e8de2814301cc01d80ad011a02840b780c39dfe35dc1468e808143030c024838901423bea061c6fb0efa061478782c121ba0a946f4407380e6100401d80ad011a429a056c3d5015901ce07b803b0186064c12a807301621ad437d877d03821eec37b803b083e07240ef8d811966100c27c41df83be0a3478941df858244fc12e830505c107262c78cde8327) (q (ReplayFast.packedGroup 6 0x2e40a98d8e812707b47294091815a3ae2047c02d010a009416485871dee16d414a8fdb096a17fc11a4085802e009478f85871e0202140568ed8810b005c0198f4b0b8a3d2446181ed1cb90096177802480e73aec7848d010546091407d881680d3085478e40258e7602b400b802500d203f42c38c07002e3bc40488d8680d301cc0128587180e052c00b80850c1e3aec6b68ee500c2008471880c500d23b8a042c085011e144418780930ca610d41f687b70efa3dfa049c30f002e024c6bd834f1a99024e2888017027238fc048c02103e9023e00b803f1b4a3c3401082c91a52100c3928e10810b005c042808f05fa35ea047c30f0a22005c590843507da3eac3db80210efa20940548f0a810b005c78685c51ead01ce00b80250cc6161c03940818cba19ea039cc07002e3cfc6c88f171df200842e28f3d00c23954034c14d0ca5018615e803a8073015409e4025980e00e43178017052a2c847ed84b509aa10d42c3804d004a3b1c6b68ee11c623aec2008199003e0af403083e8804b005c026814b004a3c2471f8a39085100e660380170072161c0b0403987b600e42638017004a161c0268ef1007e0a8c0348f0914921d7c16481dd048a340201cc0170b0e0a5425a8c07029605840128e3f1e1610a401c8ef0809b3be40198ed0809345dc2cf40178172005a021c2a500e500ae2018f770a0d005e064802b0086005c0618d9c802f010c0158017025e0202021c0170086005402481348087010c0428021009a005c05685bd005602442db810b013a18c421680bb01260d9c0558d211e9a328c2638bff201a030420686af01ae023c11940c5861e054205dce631a463d3c40386f2815700ac091404381ee02140268017025e16f4015809101860b64085809d085a024c7a88f231a423d3415e88c30d5e1034021804a813b16f4085809b8c52095455c914100ef01dc30440938b8a0212048c085002e16f401585b70c620172042c04d002e04bc05685bd0056320478380851c7a133407084c717fe40340858cff01ae0304119809b06ea3c0c2ff86af011f2214332855906a5021607b802b002e04bc0568c810032013478385bd1dde16dc08586311e0a0b64160818d0dfa012c3bf805f030a02ac19885ff085a0242026c3ef002d010e02f80dc806f00340214017819200dc00b802b0092367402680818b8a35e2026c183002d00de0648037002e00ac040808e806f03240268017005601240408f23009200ac177803719460cec108843b1c1102062e2804d802e01340428081002e00ac047c0491db9021600b8081009a005c0158ec5028a00dc71790fd041e12d401c8050809b005c040804d002e00ac024814505de0f3c87e8ca30de612d41b38e09041e04cc028404d802e0134040c32101760efc1e0844301cd0136322801700560bbc1e786f3030604d477780b101d9005e00b804d019200ac77785c501863c8a026c2ed0056032400b8d8500a209c40648e4904ce2dec04084b5096e021415b843504f6081a00bc017009a023c064802b1af2038c2e283b31b39023e176804d8056032400b8051009a02546bc8d9f061e023c070900d07661714416408f805603241a78d4a809b0324028802b002e35ac02680c5011d013601580c9002e35ac026808f9b3e0c3c07f404d819200ac6a58b7b04be367416082eb041610ec69c4017819200ac04e80171c5e03841d98edd020600ac06480e107663b7404780c90056031476f8051061e13341df83c3201a3b3c0948fa9056e0a6c3bf87a5138a375a00bc09301c60ecc01581210192005c0828f04802f058c26683bf0786270c04980e300560484064805f0012013414f8519002e063c0bc83050291058e04e81210056032471e85c50247030c730412185da024e04e80c900560144049830f0242048c26680e1077e0ecc1e181491e0a054e0108508829305240a88f7f0efe1e944e28de482a300848a78f8282933bdc010833c824738f401086fd0efe0a641508db4824303240288093061e1a1407fc445118e09b417583b3056e0bc4105829b0eee1d640ec823f046e1a1c16b84cd055a0efa049c09d0056088406480931cc63c1c07082a300420ecc1928f50812703240628092817b1d7c3bf81d905960a6a04ec0c90056027405e838901fe3b74081c2ed011d03fe00f80ed8006059205ec09d01c6043204ec0c90056014404e80ed1d7202f44618ede817b00ac064809d017a0142076c0c9003e03b476f830f0dfa06343bf8edd0536132c31882b7032103b606480bd96f6020412f84b500723b7204ec0c900a202f44618033019200ac061809d1ea102f601580c900a2007c076830f0dfa1dfc14d8299056e02f415084cb0c6206446f240ed819200ac076802d16f6027439a8f5081db00ac1d980bd003e0e4a05ec01f0dfa1d7c06482b705823c14103820b100a3822053c2a1017902861508de4813b007c37e877f039e44fc150830f1c1502566bc80331ad5024e71780331c79023e2e28eb8811b171476e407385463742026c4cd0529010e021804c808f1714656404385ee08648d4808f040e0d8416b804301fe011a026c219061a46a48c982068077066418785110e8d00ae039808d005600ec31883ef0352351c024804d1a9100ee039808d005600ec04985c116f6171404d8d50812700ac04e8092806f) (ReplayFast.packedGroup 6 0x60c031402587c20092031c01707c2002c641802585da009202dc0990335015e3bf8bb4809b00641c5817b1f55009600b800f004a014402b805b19063404026806280b7005c007805b18f233d4038889f1ad901c6201801721d21eec16e84f91dc2053c772405b810e023c02d808b0125016e00b84e305ba100485387190e06016c1228bb9005201c202dccbb14de09ac848805b023e02d2049c017113e3682047c017113e30ca043c277002e021c653808b9fb6053c0ad408787920b7202bc017001e015401c8ebb1906379c150805700c702e46bd4057a1c2006428b404d880645fa012c0171df23b4400b800f193237f415080f900ae3642007c017009a008c78f800f005a01ec0e68f14801f013401180250096005c78f805f001237c40078f150932018c7778295096a11d47cf80930103008437d406380460094176804a80470bbc056805d009a0094031808100f63b0c4a8803300463c74285896f052902060268063005a017400b8f1705e60a541ed85c51e5202042db4063809a01740128051010e018c14a8b21096a10d4045808f237a374a047c033237a288c6fc408b9d8600cc5118f1c80c7021c0318d0919de00cc689850b198e12644a4833707f2343c0ac80a4810f005c78b801700c634342018b21086a0fa43d88f7302be0e9a02ec2ef015a0174026808700f6161c77640698a1601a2043c04d004a0144031805d05da3bb467d800d1bc1017602680170b0e3bc2026c0ad006f0bbc01b800b009a01747678dd70b8a3b7424c8017007e0de4397878121aa1e0c15b82bd02561694717405d801600dc026805d0b8a021c17d8295096a13546da82bd092e413a043c2fb1c1101760058037009a017479b8dfb052a12d426a8ba51ca501762e28036809b005c76c8e050b8a3d2414a84d5024e3972020c3b1011500de01b80250016012c02f82ed1dee3ae45178de4806f002c00b85871e01002e177800a801b1264260400b815a0104006808f006e002c00b803f00c6021c02e8cf9009a0f6c28590b4810f08340438403214e008401580b91a81021e0a18cd2809b330c0b58cf8808302b400b800d007e023c031800b0082005c0268073817235b2026c0b9002e32ec69d840305420a9c85340418042005c853840319ea0dc46664037815a002c006802500e600dc01981a3063a171405c80871ae100de0108037002e00cc0e08231130100de0568017007e018c0198cf523660c7420180b31bb235b40108724801b02b4006800b006e01040268295164212d426a84351446380c0938e5a8083005c7688dfd052a0a8426a836f1ca900de006800b006e0104026c1431dad010601b85c51e8a3804590850b0342053201bc01705c50036005800d015a00cc0f98017009a0a547f084b50ffa3752006c00b0066023c01680630b56179421680ad0b5600b4031801719e2101c6ea8231056212bc15289f08017005c020803f0b0e002c05480ab00c6027402f8fe10012003401b8403005603446f640ab802e00fc0128e851fc20b24745802b19bd02a600b8041007e161c005808f00c6027402f8009001a02a414a8b21096a10d401b84031446428c6f640a9a3660a541ed8b210c2a176c2ef822b21f1027600b803f00c6340402f8403015a3aec6f382a1226e184a04bcded145e3b0201bc03719d9023e0128073815a0142020c587004a3a04020805f1bc6005c77c8295096a175488d405d880600ac89384991bbd00ae28584030056457c8d6405794de015c8484041815a3ada005c0b9001500de5178cc48017002c0128587006e0104016805d00c645dc039405d80ba3adc006810c80e7005c2b9912680bb018c8bb8cfd1aee091402f8de305421fcc7b487170f7201c404b8816808300b40318159008201162019166808316e477d403780a23a042e091751d0d002e0168025002e00dc020800b008a0164004800d11ba3be46808de71d76100c15091370ebe1dfc0ee823f0c0a0d2a022c02d17d20142020c0ad00a2005c016806300823be46bd8d010806429c00f8e3f033a194c1e18435051d01060168041008a017c063810903ca0d541cb82c4808b1e3416880450b49010601683bd033a017c0638109072e079201bc02d006e009402e80590012003400b80410b0e3aea020c02d00b2002400590ad0082021421a8072810b016400b8347078202dc0d884e880bb005c46e8e84806f0f6c01683bd086a00dc03180ad00b900de1df8025002e0144742821923be00dc08c820680e7074402ec0170b0e16e4039402585de0094042805d1e2a023c7778091012702e46c2409180421e82047c02500ba146c012805d1e2a0214047814b0c4e2744724408f804a017479185870ee501760128085011e017404880ab1fc20a5426a810f06d6398a048c025010a024402e8093015a005c01f809c812700cc14a84b50b8a3d442878f9b03fa404202ec091011e0214012805d1fc23ce404982bd0dd23e6a02ec02500ba024604880a9011e00940428497054610442268f0701763f8478240bb8546125c14a84b520a2193c0a340ab815a00940a5801703da0922048c0250b0e0242054c0250b0e3bda04ec497059233cc4c0872f109e375a047c08f010a009404e80a9092e260426e80ad017235aa054c025010a023c04e849702ed027604e80ad1d9d02760198f39061e)))) (q (q (ReplayFast.packedGroup 6 0x3246e8849b1d6a003c1528c7100de00643e990dd08ea0adc25a808f05023afa038c01f0082032475c8ec10a16374424d895902221f243e984351ee601bc1a883bd23fe3ada037d0e918e10106064804100de0244767404180de010406486850042005c00f82310e92114c0e08051101a1f4c23b847509f612d403881d703821e9c8aa87d308ee140c23a91fd074e13642e28ba7030101c67f080eb017d01be020806f019216ec7f0808c80df0084026406b8936021a033d17100cd01060358021002e01bc118833900e2008476b8ddf21da3ba40208fda80e33b5c67c84030fc501be0358021088e070487e8ddf0fa6055a035c06b01923b12035c06b0042032405d406b8b8a00840648edd079e3f542fd8e2f057a01ac163867b08a6082c32d87650c8e07fa035cedf1db6375c018c0310101018618981c480b713ec28681870d6d010631485b52126096c330806a8077109c263805a80730a94052402b84c200aa00fc01f0166005c0558ecd1ace3b1c064800f1d8a01846394037a28201da015c4fb0032000438886f70e36030402080a307c6065c037817d02e900a627d839a803f007c0148039003e00a40598d8d0192361400b80371b0600ac6c34039807232d201bc01f005202cc0648d85002e361c1728d8c805303240148039001e005c00f8c8f00323c7c68681830b1e025a014c0c9005200dc01c801f016600ec00c839d002e07043e982ed00a203f45878bd3082500de01480c9001e007c0c180368077003c646802b183500de78a8061191500a600f80b30192003c64a8019006e3c74014800f192a00642c78f24806f3c9400b804d1e5500a601c8d12803f007c06480370052113401d402983e601c401485f904da060c46382eb185e352415b820b216602f2038c1831b1d00ee00b80251b31007e0598183019200ec13b803703e601c405480250052142c2fc802b06b2007c01c8c1480e3005c01b808b142e313201dc0c9006e060c059803b003201c417688c700a20adc174403b83e6325c64f802905da231c2fc8051056e00ec62a40bb8382273c76740b79b0e01ec6c140b5991e01ec64540b38156060c00b80c90166361c6c18d8505da053c02889551b1102ce064800f002e02cc78b8057191e04f4175814f00aa082c79381b91a1902ce064800f05da053c02880b3003232346458955192102ce0e087d30f761e9c05984b507820efc21a83c30b2247f478a40b3902211d424b8f14815708840558d310306005c0648057006e005c6eb8c3f05da006402882310e9102ae0c18017015635b46b480c91ad60bb409e805100aa143420d8cb08157060c00b80c900ae00dc176813d00a20154055850d04621d2423b80190f92305c0ea887a81573b3c2b78c768153005c64b844d1941029624d8130813b143411140998192003a04bcf33004a3c5a038cf3900e23c72045cf4b004a3caa02bc0571d8d01ce0398322810f0a940ae408389321d22039c019003a359202bc0251db1010600c813e80631fa424d860c801700c40148041004a002c00e804d8382021a005c03307c2002c1728cac80631714014c02907c2002c0398c87008205b42258025220e072c1b98deb086a004c02882a11a0a00c41428d7e8063438402b804c8053022c020802507c2002c04182a1079e43f488381cb096a10d400982ff056200c40d680290239020e0458041004a01cc1e790fd220e12d421a844f1a660064018c1c122261eec0414029806200a4435408f8032438486e9113101a0362045c041004a0f84005807321fa310425a82b50936446c85487c90c9e046a043c7d30f760f3c87e9107096a10d423a808387d2124c1fc830680e7060c020c041004a1714039820d010e007422385c5003a00cc04190a7047e0fe4200819b1eb1021e1f0800b189501ce02085c5006600941f0800b193a3d1400e84468083023c0388041004a021c04b80730172022a039d17f00e60b6a04bc02500aa025c28582db017228bc699409780aa025a043c3e1001632240158c1900aa28bc62040738806142c6834041811e01c4012804100e602e404380451965021e00c87a080e701540438a2f080245fc05c8d32808300941f0800b008201cc11f895503460142049c72f0ea1023e03883e1001631fc01280b91aee006416d850d02020142042c44f0109022e6c0802b1965021e02a8a2f019e37a2039cc8704523212038c02507c20bb413682eb118e014410582b7216e02f487b87b90d91018628582da804b018c00b802500c201c477185fb1c62095c1b740718b8a0186012801700c6060c75d4025802e018c039801700c60f840058c791da2009400e845303821d943fa87a700e2021c77280611c6206741e182310749018600b806307c2002c63c801d057a01841a78051060a017c11e823b04c209bc132823f03fe082c0b48ee1062204ec3408088810f005c0318ed107c2002c63c8025003a01c419786e31dc101c600b87db00c7018c05c83e10016005c0d9802105460a4a031c017004a060c05c8d7b1fd6018c00c802508960f3c1f08017038200047d587bb0e5213ec1f483f9227a0c1c00180131bce124c68082a1071603d47c6819702fa05cc028402580c6005c05c80251df235ec00c8071214d01de3148077033501c61fc8403080234041438f0880c70f8400580171906) (ReplayFast.packedGroup 6 0x3afc02185ca807720545478041010a01e401d406b947a003c0a78017019600fc06f8ef91bc631fc71d916b01b63bf2029c04b0806026c20f8d00809701c40508ef7009603bc67f404b814a3ae47778053001e320402582a3011a1bec6f2872b1069014e77780a51d7201ac0298e3c8143379424c80a51d7202840078c8102ba12640528eb9139e0ec4154872f0f022034079864109ca3bbc8778f7f0692193c10940a582de3bdc0568c81014a3792038c0171e01014e06f8eef002e3c046f2849b00e2014c7c888e31ded01c66f2814b1dde005c780800f190233fc03880ab004501c624d82a30032438445c90dd0a120cac406807080d7003c640806b1bc9029600b8f0109321c8c01180191305028e37d872b21ba21a4079409b81363c02050c0a11ddd026e2008f088047026c6ba8023014630ac6bb80a51a660a9405485fb02ba3512054c00b02de0102052c0171af6126c69940a3802e35ec24b80a3002e35ec2608cb2814735d4051800b008216f400b8d7b092e149c0748d7c8147028c6c080171af6125c19785271af9028e00b858b1af5026e0648d78812f000401980408123014c816408f802e3bc2046c019017235e2045c0b91aed00d62dc8034810f09d48ad40819f9218bc10d813b157e028a01ac0351192066a023c3cf0102011c1778c4d052237e2023c087079e020417782a901160674023408b85de31741b78c94810f0f3c0408211010e1e2c08e4087802e0bbc1e780811c22071c6544081800242b4020407581720102033c0670192021c72280751c76005c71f8e3d0102142c20f8cd70a0e279c6d7408780ea38ec00b8e3f019238f4040841f04aa335c0d1840311da3862040ce3d1c76390400b91751c7d01d603a8e451c5238ec0408e41019238f40058401002e38fc02d8a9080eb005c71f80c900ea38f2040c0c91c7a0cbc005407580ce162c71d406780ce032471e4067850a0bbc0588017009a38fa01bc017004a3c02018c5491b0100be0588446804f010400b82851da1005609682110ead000606482f5000200540b780271c0e23c404d4027804e16f404d8017199e087c2608dfe804f005c0148e0c802b0004007801502de00c46658dfb092e00bc01340318b8a00dc8ba8030806f17940008017017d00c60008c45011a007421c8e02804f02e469c4015802e00040078ccd1c0a3124203801d02de429c6fe400181920002001c021015d000617a80010b8a005400780870f4200042e28015001e021c2de816f1e2a3cdc68a8c9701723f840638d8f1e72012c018805f0006045479a4015802e00042e28f1f1a3e3d24152800f010e2a7c05c85bd00ea05bc65080c71b3203542578f3300960304250803f01520dbc86e886f004e397415b82f90b49000617a8015073a02e400080298b82026a000c01500521264260803700461714000403780460054014839d0b16030a014c015002e1714250802300520a9405c809106de07042768cd90f4e20ec69340299a1a019c067401585ea1714047849b01020a9401485e5006e00540688023065e007464e401584aa170400a832d146e0abc19f8034806f00dc014c08f0936171400b802902de12bc21680230b7a01d454f80bb193a02e406a8d95018202f4203887e80530204047801702de12bc216802301163d0c0148c9a8117008c152849b0d56347464f80b90b7a01d42038d9701aa030443f4081811e005c04b80810bca170412a808b0149025e2e2816f012d02060b78d0901ae3c640408f1c811f171400b808f016600de2e08255006e09542e0808b81160cb2059c5c5011e02cc0b78f3a811f05bc04740b382de10b468b8f3f080e008c05c85bd00ea1abc64c80b31b22035402f80c106622212001c2a5000501c61a48070814b035c00e8d0908423c6478b82550656142c05240d78046322a052c4ed1e3a1d2405240d18e9243740e0824f06560aec4078070819f008c647407180e2190a063c2a50e96093c250830f1e71031600e824e811b2a7c70040018932023424c868521da1f8400086fb06561ca47b987e51f3e140c07883a508ea13640c0408d8a4e0232043c01d03c6021c0c58ca28187334c68e8581184502fe6668c131992333c00e849722e502f67f08f4081773f8468d40b399323ccc74d8f3b1a2e3cfc00e8407034d02ae02c80aa80cf100c00e87248053142c0334003849e0c140028003003a00043948067093600a2032c003002e113c8569099015601940f440ab835e42b4227819480ef008400e8c38804f017c01380768153017c128866c80ef08f403b8238814b068c74640a3858e0c0409d40978b7a085204ac0c91e290246010819e811f2a7c79e408d8042007461a408b8c5223aa03ac24d044a01d2043c021003a30c2040c01d087101de1268317011101ce00b809680930e740244071864e06f202bc01700ad002e0e8800a80c70744031405d87c20172037c01705e5008e1f08022807f005c01f401f913e007a020c04100de005c6b6406f80e201bc0208d69003e35940648095092e003c03991731ade17141978d7080e3010400f8d6500de032404a800f00e60132037c041003e35946b9806f1ad234c406484991ad6401c3e99171001e30a2037c0411ae634c40648d6b0a16007c0208d6500ce04441c78c288083005c02080c900ad010600f804100e2)) (q (ReplayFast.packedGroup 6 0x40078007006607cc02385fb005d002600280c9001e001c00085fb001a32346f880151c910006002800100120044005800d1d9600cc7988013130e0b947914013801a004400280011d9600cc798800b0012362c010801301923c8a009c50b20223eac25a84351f6d002e00b8011000a00047948ee30192002c7a44009800a1714001800d1e35000e009800d002e001400080b9019202640208003191a00246474013800a000403a8005001a004c00e8009000a084400980c90a5e37c2004c00d00120f8400280330002006424c874900a2001401980610036096c01a401b819a43b47974019802e37e4285815f0655004e0648017000a001c10885c5001a37cc794815f0552034c03e84b1002e3974031806a80231714002400d800a000403a82b9000900260028033008a0ae42c58d12800f0174002c011001a0014003821704da231c00481f1028208da004c00504da44ac003821704a20022008c171000900362de80068013022400380870009001e00f80058192012c0068009000a01440088107000d00460778011001a0324004800500a2012c05c80230a1a42dc16d83d11882027460c4011801201d2002c00900ea017c0028009003600440d1831d003213ec009807f068200aa00cc0c90096003405c8023001e006200dc0c90096003405c8023001e142c00cc2db0d4231f43f98c40801b0024064802500950026004800d002e02e40118019015a320a006c00902de005c064800700a6429c025400983a205bc0064005800a0022009c00502f1004600b801b1dfe3c346f684990192012c01380050592004c014801700223c32014c029006100ae01b83088053025c03b401b8192012c00b8f0d05de322401485fb1c8a006c02640298192012c0b78ec100163bd2013c4c11a0d004e00980271dfd004e6f6800500263d8c01182c919123bd400b8f0d005200e47454029800a3e42013cded002e1f9c78640118e4637b2006c011017201040138253004608fc12a80c90096003c024800d0032428466290ed1a05003660c800d1881009e0208023004e00ac064804b003207043e987bb007600b40d1803d080601b46f690ed00523c4201eccc502d6341a01dc50d040a020c662402d8392012a015c05b07c2003c01d84991881009e002804100aa40b2008c0c9000f012c00b8ef9000e33f40078c7f002214340928e8123660c74015808a8023005c77c805918fd001e002804b002e3be402a82c9001231fc008807500ae3bb2002c005039600fc222802700f611c4003802d0192010c0928fe1007a12f477e4043800e00fc013807b088a026463f801b01920d6477b403d804e01ec222803f1bc600f4003802d1fc20694854403f8086112c01f802700f6114c05c8d368087112c01f803d000e0004013807b0efe14e46ea403f800200f400382bd089600fc021831f0efe00cc22580c91f42009c03d800f193e325c8da8453096a42646174043807a0a841dd8006807f009c03d80070082026484c8c75096a439a01ec02700f611c4016803d0b8a112c04a80b901ae02dc03482da807b11140138471000a072c0214027802e111401e80271de200047634027804e00f60e8804f007e37cc225803d00de0ac4257815f05521314027800701ee039409b8405001e019a01fc117007e00f2027c071009e009e039803f088a009c0324073800e03dc07284451bce0004484404f800a01cc02781cb1bf901ce01f8071888a0b9c7784067991e00fc64c4027809e0004013404f802e00f601e844b1e2d00f60e8801f00ca049c003c0070896019c00080710896001c01e80e100e6013c6f9407380ce0004003803d01c201cc01f8ec680e700fc064803d01c2001c033800f038e323a038c0c900e5019e2258007088a00f40708043007e3be2003c0050396001a02ec00100e9001e003803d0192038403d800100ea00cc06f800f00a2195402e8f150ae202d202ec00100ea003c019807b00ba1a841ac877f003a31140538c9e80bb00cc6fd8c971e720a8418780c4800f111403d803d00ce3adc06f8e81000e001408a8efb005a042c67e805b00ba027c63f80190115019e222803d01c2010c03d80c90132012c02b8c7e807b00f4038844b0192019c01f8e5280cf112c0648079010201cc007801f0a1a31542b88066810300fc038407980e200fc225815501920e7c007801f18aa019c00e8033088e396a038c44b1c8e01ec035403d8002001401e806780ce38e2035c0171c9501962258ef8807b00f400f405b8192012a02cc2db0115015e00583e103a2005c04582db00b60492012c017004a3bc201bc06508e2015c0658037029e3bb4021849703ce01640358cfb0592378463e82a916561d7c3d089cf0126475a035c057006e032c0a78eed00ca0324022804a80cb01ac040806480d7007c032c057006e023a02cc01f00b2015e00080330192015c0198001019216e403285c5001e3f8463d406580ca032c2dc8033000217147f08ed480cb00743d04059806e3ad2021cef100f63bb201bc32f006e053c00b80cb0ae6032400780431df2378c63f82a502ba38ec06f80ab0046006413184b50145010e01b80cb0192003c0a7803f0086016403280088087012c0058029008100ee63f84c1183100de0a78a3d00960cbc005801700d6032c2b98091006e010c01d80668087) (q (ReplayFast.packedGroup 1 0x1c00280331e3a032478a850b01ae08440898dee8003003400b8007000a0004064800f191e08446f991d70ebe02e48708d868003002405c80050192) (ReplayFast.packedGroup 0 0x170002000c002800d1e2d001600680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35028 : (runProg 6 (evenMask 217) (s35028,get4 s35028 0) p35028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h58 h67 h74 h85 h89 h99 h116 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35028 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3829,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z967,Z5632,Z967,Z967⟩,⟨Z1930,Z6646,Z1930,Z1930⟩,⟨Z2778,(R Z7255 u74 74),Z2778,Z2778⟩⟩,⟨⟨Z291,Z4871,Z291,Z291⟩,⟨(R u32 Z1218 32),Z5852,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2119,Z6810,Z2119,Z2119⟩,⟨(R u116 Z3087 116),Z7413,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z521,Z5120,Z521,Z521⟩,⟨(R u96 Z1458 96),Z6120,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2305,Z6964,Z2305,Z2305⟩,⟨Z3327,Z7605,Z3327,Z3327⟩⟩,⟨⟨Z677,Z5266,Z677,Z677⟩,⟨(R u96 Z1645 96),Z6320,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),Z7106,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1024 116),Z5674,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1960,Z6726,Z1960,Z1960⟩,⟨Z2840,Z7300,Z2840,Z2840⟩⟩,⟨⟨Z320,Z4932,Z320,Z320⟩,⟨Z1315,Z5951,Z1315,Z1315⟩,⟨(R u58 Z2156 58),Z6856,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3150,Z7452,Z3150,Z3150⟩⟩,⟨⟨(R Z559 u67 67),Z5147,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1520 32),(R Z6172 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2332,Z7014,Z2332,Z2332⟩,⟨Z3394,(R Z7707 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z739,Z5307,Z739,Z739⟩,⟨(R (R Z1734 u2 2) u33 33),Z6376,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2476 112),Z7153,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3635⟩⟩,⟨⟨⟨Z180,Z4734,Z180,Z180⟩,⟨Z1108,Z5720,Z1108,Z1108⟩,⟨(R u119 (R u99 Z2009 99) 119),(R Z6751 u74 74),(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),Z7327,(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨Z354,Z5027,Z354,Z354⟩,⟨Z1376,Z6010,Z1376,Z1376⟩,⟨(R Z2214 u35 35),Z6900,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R Z3206 u122 122),Z7500,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z591,Z5197,Z591,Z591⟩,⟨(R u96 Z1559 96),(R Z6214 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),(R Z7052 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3443,Z7761,Z3443,Z3443⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5479,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6432,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2555 113),(R Z7189 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4781,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1148,Z5800,Z1148,Z1148⟩,⟨(R u112 Z2061 112),Z6780,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3031,Z7375,Z3031,Z3031⟩⟩,⟨⟨(R u65 Z447 65),Z5068,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1419 32),Z6064,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),(R Z6935 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3264,Z7547,Z3264,Z3264⟩⟩,⟨⟨Z648,Z5244,Z648,Z648⟩,⟨(R u96 Z1603 96),Z6264,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2390 112),Z7077,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3496⟩,⟨⟨Z921,Z5594,Z921,Z921⟩,⟨Z1871,Z6540,Z1871,Z1871⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z7216 u74 74) u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3842,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5636,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1936,Z6684,Z1936,Z1936⟩,⟨(R Z2782 u117 117),(R Z7270 u74 74),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z295,Z4884,Z295,Z295⟩,⟨(R u96 Z1235 96),Z5864,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2130 u97 97),Z6817,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3109,Z7421,Z3109,Z3109⟩⟩,⟨⟨Z531,Z5127,Z531,Z531⟩,⟨Z1478,Z6137,Z1478,Z1478⟩,⟨Z2311,(R Z6982 u89 89),Z2311,Z2311⟩,⟨Z3337,Z7613,Z3337,Z3337⟩⟩,⟨⟨Z694,Z5280,Z694,Z694⟩,⟨(R u96 Z1649 96),Z6330,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),(R Z7123 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3595⟩⟩,⟨⟨⟨Z147,Z3874,Z147,Z147⟩,⟨(R u116 Z1031 116),Z5680,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1971,Z6734,Z1971,Z1971⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7307,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R Z326 u5 5),Z4957,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u58 Z1327 58),(R Z5962 u74 74),(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨(R Z2183 u122 122),Z6868,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3156 u117 117),Z7469,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z564 u67 67),Z5160,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1530 32),(R Z6180 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2338,Z7021,Z2338,Z2338⟩,⟨Z3412,(R Z7716 u89 89),Z3412,Z3412⟩⟩,⟨⟨Z746,Z5345,Z746,Z746⟩,⟨Z1749,Z6396,Z1749,Z1749⟩,⟨(R u112 Z2480 112),Z7172,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3654⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4751,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1119 u21 21),Z5732,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u119 Z2019 119),(R Z6757 u74 74),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3005,(R Z7345 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z375,Z5054,Z375,Z375⟩,⟨Z1394,Z6030,Z1394,Z1394⟩,⟨(R u99 Z2226 99),(R Z6907 u74 74),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3211,(R Z7517 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R Z617 u74 74),Z5217,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1573 32),(R Z6232 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z7058,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3451,Z7801,Z3451,Z3451⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5505,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1844 u52 52),(R Z6494 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2666 116),(R Z7195 u74 74),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3697⟩⟩,⟨⟨⟨Z262,Z4821,Z262,Z262⟩,⟨(R u85 Z1185 85),Z5811,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2071 112),Z6786,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3038,Z7390,Z3038,Z3038⟩⟩,⟨⟨Z472,Z5072,Z472,Z472⟩,⟨(R u32 Z1430 32),Z6076,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),Z6944,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7560,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z654,Z5253,Z654,Z654⟩,⟨(R u96 Z1607 96),Z6276,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),Z7085,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3512⟩,⟨⟨(R Z930 u81 81),Z5601,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6552,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2749,(R Z7222 u74 74),Z2749,Z2749⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z5650,Z992,Z992⟩,⟨Z1950,Z6713,Z1950,Z1950⟩,⟨(R u119 Z2821 119),(R Z7277 u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z299,Z4910,Z299,Z299⟩,⟨(R u96 Z1245 96),Z5872,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2135 u97 97),(R Z6834 u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7437 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z536 u9 9),Z5139,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1490 u21 21),Z6142,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2315,(R Z6990 u89 89),Z2315,Z2315⟩,⟨Z3372,Z7626,Z3372,Z3372⟩⟩,⟨⟨(R Z718 u74 74),Z5290,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1653 96),Z6344,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),Z7130,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3615⟩⟩,⟨⟨⟨Z151,Z3878,Z151,Z151⟩,⟨(R u85 Z1071 85),Z5695,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1975,Z6740,Z1975,Z1975⟩,⟨(R u113 Z2933 113),Z7313,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z336,Z4986,Z336,Z336⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5974,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6887,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u58 Z3164 58),Z7482,(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩,⟨⟨Z569,Z5173,Z569,Z569⟩,⟨(R u32 Z1534 32),(R Z6193 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2342,(R Z7039 u74 74),Z2342,Z2342⟩,⟨Z3424,(R Z7732 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z765,Z5388,Z765,Z765⟩,⟨(R Z1760 u97 97),(R Z6408 u89 89),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2485 112),(R (R Z7177 u74 74) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u85 Z1126 85),Z5744,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2038 48),Z6766,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3009,(R Z7352 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z380,Z5059,Z380,Z380⟩,⟨Z1406,Z6040,Z1406,Z1406⟩,⟨(R u99 Z2232 99),(R Z6915 u74 74),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3233 u55 55),Z7524,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z628,Z5232,Z628,Z628⟩,⟨(R u32 Z1578 32),Z6242,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z7066,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3456,Z7817,Z3456,Z3456⟩⟩,⟨⟨Z883,Z5540,Z883,Z883⟩,⟨(R u99 Z1848 99),(R Z6506 u89 89),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u116 Z2670 116),(R Z7202 u74 74),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3704⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4832,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5816,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z2083,Z6793,Z2083,Z2083⟩,⟨(R Z3047 u115 115),(R Z7400 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5091,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z6098,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),Z6949,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7581 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z665,Z5258,Z665,Z665⟩,⟨(R u32 Z1629 32),Z6294,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),Z7093,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3531⟩,⟨⟨(R Z934 u81 81),Z5618,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6602,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7240 u74 74) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3862,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z5658,Z1018,Z1018⟩,⟨Z1956,Z6718,Z1956,Z1956⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7294,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z308,Z4924,Z308,Z308⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5895,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2145,Z6841,Z2145,Z2145⟩,⟨Z3138,Z7445,Z3138,Z3138⟩⟩,⟨⟨Z548,Z5143,Z548,Z548⟩,⟨(R u85 Z1507 85),Z6164,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2328,Z6996,Z2328,Z2328⟩,⟨Z3380,(R Z7692 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z735,Z5303,Z735,Z735⟩,⟨(R u96 Z1657 96),Z6362,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z7145,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3619⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5706,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R Z1999 u35 35),Z6747,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u58 Z2962 58),(R Z7321 u89 89),(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨(R Z349 u67 67),Z5003,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1362,Z5992,Z1362,Z1362⟩,⟨Z2199,Z6893,Z2199,Z2199⟩,⟨Z3182,Z7493,Z3182,Z3182⟩⟩,⟨⟨Z580,Z5185,Z580,Z580⟩,⟨(R u96 Z1548 96),(R Z6201 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2346,(R Z7045 u74 74),Z2346,Z2346⟩,⟨Z3434,Z7747,Z3434,Z3434⟩⟩,⟨⟨Z773,Z5439,Z773,Z773⟩,⟨(R u99 Z1796 99),Z6420,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7183 u74 74),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4771,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u85 Z1130 85),Z5788,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2047 48),Z6772,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u51 Z3019 51),Z7360,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z403,Z5064,Z403,Z403⟩,⟨(R Z1410 u89 89),Z6048,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2247 48),Z6925,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u119 Z3248 119),Z7539,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5239,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),(R Z6252 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),(R Z7071 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3488,Z7848,Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5589,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1853 99),(R Z6528 u89 89),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u116 Z2674 116),(R Z7208 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3716⟩⟩,⟨⟨⟨Z285,Z4844,Z285,Z285⟩,⟨(R u32 Z1209 32),Z5843,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6799,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3052,Z7406,Z3052,Z3052⟩⟩,⟨⟨Z517,Z5104,Z517,Z517⟩,⟨(R u96 Z1451 96),Z6106,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),Z6958,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3321,Z7590,Z3321,Z3321⟩⟩,⟨⟨Z669,Z5262,Z669,Z669⟩,⟨(R u32 Z1640 32),(R Z6306 u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),Z7099,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3555⟩,⟨⟨(R u51 Z946 51),Z5623,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1924,Z6626,Z1924,Z1924⟩,⟨Z2774,(R (R Z7247 u74 74) u89 89),Z2774,Z2774⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5633,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1931,Z6648,Z1931,Z1931⟩,⟨Z2779,(R Z7256 u74 74),Z2779,Z2779⟩⟩,⟨⟨Z292,Z4873,Z292,Z292⟩,⟨(R u32 Z1221 32),Z5857,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2121,Z6811,Z2121,Z2121⟩,⟨(R Z3101 u122 122),Z7415,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z522,Z5122,Z522,Z522⟩,⟨Z1463,(R Z6126 u89 89),Z1463,Z1463⟩,⟨Z2306,Z6966,Z2306,Z2306⟩,⟨Z3328,Z7607,Z3328,Z3328⟩⟩,⟨⟨Z678,Z5267,Z678,Z678⟩,⟨(R u96 Z1646 96),Z6322,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),(R Z7118 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3869,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u116 Z1025 116),Z5675,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1963,Z6730,Z1963,Z1963⟩,⟨(R Z2864 u55 55),Z7302,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z321 u5 5),Z4934,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u58 Z1316 58),Z5954,(R u58 Z1316 58),(R u58 Z1316 58)⟩,⟨Z2158,Z6861,Z2158,Z2158⟩,⟨(R Z3152 u117 117),Z7461,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z560 u67 67),Z5152,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1521 32),(R Z6174 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2333,Z7015,Z2333,Z2333⟩,⟨Z3395,(R Z7710 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z740,Z5308,Z740,Z740⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6382,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z7156,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3637⟩⟩,⟨⟨⟨Z185,Z4738,Z185,Z185⟩,⟨Z1113,Z5722,Z1113,Z1113⟩,⟨(R u99 Z2014 99),(R (R Z6753 u74 74) u89 89),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),Z7330,(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨Z357,Z5036,Z357,Z357⟩,⟨Z1380,Z6024,Z1380,Z1380⟩,⟨(R u99 Z2217 99),(R Z6903 u74 74),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3207 u122 122),(R Z7512 u89 89),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z613 u74 74),Z5203,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1560 96),(R Z6216 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z7054,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3445,Z7762,Z3445,Z3445⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5489,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6444,Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R (R Z7191 u74 74) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z4782,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1175 85),Z5805,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2065 112),(R Z6782 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,Z7376,Z3032,Z3032⟩⟩,⟨⟨(R u65 Z450 65),Z5069,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1420 32),Z6070,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2260 48),Z6936,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7550,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z650,Z5245,Z650,Z650⟩,⟨(R u96 Z1604 96),Z6266,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),Z7081,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3500⟩,⟨⟨Z922,Z5596,Z922,Z922⟩,⟨Z1873,Z6542,Z1873,Z1873⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7217 u74 74),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z5644,Z989,Z989⟩,⟨Z1941,Z6686,Z1941,Z1941⟩,⟨(R Z2783 u117 117),(R Z7271 u74 74),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z296,Z4903,Z296,Z296⟩,⟨(R u96 Z1238 96),Z5866,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2131 u97 97),(R Z6829 u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3115,Z7422,Z3115,Z3115⟩⟩,⟨⟨(R Z533 u9 9),Z5132,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1479,Z6138,Z1479,Z1479⟩,⟨Z2312,(R Z6984 u89 89),Z2312,Z2312⟩,⟨Z3339,Z7616,Z3339,Z3339⟩⟩,⟨⟨Z695,Z5283,Z695,Z695⟩,⟨(R u96 Z1650 96),Z6332,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R Z7126 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3596⟩⟩,⟨⟨⟨Z148,Z3875,Z148,Z148⟩,⟨(R u116 Z1035 116),Z5682,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1972,Z6735,Z1972,Z1972⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7309 u89 89),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z329,Z4970,Z329,Z329⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z5964 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2184 u74 74),Z6876,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3157 u117 117),Z7472,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z565,Z5163,Z565,Z565⟩,⟨(R u32 Z1531 32),(R Z6184 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2339,Z7029,Z2339,Z2339⟩,⟨Z3417,(R Z7717 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z748,Z5349,Z748,Z748⟩,⟨Z1751,Z6398,Z1751,Z1751⟩,⟨(R u112 Z2482 112),(R Z7173 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3656⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4755,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1121,Z5733,Z1121,Z1121⟩,⟨(R u119 (R u99 Z2020 99) 119),(R Z6762 u74 74),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨Z3006,(R Z7346 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z377,Z5056,Z377,Z377⟩,⟨Z1395,(R Z6034 u74 74),Z1395,Z1395⟩,⟨(R u99 Z2229 99),(R Z6909 u74 74),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3223,(R Z7520 u89 89),Z3223,Z3223⟩⟩,⟨⟨Z618,Z5222,Z618,Z618⟩,⟨(R u32 Z1574 32),Z6234,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),Z7060,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,Z7802,Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5508,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 Z1845 99),(R Z6496 u89 89),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u116 Z2667 116),(R Z7197 u74 74),(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3699⟩⟩,⟨⟨⟨Z263,Z4828,Z263,Z263⟩,⟨(R u85 Z1186 85),Z5812,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2073 112),Z6788,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3041,Z7391,Z3041,Z3041⟩⟩,⟨⟨Z475,Z5075,Z475,Z475⟩,⟨(R u32 Z1431 32),Z6082,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),Z6945,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7566,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z656,Z5254,Z656,Z656⟩,⟨(R u96 Z1608 96),Z6288,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),Z7087,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3514⟩,⟨⟨(R Z931 u81 81),Z5603,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6564,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2750,(R Z7225 u74 74),Z2750,Z2750⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1014 u52 52),Z5651,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1951,(R Z6714 u74 74),Z1951,Z1951⟩,⟨(R u119 Z2822 119),(R Z7285 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z300,Z4912,Z300,Z300⟩,⟨(R u96 Z1247 96),Z5875,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z6837 u89 89),Z2136,Z2136⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7439 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z538 u9 9),Z5140,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u85 Z1500 85),Z6150,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2319,(R Z6991 u89 89),Z2319,Z2319⟩,⟨Z3375,Z7632,Z3375,Z3375⟩⟩,⟨⟨(R Z720 u74 74),Z5292,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1654 96),Z6346,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2466 48),Z7132,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3616⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,⟨(R u85 Z1076 85),Z5698,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1976,Z6741,Z1976,Z1976⟩,⟨(R u113 Z2936 113),Z7315,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z346,Z4989,Z346,Z346⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5978,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6888,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3167,Z7488,Z3167,Z3167⟩⟩,⟨⟨Z573,Z5178,Z573,Z573⟩,⟨(R u32 Z1535 32),(R Z6194 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2343,(R Z7040 u74 74),Z2343,Z2343⟩,⟨Z3427,Z7741,Z3427,Z3427⟩⟩,⟨⟨Z767,Z5417,Z767,Z767⟩,⟨(R Z1761 u97 97),Z6410,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2487 112),(R Z7178 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4761,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u85 Z1127 85),Z5745,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2039 48),(R Z6768 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u51 Z3016 51),Z7354,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z382,Z5060,Z382,Z382⟩,⟨(R Z1407 u89 89),Z6042,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u99 Z2233 99),(R Z6916 u74 74),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3234,Z7526,Z3234,Z3234⟩⟩,⟨⟨Z634,Z5233,Z634,Z634⟩,⟨(R u32 Z1579 32),Z6243,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),Z7067,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3460,Z7825,Z3460,Z3460⟩⟩,⟨⟨Z894,Z5541,Z894,Z894⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z6508 u89 89),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u116 Z2671 116),(R (R Z7204 u74 74) u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4833,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1191,Z5838,Z1191,Z1191⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6795 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3049 u115 115),Z7401,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5097,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z6100,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),Z6951,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3317,(R Z7583 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z666,Z5259,Z666,Z666⟩,⟨(R u32 Z1632 32),Z6296,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),Z7094,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3533⟩,⟨⟨Z936,Z5619,Z936,Z936⟩,⟨(R (R Z1920 u97 97) u117 117),Z6604,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7241 u74 74) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3863,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1019 116),Z5661,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1957,(R Z6720 u89 89),Z1957,Z1957⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7296 u89 89),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z309,Z4926,Z309,Z309⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5926,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u58 Z2146 58),Z6843,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3141,Z7446,Z3141,Z3141⟩⟩,⟨⟨Z551,Z5144,Z551,Z551⟩,⟨Z1508,Z6166,Z1508,Z1508⟩,⟨Z2329,Z6999,Z2329,Z2329⟩,⟨Z3384,(R Z7695 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z736,Z5304,Z736,Z736⟩,⟨(R u96 Z1658 96),Z6364,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),Z7147,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3620⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3885,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5707,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R (R Z2002 u35 35) u55 55),(R Z6748 u74 74),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u58 Z2965 58),Z7322,(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨(R Z351 u67 67),Z5007,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1371,Z5998,Z1371,Z1371⟩,⟨Z2202,Z6894,Z2202,Z2202⟩,⟨Z3192,Z7494,Z3192,Z3192⟩⟩,⟨⟨Z586,Z5186,Z586,Z586⟩,⟨(R u96 Z1549 96),(R Z6202 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2347,(R Z7046 u74 74),Z2347,Z2347⟩,⟨Z3436,Z7749,Z3436,Z3436⟩⟩,⟨⟨Z774,Z5459,Z774,Z774⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6422,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7186 u74 74),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4773,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1131 85),Z5796,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2048 48),Z6774,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3026,Z7361,Z3026,Z3026⟩⟩,⟨⟨Z404,Z5065,Z404,Z404⟩,⟨Z1411,Z6050,Z1411,Z1411⟩,⟨(R u48 Z2248 48),Z6927,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u119 Z3251 119),Z7541,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5240,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z6254,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),Z7072,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3491⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5591,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z6530 u89 89),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7210 u74 74),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3719⟩⟩,⟨⟨⟨Z288,Z4850,Z288,Z288⟩,⟨(R u32 Z1212 32),Z5844,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,Z6804,Z2110,Z2110⟩,⟨(R u58 Z3055 58),Z7409,(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨Z518,Z5110,Z518,Z518⟩,⟨(R u96 Z1452 96),Z6110,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,(R Z6960 u89 89),Z2295,Z2295⟩,⟨Z3323,Z7592,Z3323,Z3323⟩⟩,⟨⟨Z670,Z5263,Z670,Z670⟩,⟨(R u32 Z1642 32),(R Z6308 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),Z7100,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3557⟩,⟨⟨(R u51 Z954 51),Z5624,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1925,Z6628,Z1925,Z1925⟩,⟨Z2775,(R Z7249 u74 74),Z2775,Z2775⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5634,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1932,Z6650,Z1932,Z1932⟩,⟨Z2780,(R Z7265 u74 74),Z2780,Z2780⟩⟩,⟨⟨Z293,Z4874,Z293,Z293⟩,⟨(R u96 Z1229 96),Z5860,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2122,Z6813,Z2122,Z2122⟩,⟨Z3105,Z7416,Z3105,Z3105⟩⟩,⟨⟨Z529,Z5123,Z529,Z529⟩,⟨Z1466,Z6130,Z1466,Z1466⟩,⟨Z2308,Z6969,Z2308,Z2308⟩,⟨Z3333,Z7610,Z3333,Z3333⟩⟩,⟨⟨Z679,Z5272,Z679,Z679⟩,⟨(R u96 Z1647 96),Z6324,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),(R Z7120 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3579⟩⟩,⟨⟨⟨Z141,Z3870,Z141,Z141⟩,⟨(R u116 Z1028 116),Z5677,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1969,(R Z6731 u74 74),Z1969,Z1969⟩,⟨(R (R Z2865 u52 52) u55 55),Z7305,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R Z322 u5 5),Z4935,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u58 Z1317 58),Z5956,(R u58 Z1317 58),(R u58 Z1317 58)⟩,⟨Z2164,Z6862,Z2164,Z2164⟩,⟨(R Z3153 u117 117),Z7463,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z562 u67 67),Z5157,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1522 32),(R Z6176 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2334,Z7017,Z2334,Z2334⟩,⟨Z3397,(R Z7711 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z741,Z5310,Z741,Z741⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6384,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z7157,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3639⟩⟩,⟨⟨⟨Z187,Z4742,Z187,Z187⟩,⟨Z1114,Z5723,Z1114,Z1114⟩,⟨(R u119 (R u99 Z2015 99) 119),(R Z6754 u74 74),(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨Z2999,Z7331,Z2999,Z2999⟩⟩,⟨⟨Z372,Z5037,Z372,Z372⟩,⟨Z1383,Z6026,Z1383,Z1383⟩,⟨(R u99 Z2223 99),(R Z6904 u74 74),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3208,(R Z7514 u89 89),Z3208,Z3208⟩⟩,⟨⟨(R Z614 u74 74),Z5211,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1561 96),(R Z6226 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),Z7055,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3446,Z7768,Z3446,Z3446⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5499,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1842 u35 35) u52 52),Z6446,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7192 u74 74),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3684⟩⟩,⟨⟨⟨Z247,Z4786,Z247,Z247⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5807,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u112 Z2067 112),Z6783,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,Z7378,Z3035,Z3035⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5070,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1425 32),Z6072,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z6939,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7551,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z651,Z5247,Z651,Z651⟩,⟨(R u96 Z1605 96),Z6268,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2403 48),Z7082,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3505⟩,⟨⟨Z923,Z5597,Z923,Z923⟩,⟨(R (R Z1892 u33 33) u53 53),Z6544,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2734,(R Z7219 u74 74),Z2734,Z2734⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,Z5645,Z990,Z990⟩,⟨Z1943,Z6688,Z1943,Z1943⟩,⟨(R Z2784 u117 117),(R Z7273 u74 74),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z297,Z4904,Z297,Z297⟩,⟨(R u96 Z1241 96),Z5870,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2133 u97 97),(R Z6831 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3121,(R Z7434 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R Z534 u9 9),Z5133,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1482,Z6139,Z1482,Z1482⟩,⟨Z2313,(R Z6985 u89 89),Z2313,Z2313⟩,⟨Z3351,Z7617,Z3351,Z3351⟩⟩,⟨⟨Z697,Z5287,Z697,Z697⟩,⟨(R u96 Z1651 96),Z6342,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R Z7127 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3613⟩⟩,⟨⟨⟨Z149,Z3876,Z149,Z149⟩,⟨Z1036,Z5688,Z1036,Z1036⟩,⟨Z1973,(R Z6737 u89 89),Z1973,Z1973⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7310,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z330,Z4979,Z330,Z330⟩,⟨(R (R Z1355 u89 89) u122 122),Z5966,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6883,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3158,Z7473,Z3158,Z3158⟩⟩,⟨⟨Z567,Z5167,Z567,Z567⟩,⟨(R u32 Z1532 32),(R (R Z6190 u74 74) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2340,(R Z7037 u74 74),Z2340,Z2340⟩,⟨Z3418,(R Z7725 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z749,Z5350,Z749,Z749⟩,⟨Z1753,Z6400,Z1753,Z1753⟩,⟨(R u112 Z2483 112),(R Z7174 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3658⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4757,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 Z1122 85),Z5738,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u99 Z2021 99),(R Z6763 u74 74),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u51 Z3007 51),(R Z7348 u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z378,Z5057,Z378,Z378⟩,⟨Z1403,(R Z6036 u74 74),Z1403,Z1403⟩,⟨(R u99 Z2230 99),(R Z6910 u74 74),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3224,(R Z7521 u89 89),Z3224,Z3224⟩⟩,⟨⟨Z621,Z5224,Z621,Z621⟩,⟨(R u32 Z1575 32),Z6238,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),Z7061,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3454,Z7810,Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5516,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 Z1846 99),(R Z6502 u89 89),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u116 Z2668 116),(R Z7200 u74 74),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3701⟩⟩,⟨⟨⟨Z267,Z4829,Z267,Z267⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5814,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u112 Z2074 112),Z6791,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,Z7397,Z3044,Z3044⟩⟩,⟨⟨Z478,Z5077,Z478,Z478⟩,⟨(R u32 Z1432 32),Z6084,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),Z6946,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7578 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z657,Z5255,Z657,Z657⟩,⟨(R u32 Z1627 32),Z6290,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2407 48),Z7088,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3515⟩,⟨⟨(R Z932 u81 81),Z5610,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6566,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2754,(R Z7226 u74 74),Z2754,Z2754⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1015 u52 52),Z5652,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1954,Z6715,Z1954,Z1954⟩,⟨(R u119 Z2823 119),(R Z7286 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z305,Z4916,Z305,Z305⟩,⟨(R (R Z1275 u9 9) u17 17),Z5879,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u58 Z2142 58),(R Z6838 u89 89),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3132,(R Z7442 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z541,Z5141,Z541,Z541⟩,⟨(R u85 Z1501 85),Z6152,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2326,Z6993,Z2326,Z2326⟩,⟨Z3376,(R Z7689 u89 89),Z3376,Z3376⟩⟩,⟨⟨(R Z723 u74 74),Z5293,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1655 96),Z6350,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2468 48),Z7135,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3617⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨(R u85 Z1082 85),Z5700,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1977,Z6743,Z1977,Z1977⟩,⟨(R u58 Z2958 58),Z7318,(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨(R Z347 u67 67),Z4993,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z5986 u89 89),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2189,(R Z6890 u89 89),Z2189,Z2189⟩,⟨(R u58 Z3175 58),(R Z7490 u89 89),(R u58 Z3175 58),(R u58 Z3175 58)⟩⟩,⟨⟨Z574,Z5183,Z574,Z574⟩,⟨(R u96 Z1546 96),(R Z6195 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2344,(R (R Z7042 u74 74) u89 89),Z2344,Z2344⟩,⟨Z3432,Z7743,Z3432,Z3432⟩⟩,⟨⟨Z771,Z5434,Z771,Z771⟩,⟨(R Z1762 u97 97),Z6412,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2508 113),(R Z7180 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4763,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1128 85),Z5746,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u48 Z2041 48),Z6769,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u51 Z3017 51),Z7355,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z400,Z5062,Z400,Z400⟩,⟨(R Z1408 u89 89),Z6044,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u99 Z2235 99),Z6918,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3235 u55 55),Z7529,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5236,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z6244,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),Z7068,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3463,Z7826,Z3463,Z3463⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5561,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u99 Z1851 99),(R Z6514 u89 89),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u116 Z2672 116),(R Z7205 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3708⟩⟩,⟨⟨⟨Z276,Z4836,Z276,Z276⟩,⟨(R u119 Z1192 119),Z5840,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6796,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3050 u115 115),Z7403,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5100,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),(R Z6102 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),Z6952,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3318,(R Z7587 u89 89),Z3318,Z3318⟩⟩,⟨⟨Z667,Z5260,Z667,Z667⟩,⟨(R u32 Z1633 32),Z6298,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),(R Z7096 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3534⟩,⟨⟨Z944,Z5621,Z944,Z944⟩,⟨(R (R Z1922 u97 97) u117 117),Z6612,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2771,(R (R Z7243 u74 74) u89 89),Z2771,Z2771⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1022 116),Z5666,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1958,Z6721,Z1958,Z1958⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7297,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z310,Z4928,Z310,Z310⟩,⟨Z1307,Z5946,Z1307,Z1307⟩,⟨(R u58 Z2152 58),Z6846,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨Z3143,Z7448,Z3143,Z3143⟩⟩,⟨⟨Z554,Z5145,Z554,Z554⟩,⟨(R u85 Z1512 85),Z6168,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2330,Z7000,Z2330,Z2330⟩,⟨Z3385,(R Z7696 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z737,Z5305,Z737,Z737⟩,⟨Z1712,Z6370,Z1712,Z1712⟩,⟨(R u112 Z2474 112),Z7150,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3632⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3886,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5712,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨(R u99 Z2004 99),(R Z6749 u74 74),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),Z7324,(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨(R Z352 u67 67),Z5022,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1374,Z6002,Z1374,Z1374⟩,⟨Z2205,Z6896,Z2205,Z2205⟩,⟨Z3193,Z7496,Z3193,Z3193⟩⟩,⟨⟨Z588,Z5190,Z588,Z588⟩,⟨(R u96 Z1556 96),(R Z6206 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),(R Z7048 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3437,Z7752,Z3437,Z3437⟩⟩,⟨⟨Z775,Z5476,Z775,Z775⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6424,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7187 u74 74),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4775,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,Z5797,Z1140,Z1140⟩,⟨(R u48 Z2050 48),Z6778,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3028,Z7370,Z3028,Z3028⟩⟩,⟨⟨Z405,Z5066,Z405,Z405⟩,⟨(R Z1412 u89 89),(R Z6058 u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2249 48),Z6932,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u119 Z3252 119),Z7544,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z645,Z5242,Z645,Z645⟩,⟨(R u96 Z1600 96),Z6256,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),Z7074,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3493⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5592,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1856 116),(R Z6532 u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7213 u74 74),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3724⟩⟩,⟨⟨⟨Z289,Z4854,Z289,Z289⟩,⟨(R u32 Z1215 32),Z5845,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2113,(R Z6807 u89 89),Z2113,Z2113⟩,⟨(R u58 Z3056 58),Z7410,(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨Z519,Z5116,Z519,Z519⟩,⟨(R u96 Z1456 96),Z6114,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2300,Z6961,Z2300,Z2300⟩,⟨Z3325,Z7595,Z3325,Z3325⟩⟩,⟨⟨Z671,Z5264,Z671,Z671⟩,⟨(R u96 Z1643 96),Z6310,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z7102,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3559⟩,⟨⟨(R u51 Z956 51),Z5625,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1927,Z6634,Z1927,Z1927⟩,⟨Z2776,(R Z7250 u74 74),Z2776,Z2776⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5635,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1934,Z6652,Z1934,Z1934⟩,⟨(R Z2781 u117 117),(R Z7267 u74 74),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z294,Z4878,Z294,Z294⟩,⟨(R u96 Z1232 96),Z5862,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2125,Z6816,Z2125,Z2125⟩,⟨Z3108,Z7418,Z3108,Z3108⟩⟩,⟨⟨Z530,Z5125,Z530,Z530⟩,⟨Z1476,Z6132,Z1476,Z1476⟩,⟨Z2310,Z6970,Z2310,Z2310⟩,⟨Z3335,Z7611,Z3335,Z3335⟩⟩,⟨⟨Z692,Z5278,Z692,Z692⟩,⟨(R u96 Z1648 96),Z6329,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R Z7121 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3589⟩⟩,⟨⟨⟨Z146,Z3873,Z146,Z146⟩,⟨(R u116 Z1030 116),Z5678,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1970,Z6732,Z1970,Z1970⟩,⟨(R Z2866 u52 52),Z7306,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z323 u5 5),Z4939,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1324,Z5958,Z1324,Z1324⟩,⟨Z2167,Z6864,Z2167,Z2167⟩,⟨(R Z3155 u117 117),Z7466,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z563 u67 67),Z5158,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1523 32),(R Z6178 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2335,Z7020,Z2335,Z2335⟩,⟨Z3399,(R Z7713 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z745,Z5312,Z745,Z745⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6393,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z7165,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3641⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4744,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1115,Z5727,Z1115,Z1115⟩,⟨(R u99 Z2016 99),(R Z6756 u74 74),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u51 Z3004 51),(R Z7343 u89 89),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z374,Z5051,Z374,Z374⟩,⟨Z1385,Z6028,Z1385,Z1385⟩,⟨(R u99 Z2224 99),(R (R Z6906 u74 74) u89 89),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z3210 u122 122),(R Z7515 u89 89),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z616,Z5213,Z616,Z616⟩,⟨Z1572,(R Z6230 u74 74),Z1572,Z1572⟩,⟨(R u48 Z2361 48),(R Z7057 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3447,Z7798,Z3447,Z3447⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5501,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6448,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u116 Z2665 116),(R Z7194 u74 74),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3688⟩⟩,⟨⟨⟨Z261,Z4804,Z261,Z261⟩,⟨(R u119 Z1181 119),Z5809,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2070 112),Z6785,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3037,Z7382,Z3037,Z3037⟩⟩,⟨⟨Z471,Z5071,Z471,Z471⟩,⟨(R u32 Z1426 32),Z6074,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),Z6941,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7559,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z652,Z5249,Z652,Z652⟩,⟨(R u96 Z1606 96),Z6274,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),(R Z7084 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3510⟩,⟨⟨Z926,Z5599,Z926,Z926⟩,⟨(R (R Z1893 u5 5) u33 33),Z6550,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2748,(R Z7220 u74 74),Z2748,Z2748⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,Z5649,Z991,Z991⟩,⟨Z1948,Z6712,Z1948,Z1948⟩,⟨(R Z2785 u117 117),(R Z7276 u74 74),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z298,Z4905,Z298,Z298⟩,⟨(R u96 Z1244 96),Z5871,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2134 u97 97),(R Z6832 u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7436 u89 89),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z535 u9 9),Z5138,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1485,Z6140,Z1485,Z1485⟩,⟨Z2314,(R Z6987 u89 89),Z2314,Z2314⟩,⟨Z3352,Z7625,Z3352,Z3352⟩⟩,⟨⟨Z706,Z5289,Z706,Z706⟩,⟨(R u96 Z1652 96),Z6343,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z7129,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3614⟩⟩,⟨⟨⟨Z150,Z3877,Z150,Z150⟩,⟨(R u85 Z1070 85),Z5693,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1974,Z6738,Z1974,Z1974⟩,⟨(R u113 Z2930 113),Z7312,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z335,Z4984,Z335,Z335⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5970,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6884 u74 74),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u58 Z3163 58),Z7481,(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩,⟨⟨Z568,Z5172,Z568,Z568⟩,⟨(R u32 Z1533 32),(R (R Z6192 u74 74) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2341,(R Z7038 u74 74),Z2341,Z2341⟩,⟨Z3420,(R Z7726 u89 89),Z3420,Z3420⟩⟩,⟨⟨Z761,Z5368,Z761,Z761⟩,⟨(R Z1759 u97 97),(R Z6406 u89 89),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2484 112),(R Z7175 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3660⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4759,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u85 Z1124 85),Z5743,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u119 (R u99 Z2022 99) 119),Z6764,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨(R u51 Z3008 51),(R Z7351 u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z379,Z5058,Z379,Z379⟩,⟨Z1404,Z6038,Z1404,Z1404⟩,⟨Z2231,(R Z6912 u74 74),Z2231,Z2231⟩,⟨(R Z3232 u55 55),Z7523,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z622,Z5230,Z622,Z622⟩,⟨(R u32 Z1576 32),Z6241,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),Z7063,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3455,Z7811,Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5537,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z6504 u89 89),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 Z2669 116),(R Z7201 u74 74),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4831,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5815,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2076 112),Z6792,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3046 u115 115),Z7398,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5083,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z6094,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),(R Z6948 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7580 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z663,Z5256,Z663,Z663⟩,⟨(R u32 Z1628 32),Z6292,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),Z7090,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3528⟩,⟨⟨(R Z933 u81 81),Z5612,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1899,Z6568,Z1899,Z1899⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7238 u74 74) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3861,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1016,Z5657,Z1016,Z1016⟩,⟨Z1955,Z6717,Z1955,Z1955⟩,⟨(R u119 Z2833 119),Z7293,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z307,Z4919,Z307,Z307⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5883,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u58 Z2144 58),Z6840,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z3137,(R Z7443 u89 89),Z3137,Z3137⟩⟩,⟨⟨Z542,Z5142,Z542,Z542⟩,⟨(R u85 Z1506 85),Z6162,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2327,Z6994,Z2327,Z2327⟩,⟨Z3378,(R Z7690 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z724,Z5298,Z724,Z724⟩,⟨(R u96 Z1656 96),(R Z6358 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z7136,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3618⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5705,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1992,Z6746,Z1992,Z1992⟩,⟨(R u58 Z2959 58),Z7319,(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨(R Z348 u67 67),Z4996,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1360,Z5990,Z1360,Z1360⟩,⟨Z2193,Z6891,Z2193,Z2193⟩,⟨(R u58 Z3176 58),Z7491,(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨Z579,Z5184,Z579,Z579⟩,⟨(R u96 Z1547 96),(R Z6196 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2345,(R Z7043 u74 74),Z2345,Z2345⟩,⟨Z3433,Z7746,Z3433,Z3433⟩⟩,⟨⟨Z772,Z5436,Z772,Z772⟩,⟨(R Z1763 u97 97),Z6418,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z7181 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u85 Z1129 85),Z5750,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2045 48),Z6771,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,Z7357,Z3018,Z3018⟩⟩,⟨⟨Z401,Z5063,Z401,Z401⟩,⟨(R Z1409 u89 89),Z6046,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2238,Z6919,Z2238,Z2238⟩,⟨(R Z3236 u55 55),Z7530,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5238,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),(R Z6250 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),Z7069,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,Z7832,Z3465,Z3465⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5588,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u116 (R u99 Z1852 99) 116),(R Z6516 u89 89),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u116 Z2673 116),(R Z7207 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3712⟩⟩,⟨⟨⟨Z277,Z4843,Z277,Z277⟩,⟨(R u119 Z1193 119),Z5841,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6798,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3051 u115 115),Z7404,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z512,Z5103,Z512,Z512⟩,⟨(R u96 Z1450 96),(R Z6104 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),Z6954,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3319,Z7589,Z3319,Z3319⟩⟩,⟨⟨Z668,Z5261,Z668,Z668⟩,⟨(R u32 Z1636 32),Z6300,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z7097,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3553⟩,⟨⟨(R u51 Z945 51),Z5622,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6624,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2773,(R (R Z7246 u74 74) u89 89),Z2773,Z2773⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1023,Z5673,Z1023,Z1023⟩,⟨Z1959,Z6724,Z1959,Z1959⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7299,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z318,Z4930,Z318,Z318⟩,⟨(R u58 Z1311 58),Z5950,(R u58 Z1311 58),(R u58 Z1311 58)⟩,⟨(R u58 Z2153 58),Z6847,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z3144,Z7451,Z3144,Z3144⟩⟩,⟨⟨Z557,Z5146,Z557,Z557⟩,⟨(R Z1515 u89 89),(R Z6170 u74 74),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2331,Z7009,Z2331,Z2331⟩,⟨Z3392,(R Z7705 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z738,Z5306,Z738,Z738⟩,⟨(R (R Z1733 u33 33) u50 50),Z6374,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z7151,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3633⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4733,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1095,Z5718,Z1095,Z1095⟩,⟨(R u119 Z2006 119),(R Z6750 u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),Z7325,(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨Z353,Z5024,Z353,Z353⟩,⟨Z1375,Z6004,Z1375,Z1375⟩,⟨Z2212,Z6899,Z2212,Z2212⟩,⟨(R Z3205 u122 122),Z7499,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z590,Z5192,Z590,Z590⟩,⟨(R u96 Z1558 96),(R Z6208 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),(R Z7051 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3439,Z7753,Z3439,Z3439⟩⟩,⟨⟨Z777,Z5478,Z777,Z777⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6430,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2554 113),(R Z7188 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z4779,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1147,Z5799,Z1147,Z1147⟩,⟨(R u112 Z2058 112),Z6779,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3029,Z7372,Z3029,Z3029⟩⟩,⟨⟨(R u65 Z443 65),Z5067,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1413,Z6062,Z1413,Z1413⟩,⟨(R u48 Z2253 48),Z6933,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3260,Z7545,Z3260,Z3260⟩⟩,⟨⟨Z647,Z5243,Z647,Z647⟩,⟨(R u96 Z1601 96),Z6262,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),Z7075,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3495⟩,⟨⟨Z920,Z5593,Z920,Z920⟩,⟨(R u116 Z1860 116),Z6538,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7214 u74 74),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3735⟩⟩,⟨⟨⟨Z290,Z4869,Z290,Z290⟩,⟨(R u32 Z1216 32),Z5850,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2116,Z6808,Z2116,Z2116⟩,⟨(R Z3077 u52 52),(R Z7412 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z520,Z5118,Z520,Z520⟩,⟨(R u96 Z1457 96),Z6118,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2302,Z6963,Z2302,Z2302⟩,⟨Z3326,Z7596,Z3326,Z3326⟩⟩,⟨⟨Z676,Z5265,Z676,Z676⟩,⟨(R u96 Z1644 96),Z6318,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),Z7105,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3560⟩,⟨⟨(R Z957 u17 17),Z5630,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1929,Z6636,Z1929,Z1929⟩,⟨Z2777,(R Z7252 u74 74),Z2777,Z2777⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35028 ok35028)
