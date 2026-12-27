import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s28931 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 128655344124076) (lf 9298185919634883772444) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695945) (lf 103363220308019) (lf 1695945) (lf 1695945)) (node (lf 1859795) (lf 990876589947060250) (lf 1859795) (lf 1859795))) (node (node (lf 86321931657363) (lf 878300894926897196) (lf 86321931657363) (lf 86321931657363)) (node (lf 417815) (lf 8412724196293774934056) (lf 417815) (lf 417815)) (node (lf 14967087323) (lf 135799618994196) (lf 14967087323) (lf 14967087323)) (node (lf 114852565098911132447113276) (lf 999887088139354132) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286173) (lf 1117009268907638868) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 8265006135112823734324) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 1062952878165819452) (lf 1843297) (lf 1843297)) (node (lf 9482770506747171569856) (lf 1071941381092343834) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1351843) (lf 9371657643955939688476) (lf 1351843) (lf 1351843)) (node (lf 9445602264933595545760) (lf 9150620998433449492552) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040960235) (lf 990876589544407066) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 1071960072790016060) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 954870333587488792) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 8264979101420431556638) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 130853897306222) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 891802895702868004) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822230218758660702340) (lf 963877534318641198) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361316282518) (lf 9297969755648862617644) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 84669375078426) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104127525053) (lf 8191246162823429537812) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506840682645) (lf 1135032463510175844) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100906021037) (lf 8265105217603160948794) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564941984) (lf 120953259130931) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424537) (lf 103364831281212) (lf 3424537) (lf 3424537))) (node (node (lf 125905424130211) (lf 7822194192156302082076) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027664488512367419398) (lf 9372062998708729348180) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15906726061) (lf 990882087102545956) (lf 15906726061) (lf 15906726061)) (node (lf 3178845) (lf 9445732885811436437596) (lf 3178845) (lf 3178845)))) (node (node (node (lf 110511187370119) (lf 963877533110681628) (lf 110511187370119) (lf 110511187370119)) (node (lf 532527) (lf 9371720700947792756776) (lf 532527) (lf 532527)) (node (lf 1108007568553951430) (lf 90169483911204) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023655) (lf 1062958373240930374) (lf 2023655) (lf 2023655))) (node (node (lf 7895918115861830975622) (lf 1135014320561684532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 8265042159511796252716) (lf 12953526425) (lf 12953526425)) (node (lf 8265136760400524181660) (lf 135802974896198) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445881521099734106302) (lf 87971265839130) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357582479) (lf 7084324427007554584600) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298010295745849426076) (lf 7896161332227578953792) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134156258156770) (lf 135805524607080) (lf 134156258156770) (lf 134156258156770)) (node (lf 3457327) (lf 1071978767843180638) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113757855876) (lf 7822257242551085383708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512009) (lf 9298276029010826690656) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538449985582) (lf 1062958372838277190) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3457383))) (node (node (node (lf 927837191354310790) (lf 1116999920575774750) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 93091568025198314593337380) (lf 9298023796645367906344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967253) (lf 135805524885612) (lf 8120967253) (lf 8120967253)) (node (lf 17114833147) (lf 1153051256509431916) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404224882845128286226) (lf 1035935129564659776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16845856923) (lf 9150593961442522431532) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664121374) (lf 990882084149420068) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249067261) (lf 8117459189826991996954) (lf 17249067261) (lf 17249067261))) (node (node (lf 106113677910173) (lf 8265096191712208519192) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 7896161336625625464904) (lf 12819325087) (lf 12819325087)) (node (lf 66527500755045) (lf 130851414278254) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 8707854084876131860516) (lf 3506491) (lf 3506491))) (node (node (lf 7046766629) (lf 7896161312436369653788) (lf 7046766629) (lf 7046766629)) (node (lf 1810637) (lf 135805524607027) (lf 1810637) (lf 1810637)) (node (lf 17181819116) (lf 1153052355618406510) (lf 17181819116) (lf 17181819116)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 4094009381) (lf 9298275991627431346204) (lf 4094009381) (lf 4094009381)) (node (lf 1843405) (lf 120955406614579) (lf 1843405) (lf 1843405)) (node (lf 2007157) (lf 1071941383239876634) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 954870334929666092) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515687) (lf 9371954888128416448552) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 1153057304226037780) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180253) (lf 1153009475470229524) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6241361947) (lf 1026938375871692886) (lf 6241361947) (lf 6241361947)) (node (lf 68723570745373) (lf 9298167918430513791028) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838173) (lf 1153024870713393212) (lf 8657838173) (lf 8657838173)) (node (lf 3318163) (lf 9445804907121590779930) (lf 3318163) (lf 3318163))) (node (node (lf 1859747) (lf 7379454319987958022172) (lf 1859747) (lf 1859747)) (node (lf 1630403) (lf 8265105231896812109908) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 1071941382837223450) (lf 16846282987) (lf 16846282987)) (node (lf 3260743) (lf 990900776652734534) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 1116999920173121560) (lf 4765048839) (lf 4765048839)) (node (lf 11745419407) (lf 8265096195010743402526) (lf 11745419407) (lf 11745419407)) (node (lf 6241820693) (lf 140749501956224) (lf 6241820693) (lf 6241820693)) (node (lf 16980549845) (lf 1062939681543258148) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 1116999921649516590) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 8412553061706957799468) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441811996) (lf 1112518860668239898) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872513899808129212) (lf 9445723839029763080212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990879889489084564) (lf 1144040762276560998) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 139101174472885) (lf 9150593969139103825978) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772459235) (lf 1112518865097424988) (lf 15772459235) (lf 15772459235)) (node (lf 3277083) (lf 990900780410830918) (lf 3277083) (lf 3277083))) (node (node (lf 95119098552453) (lf 9297933718055750565916) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007083520135) (lf 9150593984532266614870) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676941) (lf 1071946880395362340) (lf 15906676941) (lf 15906676941)) (node (lf 3162463) (lf 8781713149551467921500) (lf 3162463) (lf 3162463)))) (node (node (node (lf 110512261243017) (lf 1116999920441557020) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369129474180087848) (lf 8412499016312405999656) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9076798001593970114710) (lf 135802974748742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034793) (lf 120955809366108) (lf 8658034793) (lf 8658034793))) (node (node (lf 84122774184073) (lf 954870335869190202) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 7896161321232462676012) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976408625308) (lf 122056528871475) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2105473) (lf 6936714446720102334490) (lf 2105473) (lf 2105473))) (node (node (lf 122608365609119) (lf 8412490000317058220056) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 9298113881832055013440) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820260004) (lf 140754065293416) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424565) (lf 140748226822248) (lf 3424565) (lf 3424565))) (node (node (lf 6912598055) (lf 7822284264148849655836) (lf 6912598055) (lf 6912598055)) (node (lf 181426532859982) (lf 9298276031209849946212) (lf 181426532859982) (lf 181426532859982)) (node (lf 17114718443) (lf 120955406712924) (lf 17114718443) (lf 17114718443)) (lf 3309929))) (node (node (node (lf 10403094675) (lf 878300894658461736) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 8486403086197690269736) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120967241) (lf 140749502005376) (lf 8120967241) (lf 8120967241)) (node (lf 17114816747) (lf 6936669407425293664276) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404369013426501148690) (lf 954873085252239432) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026797) (lf 9150611975841031946284) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862871) (lf 98417297391652) (lf 140202833862871) (lf 140202833862871)) (node (lf 17249067233) (lf 8781541976481743814682) (lf 17249067233) (lf 17249067233))) (node (node (lf 123708011454623) (lf 8412679151501408124952) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 9150539933640156676168) (lf 17114325151) (lf 17114325151)) (node (lf 66527500754985) (lf 738671711876317204) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277117) (lf 8707863092075386617892) (lf 3277117) (lf 3277117))) (node (node (lf 828755251310133384) (lf 9150539909450900865052) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731143) (lf 81372987678740) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 846758103336058900) (lf 2023669) (lf 2023669)) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 878288798956634136) (lf 1335431) (lf 1335431)) (node (lf 7315365933) (lf 7822176178857304195102) (lf 7315365933) (lf 7315365933)) (node (lf 12470404365078758055954) (lf 135804585312350) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8121131061) (lf 108862389731398) (lf 8121131061) (lf 8121131061))) (node (node (lf 117108525703317) (lf 1035935128222482476) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466535) (lf 9150620980841263448104) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 738675004706947098) (lf 16846119067) (lf 16846119067)) (node (lf 141304224719069) (lf 738671709728833556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164998020038606868) (lf 1144031966183538774) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557187765) (lf 7822320309438543102010) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025212065) (lf 108863664488518) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178765) (lf 999889287967916068) (lf 3178765) (lf 3178765))) (node (node (lf 55528894308389) (lf 8486258964412544385052) (lf 55528894308389) (lf 55528894308389)) (node (lf 178127595274312) (lf 8486511196778003169364) (lf 178127595274312) (lf 178127595274312)) (node (lf 1941613) (lf 108862389682246) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 999907975907491910) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355786375) (lf 878294296783290396) (lf 13355786375) (lf 13355786375)) (node (lf 16040452239) (lf 9298167906335885885470) (lf 16040452239) (lf 16040452239)) (node (lf 120960574963860) (lf 84671925215258) (lf 120960574963860) (lf 120960574963860)) (node (lf 16443416757) (lf 990895281644732476) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671562903) (lf 878307492533633076) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 8265006130714777223212) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766869) (lf 1153006175592538138) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023726687) (lf 1062930883168501780) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1302559) (lf 6641584554839210524696) (lf 1302559) (lf 1302559)) (node (lf 103915996946589) (lf 9150611983537613340730) (lf 103915996946589) (lf 103915996946589)) (node (lf 1876069) (lf 122057804021854) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 1153030366996463686) (lf 3359007) (lf 3359007))) (node (node (lf 99517413499013) (lf 7895990175650529263644) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 9298194958719975735382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298226494919463764140) (lf 999902480496836668) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3293535) (lf 1153043558988316766) (lf 3293535) (lf 3293535)))) (node (node (node (lf 900812294652502150) (lf 878296495940796446) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 417827) (lf 9150395800859894513704) (lf 417827) (lf 417827)) (node (lf 5839167513) (lf 122055320911923) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284664) (lf 122055320993886) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094446217) (lf 1035935129162006586) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532957909018) (lf 9298113870836938735660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001999) (lf 16577200232) (lf 53332690001999) (lf 53332690001999)) (node (lf 70927023808609) (lf 8781388854094412939290) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122608365592719) (lf 9298023787849274884120) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 9298167925027583557696) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 10738581640) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408183) (lf 8191201135623248773156) (lf 3408183) (lf 3408183))) (node (node (lf 15503532199) (lf 9371810766343270563868) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 9372081032898448162936) (lf 1925325) (lf 1925325)) (node (lf 17114718415) (lf 122054918340702) (lf 17114718415) (lf 17114718415)) (lf 3260781))) (node (node (node (lf 7748434236364146507923) (lf 954870334661230632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 8265096200508301541416) (lf 134702859460757) (lf 134702859460757)) (node (lf 12691900407449786155080) (lf 87970862751764) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9372081034554964132026) (lf 693635713455046676) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 102815008776339) (lf 1035937878545055816) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504349) (lf 9372062976718496792620) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612319) (lf 891816085010481203) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224751841) (lf 8707854079378573721626) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 123708011454617) (lf 9150593950447406153752) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421857) (lf 8486466154184659615816) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731139051561) (lf 81372988112916) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408193) (lf 891816087292264508) (lf 3408193) (lf 3408193))) (node (node (lf 101166412497032) (lf 9371909845535072895004) (lf 101166412497032) (lf 101166412497032)) (node (lf 1958095) (lf 135800021909530) (lf 1958095) (lf 1958095)) (node (lf 2007219) (lf 81373390766100) (lf 2007219) (lf 2007219)) (lf 3473785)))) (node (node (node (node (lf 1597603) (lf 878300893584719896) (lf 1597603) (lf 1597603)) (node (lf 7315365933) (lf 8264916051025648255006) (lf 7315365933) (lf 7315365933)) (node (lf 14698602707) (lf 129754385678444) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 129753110659180) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136348821) (lf 878304193596047406) (lf 117110136348821) (lf 117110136348821)) (node (lf 2023615) (lf 9150368781461153497132) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 990876586591281178) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224522429) (lf 8191201126827155750932) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386186389) (lf 1135030264486920288) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399665325) (lf 8486457139288823463994) (lf 103916399665325) (lf 103916399665325)) (node (lf 17248821469) (lf 1112519963132674118) (lf 17248821469) (lf 17248821469)) (node (lf 3293453) (lf 1153011675298791460) (lf 3293453) (lf 3293453))) (node (node (lf 10773348927599370608674) (lf 6420241642551826022428) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 21744091220) (lf 8486529211176512684116) (lf 21744091220) (lf 21744091220)) (node (lf 1639378441399517228) (lf 129753110610028) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3162451) (lf 1153030364848783430) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355901063) (lf 878304192388087836) (lf 13355901063) (lf 13355901063)) (node (lf 3154485289) (lf 8264916056523206393896) (lf 3154485289) (lf 3154485289)) (node (lf 134155184283796) (lf 10738581623) (lf 134155184283796) (lf 134155184283796)) (node (lf 974951) (lf 1153024868230365244) (lf 974951) (lf 974951))) (node (node (lf 14429642899) (lf 1008913530995081268) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 9298023798844391161900) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218701) (lf 103366106808380) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304358887647) (lf 846764701211131930) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521357615255) (lf 8264898033328603856920) (lf 88521357615255) (lf 88521357615255)) (node (lf 7084401006900703232156) (lf 7822320312737077985344) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7315693605) (lf 1071978769118249054) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 1071977668331552860) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113757855906) (lf 9297942725255005323292) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 598087) (lf 9298185957018279116896) (lf 598087) (lf 598087)) (node (lf 69826438291503) (lf 1153024867827712060) (lf 69826438291503) (lf 69826438291503)) (lf 3514795))) (node (node (node (lf 95668115988614) (lf 900827138461597726) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466531) (lf 9150422822457658785832) (lf 1466531) (lf 1466531)) (node (lf 8120885321) (lf 16577052776) (lf 8120885321) (lf 8120885321)) (node (lf 2056315) (lf 129751902421096) (lf 2056315) (lf 2056315))) (node (node (lf 828746454143238280) (lf 954870336271843392) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16845873339) (lf 9150548925446248644652) (lf 16845873339) (lf 16845873339)) (node (lf 69825498701855) (lf 135805659250798) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590849) (lf 846761399320805402) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8191210140627843104910) (lf 8486403077401597247512) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575599) (lf 9371981922920320254016) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720846502) (lf 120955809628252) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3522871) (lf 9445579732637779984420) (lf 3522871) (lf 3522871))) (node (node (lf 15503581351) (lf 8486403079600620503068) (lf 15503581351) (lf 15503581351)) (node (lf 1794243) (lf 135800021213210) (lf 1794243) (lf 1794243)) (node (lf 17248936173) (lf 129751499767912) (lf 17248936173) (lf 17248936173)) (lf 3211631))) (node (node (node (lf 46732801155093) (lf 1035935127954047016) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 8265105207707556298792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 990873288056397844) (lf 1794139) (lf 1794139)) (node (lf 70926889361469) (lf 738678309751390228) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 981871590655615122) (lf 963886881576763476) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570860061) (lf 9371846805035894243374) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194654) (lf 999902477677985843) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224555201) (lf 8707863086577828479002) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1008911880453079192) (lf 7822131141761518780444) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728417) (lf 9371954905720602493000) (lf 141300197728417) (lf 141300197728417)) (node (lf 13282196222757367775272) (lf 87971266101274) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3178821) (lf 8707854098070271393852) (lf 3178821) (lf 3178821))) (node (node (lf 15772016803) (lf 9298167905236374257692) (lf 15772016803) (lf 15772016803)) (node (lf 13893165199) (lf 90169080700964) (lf 13893165199) (lf 13893165199)) (node (lf 2023603) (lf 87971266150426) (lf 2023603) (lf 2023603)) (lf 3375485))))) (node (node (node (node (node (lf 286727) (lf 3359103) (lf 286727) (lf 286727)) (node (lf 128655344107682) (lf 9150620974244193681436) (lf 128655344107682) (lf 128655344107682)) (node (lf 1843407) (lf 135802303610940) (lf 1843407) (lf 1843407)) (node (lf 1859763) (lf 999883789201817626) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190675) (lf 878304193461829676) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123072213014) (lf 8486511172588747358248) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 1062947928283119636) (lf 14832853203) (lf 14832853203)) (node (lf 141304224768237) (lf 87970863185940) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1946378261) (lf 1135023667417153620) (lf 1946378261) (lf 1946378261)) (node (lf 68723839311901) (lf 7822320306140008218676) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338141) (lf 1112518862949941308) (lf 6510338141) (lf 6510338141)) (node (lf 3162371) (lf 1153006175592972314) (lf 3162371) (lf 3162371))) (node (node (lf 15235063971) (lf 6346436651858344083484) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231151776) (lf 9371981927318366765128) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726115) (lf 999883788799164442) (lf 15906726115) (lf 15906726115)) (node (lf 3342661) (lf 1153024867290644540) (lf 3342661) (lf 3342661)))) (node (node (node (lf 90169886703749) (lf 963877532842246168) (lf 90169886703749) (lf 90169886703749)) (node (lf 129754989961380) (lf 7822320294045380313118) (lf 129754989961380) (lf 129754989961380)) (node (lf 761941) (lf 130851011485806) (lf 761941) (lf 761941)) (node (lf 16712114389) (lf 990882087505199140) (lf 16712114389) (lf 16712114389))) (node (node (lf 7822230220957683957892) (lf 1008913530592428078) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 7084387488397454164012) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 98416626303002) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131228) (lf 990873288862040084) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719763613) (lf 1144039662764933220) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021021) (lf 9150548933142830039098) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913040483) (lf 120958292394076) (lf 6913040483) (lf 6913040483)) (node (lf 3490073) (lf 1062952876890751036) (lf 3490073) (lf 3490073))) (node (node (lf 99517413499043) (lf 8264916049926136627228) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736546106405347334) (lf 9372081013107238862932) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 139104127639781) (lf 999889286357303332) (lf 139104127639781) (lf 139104127639781)) (node (lf 3244381) (lf 1062970465587101788) (lf 3244381) (lf 3244381)))) (node (node (node (lf 92919001325701) (lf 1008913529384468508) (lf 92919001325701) (lf 92919001325701)) (node (lf 368681) (lf 6862972514117985091624) (lf 368681) (lf 368681)) (node (lf 1108007568553951382) (lf 103363622961203) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023639) (lf 1071965572495687750) (lf 2023639) (lf 2023639))) (node (node (lf 1253401) (lf 1144021519816441908) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 8412616112101741101100) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344028) (lf 120957017227315) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445881521099733975230) (lf 1062937483325308954) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122606352326807) (lf 7822194189957278826520) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 8265096213702441074752) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260004) (lf 130853897093224) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309873) (lf 1153043561135997022) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 8264979100320919928860) (lf 1368103) (lf 1368103)) (node (lf 13490503816) (lf 9372063005305799114848) (lf 13490503816) (lf 13490503816)) (node (lf 13503584176538181550126) (lf 1071965572093034566) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539303))) (node (node (node (lf 1204243) (lf 1144021518340046878) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 9371810772940340330536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510256153) (lf 130853897355374) (lf 6510256153) (lf 6510256153)) (node (lf 16980599019) (lf 1153052356021059694) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404368998033204142098) (lf 1116999922857476160) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9224227824150620029082) (lf 9298167914032467279916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424395685918) (lf 1112510065246175268) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304359002337) (lf 8191246166121964421146) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 123705863954589) (lf 8412670144302153367576) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325179) (lf 8265096218100487585864) (lf 17114325179) (lf 17114325179)) (node (lf 57731273498697) (lf 140747018928256) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522875) (lf 8781641061171104284708) (lf 3522875) (lf 3522875))) (node (node (lf 10920940896786378440740) (lf 8265096193911231774748) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1941709) (lf 9530572851) (lf 1941709) (lf 1941709)) (node (lf 958515) (lf 693635716005183508) (lf 958515) (lf 958515)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 368677) (lf 9372062967922403770396) (lf 368677) (lf 368677)) (node (lf 1843401) (lf 120958292656220) (lf 1843401) (lf 1843401)) (node (lf 8389599349) (lf 1153006176532693018) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136283283) (lf 963877534184423468) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515671) (lf 8486529186987256873000) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 87971265404954) (lf 16846151899) (lf 16846151899)) (node (lf 139105067180221) (lf 6936714443421567451156) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4093878293) (lf 1035945575126450262) (lf 4093878293) (lf 4093878293)) (node (lf 95507501207548606221221916) (lf 9298185932829023305780) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1585337444088922204) (lf 1153057306910392380) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3514795) (lf 846766900637040676) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 7822176177757792567324) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 8412679184486756958292) (lf 1728707) (lf 1728707)) (node (lf 1958123) (lf 1153006176130039834) (lf 1958123) (lf 1958123)) (node (lf 3293511) (lf 8707854103567829532742) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 1135014318682636312) (lf 9597689991) (lf 9597689991)) (node (lf 16040452263) (lf 9150539910550412492830) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785941) (lf 140754065358976) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 1071946880798015524) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 1135014320159031342) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 9150422824656682041388) (lf 8120639541) (lf 8120639541)) (node (lf 123709890978005) (lf 1071941381091909658) (lf 123709890978005) (lf 123709890978005)) (node (lf 9335178535360133824700) (lf 999880488116797460) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282853224602) (lf 1135043458626453624) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557073053) (lf 9298167921729048674362) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772475619) (lf 1112519964609069148) (lf 15772475619) (lf 15772475619)) (node (lf 3293467) (lf 999907979665588294) (lf 3293467) (lf 3293467))) (node (node (lf 125905692598437) (lf 9371720694350722990108) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044231) (lf 9298167937122211463254) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676909) (lf 1153011673688178724) (lf 15906676909) (lf 15906676909)) (node (lf 3211615) (lf 9445804943405474496604) (lf 3211615) (lf 3211615)))) (node (node (node (lf 756688309476966532) (lf 1135014318951071772) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1466419) (lf 9150368779262130241576) (lf 1466419) (lf 1466419)) (node (lf 6510272597) (lf 120955809267763) (lf 6510272597) (lf 6510272597)) (node (lf 8121032761) (lf 1062970467868835932) (lf 8121032761) (lf 8121032761))) (node (node (lf 88520954929289) (lf 963877535123947578) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 8265096202707324796972) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 135804585508958) (lf 1826911) (lf 1826911)) (node (lf 70927023841401) (lf 8191093043734633545754) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 87421577519247) (lf 9150359763266782461976) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 9371900858127027437632) (lf 4362592287) (lf 4362592287)) (node (lf 134156258156708) (lf 1153057310265835630) (lf 134156258156708) (lf 134156258156708)) (node (lf 3473717) (lf 1071986464424575084) (lf 3473717) (lf 3473717))) (node (node (lf 11342766243) (lf 7896071240443822080028) (lf 11342766243) (lf 11342766243)) (node (lf 1695949) (lf 9372063007504822370404) (lf 1695949) (lf 1695949)) (node (lf 16040943791) (lf 1062970467466182748) (lf 16040943791) (lf 16040943791)) (lf 3178861))) (node (node (node (lf 14161191059) (lf 878304193193394216) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 9150485872852442087464) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510157849) (lf 140747018862711) (lf 6510157849) (lf 6510157849)) (node (lf 17114816731) (lf 7305604288900155785236) (lf 17114816731) (lf 17114816731))) (node (node (lf 87421711769747) (lf 963880284506996808) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026781) (lf 9371972904725949218860) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025162911) (lf 135800692736036) (lf 123710025162911) (lf 123710025162911)) (node (lf 17249067201) (lf 9445624763136495632410) (lf 17249067201) (lf 17249067201))) (node (node (lf 106113677893785) (lf 8486466127796380549144) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 9298113886230101524552) (lf 1581121) (lf 1581121)) (node (lf 57731273269289) (lf 846758102933405716) (lf 57731273269289) (lf 57731273269289)) (node (lf 3309885) (lf 9445732855025110859812) (lf 3309885) (lf 3309885))) (node (node (lf 101166412513444) (lf 9298113862040845713436) (lf 101166412513444) (lf 101166412513444)) (node (lf 7449862223) (lf 135799619256340) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 891794099609845780) (lf 2056437) (lf 2056437)) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 878294296514854936) (lf 1597575) (lf 1597575)) (node (lf 892973) (lf 8264898036627138740254) (lf 892973) (lf 892973)) (node (lf 14430150867) (lf 12013600872) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 120957017636956) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516071190661) (lf 1116999921515298860) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466519) (lf 9298275998224501112872) (lf 1466519) (lf 1466519)) (node (lf 9224371956933029675162) (lf 1112492472388780058) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 8707601874500905631764) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521223397525) (lf 1026943873429831776) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557187757) (lf 9371846811632964010042) (lf 106115557187757) (lf 106115557187757)) (node (lf 17248821471) (lf 135802974437446) (lf 17248821471) (lf 17248821471)) (node (lf 3195149) (lf 90170691747876) (lf 3195149) (lf 3195149))) (node (node (lf 55528894341157) (lf 9150341751067296202780) (lf 55528894341157) (lf 55528894341157)) (node (lf 21743960136) (lf 9150593983432754987092) (lf 21743960136) (lf 21743960136)) (node (lf 68726792429613) (lf 120957017587804) (lf 68726792429613) (lf 68726792429613)) (node (lf 3260747) (lf 9445732873716808532038) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10134610055) (lf 878296495806578716) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 9298275992726942973982) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 84671925772314) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 999902480899489852) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 900827139937992756) (lf 10268893319) (lf 10268893319)) (node (lf 8120639529) (lf 8412580083304722071596) (lf 8120639529) (lf 8120639529)) (node (lf 121510733455517) (lf 90170691313700) (lf 121510733455517) (lf 121510733455517)) (node (lf 69827243663455) (lf 1071938082557460500) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 52228882915351) (lf 6862945483724127797272) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100905971885) (lf 9298185936127558189114) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315726437) (lf 135804585050206) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 999920074293493852) (lf 3473695) (lf 3473695))) (node (node (lf 125906229502117) (lf 8264925057125391384604) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 9371981935014948159574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 103363220668476) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 9445795937305731367006) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652502148) (lf 878300893987373086) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 417811) (lf 7822257249148155150376) (lf 417811) (lf 417811)) (node (lf 6510272585) (lf 9530310707) (lf 6510272585) (lf 6510272585)) (node (lf 1153058410315284664) (lf 1062971567380463710) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715631349897) (lf 1116999922454822970) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819341499) (lf 9371900847131911159852) (lf 12819341499) (lf 12819341499)) (node (lf 69825498701911) (lf 129754385875052) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808577) (lf 7305757414586021543962) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 7010483411371519295630) (lf 9371810764144247308312) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 9371954901322555981888) (lf 4228243487) (lf 4228243487)) (node (lf 108203214755541699262988326) (lf 90169484050468) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424567) (lf 846766896878944292) (lf 3424567) (lf 3424567))) (node (node (lf 11745419427) (lf 7822320292945868685340) (lf 11745419427) (lf 11745419427)) (node (lf 1695939) (lf 16577003571) (lf 1695939) (lf 1695939)) (node (lf 17114718383) (lf 1062971566977810526) (lf 17114718383) (lf 17114718383)) (lf 3309933))) (node (node (node (lf 1220629) (lf 963877533915988008) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 8412670153098246389800) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792315561036808216) (lf 87970863308820) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2072701) (lf 8707556838504631844884) (lf 2072701) (lf 2072701))) (node (node (lf 120407194820755) (lf 1117002671837872200) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570860085) (lf 9372080991117006307372) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 1112497972228702268) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224751809) (lf 8781641055673546145818) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 864779649745649816) (lf 9298167903037351002136) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744829) (lf 9150548940839411433544) (lf 141300197744829) (lf 141300197744829)) (node (lf 66527500509225) (lf 1062930885047582740) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440961) (lf 8707755018878469062716) (lf 3440961) (lf 3440961))) (node (node (lf 11745468579) (lf 8412724189696705167388) (lf 11745468579) (lf 11745468579)) (node (lf 1695887) (lf 10738532403) (lf 1695887) (lf 1695887)) (node (lf 2056439) (lf 1062930885450235924) (lf 2056439) (lf 2056439)) (lf 3539321)))) (node (node (node (node (lf 873787397950718084) (lf 878304192119652376) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12684992677) (lf 9150359766565317345310) (lf 12684992677) (lf 12684992677)) (node (lf 14430134419) (lf 129751499858028) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 130852622286958) (lf 7852564533) (lf 7852564533))) (node (node (lf 6641530511650192507012) (lf 878307492130979886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1368215) (lf 9297942734051098345516) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 1112510064575086618) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527069) (lf 8707709960891962720276) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230805) (lf 1144037463741677664) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399665309) (lf 9150539925943575281722) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101304993) (lf 1153057307581481030) (lf 15101304993) (lf 15101304993)) (node (lf 3326221) (lf 891816091050360892) (lf 3326221) (lf 3326221))) (node (node (lf 10773348927599370633253) (lf 6641602571436743295004) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1630279) (lf 9150611997831264501844) (lf 1630279) (lf 1630279)) (node (lf 1639378441399468076) (lf 130852622237806) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3211609) (lf 999920070535397468) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13356032135) (lf 878307490923020316) (lf 13356032135) (lf 13356032135)) (node (lf 385069) (lf 8412490009113151242280) (lf 385069) (lf 385069)) (node (lf 1761367) (lf 16577200270) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 990900779202871366) (lf 974935) (lf 974935))) (node (node (lf 10671546503) (lf 1026927929504596020) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 9371810775139363586092) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218653) (lf 135802303807548) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358756543) (lf 891800697484918810) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521357615247) (lf 9297915701458217795608) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697964) (lf 8265042170506912530496) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 107598678076773038304280612) (lf 1112519964743286878) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 1153042461624369244) (lf 3309861) (lf 3309861))) (node (node (lf 8412490009117514285188) (lf 6862999529118679597084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028807) (lf 9150621011627589025888) (lf 7047028807) (lf 7047028807)) (node (lf 13503584176538450182222) (lf 990900778800218182) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3457381))) (node (node (node (lf 113260302033030) (lf 963877533244899358) (lf 113260302033030) (lf 113260302033030)) (node (lf 1466515) (lf 9297996775047603634216) (lf 1466515) (lf 1466515)) (node (lf 5839069209) (lf 129751902421043) (lf 5839069209) (lf 5839069209)) (node (lf 8523849851) (lf 130851414065256) (lf 8523849851) (lf 8523849851))) (node (node (lf 828750302635278472) (lf 963877535526600768) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001394393243) (lf 9371909854331165917228) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364418591) (lf 140748226822195) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889394241) (lf 8707709964190497603610) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8191210140627843072142) (lf 9150485864056349065240) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575583) (lf 9298276011418640646208) (lf 12953575583) (lf 12953575583)) (node (lf 1108012517094375590) (lf 122055321256030) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359035) (lf 8117459195324550135844) (lf 3359035) (lf 3359035))) (node (node (lf 15503515783) (lf 9150485866255372320796) (lf 15503515783) (lf 15503515783)) (node (lf 1925315) (lf 16577200179) (lf 1925315) (lf 1925315)) (node (lf 1958125) (lf 130851011412072) (lf 1958125) (lf 1958125)) (lf 3260783))) (node (node (node (lf 46732801187861) (lf 1116999921246863400) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 8412679160297501147176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376104027) (lf 990890334245060628) (lf 6376104027) (lf 6376104027)) (node (lf 68726792364093) (lf 846764700808478740) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 981886983952629915) (lf 1008922877850550356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738221977645) (lf 7896161322331974303790) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161129118) (lf 999902483382517820) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249018081) (lf 8781650062872800903194) (lf 17249018081) (lf 17249018081))) (node (node (lf 1008911880453062808) (lf 7895918118056491204636) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197695649) (lf 8486529204579442917448) (lf 141300197695649) (lf 141300197695649)) (node (lf 13282196222757233557544) (lf 738675010411200538) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3195205) (lf 9445723861019995635772) (lf 3195205) (lf 3195205))) (node (node (lf 15772115119) (lf 9371954881531346681884) (lf 15772115119) (lf 15772115119)) (node (lf 16040845519) (lf 98417297653796) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 738675010813853722) (lf 2056419) (lf 2056419)) (lf 3391869))))) (node (node (node (node (node (lf 141839281831942) (lf 3383707) (lf 141839281831942) (lf 141839281831942)) (node (lf 128655344124066) (lf 9298194926834138529820) (lf 128655344124066) (lf 128655344124066)) (node (lf 15101173961) (lf 108863664750662) (lf 15101173961) (lf 15101173961)) (node (lf 1728691) (lf 84671925649434) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235091) (lf 878307491996762156) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515699) (lf 9150593959243499175976) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 1112518860265586708) (lf 16846135515) (lf 16846135515)) (node (lf 141304224768221) (lf 1062937482922655764) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 51129237069845) (lf 1144030866671910996) (lf 51129237069845) (lf 51129237069845)) (node (lf 33538661785629) (lf 9371846808334429126708) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329693) (lf 1071960072789655603) (lf 70925010329693) (lf 70925010329693)) (node (lf 3227907) (lf 8781713113267584204826) (lf 3227907) (lf 3227907))) (node (node (lf 1368227) (lf 6420223628153316507676) (lf 1368227) (lf 1368227)) (node (lf 1153027620231119008) (lf 9372062992111659581512) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846266603) (lf 84671522996250) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 9445795918614033694780) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 1008913529116033048) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9371846796239801221150) (lf 1433647) (lf 1433647)) (node (lf 6241820693) (lf 135805659054190) (lf 6241820693) (lf 6241820693)) (node (lf 16712114357) (lf 999889286759956516) (lf 16712114357) (lf 16712114357))) (node (node (lf 7822230220957885309060) (lf 1026927929101942830) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543157) (lf 7822257251347178405932) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 135800021647386) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345131196) (lf 8707854076080038838292) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730837) (lf 1117019164512288870) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557138605) (lf 8412724206189379584058) (lf 106115557138605) (lf 106115557138605)) (node (lf 7181492323) (lf 135804450832476) (lf 7181492323) (lf 7181492323)) (node (lf 3162395) (lf 1071960076145508412) (lf 3162395) (lf 3162395))) (node (node (lf 125906229436579) (lf 8486276978811053899804) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 8412724221582542372950) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639725) (lf 90169081135140) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277149) (lf 1071977664976060508) (lf 3277149) (lf 3277149)))) (node (node (node (lf 110511187370117) (lf 1026927927893983260) (lf 110511187370117) (lf 110511187370117)) (node (lf 532525) (lf 7822203205952626606120) (lf 532525) (lf 532525)) (node (lf 1108003719927611542) (lf 103366106660924) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 1153030365788504134) (lf 2039929) (lf 2039929))) (node (node (lf 1261038683667218452) (lf 878307492936286266) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416524441) (lf 9150485875051465343020) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811278492) (lf 120958292852828) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445881518900173848766) (lf 1071944682580066330) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 105014166282383) (lf 7895981166252251250712) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 8486457142587358347328) (lf 1564735) (lf 1564735)) (node (lf 129757741858980) (lf 135805658841192) (lf 129757741858980) (lf 129757741858980)) (node (lf 3375413) (lf 129753110380648) (lf 3375413) (lf 3375413))) (node (node (lf 3154452519) (lf 8486340029205837201436) (lf 3154452519) (lf 3154452519)) (node (lf 745551) (lf 9372081019704308629600) (lf 745551) (lf 745551)) (node (lf 110621361574202983892762670) (lf 1153030365385850950) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3178857))) (node (node (node (lf 1812111379) (lf 878296496611885096) (lf 1812111379) (lf 1812111379)) (node (lf 93091568007182266614972436) (lf 7822320299542938452008) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8120868937) (lf 135805659103342) (lf 8120868937) (lf 8120868937)) (node (lf 16980599003) (lf 720660612706942996) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404369013426501156891) (lf 1135014321366990912) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 9371954890327439704108) (lf 1548349) (lf 1548349)) (node (lf 105785658223678075989245982) (lf 999889283538378788) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304359002305) (lf 891797395594592282) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 106113677910169) (lf 9150539907251877609496) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226783) (lf 8412670170690432434248) (lf 12819226783) (lf 12819226783)) (node (lf 57731273498665) (lf 693635715602530324) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178813) (lf 9445723847825856102436) (lf 3178813) (lf 3178813))) (node (node (lf 92919941079177) (lf 8412670146501176623132) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611405) (lf 12013650056) (lf 15906611405) (lf 15906611405)) (node (lf 1007667) (lf 87970863497236) (lf 1007667) (lf 1007667)) (lf 3539315)))) (node (node (node (node (lf 1597573) (lf 3277185) (lf 1597573) (lf 1597573)) (node (lf 7315234853) (lf 9372080982320913285148) (lf 7315234853) (lf 7315234853)) (node (lf 123159128408264) (lf 135804451094620) (lf 123159128408264) (lf 123159128408264)) (node (lf 8121131109) (lf 90170692059172) (lf 8121131109) (lf 8121131109))) (node (node (lf 86321931657349) (lf 1008913530458210348) (lf 86321931657349) (lf 86321931657349)) (node (lf 2023609) (lf 9150611973642008690728) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 98417029365786) (lf 14967070875) (lf 14967070875)) (node (lf 139105067049149) (lf 8117306064141126238228) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6241361941) (lf 1117010368419266646) (lf 6241361941) (lf 6241361941)) (node (lf 95509714830349899919687724) (lf 9150620987438333214772) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15101321437) (lf 1112510067527876678) (lf 15101321437) (lf 15101321437)) (node (lf 3547567) (lf 891802896910827556) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 8264898035527627112476) (lf 29140078370853) (lf 29140078370853)) (node (lf 1859779) (lf 9150548947436481200212) (lf 1859779) (lf 1859779)) (node (lf 1925347) (lf 90170692010020) (lf 1925347) (lf 1925347)) (node (lf 3162443) (lf 8781641079862801956934) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10134560903) (lf 1144021517937393688) (lf 10134560903) (lf 10134560903)) (node (lf 12819226767) (lf 9298113863140357341214) (lf 12819226767) (lf 12819226767)) (node (lf 134705007206549) (lf 81373390331924) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 1153011674090831908) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838725143) (lf 1144021519413788718) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 7379562415175108132908) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218715) (lf 1071955127940530202) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872510601273245884) (lf 8781650059574266019860) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 990895282651873428) (lf 1144050657881211000) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139101174472877) (lf 9371954898024021098554) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007331) (lf 1153057309057876060) (lf 15504007331) (lf 15504007331)) (node (lf 3326235) (lf 108862389420102) (lf 3326235) (lf 3326235))) (node (node (lf 125906229469349) (lf 6862972507520915324956) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093634) (lf 9371954913417183887446) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484301) (lf 891816089439748156) (lf 16980484301) (lf 16980484301)) (node (lf 3244383) (lf 1062971565098729566) (lf 3244383) (lf 3244383)))) (node (node (node (lf 900803497552822404) (lf 1144021518205829148) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 434227) (lf 9297942731852075089960) (lf 434227) (lf 434227)) (node (lf 5839167561) (lf 120958292705372) (lf 5839167561) (lf 5839167561)) (node (lf 113643749955258445950943288) (lf 1071977667123593308) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88520954912905) (lf 1008913531397734458) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104751533025091634) (lf 8412670155297269645356) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332690034775) (lf 10738270259) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023841377) (lf 738675008263716890) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122606218076303) (lf 9371720692151699734552) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 8486466149786613104704) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 81373391028244) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 1153051257717391468) (lf 3506485) (lf 3506485))) (node (node (lf 11745435815) (lf 9150449837458353291292) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 9298276032309361573990) (lf 1679555) (lf 1679555)) (node (lf 17114718439) (lf 1071977666720940124) (lf 17114718439) (lf 17114718439)) (lf 3195245))) (node (node (node (lf 10403111059) (lf 878307491728326696) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 9371846801737359360040) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120967193) (lf 140754065408128) (lf 8120967193) (lf 8120967193)) (node (lf 17114816699) (lf 8117261028144852451348) (lf 17114816699) (lf 17114816699))) (node (node (lf 102815008792731) (lf 1008916280780783688) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 9150620983040286703660) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862815) (lf 1062947929356861476) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358772929) (lf 8191345245313766752282) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 123705863938201) (lf 9150548914451132366872) (lf 123705863938201) (lf 123705863938201)) (node (lf 8657575997) (lf 9371900862525073948744) (lf 8657575997) (lf 8657575997)) (node (lf 66527500738633) (lf 990873291009523732) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 8117459208518689669180) (lf 3350935) (lf 3350935))) (node (node (lf 92919873962120) (lf 9371900838335818137628) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695943) (lf 84671522562074) (lf 1695943) (lf 1695943)) (node (lf 2007267) (lf 990873291412176916) (lf 2007267) (lf 2007267)) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 878296495538143256) (lf 1335443) (lf 1335443)) (node (lf 4094009381) (lf 7822194193255813709854) (lf 4094009381) (lf 4094009381)) (node (lf 14698586323) (lf 16577003624) (lf 14698586323) (lf 14698586323)) (node (lf 8389566549) (lf 122056529264734) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108257235077) (lf 1135014320024813612) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564839) (lf 9372080988917983051816) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 891797393312735258) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 9445471637450629873684) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914654638235) (lf 1035951072684589152) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557187741) (lf 8265096210403906191418) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101321377) (lf 1112518863621029958) (lf 15101321377) (lf 15101321377)) (node (lf 3244301) (lf 1062939682751217700) (lf 3244301) (lf 3244301))) (node (node (lf 10773132750418941878306) (lf 9297915703657241051164) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 21744091208) (lf 9298167936022699835476) (lf 21744091208) (lf 21744091208)) (node (lf 1639378441399517284) (lf 122056529215582) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293515) (lf 1062958370959196230) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 878297595318222876) (lf 11208351879) (lf 11208351879)) (node (lf 131404458745999) (lf 9372062969021915398174) (lf 131404458745999) (lf 131404458745999)) (node (lf 134154714497172) (lf 10738581555) (lf 134154714497172) (lf 134154714497172)) (node (lf 991351) (lf 103363623321660) (lf 991351) (lf 991351))) (node (node (lf 14429659287) (lf 954870335466537012) (lf 14429659287) (lf 14429659287)) (node (lf 8120639513) (lf 8486367059599694495788) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218709) (lf 135800693194788) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138711704186634747966) (lf 1153002877058088980) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10551960982613777399830) (lf 7822176175558769311768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100905971869) (lf 9150620990736868098106) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930430971941) (lf 1062971569863491678) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490079) (lf 120957017325660) (lf 3490079) (lf 3490079))) (node (node (lf 125906229436549) (lf 8412499009715336232988) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 9372081014206750490710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438324327) (lf 1062952875280138300) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375457) (lf 9445804944504986124382) (lf 3375457) (lf 3375457)))) (node (node (node (lf 368669) (lf 878304192522305566) (lf 368669) (lf 368669)) (node (lf 1482931) (lf 8264979106917989695528) (lf 1482931) (lf 1482931)) (node (lf 8120967255) (lf 12013650024) (lf 8120967255) (lf 8120967255)) (node (lf 136905708437688) (lf 1071978766635221086) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6789122479188201341064) (lf 1144021520219095098) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105016045559963) (lf 8265105209906579554348) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 135805525033068) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023611969) (lf 8117414153830718210074) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8191075032088930599054) (lf 7896107267041817853976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 9298185939426093072448) (lf 8523341855) (lf 8523341855)) (node (lf 131407143297191) (lf 103363623583804) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473719) (lf 8707709969688055742500) (lf 3473719) (lf 3473719))) (node (node (lf 15503515811) (lf 8265042150715703230492) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 16577052723) (lf 1794255) (lf 1794255)) (node (lf 131407411994799) (lf 1071978766232567902) (lf 131407411994799) (lf 131407411994799)) (lf 3342701))) (node (node (node (lf 29139004497941) (lf 1008913530189774888) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 9150539916047970631720) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900407449786056728) (lf 846758097833058324) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 70926889492573) (lf 8781343814799604269076) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 120409073901723) (lf 1135017070347386952) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064438813) (lf 8264979110216524578862) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194702) (lf 990895278289027123) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17249050849) (lf 9445723842328297963546) (lf 17249050849) (lf 17249050849))) (node (node (lf 1008894837821505688) (lf 9371954879332323426328) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744801) (lf 9371909869724328706120) (lf 141300197744801) (lf 141300197744801)) (node (lf 13282196222757368004680) (lf 1071938084302340116) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522881) (lf 9445624781828193304636) (lf 3522881) (lf 3522881))) (node (node (lf 12550791341) (lf 8486511165991677591580) (lf 12550791341) (lf 12550791341)) (node (lf 14966972615) (lf 12013797512) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 1071938084704993300) (lf 2023651) (lf 2023651)) (lf 3187075)))) (node (node (node (node (lf 10000343173) (lf 878307490654584856) (lf 10000343173) (lf 10000343173)) (node (lf 15906218149) (lf 9371720695450234617886) (lf 15906218149) (lf 15906218149)) (node (lf 14698569875) (lf 135805524836460) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 140748226936960) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822122132367603810436) (lf 900827139535339566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023591) (lf 6862999537914772619308) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 999883785980239898) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 9445579723841686962196) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730843) (lf 1035953271707844708) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021045) (lf 9298113878533520130106) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345474209) (lf 999920069864292403) (lf 141302345474209) (lf 141302345474209)) (node (lf 3227925) (lf 990895282852692028) (lf 3227925) (lf 3227925))) (node (node (lf 95119098552483) (lf 6862963500321660567580) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630687899719) (lf 9298185950421209350228) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726117) (lf 140748226887808) (lf 15906726117) (lf 15906726117)) (node (lf 3227993) (lf 8707863122861712195676) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7305658333200028598407) (lf 900827138327379996) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362461225) (lf 9150359772062875484200) (lf 4362461225) (lf 4362461225)) (node (lf 6376054855) (lf 90169483354148) (lf 6376054855) (lf 6376054855)) (node (lf 2040055) (lf 999907978457628742) (lf 2040055) (lf 2040055))) (node (node (lf 14429708439) (lf 1035935128759353396) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 7822320301741961707564) (lf 16711622837) (lf 16711622837)) (node (lf 139103053717661) (lf 108862389141555) (lf 139103053717661) (lf 139103053717661)) (node (lf 140203773386943) (lf 990879889287249946) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014166282395) (lf 9371702677753190219800) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697948) (lf 9150485886046581620800) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681061) (lf 1153043562411065438) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457321) (lf 122056528953438) (lf 3457321) (lf 3457321))) (node (node (lf 8412526037914533249156) (lf 7084360458003596869660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 9298194964217533874272) (lf 7047028807) (lf 7047028807)) (node (lf 13503584176538450182190) (lf 999907978054975558) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3539301))) (node (node (node (lf 113261375774854) (lf 1026927928028200990) (lf 113261375774854) (lf 113261375774854)) (node (lf 1482805) (lf 8265006128515753967656) (lf 1482805) (lf 1482805)) (node (lf 8120885273) (lf 129754385727596) (lf 8120885273) (lf 8120885273)) (node (lf 8389615675) (lf 140747018862696) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1008913531800387648) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 8412724198492798189612) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424664186958) (lf 140749502152832) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926620958785) (lf 8781496940485470027802) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8191210140077751713934) (lf 9371846792941266337816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 9372062987713613070400) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720617126) (lf 9530572904) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391803) (lf 8191345250811324891172) (lf 3391803) (lf 3391803))) (node (node (lf 8486285992611741450374) (lf 9298059818845317169180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925339) (lf 135802302988339) (lf 1925339) (lf 1925339)) (node (lf 2105583) (lf 140746616209512) (lf 2105583) (lf 2105583)) (lf 3285391))) (node (node (node (lf 10182981046451145187346) (lf 1135014319756378152) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9002857884217955877012) (lf 8486466136592473571368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241869851) (lf 1112510064172433428) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672658419772) (lf 891800697082265620) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 981886983818403986) (lf 1026937276360065108) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738221977629) (lf 7084387492795500675124) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918370892693662) (lf 1112511166368432188) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17249018049) (lf 9445732849527552720922) (lf 17249018049) (lf 17249018049))) (node (node (lf 1335331) (lf 8264852999531353325596) (lf 1335331) (lf 1335331)) (node (lf 869299194305118368) (lf 9150611991234194735176) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925227) (lf 846761401468289050) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 9445732868219250393148) (lf 3227973) (lf 3227973))) (node (node (lf 102266259734690) (lf 8486529180390187106332) (lf 102266259734690) (lf 102266259734690)) (node (lf 14966972559) (lf 90169081258020) (lf 14966972559) (lf 14966972559)) (node (lf 2056403) (lf 846761401870942234) (lf 2056403) (lf 2056403)) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 9371981903129110954012) (lf 1417261) (lf 1417261)) (node (lf 1679561) (lf 135802974699590) (lf 1679561) (lf 1679561)) (node (lf 9224480056518695862450) (lf 1062934183985119258) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626131) (lf 900827139401121836) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564857) (lf 9298167911833444024360) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 1071955127537877012) (lf 14832853147) (lf 14832853147)) (node (lf 141304224768189) (lf 1071944682177413140) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 4093878299) (lf 1008923977362178134) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810909) (lf 8265105214304626065460) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838175) (lf 1112519962461585468) (lf 8657838175) (lf 8657838175)) (node (lf 3252619) (lf 9445795899922336022554) (lf 3252619) (lf 3252619))) (node (node (lf 15235080355) (lf 6862945485923151052828) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620096901280) (lf 9372081006510169096264) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1941739) (lf 1062934183582466074) (lf 1941739) (lf 1941739)) (node (lf 3211591) (lf 8191345269503022563398) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 1026927927625547800) (lf 4764917767) (lf 4764917767)) (node (lf 1360147564766552102) (lf 7896161313535881281566) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 696341) (lf 140746616209459) (lf 696341) (lf 696341)) (node (lf 16980549861) (lf 90169483788324) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 1035935128356700206) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 8264979109117012951084) (lf 3825639465) (lf 3825639465)) (node (lf 12839492372788973043740) (lf 1062947928685772826) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345000124) (lf 8781641052375011262484) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 846764701413228692) (lf 1135033563021803622) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557138589) (lf 8486511182484352008250) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 1062970470351863900) (lf 15504023779) (lf 15504023779)) (node (lf 3244315) (lf 1153024869438324796) (lf 3244315) (lf 3244315))) (node (node (lf 99517413531813) (lf 9150359765465805717532) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 8486511197877514797142) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484325) (lf 1062939681140604964) (lf 16980484325) (lf 16980484325)) (node (lf 3342685) (lf 1153042459476688988) (lf 3342685) (lf 3342685)))) (node (node (node (lf 110512261111941) (lf 1035935127148740636) (lf 110512261111941) (lf 110512261111941)) (node (lf 532521) (lf 8264925063722461151272) (lf 532521) (lf 532521)) (node (lf 1108007568553853078) (lf 108863664799814) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131113) (lf 999920073085534300) (lf 8121131113) (lf 8121131113))) (node (node (lf 88520954929301) (lf 900827140340645946) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622825) (lf 9371846803936382615596) (lf 16711622825) (lf 16711622825)) (node (lf 9298154428528259072156) (lf 135804451291228) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9408965512754617893054) (lf 1153009475872882714) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606352326799) (lf 8264916047727113371672) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592315) (lf 9150539929242110165056) (lf 4362592315) (lf 4362592315)) (node (lf 134155788370084) (lf 140749501890664) (lf 134155788370084) (lf 134155788370084)) (node (lf 3391797) (lf 130852622024808) (lf 3391797) (lf 3391797))) (node (node (lf 6912548903) (lf 9150422815860589019164) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 9150621013826612281444) (lf 876635) (lf 876635)) (node (lf 16040943847) (lf 999920072682881116) (lf 16040943847) (lf 16040943847)) (lf 3211625))) (node (node (node (lf 10134659219) (lf 878297596123529256) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 8412616109902717845544) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120868889) (lf 140747018862643) (lf 8120868889) (lf 8120868889)) (node (lf 16980598971) (lf 6051225691885624573972) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404369013426366930962) (lf 1144021520621748288) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 8486529189186280128556) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025195679) (lf 1112511164757819428) (lf 123710025195679) (lf 123710025195679)) (node (lf 17249067257) (lf 8707755000186771390490) (lf 17249067257) (lf 17249067257))) (node (node (lf 123705863954585) (lf 8265105198911463276568) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325167) (lf 8486457146985404858440) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755017) (lf 87970863448084) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244349) (lf 999889284209819684) (lf 3244349) (lf 3244349))) (node (node (lf 101716168319113) (lf 8486457122796149047324) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989319) (lf 16577052808) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 738671712278970388) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 878287699444989976) (lf 1204359) (lf 1204359)) (node (lf 499757) (lf 6420223629252828135454) (lf 499757) (lf 499757)) (node (lf 5839167571) (lf 122057804283998) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 103364831592508) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516339658901) (lf 1026927928967725100) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 9371972902526925963304) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 135800424710170) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719085) (lf 8191093040436098662420) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6241624093) (lf 1135024766928781398) (lf 6241624093) (lf 6241624093)) (node (lf 95509714830349899919622172) (lf 8265006138411358617658) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490653) (lf 1112511167039520838) (lf 141302345490653) (lf 141302345490653)) (node (lf 3383707) (lf 990882088713158692) (lf 3383707) (lf 3383707))) (node (node (lf 55528357437477) (lf 8412471988117571960860) (lf 55528357437477) (lf 55528357437477)) (node (lf 6778691657) (lf 8412724220483030745172) (lf 6778691657) (lf 6778691657)) (node (lf 2056427) (lf 103364831543356) (lf 2056427) (lf 2056427)) (node (lf 3195211) (lf 9445723866517553774662) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208302727) (lf 878288799225069596) (lf 11208302727) (lf 11208302727)) (node (lf 16040583343) (lf 8412724190796216795166) (lf 16040583343) (lf 16040583343)) (node (lf 134155184283858) (lf 81373390888980) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547829) (lf 891816089842401340) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893331) (lf 878304193998700596) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 7896071249239915102252) (lf 4362543129) (lf 4362543129)) (node (lf 123709890977949) (lf 1112519960179884058) (lf 123709890977949) (lf 123709890977949)) (node (lf 2089087) (lf 9445732846229017837588) (lf 2089087) (lf 2089087))) (node (node (lf 990895282853224596) (lf 1144052856904466556) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139101174472861) (lf 8486529196882861523002) (lf 139101174472861) (lf 139101174472861)) (node (lf 8634112179769926238370) (lf 122052770775091) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490077) (lf 1062958374448889926) (lf 3490077) (lf 3490077))) (node (node (lf 125905424130181) (lf 7822203199355556839452) (lf 125905424130181) (lf 125905424130181)) (node (lf 7896134315035445444742) (lf 9150621006130030886998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484269) (lf 990895281242079292) (lf 16980484269) (lf 16980484269)) (node (lf 3277151) (lf 1071978764487688286) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900812293645844612) (lf 878294296917508126) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 483379) (lf 9371729708147047514152) (lf 483379) (lf 483379)) (node (lf 8120885333) (lf 135804451143772) (lf 8120885333) (lf 8120885333)) (node (lf 140754200477940) (lf 1153042460416409692) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 101715631349909) (lf 1026927929907249210) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124558541550665754) (lf 9150539918246993887276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701915) (lf 12013797480) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023841345) (lf 8707601877799440515098) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122606218043535) (lf 8265006119719660945432) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 9150593972437638709312) (lf 4228341791) (lf 4228341791)) (node (lf 61029942616135) (lf 84671925911578) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359031) (lf 1153052357229019246) (lf 3359031) (lf 3359031))) (node (node (lf 11342766215) (lf 9298023790048298139676) (lf 11342766215) (lf 11342766215)) (node (lf 1794253) (lf 9372063008604333998182) (lf 1794253) (lf 1794253)) (node (lf 16040911023) (lf 1153042460013756508) (lf 16040911023) (lf 16040911023)) (lf 3244397))) (node (node (node (lf 14161240211) (lf 900827139132686376) (lf 14161240211) (lf 14161240211)) (node (lf 134702859460773) (lf 7896161319033439420456) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120770585) (lf 693635709898276884) (lf 8120770585) (lf 8120770585)) (node (lf 16846119099) (lf 8191048004439824875540) (lf 16846119099) (lf 16846119099))) (node (node (lf 120407194837147) (lf 1026930679290298440) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504365) (lf 9298276000423524368428) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245099679) (lf 1153019921904435236) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249050873) (lf 990876587396923418) (lf 17249050873) (lf 17249050873))) (node (node (lf 123708011454621) (lf 8412724187497681911832) (lf 123708011454621) (lf 123708011454621)) (node (lf 11806492703664705601592) (lf 8265105225299742343240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500738601) (lf 999880490264281108) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375425) (lf 8191246184813662093372) (lf 3375425) (lf 3375425))) (node (node (lf 101166412513416) (lf 8265105201110486532124) (lf 101166412513416) (lf 101166412513416)) (node (lf 1827023) (lf 98416626565146) (lf 1827023) (lf 1827023)) (node (lf 2007251) (lf 999880490666934292) (lf 2007251) (lf 2007251)) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 878297595049787416) (lf 1597587) (lf 1597587)) (node (lf 7315234853) (lf 7895981169550786134046) (lf 7315234853) (lf 7315234853)) (node (lf 14295916691) (lf 129751499767859) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 10738581608) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136316053) (lf 1144021519279570988) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564823) (lf 8264925065921484406828) (lf 1564823) (lf 1564823)) (node (lf 68725718605853) (lf 1112497969947000858) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653501) (lf 8117414150532183326740) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506840682651) (lf 1117015865977405536) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472891) (lf 8412670162993851039802) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490593) (lf 1071965574978715718) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260685) (lf 1071946882005975076) (lf 3260685) (lf 3260685))) (node (node (lf 10773348923201055662114) (lf 9371702679952213475356) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 178127595274312) (lf 9371954912317672259668) (lf 178127595274312) (lf 178127595274312)) (node (lf 1639370194860933164) (lf 10738532456) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3342667) (lf 1071965570348154950) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 878300893853155356) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 7084324435803647606824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364884) (lf 12013797518) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1040503) (lf 1062952875682791484) (lf 1040503) (lf 1040503))) (node (node (lf 10671546515) (lf 963877534721294388) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 9150449846254446313516) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 103364830920755) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457138711704186634616894) (lf 738678310154043418) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1288081174635470870) (lf 7895963151853741735960) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 139100905906333) (lf 9298276008120105762874) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258149) (lf 1112518865231642718) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 1062970469076795484) (lf 3195173) (lf 3195173))) (node (node (lf 6641602578041397330052) (lf 9150368772665060474908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 9150612004428334268512) (lf 1646665) (lf 1646665)) (node (lf 69826438291535) (lf 1071960074534895676) (lf 69826438291535) (lf 69826438291535)) (lf 3490145))) (node (node (node (lf 17985536028) (lf 878307491057238046) (lf 17985536028) (lf 17985536028)) (node (lf 1532083) (lf 8412553059507934543912) (lf 1532083) (lf 1532083)) (node (lf 6510272537) (lf 9530433640) (lf 6510272537) (lf 6510272537)) (node (lf 140754200477880) (lf 1153043559928037470) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 828750302635278484) (lf 900827140743299136) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12685107355) (lf 8412679162496524402732) (lf 12685107355) (lf 12685107355)) (node (lf 69825498701903) (lf 130853897502830) (lf 69825498701903) (lf 69825498701903)) (node (lf 70926889590881) (lf 8191201130125690634266) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8191210140627843104918) (lf 8265042148516679974936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 9150620994035402981440) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720846534) (lf 108861181722694) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506487) (lf 8781496945983028166692) (lf 3506487) (lf 3506487))) (node (node (lf 11745419399) (lf 8412616103305648078876) (lf 11745419399) (lf 11745419399)) (node (lf 1925327) (lf 135799618560020) (lf 1925327) (lf 1925327)) (node (lf 9372022478413690945710) (lf 1153043559525384286) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3162479))) (node (node (node (lf 46731190542357) (lf 1026927928699289640) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 9298113868637915480104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449651839000) (lf 1112492471986126868) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 70926889492541) (lf 9445426601454356086804) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 837756402579759250) (lf 1144024269602144328) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860077) (lf 9150422825756193669166) (lf 68723570860077) (lf 68723570860077)) (node (lf 8265145767599913156766) (lf 1112510066856788028) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17249050817) (lf 999883786651680794) (lf 17249050817) (lf 17249050817))) (node (node (lf 1008911880453079196) (lf 9372080980121890029592) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557171361) (lf 9150593976835685220424) (lf 106115557171361) (lf 106115557171361)) (node (lf 13282128667113555558440) (lf 1153002877595156500) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3547567) (lf 8191345264005464424508) (lf 3547567) (lf 3547567))) (node (node (lf 15772016813) (lf 9150593952646429409308) (lf 15772016813) (lf 15772016813)) (node (lf 16040714439) (lf 16577200264) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 1153002877997809684) (lf 2023635) (lf 2023635)) (lf 3219847)))) (node (node (node (node (lf 11074084997) (lf 900827138058944536) (lf 11074084997) (lf 11074084997)) (node (lf 15906349229) (lf 7822257243650597011486) (lf 15906349229) (lf 15906349229)) (node (lf 8043744303020015894674) (lf 130851011412019) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 846766899429081124) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822230220957885309074) (lf 954870335063883822) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023575) (lf 7084360466799689891884) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 1112511164086730778) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 8117459186528457113620) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638229) (lf 1117018065000661092) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399599773) (lf 9371900854828492554298) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821409) (lf 1112511168515915868) (lf 17248821409) (lf 17248821409)) (node (lf 3277077) (lf 999902482107449404) (lf 3277077) (lf 3277077))) (node (node (lf 99517145063587) (lf 7084324429206577840156) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736550504854519879) (lf 9298276022413756923988) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16980484331) (lf 891802895300214820) (lf 16980484331) (lf 16980484331)) (node (lf 3277145) (lf 8781650099156684619868) (lf 3277145) (lf 3277145)))) (node (node (node (lf 92919001325703) (lf 954870333855924252) (lf 92919001325703) (lf 92919001325703)) (node (lf 385065) (lf 9297933724652820332584) (lf 385065) (lf 385065)) (node (lf 122609976533143) (lf 98417297702948) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 108861181460550) (lf 2089207) (lf 2089207))) (node (node (lf 14429642887) (lf 1116999922052169780) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 7896107278036934131756) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344076) (lf 108863664947270) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445881521099734106334) (lf 999887088542007322) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606352326811) (lf 6641602569237720039448) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401632412) (lf 9371846814931498893376) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081079461) (lf 1153057309192093790) (lf 134706081079461) (lf 134706081079461)) (node (lf 3522857) (lf 1062971568588423262) (lf 3522857) (lf 3522857))) (node (node (lf 8412526040113556504708) (lf 7084387479601361141788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 860233) (lf 9371981940512506298464) (lf 860233) (lf 860233)) (node (lf 13503516619794991923246) (lf 108860778807366) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359079))) (node (node (node (lf 113261375897743) (lf 1035935127282958366) (lf 113261375897743) (lf 113261375897743)) (node (lf 33538661720085) (lf 9150449844055423057960) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510256201) (lf 129751902511212) (lf 6510256201) (lf 6510256201)) (node (lf 8523833403) (lf 1071986463216615532) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437673631771) (lf 1026927930309902400) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845889723) (lf 8486511174787770613804) (lf 16845889723) (lf 16845889723)) (node (lf 105784551419033653416149022) (lf 140754065555584) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14167680481138641207360) (lf 9445579727140221845530) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 88521357631641) (lf 7896161310237346398232) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325103) (lf 9372081002112122585152) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 129751902650476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 990882084955062308) (lf 3440955) (lf 3440955))) (node (node (lf 1384489) (lf 9371846795140289593372) (lf 1384489) (lf 1384489)) (node (lf 1053962173398220994) (lf 135804450734131) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2105581) (lf 1071986462813962348) (lf 2105581) (lf 2105581)) (lf 3309935))) (node (node (node (lf 10182981059645553156114) (lf 1144021519011135528) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 466995) (lf 9150548923247225389096) (lf 466995) (lf 466995)) (node (lf 6376087579) (lf 98416223649812) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658288700) (lf 990879888884596756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 981886983952621714) (lf 1035944475614822484) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723839311925) (lf 8264979113515059462196) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371950412022486253726) (lf 103361072824371) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17248821441) (lf 1062934181703385114) (lf 17248821441) (lf 17248821441))) (node (node (lf 11208532131) (lf 9150296715071022415900) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231151800) (lf 9371972920119112007752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 891797397742075930) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 1062952873401057340) (lf 3260741) (lf 3260741))) (node (node (lf 128654538801314) (lf 9150611967044938924060) (lf 128654538801314) (lf 128654538801314)) (node (lf 16040714383) (lf 135800692998180) (lf 16040714383) (lf 16040714383)) (node (lf 2056371) (lf 891797398144729114) (lf 2056371) (lf 2056371)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p28931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec25241c18506179c3f187508373070400581b8846700d4119805ca21b0adc160809aa217105424951098906181a883c2c1056e02823acc2830eee1d6285cc58d217143f6246814d21f9441678e81091d711c4e3fb8712a2070e2c1ef41af84ae06ba880c8dd11ce1b4447147a58f4a1f743bf50ff8902130287ed0d501f143ee083810f1dd943e61659092a1ef19ac36150f58cf61662879ca93150e1b4454a50f1845a0a82877c02b21db007402550d3898a1304333862921a50b8e12b836105c543ae08781071d793ff631e8ffc8b1317ec2c4855b0bad43a612b82e2a1cf08c42c581fea1cb19dc33d8e4ea1c7163c30350e18302080a86fc4f921bb1224222c6430889436e0bb817505820dfa86cc0110375435e07f90d5801e016a862c2310b16431239ac7b90e69434e21590cb0c0d41e60589078a1a3004c1ef5091829a4242867c643017a111284fc37f02f11c763f3871c8e4b1c943fa8778a11f423c27b805b0826427a866c1810379432e1c6858d07bd43262c790c78b1a181a838c48120e14176321905ca18b08140088060a187142425050c18242130285fc3e10a36103285ec01707bd42ee24680faa173062410246b98a2e1ae285bc6bd09f542d600f80d303ce014a859c38d0c0d42c62c583dea15f06040db50ad80560172855c2c106f942a628284a4a14f08c4852c02b1f8d428e066804c8ed31f743b4471b8eda1c6a850c23100b9427e0198444a13b08c484dc58b2045426631486a4a12f01a435650958056016a849c58b04094246034848d01f1423e321863f09fd4236321863f09e9422e14886030ab142263e483948e531f7439450878302088a842c1810409420e0a384fa8d731ae427d46878d0e1a4c3035081843606040dd507f86ea0dec150507d879a41ee12d825900353f267e485988e871ecc3a143b387123f0c15083b10766072c1fa801b0836110a7f1c3e51fc541e6027804d058a035a3e9c141028a0a8227ec7b30fa513e627e83d509f117461eb83dd09ed17262e885c907bd41de05c84428e9f18fc1b1874e8d8718fc361507584aa023c15d8278a0e70a2c143815ca0e3144426247978f2e0f22803c63d200d195e31e86568f9b1fdc3e646538c7a194a837d03504c541b61648652a0d70d743758384859f093c06f82cea0d3093c167506785160a1c0a94803900a200a328c63d058e1942832c29707091dee3fb877aa0c71a84262506181c6417e7e58710a0bb104c222505b8e361db43c147758eea1ddc40047498fde1d223adc8050eb541660e8855aa0af056413150558c7a1942829c6270b4e1a8a828c63d058e194a81fc627207d413e15f835d06fd413604b84c084c70934131504b8c7e198435f504984aa0ca415b862b04f11cf63f0873ca08f0adc1bf50458b5e1aa23f6c7ef0fd9399e74681091ccd09f612a827ca08701e46b4504184aa0adc13c503f8b4e1a920acc7470fd505560aa829702b13a5e31385a70a8217ec3514e699cd2042474b46a78c561a9a386c70d0ee940f629385408e431fbc39047c18fc21f0281dc63d0c4a0af4328503980f206446b450378a4e156a81ac7710e8f1ff43a3474f8cda1b0a387c70f0e9e0a0a3dfc8050f7d40ce0ec85cf0ab940c62ff82a0a05f18bc13d4723821239fa385c70b0e4540b612b863f0cda181a13bc25504ed09ee12a827aa0571974166c24f059940a633086c0a04f161c8115025824205ea811c18103fd407e80f807ca04305fc0ee501f8efe1c7e3ee871ea03b104c21a46ad890e03e213ac25504e91aa635685eb0d51406e32180b50826110a80cc63d0c4240027fdc6290d55152e31e8ffa8a5b19040ea852d0ab115162a285ed0a950e1e21184271bd90e0e1c382870705297e5318a5d0da2297a80bc06901f1405656b845515b9404e3168540a0232ac43698ae4a01f0b140f747c98f0215dc384c7090f9140363e7877d8fce1df2805c2bf03de402614a837ea00f0b0c32b479b8ef61fdc3cd43b187120ec2802c63d058e195a21cc2bf058a05e2218c4310bde10e2801c5eb0bfa10ba3a0c7e10e8107c60e8855c83db07b414481f0a0030b1c32a496192c225944b6844b12e13ffe04b84349ffb0b2432b4ffb8592195253fcff914fe2a142258a749ff33fe453c844f14e13fe622a846114dd25864af8967089e25824afc45508c2257a7fbc51509f93fd60ec85270ab13fce310864e9fe3016c02e804f009a02f41b282c51f851c1e1ca877d0e0e1f3c2cb4fef8a66165a7f6c2b707013fae2528fe98e2e3f9e3ee87a49fcb14e41ca4fe38b0e0f7a7f0c0cd01351cee29b83950f021c2439d8fd89fbf06647eec7811fb71ecc39d42d585aa04f407b46538c3e194a7ecc1e10a6e065a7ebc13b00b53f56027804d1fa70b140f54fd185820e123f1c7fd0fc51e163fa87849f9f0044005804e811b0da4330808c9f9b032c1504fcb8fea1c927e4c7d30f661c6239cc7150fce1ce27e3c3f300b93f161e883d708191ede24c86150cfd1b8e3dc87b6811b18fc27686e30d850206040808d00353f0e32081d1054106be1b1866d05c506860d081af00353f0616280b5088a3ee406c83f5006201241d84fbf83b2157a7dec1d10ab13eee230846d08aa258c5c58fb9816a110a7dbc6390c762eba2a8c34706922bda0d4c5230aa106760ce81a90035) (ReplayFast.packedGroup 6 0x1740bd81cd06ee1f4a913c3e50d42121c28d84c4a44b0344911c2690135488607e921f802a080a90ec3b722a9486e034921985ae03f290bc1c70aca078a90ad03b036d484e2e7921183b21562907c01b20f6074c150520d8cc619941ef45a98b521502905c561035148260038011037d08d611a814500bd481e32f9068a40b0d5c874520382de0c9c1c05159806e4562900c6e106ce174c81451ff8c56199c874828706be409c13b51fd8d9e47ee1a6836ea3f317ac2f784e908860a5c36151f78b9a1b1283ac5c90d812dee2f485f708690cd619a907494d703b41714a6996f629ac534856114cd2dee8fb856f0ad22dea8fbcb810aca2df28fac6610d8542a623d90a887f712041fd83dea3e7153c2bb87090f1547c63338202a3df0da436351ed8982132423c867323d71d543e585988ba30f5c2e884f506d21b023a5c73d0e9546ee8dd9016a3d3045c24384c0a3cf0f7426051e5890e03f28f1c10908fa128a8f0cfe70941477e089813f202d477602b80050e29476e1fe814700b54766112805ea287051c8a151d78a1e13121fac3f507614756246815aa38f18bc8e351658b1645928e9c0670541474633390e8a39f3f740cb40878036021c0df414f829e016a8e6c48b0b1e0f7a8e5c4fd0ead472629c8398a38f06cc13b47dd87f200c43ee51c5855619328e1c5330e0d47063c887a0a37f131426086290cc6181a8dec66d06c70d8c36051bb86c203f28dcc3fd029a425283cd079009946de29c9190a36b10f456a51b38e36015a8d8c2a101a243ba8d7c0bd088d46b61c9879b08e546ae1f587548fbb0ebc3ee83b0a3530aec13c5175a2ea015a8d3c42b22e546960c0821d037543c611490f0a347053c0a882a0a343106c222519f890212fa8cec1a50035466e14381569fef0fa47fb519981a21f8a8cbc0110379465606482a0a32700ec15051918afe165a8c7c3e50d3610b4263518d831214ba8c5c2bb01b546260ff8203039a0d7c11b51878e3e1c5a8c2c71d0e4d460e21e917696e3153c5b85181857e07aa8bfc19f003545f604d8631013945ee0a383fd212945e615c8276a2ef0fa42a7839ea2eb416c1ca51738b0a160c30351718312151a8b7c1b7037614fc13c516d8e1215ea8b5c43d074145a688486070b0a0f7a8b3c56d132545961188204a2c7180422143a387d20e8a887c49105c203f2052d10f04f1027e0528009013d4586242848721d1457e2478606a2bb08c481351038d361a2488491030c0d456e09d9120a25f040c897515987f201728abc42900f945562138392a2a70eec8a850a187fe42828a8c5370729453e2148392a29b0d8c33686c6a297149c2ac514980b600cc1505147876a45162098442a2870ff427d514188fa039a7e6c0d31f9944a623d9128874714dc1dd83a2a27f1e143bc513d8a620edc1ca43a3872a153c3bc8785074544ee1af90e8a27344ac0715137882e01c2071c065020a038a89ac66f05c544ce1509131816e02ec00d512f80ca038a896c6750b3544ae39290c4a253140c251512780e2006a892c7e30095448e3e9880d03ce43ba890c113202d447e2fe8444a23b1d743b8479788f61e5a88bc423072543f60bf801a90171d8c40550ed821a015a869c3c709491ff608987fc8d73123435c50c588520e6285bc021222d423e3ef85bea10f11f47ffc06501cd3fde2a783a29fe31f7c3c54fc1819a43b24afc47f20c1203606380cf054120161ff805e8eeb1dd433f47fd80d202723fdc00101d11fde2c59093210e08023fac3f9006e016a3f7c031071244523f3c3ff21891f9612b90d28fc30ff484747dd80563fc22c4c5f30b111f5e2098fc08d730fec35c47bb87f642da391c1030e451ee63188ffe8f670fbc7fb477788da257a0d4c6390351154e31c855285a3093c168464d8c6a193235bc6370d6d1ad631b86b484c309341304265849a09923b6c3fd21f91d8e3bb87628e7f1ddc39f47058fde1c12396c76d0e591e363fb878c8e6f1fdc39b472f8f721cba3d4c7e10f751e7e3fe87fa8ebb1ff43ae4731900a1cc23b5c7b30ed51e763ee880c8f331f743cf40058fce00123cac7e70f3910463fa84108eab1fd43aa47038fea1c0a3c9c7f50fad1e463fa87a88bcf1f942f344118f3210421e4c79307911e3e3c883c88f1b1e3c1e447578f2a0f223aac78d07910a0e3ab82828ea71d5414147058ea60a0a002c70500091c0e3818004a0db18f4836508b8dfa401a82cc64120b141de20d9076a05318fc81450338c8240ca81bc641206d413e375904e9fe718f47f950018c7a40027fac6411fe907c632081f0876b0e241da43ad87120eb235fc63f0d7d1b1e31f86c68d8318fc360441f8716107a32ac63d0ca9193e31e864e8d8b18fc362407184b601c213cc25504f1156e320855a9f7f19047df455f8c82157a2abc6410aad3ef63208fbc8ab319042ac455d8c8215721d7c389075d14be1c6852e9f73190c7dc44418c861102224c6430891110e3218442888f190c223423387fe08ca2fcc5f92115446e1f99094a2331bbc8285027843a409a7dbc6351f6d1f6e3ed87af8fba1eba830c10300ca418402b51178542033c135809aa21312148845115803e444e0c0801aa2230f2c1ea84c08fbf1ecc3ef510f804206ea3f1c02d005e0a822bac57f0b81014e2a7857480a3014400380528ea3)) (q (ReplayFast.packedGroup 6 0x3dd421e83e71f0a3a7406690ef039a1f4c0f38f5922a6082c3bc873b0f0a000c1d04f85a25e109c393877d07253dee6dc8e390056476c7be922b1dbe11fc88d813107e63e0c85190bf1d3a3dec214810d225e44e47e585330f423e1425183e30a023d7a851c01d21454d4e1649054a6a3153c844534f87da0eba9a6c42322514d2e041801a895b12b41ef534987be42ce1c590b28c9f188c327534788f60f9c3aa534589da1b0a8efc48d23bd4d0e2c381fea26b03d489a51cfa39e0e523c7c4790f1d4d062098440a67f059c02651ab88f646aa96bc3ef25ad4cf60b2926ea6770d4432f82cd10161ad20acd32502b2471299cc06901ed43f61c4803b21f945ae1f3916aa66f04340858daea66b02d406b51058cba19fa875d0eb22094cce318809723514cc6306856f265f0acc326530986a24c22996c0bd02b94cae3ad8744a003188c80053298c2e098a993c5eb0ca94c963088260a6470adc990c62b04ed1bce37982c30ca54c7e04780d6a63b023c093531b82464c4298cc61f0c9d4c5e32e9068a62b0d9c36253138cb61ada988c69909894c3e32f86b6a61b18c480e530b857218bc0d6827aa613197c26c86b6a6071894981530786b60e02982c2bd04f14c0e15e8654a6030af431282768ed31da438b50418c62026482050638246418a97fc631097d41e61c4838b24d93f261b2804d009e3f2483c80d1039a0a8297ec6230a954bee35d814909f51f6e2e187db09b94be60f58050a5ef3ff48028050a5eb40147fe804aa5e70cac1c152f1803e099c0f381b6a5df121c90c52ed8d3e181a971c48107de4b8a970c487023a4b82975c2a121e20b4c0fe52e9835e13e2973c2d701ed486e08c921aa5cb00dc00d52e38a1a13ea970c2d701f54aee95d9092a5bf0f6c2eb47e58fca03f296ec2bf07090c3e1b6830ea5b707340f752d987f200dc3fa83af026210ec26f52d78a2a103296ac6f702f54b4e15d8274a5a300c402752cf87b6006a966c21500ad4b2e0349121091e1ab4964d17d085e027286cc00721b14b1e008852d07614b163588bc2a5870fb41e092c180620ec295fc3ed217d4af62938556a5771d3c2eb52b9818614040bc430f8cf20c3a95bc06d027203e295ac2b904e94ace13681b6a563086c81152af83ca05fc0db52ad80ce032405052ab8442161c94a52a98a7e14f430352a782c61fd2952c2ab04c94a8e1f683c2a54319ec2bf8da4a53f093c1a78758a53b0aec04b80d88aa7148c2a950bd89220b6c85e529b87c61a8428d81230b62131429f853d22114a6610e90e0a52f06ec0dc818304de181a94ac18105ae080a949c3e507ba167c26352918a1a1032947c18103f94a361c987a509414a2e02d8179006600d483f5289817a110a943c13b0fe94a161e7840ca50701bc20f44c98992015a940c1470fe949fe2408fe2a4fb0054036895702b5464e01c9192a4f749ec232845f169d2cee2308b3aa4f72d0c2348b46a4f319241df8b68a4ef0f84260527587d20e82939c181037d070629181c0a4e300dc1fc83aea4df0b041c0526d816a111285ed0bd01f949ae00a81bca32f465c02552698a361302933c43d07722d82932c3f300b5498e092809ea4c312d431486a2a4bf13b492ec3690d89389e92e8e270a6638a292ec5370a7239621fac44507ea110a92dc635056a02a43824afd812a021400d4a9d88862582182c17f07b2007c017801a86030c0418282f515f9266e54e925913360b9c4cf5259953a0bac1788a9ea0bf417c02b4aa388860ed254ec99d153a0bf4551525782460cfa4b3c09712cd495605980af0035494e115822f05414946091924f8d32130a926c541043a151a4adc21312b544561ec9114a497109c758524983c2097c0cd5247a0b6015a922c3951fbb3f740cd4f559fb61c6402b4b6f8efa0e524b8c0b9003525b612c81892211259e318827a92b7083c1058f5492af0d941b0909292ab259c4aa896d12ae11544ad496d88ba115c5bb495592ce2dbc4aa846d16e5259e4b8924512ce11a44b6524588de11ac5d4497188a6116422d8970a48707846d351c58c224712920c75b0ff148fe0058202a47b008404d523b80ce026a4b0c9610eee487690e845708a22e4a90ecb8d08c62ea23bbc4670eee11745c451d38042027c04e825523a513267f484a28987130c1e784c89fa70f7407a82049f9302ec058804c9ecf013402781cd1fa533a66748f129ebf0fcc2064f538d621382766c7910ef136967e4805699d333a46d24e91822e1ab2674ce2719d23a447a9917b22360fcc9158f6702623b3423f912f0e4e3f2c3be87a1243a42fc9148f5ea473123409f84f6a45f07440f540e388fa038a916c587040548a621291288f4f0f04206472d8e5a1e9a674cf131c4e33a40898ecd02423d7c23e8f531b4a0074066917b00563d9c0268503247133ae388805699d33c4c9168ce91c4e0fcc84a8da499d33b346758ce9245e3d7c23e8e2707e648a49178f5f0a02059c6d28f53003a00ac0269239876e48de211923587261e94251522f9c4e146c6758ce907e648a66d280cd005643bc0bd805d039a0afc3e94f539b4a3c4c9178e2707e6425409d8ecd020e48a47a9523382764252918c3f31fad48be74881031d9a3c4c916cda51c4e48ae09d911aa45304046758ce9021236947138f5f0a36033401590ef07e6) (ReplayFast.packedGroup 6 0x30b2125c24f049a19cc34a830d06da319a03fc27f000a310c107824f021e015c38c876b061e177c63340058bc609fc5ea824b04a209340028c4b07ca1a84091851b098a130c1ee8421253616c461e853104163f7c1cc40058bc609fc129825117c60e8461891390e4e1c743be800500fe0094616911721450e8613f8be30bc60e8449f8c2d21da461c03f493f822a2f54125825100d2033400e82d5244a026c3f1826d214630f41db873b18a5178e13f8c348743082c9558c3c84ff093c126827f0bc624fc1f98bdd0bbe176c1d08bed1802309c107810706da1da602b876906150e861f98bdd0a36094c127824d22f6446c8528f7d026205140a09033088e1b145ef83a1041e015c38c87110ed63f2c18580e126ed0e8667c8cff074234146788be98a9e1ac421e8bb297bf01545f48107193a32846588cab17be32525f4ccf919fe0e846828cf117bf153c2838ade97bb045c09d90d50d592f6e0c09374927f09fc129824f196e2fcc107911b026224fc64592b320be038249fcbf3214a446c015827f196e083c66683f30bc6121c0a5814d127e066465992991fc603b4419493f9992121c65b8bdb0496042c638801d1f920f042238cbd087a222c7f145e384fe178c2f2872117da302460091390212083c82f47218bca092c8bd911b214a04c40a281410e4231e449f8bd722721c9c3948fcb0e3a1c5c3d0807f00ae3394107822917ba448c63a4bd78056092c5ec8c91003e08a48788fcd1543079c025493f84a6093c67a8c991a3a083c23f905f01d11c8688d8145214a17941f98c6f26f917961f9825304a204ec915805b18123004012810f041e47722f1c27f049e330c65b937b041e015c38c876b061e177c66d427f84a6093c1288bd707ca1a8413f81230bc60fcc85f851b076e131426183dd08f2120c24284210b620e4c3c087791fb63f2c381802500b604c40748ca126ae082c7ec45e38246489a140c62d086909fe5eb86a107ca1254129824b049e09442c88bdb17e63334015911b214a04c45ef8c8b04fe3d540708cb30e4e161c00f877d0b6244f47e4427f86ca2fcc5ed82e5050209fc2f285e304960944126810100aa040c638801d1f920edc39d8cb304da0d0c9578aa10d021ffc39080c5127e0b048ca4bdfa23600ac1f9811d090e053474e84c519921084280851919b619241df83930efe1e64238843b087a32f41e083ae97af094c1258251049a3d649bf83f317be2f5c5f68bd32272042439387290e3a001438b807f004a015c5f48fc700b60914105811f02822fe413690f106ee26f25ebcbdf1eb24dfc1f9917b223642940988145028231bc63c8ce117ae44e429887270efa108c1cc4bd7a23605048528ce122721c9c7e5871d0f4201fc672824b24e606041148bd725e24baa672d17b269a3392670c24b17b24e0c6484c7984a6093c128820b1eaa015c6978ca10e223f2c0744c6f8056092c1288055021a04246378bd91942428c06683b721de1cec0e68c9103ce45225efcf5926fe094c1278d2118123264015917b2236429468e8131028211fc074872b0e4e3f6c3be8bdf18f24e0489e90a297bf2f7c12582511eaa33849c1c18125e243c29c0c25100aa31e47ec927319c14dfe7ac8115027646da7acc24b17b6330c5f9802b223642949bf8c8b1eb244e400e87271f921df488bc3b7222d4dfe5f990a522363334128814b26fe3d549558cb29eab082c7aa8fd8a6ff2f6c1258101021a31c4034922521e14df667a8107193131e664c810318f14dee0878cb6a6f301a408c802104da028a9bbc36d19614dd6101913b03fd46de2c391b6a4e700841369272a6e70f3c1ee85b0a16f04f487e90b6a6e3192423b536f87fa051c02f44ff888a13fa9b6c26703714dae03480fea6d318bc13b53678bd617ec2a351498fa645229b2c643017a0a820ccc2151eaa06629b1c3e50d42048c8384d2f9a4211ec697536187760e529afc0c921dd4b2e05880d6a543044c965527d84324a823f0c7f50fc1496693e815486030c0492c47d78c861f5a0acc2ab02b14bee28b92fa8eef030c3bb5225803a4892901c2b7240536e610f8db8a67b0d6c99e52ad803a4ab2992c2ab26494abe00f92aea61f0d4498752a58c224a9294ac21b2529494628e9250a3ff0c748ff520786a2481a11ac3ff04691ae609f86b8a10f04148435041864e4102991c32926454a662c392988de31bc4836518d8b1a46324b3c2bb12cd0cd63158334a6bb02d482e50778c8641da9adc6210ca14d662c385b0a6af092c6488bd92551029605281b8a6ab0e241ef52ff87763fda288c3ef0b0e14441f2824f049a49fc27d81af10724a64457812104fa1a6c97f52b3820e32da90fc487022e13128c2c359046d3e0e23d84de9eb331c4645810d1f0646147ac51b785ae487c07b51418f22138203fc42900fd3d4e2828f52a27304247c1512f88460ee41c9419984a2093429b82150331425e31785408ffb007406687fc9f07094c12791409efb0fb41e090be8a4f149c7de407f84a60934086807e9ef714442604f7580424aca7acc253049a10a403f4f278236425a76fc20d236d3a76243811d098d0b5608a82d49c7304fc246811501f136e62c382d30401342e1d08f269a13153c2df43a19f0636e46858d091c7200ac88d90a523b648ac0988f7d1dbe11fc7bd83b70782))) (q (q (ReplayFast.packedGroup 6 0x4e1a346c68d25d94f8e18b80fca06317cc81853e18582035a9efc0ff025942a68548e12a7bb10ac035809ca1830f9486047038e0635f40818d6aa16f048485b53dba026180421a51d5a3aa03f29ecc42708463a929ebd01515d14dc6284937093cf262c4f3856913d14f562058960a7a70d940bb52b9a29e1dfc7f3871f08520e84032918702624ae403e534f80620f049a753d185360a2406b406f80de03f29e7d20f03ae0a8292bc10b1c1d431e243812305ae495c07e868d0d3e005403790c704054d5601883c1214547c68f89374a5474a8c9aa83c29ef712040908f7aa153043c707493f821e24fc33c90a8a79b10f49e5c5070d622eb29e4c3dd098d4f1e0c28204a1ff143487f53c580d2044c04d53c39e6e042476153c1891a486a9dfc0c922494ef635083e50b614eee2fb842e8e4b1a843925199803a013c8cc8050a7730b2406b537b84b64dea968c3c125a14bbe08e92ee8b2b19cc2ca53b7887a3d0a939c25524e535266a38d490fa54ed612b825904094ece2bf91c29d573aac0818ef698f34e7c63c53b1877e4ec41db8eb50772428c0188f98a7630efc6ee53af877e3e9a6e2c3b91b89416e876905b21894eb61df83b91f114eae1df83b91b7d4ea6008800b00994e9e31791a8a74b1cb425343c987924e8e7f384a699f333e41ca4c13982a304c15053a18a360f84262539f8a7214cc674539d8a360f8409084c48b2b15fc2ca539b802a002c05151218a7233e47f250b7890e4adc0908021090e448403490b6a73304fc08a82d721754e5e0bd80b102ed4e5621e8f82a7270f2c27b5391a25e043c9235025819a409293ec10f24f94e3e1dc8dbaa71b108c6e7538b897e131421081010bc54e262118e7ea70f121c08e84c4a70b00747e450e38ece00dc1c4801d20f63f2601590a51f92446a686c7671a1942e610290b921c5467e1f0850d233d33ae081922719d5493e092924ea70715fc7f753618a664d829c0c3bb26a13a760338e9ca6ff04842614da5821a19d46d2419987ce06629bec38d0306006a9bdc25501414dde0ec855ca6d7121c07f53578246130a959ceb102063bfa949c13b23b949ce15b82a0a44f0fac0cc51eb80d610ba8eed29505ae04541ee80faa3af461c39680e2a33b453c3d29186a32b016c007809b056e05ca8c3c47d08520414251516984d6027a89ec23126dd44e6321863f09f11e363c687d88fcf04ec16b87e6a24708140ff8223222f0c4c18f817aa0531b9481450f9887a23e287ac34303ea0cf286bd33304f218ac26150ad8716105c00d4aa1803e034c550508f839a07aa82fc35906fd411e2fb80709fbf15fc8d54f598afe0fa43aa4f558afe0fa43c64f138dfe0e0a75ec35d0d893a7603481569cf704c42704d2f8902475a690c57f0b3134760c0821b04ce06fa2ebc3ff0c7e1904118858b0bad1c1e1f4870681d3005403180e89933034464c47078a9e14cc2bf83950e0e42243c08239211d34162bf8ccc99ff10bc0504cf98f0213f42cd4cf58a72473a678c6010a81339629c85331e25338617f815899b701b400d4ccd8a7208343834cc984aa09640de4cc3834e0ae41988274997b15f42cc4cb784aa09642f88603196715040de4cb1852a055a655c1e703ca0a82650c11901f9327605882a0993309ac91e4c918302324264ac36106790f5e00d806721e103c602e83d307ae0ff400d820500b202dc0784c9184363dd2645c21b213931ee357857498f315fc3834c4b803e079c6254c75843649ca3b3c3f90ecd31c610890f498df0ff40a690d681d343e40744c518afe47aa625c26b036d310e246936a984f14e41068596981346fc1ef47efa0ee1fba600c23122b103c61b080f102ad2fce84a8fc921592fb6015801f20f52f8e015803707851c8e3918be3021a3af25f1c7231cc92f7e0da919c97af095412c81be97ab04bc9b5812a894b0424252893f9fd2015a0a7c033029d129623e810909491d9e32086430ecb00dc1da472587ca4a4c2d847218e42043c0868e7a8e433c740858e7e8e07041c0858d648bcb042c21385e380ae416c1c9451188fa11ec6c143a1a29e1c94071430d9f7218147e6430b8846109c63d427f819a43ba129d14f20b643b2128cf35021a3a0a125c3e522d1066623f8754832b096c12b80fc81cf02dc058923c81c33c3c0848eb6800b0934128824f000a081c0708c3501ce310c5f1819900ae1c647ed876b0616091c0ca821d1879066662183e30202043c083810b189630c4616851b090e3c9c03480cd003a131409e809b02f61a5482340e187e606641f28005040e094c127825104962f7485f83b70b5e0c3408080570e223f2c38180251f8e016c1b281310282038413f430d87e642fc1db8bdd0a36094c127825109861314210847907261de47e58703004a3f1c02d836502620504074827f97da328439d8bd6849700141038251199a087465983bf0e75066600282070332039c39085e5181230045f6810f20be44e20ccc005198633340738cb726f6066410e8cb281cf087c002407f87fa053402d400584a6093c13f85e3000a310c107807f1896092c618810700ae1c447e580e701c211e423f81310a223142125c27f17c6178c03f8c4b0a360f8c0028c43041e094c1288117090e1314260824b08421d943b3876b0e061df438c80250726015c1db810b2146) (ReplayFast.packedGroup 6 0xac01784530bba4bdc3dd87e3160617a42fa91a919651eee1ac83650f76111c53283b29607007c65b87e30bd217d42a0908088bf117c22684651751114e11b835906ca0d7c0bb820301fe086c096430b861645ec59e802d01960334203819507c60f84819854508620e1c58184450bde152c5c6939f08a629a45b48ce8971b2e6c5b28469171d2da67d18eb11f2a082c1294b678ba60d9c3604b03879e0f2c27a83b30dce3ff2532ca7f048e0cea229c3bf1f290c2e01680d3019603340ca83e307c2114c18584270846333463e925288a70f8c2a28195206600b40658447167a0f84066843101a6101c1d9863d2606152c2f8860908a60b948788b6114ca2d9c0e38b0296c30ee41df8e3e960729945b28b67160615940c88a27854e1d2a229c22312b6289c56543b38766114c5b084691719114e229845516d13a36004800f009d333621393d908463a9c2bf8ccc944f2b242298abc9447288c5148453144d333674f8e8d17330ee46664b3d805a034c84744398416084c7b043b397122d8c22c8b92805b0ecc2038051275206541f083cf07962cf42ee85d31732428c00e800f005600b421c90b520fa13d491f87fd013a057408f909ea47f26fc4de8caa88730f3c1e5908f08720ae427a905d01412e662038051032a0ecc1f183e1173241f414581e7057e111c0bd917b020248fc10582131c5148fe713838727dd41f63218051211e007c026802d0fc6324e30284449733101c0288b3d0bba40144aa44398766101c1e8908f05160afc21c817b02ba03b408a944304052cf60ca83b3080e01440e6823722f6446c0158141088e013400f908f058e25522acc5670ada2e621d9c35906ca05e20cad2c30c820f041e58031075e065400f90b5009a013c83e80cb07660d941b38409079e0f2c59e42df8c023ee20cac559258607641e0819500a2102416f85cf06ca08da19ecfa71d6a500c7d8430d86ca4d920cac1950ab24b0c0ec864107820f2c01883af26aa0f8c1f080d3247e49ec28f851519260c347dc835f0bde17f413d86a3067a088a93dc1d90b9e08dc1ac93d2a47f07641e783cb02be05b42e7823706ce2cf627d8fb90c02484a59dc6cb0da22d4219dd27b16762cf20cac3c100620f440ca9447052e0a1c1ac836506be0cec0b682df247e013a19dc3c1079600c41d7935507c60f841e7804d02f2002428f851501fe110c09685ef0bfa09ec19d54478ab24b0c0ec85cf046d0b7e21c908e832b065416f4f67857e417a0cac3cf032a0d941af80fa832b0f3c0ca92b72586076432083c105423f3402882bf081205ea16fc55925860f4416f85cf2586076411b82d31ece080a16fc55907a24b0c0ec86410782505416f83591f9a460402842dfa5860f04a0a81d90c823d9c9ba820305be3f34028817302f607ac28a90729ecf0f04018800b1ecd156696181d907820f2c01883af22f6446c0a084430c0208c42ac53efa7de015aa22c20b1c51510e0e681eb04460a1c1f185db1ebe08daa20c01d2541458e938803707e60ec43fa8fc7017a458c909543f86ee05ea2eac05b00be001c0eb880d232a4522295c5d503b214aa766c43d0a0644bc7668f8299431244650543d8b0e16342a1543b83ea017aa1cc57f18e14a461f792909d2304fc74854378c461952a1ac7f51ebe13ac93843d783020f5aa19c6fd20a94eee0ea801a99c31b646704c9382e20b0499a474b84c21d2c0f14265855201e41324b07886201a464c89bf137a400c00f87e3160e025c06482a1195605fc0de801b0c5a42ca583c43100d226fc4de900322fa42cc88949bf8bd24eea4dec6050be210ba4ddc1091925266e083810b1bc50c064f78b2105e22c1a177c99b06020bbc4dd82e913790bbe17d82ef137d2a5e010826d037d02ce05880b300b5291e54b8a390476291a54bc23f04862a5a2c1c5830a5d022605b80eb011244daa18c05d06ca016aa17c65f0599336e00f81bb057232ac3f18cda8837106c05c8070a85b188c82a433b8d460ceaa15c257253150a601b83f90761509e12b825b0276044c07b54258be2181412a825b085e028a7f0c01d1fc1508e3509356a843000c7ec541f8442507a972c25904b60e249725413822e504a9bdc0cd26f54ed62c393b4a83f095c12a86a102460d02a0ec25904ae4592a0dc25904b65066021803f0035505e10f922d84b2095c916541585220a3c12c825703fa080c2c58236894f0f1c2534c6f891a31baa09c4870329504600e907a8dbf192436f4ca180d20b6c650540fa28a131a295c52b0ab107c60f892bd0a5a06ea86bc2bb21ad4fbe9f78714a7d30f949f4540d8f121ebc26e4c43829a310aa05c069194150268d987d4a80f192421e8ba8a2e745cc9de540588aa15e2a01c10d21da3fa4914540187d21ac4283843d09c54ffe03886010aad4b1632492c4a3070ef48c153fd8a6a2b9a9fdc8810322223a9fcc5fd0d494fde05a8446990b1f643bd83949907321464182a0a7eb14dc7d1414f87fa053a9f9c5f50a8d4fc629b9350a7df1df41cc4ae795ce28ec2b48ae89fbb454429b8fdca6bf040c76a45a58d121a6c2d29348954718142fc8aa29cd339a4083810f1cd946c69af91b0a7db334c66a82a0a7cf12041f2850f27cd4e262139388a7d702c40ab53e98d424e1a9f3c69527153e561dc8f94a7cb13ac22152ed8d32)) (q (ReplayFast.packedGroup 6 0x43ec50b830905ea296a545c9890ade276a534ca8b14d12f1e13c85ef00e12a2e54585630ae215b45484a8b9516159c2b58a8c95172a2c2b98bc69793280c2b28992976f2f2c5e486cd176d405e8ea80f693df07544f74f2787b6006410241b186ae06c496982bb04ee17a493985eb030a4814047837d06fe059480b83d907ba4cfc0eb81ff0bbe088a4f8c49f093a23ea4f7c1db267d03c60c2803501e106c615d835703620df24c0ccc7021e32ea0d8d33302e205940d88f27019a020c049816b0302506c4c089ef21fa447ca20810f020e43ec80b83d9275227c499f511fa3be4ba488f9204a5d3477c9745441a8360b2c1b5825d0ed2083ca0d53a987b20f7499f81d7204527be1ab9273227230424c0d41b266605c40b281b11e4e03340b583570302132c4c089ef12f6043c9d4942f981a49ca9d4c97b020e043c9d489f100aa285a4f8c27304aa06cc4f853a9a67e0f649d449f1853a076c4f8866f2753405c6c049f1a40a405c8c6915e93df1bac3a74981836205ac0b283570c864ea4939497b92f626044f784db13f5260626c84d513e125ee4be897b09a62602a0dc165036203341ab8c0324e649946aa54098c922f02932c03524c93c9e793937f060b199c90241b1857609e42f4825506ae05c40b2816b060a436c0fa81b1034e49cc2f6818101b21f8c0ee92d127a717742ab43a5874a1112182c357057609e42f585e9240a18bc0c08255060a005c66d80d8860b05940b582bb04f20d5c2f492730bd6481407c830501b14ede4d189a9093226829d4c093010643f422485fd0832405c902534b97be4da299fc0932695073e0e7933ea7231d6c7a8537ba4220ed29a4c0cd288133f61c483f919fa1fd2971c5df075d1f862868481028e4dbc97187e12402467a7f8c1a71fe14cfe0e5801aa5cb19a435f4725824a1c9295cc4230a1248d294dc43d0a0e11c284fc539213d4a5e0879174a523073411b527ba8124e0a923c10525711aee35d836509f5479e1e891e6a4831fd402d8033088d48769db8f30a397161c10051bf8cde4dd25a8c38907852c2658482e716a146ee27591aea36f18042fd849299cb33948c38f44a36717ac2fd8548a34302c42768156a1a30fcc8688fc6a2f30e248bc51878a6614dc78a517987da0f7a1d5d07700360eac05f8446a24f064467451138d12167c34d93489a074d5468150e38a9e242a870c35b06fd407e0328103203e0e4a85ad28120fb0ff40a3814f26de145483e844520dd427e10b93ee8e5b3ffc396918697b7161c5ed5095882e105407e507d8bfa12245b384faa0df13dc27c848b16cd19f632e867d20af49048344ce18ade06446704ff185724c82186c1cd06193fae12a82b905413dfe152906f23f50b8617090b8943b184482b91c4942f285c56a8a1909b62b9250bcf7f142e134c50e4f7f89aa136456d4f7984260eba59dc6d316753dde1dd93b29ee70f048714f6f843e46da3bbc77724391f7697287dc8c3b01a48dd42658c3a09927a8c351285d3c8e00e937a9db70f849484c89817a322205cc0b923411f6e1f587da9d37088494d4cc999924a5a043c021010d38de1ee91be9b6b19a41ef43af875e3c8a681c3c12709340603491bb160d0ebe71b83af1ef23dfc1df8db52456446c8bd8edb026201b41d08e9b26aa3dcc5eec3e71d990ebe1f98d031a0242fc5ee83b71db636d488d917b026201b41d7847f1f0a3a6a78fc4471daf10f45b8c3bd16e13a660d3809a9c670ffc1198235229136c63c892d899fb44d41ef4cfb8afe472c8c846ad8c02150a036cf1f1c6636c488d813100561ab41f98cfb076e1034280806d1eee48ac8518ed723ae3a6267dcdb11e3e38cc852911b06ca04c40368f7719fa33ec91581411dae0e8474c935504fe3dbc655912f02123d443c1820b2365065e10681968d5b36c478f8b39214a38ca036cf1f1b621ab474c806d1dae040c67e8cfb1fd60edc8aa87831c661c6c1f99095214a00ac02b814121e2082c5508f509fd73c7c28d83e11ebe38ca7cac3e11d430fcc850858b0462004400983df00be44d484946ad9e3e33f467d8e331b620ebe1f9851b019a425485290ef204a05040a282bf1956423a036cea11e3d00e601c806d075e02f43564ea19c6633361f98bdc9967067c8bc4c8989d6451263ec21b21c131de55e8ac5089e2afa5c6c25505721f4a5b5c67509492da688d802b267d2cf6066811f02e52ce6204802c962304347f590ec960740ec04d4a65821e4b32511c20f27211eee9b08213248d114e55090f087973fc419dc54f0afe0fa42df430b8656065618a8202805b114c016803f0616007c1f080cd0862032c0618407032a0f3c1e5833b06b20d941b3835f286205dc27d8101088e1eec00a8063070e0ecc511901922324c0c0df8207043629949d68b6d16c62ce45888b6b09b20bb47bb4a6594ca015c38a87170efa3f9c897934d1d41299603e871f0e2e015a3ddc3cd22250cee01683cd08a6506c0e6803f0616007c06580cd1f9a17dc19d85dd046e48ac0c09126867700b40668453079a506c0e68fcd080e0f84218863d0c860ecc2fb80cb01a600fc185801f14ca0cec3dd83d1079a060494a912686770b941b6905f067529962138c888f77109c63b4453832a0c2c00f83e1005a033421880d30196101c1f183d1079e32dc7e78e8d009e) (ReplayFast.packedGroup 6 0x287c3758b1f061313641aa931283470be488241339422294c1a780df05f2197482b910480870aec01e829506fe1b241be816b02ca05c40d893330086068c1848133138225e44f189e91316182c99787e910064c2437589ec82670aec01e829506fa05ac0b883090346010c1bf8165038606c437586c92666270c339931d049e19741d3897d13ee27ec4c6834f0c6a0acc99787e90eb6200c38781330d6d0e9e24c846112fe282c26c930910121b8c285430983460aec01e829506fa05ac0b8837f26661bdc20f41a3857600f414a86fd06fd010e9818043057600f414a837d02d605c499982f71406430418483a708c2262a021c2bb007a0a541bf837d02d605940b8829d03624ccc3179369034a471c0da827901064c0c87e86eb0dee25eca2481db1312100402189e700da111424484fa808727644e3403da6062f2c8428bc722ce068c01e82bb03d6403c021803f009206b40cf8273075215b4424801a8753211400d4273907a006a01ec273034642148b38bcb13760d6c14c93a92666095478984c3007a15c486089d705ee201402c8309074e26544c586d70932393c83f8e12874f15bc11f89b4861326dc11f899285ef0bdc5e489fe85ef0bdc4c7856113210bde2b4856f13f900f6842916704e64ccc78984c303462f1c5e589bb06b60a649d4911f03620aec8e3858307521edc020840100be00f41d389e7138e0c242b489c5140a0bdc4d247b7857618bc13c9369034a4ccca2445a987a64b7a1d4d03707120ea49a545838c5e068c84291671796262481e85db229509ce3db9049034642148b38bc7179626ec1ad829927524ccc37b838304e640fc2d3866524ee1aa2139c2bb019a07bc2b889d716a2024c15d93210c564ccc12a8583080e100490686a68347068c37b81a30f6e412404982bb264218ac8429167178e2f2c4dd835b05324ea488f933304aa0e0c06685830d521a9c1f186650cc645e44bd82728b070f842609111081a121488485a90d4a4df40c188050b051ede0b886f9070509ce35486a70b3e16b433292a325ae37420d1c9990362447c9d489bb210a1edc7898bc704e626740d180cd0446177c1c1441f883e27aa4cec999210a459c9998f1309862f2c4dd835b2752447c0d882bb01ae0dd44e189af1366107e4fc8461141109ce4dd82bb01b60dd484291672666130c5e5835b2752447c0d889c3083e26bc4d98a0883474ccc14c81a3289200c4139441fa10a459c99984c3179626ec1ad93a9223e06c415d80db06ea26bc23089b313f109ce13981a326660a6412a899d040a42e41ee841e933b0d6c93693f708320fbc27d497b89964fdc4bd499985761894a19413382660b423dbc1b127522f2c8429167223e1edc4d6823b266606c45e5908522ce447c9d487b713aa26644e384611e26268a3dbd333251e4c044d489a1135626744d3865d0d96342c9c887f90f6e26e2980d1cb1ef1266698082bb0c4a09e44198999047e260c0cf933f007e07ba947d28f2601271e4e38a0905ee269a4dcc6ff134526b64d689b905ee266298ec60f0c2a28228b3c16b263926ce81d944d13f626cc4fb86cb1a160bdc11f89a322ce2632a26c461093225fc50586cd09b2393c9b78fa0935f278c4d789eb13da1b3468589d5047e262c8b3c1a703d543ee36b86cd1415276e2b889d6931326244ed4571a1f615c48b350fb93fe15cc4c7508593760d6c0d882bb210a0f7487d80faa10b0aec87d90848ab7156c5344a8b890e12fa4ebca8b13ad43064fb89f30ade2632842d3a9036226ec1ad9339210a4b4a5e5cbcb1e2705c47894bcb820226ec1ad93a903624ccc15d90c117964ce487584c323ce4214990544ba896126c24e8b9ca8972e3c24f8bb8a89309cc041809304aa4cfc9be83d907b641e49654bcba1822f2a86bc10121ae42ec4c350c193760d6c9d481b12182040467b80f701f600541ee8204a18326ec1ba810106b60a649d481b1267203348609443a886511e6c081071b5d510e066810f021235f2a20cb951782113c5d5541b94e2127c54353c99dde192477a50c182024ccc15d8255098618ac99090c10306442493b50c182024ccc888805f2666444473491e7098643042429276a1830aec990862b019a4ccc12a86a507ca430499f8483221200f4954852f075210324ddd3a9223e06c499982bb06fa49cc0b8816502d617a413b8279267203340c0820526d6479c4dd53a983624ccc15d835906fa49cc0b8816502d617a413c80cd06b249cc2f482792672417c88f936b13761bdc261536ba272190c4bd8c10978f0aec0418bc682a705940a94a0d8da228329afc9f713f21b2c4fd49c39382271c23089c2a63f094c7574cf78202435c4c3417f82fe06ea4ddd31f137633da98fc10f020e326a734c3cd07b213024c3c9871cd204349af52e98106035a4facfcf03f927761e893c893ab26844e082f713d5274e4e989dd093227520a9c35b02a516a6261903f0bf612142d484c093cf13e44bd806c93b3279c23089f50ad226324c4c9890ace15cc4c84989931215a44ec52cb883e19c430351d58b4e150288fc63f06ba49ca80bc1652595201602083a9007a20142ae4a0386b219040ec927282a7405c0a949db93b6264c2b58a02a1f705ac98f4bcb8576035a52dc12f26d6049a4c3c10b1cd10c261848987132a0bdc4c1430989f2)))) (q (q (q (ReplayFast.packedGroup 6 0xa647e444999c1a386470e8df9042e2daa0d1c0d502e200fc15d8d9302e2384c01583f32862068a06ac03d064a0354981804109322b0c566846515d1126601e832501aa4c0c020849915822af42308ac4893300f419280d526060e3c5658469159d03569818041007a0c9c19480d5008601544e98055071e278c23489e881ab010401f83a7007a0c9412a84390932084c6e58f370aa60dc46554041807a0c9418882bb008218f4312905506f20dcc06b80d524e6020c02c4499842634a20fed2651ab1035615d8093008a0352021d44b008501663b1818503ae07f2020c03f074e00f4192832706220ca415d84d502e2059402080d904da4ce402c8439048607b424c40598362160c02c8a19142a118450d4583954e2a942308aaa83634edc0d8860f15c506c624f849d159501666c080df1342269c23089a2808300f40248045210200f419284d5019a0104022804906e205940b88583007e0e9c193831106520aec12a827b0bd217bc2f58fcd00b2280c0d88439048612662fd86ed093a12644c545fb94ee2a1c24d899483630334020804500920edc37185fb276e01c407d90bb1f7243dc50b931f0362186430746e3a4ca389c5738e4880b3016440086e30d8642ec03885fb148e393c40286d70ffd201651e823f1531200621c823b0486291c4c2849d14991b8e3718a471c9e18643ffca3f047e2a6a30cc6d70d9a2bc226ac583007e00f4192832706220ca417282bb01b60e140248041068a0d6c1ae835900b21ffc11d8243149e29145078985149a29245218a4b0c321b2c2c984d48fff384c20586e3a76e1b8c5234583807e0e9c01e82bb06f2035c06d80930106012402086ff064a0c9c136837306f20c4419485830ec649ca3dbd40b1942457a3b1c185259e080a376d41b131917ee9db85fb0dc71274307c49b15a117ee523888d241d160e668864105ee160ca258cd50a6a32d22c1c6411a52338c10593fc8ae30f6400d403f8b0605c415d92e9007d061e243848300e100fe2c1803d064e0ca401f850d07c23ee420c940e807f160c15d803f053205c428c8384807f160c0b88571007a0c9c194803f06ba1bb428683e121ee131a01fc03d0b0605c415d803f04e2035a01fc03d06520c9c2c181710ae21b8c4ee832506220aec12a860f007e09ec049818706b208020c3c38d04aa49cc3f18187003500fe2fd838d0c02007c01f8cc88dc7160c33ec1712315183e88492ca8b0700f4193832909864a7401e83270652130c4b38325003e160c0bfc1e502fd160e01e83270652130c04b82550b060dc45bd8fcc8b0700f419383290ae2130a01fc01f007e45fa2b8c2bb012e035a2b6c26d01ad154e00f90d9009d135606f867c883f2b3c1218a74875304240818ea8874f00f4192832907c64d620e7c3cd07b616c20d8d41b2882127c1218aca834705c437f8384808728044f2849913e500f615d81b1007a0a541be817102ca05ac02181a3039e4b4c0f280d8839f4ccc261809301064ce406693032886073c17ac83f1086118442441a3807a0aec14a81338dee0dfa021c2bb007a0a541bf86f700860aec01e829506fa05ac0b2817103624ccc26181330c4a09e499c80cd288504ce15d803d052a0df40b881b10266068c17a8b2b08c22cda17ac043057600f414a837d02ca05c40d882f51652234c52c823f15ee075c0e9933f04f2112c2f78b2321ae3ee217ac043057600f414a837d02e206c417a846114a90bd615d803d052a0dfc364837d02ca05c40e181b105ea11844668243047e2a9c57a91c70dd6280c0eb81d3164a2cb4593933f0ade4cc41aa82790fd217bc3df880321ae154c989839b09b6112459042f588c228820d1c133057600f414a837d02d605c499984c300860dfc364816505ea127c30a82f90cba068c3ff87f90fda1d6c1d382790c5e0b3c1d4846114264cc451743a980860aec01e829506fa05940b8837f0dd633dc51a80dd240d0b3e1a782ce874f03346d742f5849e04cc15d803d052a0dfc364837d02ca05c40e182f517822a1c48c8a310c6a183c159834f074e27bc5de8569265e1fa43f887bf0e1e1cf40568bab075209dc0c581e2875317bc317844517720e6c2a943a785660aec9698279031618bc5dc856f26621fc439e81e285eb04cc15d803d052a0df40b282f508c228ca17ac0430266037c0d882bb007a0a541be816502d605c499984c309360bd499c80cd1b010bd60d882bb007a0a541be816502d605c499984c306fe09e42f78cf7093603dc07d90bb001e0f5402d8e4709b213547dc86eb176904ce02182bb007a0a541bf86c906fa05940b881b1266604cc5ca8b9f163a28b453b80df074e0bd456891c7173a4cc43f4880326121bac5d143a78d921bac5d193091016481a099c2bb007a0a541be816b02e24ccc261804306fe1b240b281b1026629c45c98a29162a182c1a780df05f21974834875f0ec6090c3f6880115964cc40d191c7289504ce02182bb007a0a541bf86c906fa05ac0b281b1266612740998a2b16360d3c06f82f90cba41a476a87632672200413c8609034504ce021849d057600f414a837f0d920df40b28171053a06c4999860b02660e9c2b7856907520be46d780cd04f217bc31790d71f750ea699982bb11922c5c58c862f13de09e21d3c60b093a1b240b2932f0fd21fac401879f0346) (ReplayFast.packedGroup 6 0x161c91685b1277a1a2434d8f0b197642cc0c0929923e20b746c7801f19b606fa029cec100a6081c6478c8d0416084c1078d791d6e3b0c75c8df90302007c8ae9299204e4bc47e4911b1d8a0b4c114936523460f041b28ebf1d7607c421e90e280a73b041df8d791bf2014c7618ec1214a08c49d98ec480a737e476083bf00a50e8ea18815680a73b046478c8d00a6087410f8eb71d72078429b91511fba473c3bc825f000635e43c28e65214a340c75d823125fe3b12029c58707c6014c2d885db1d8a0e8c94c818123fe06fc00f8d788747014c7608eb703c214dc8448a3b0a9a153c2ff81ec80a70e8c7608d791bf200ac1e08ebb00a63b0c7bb857080a7014c2ed8ec480a714c41d183b7072a1e0c38d80571af20f0475d8df907e600aca1887790f0a1e0438490a51d82323c646854f2306014c8448ebf0c92077c1148ec723624f9c39143a38a623b042aa8eb70a8a07842fd91cf1bf235e400185db214a3b147fa83a30bff4b0c75d45fb877e3b022aacd79191e323400f8fc91bf10ec62839406807700ec2aa83b08be311ec89686750a0a47843e845bba2da1e022c1c10908fa48d22b8d0a11d8912e6a1a916287af00841eb44ad897212b22b6c49d0eea47f21b2c3652265154e1b28c9c8a87185c17f826089ab188c9a94499891613d220dc01d00990e9e312930486e7189415e827a817f02fc4b8428f8646474212dc4b5085d0966148828503de32da0d1c5371475020e0418207245a020c1038291050a096412b8213041633b4a0a820303460f6c5f681ee8347180c2f882550a8206e20a9c0ef02ad024e2b291268107054c04985f9074e4b0ca14840b0105054e14281530bbe096c2f89055012617e4148825703464a6491681eb0b56333c5348bf5003a17c4302829308160114222843512c1068e142828f02a6177c12d83850be241542ff80930d820e9c3018373005650ac2a3907b245a505c20d85af0346351c29b8cee86e72fd412dc153050a17c42ef9055074e0a4412b825b06e607bc94c86030be20a4414782850526151c2ad8c1286e70fcc1f1840d05220a1488d942b02ce4be212dc3a702a60a142f885df20aa0f8c3018291051e0964302825504b6102c1b983c3223600ac915942b03d6151c916941704fe16bc1bf8435093241ec2b8804b083612fc0af8987106e2124418884b19c220ea24cc5f10c0a10d414980451539020e142829102a607bc2f885df20aa0a3c2ff80930d82095c94c922d282e020c2d7837f185210ce52f90f30d9e1b6436d8bc286e7177c83e4153874e054c1b98c1905220a3c1428293223648ac8bd8131194e34d44af8c8304fe3c8c0fe81eb024248fa1b9c15305220a3c142829327d9054e1d380930bf2054ca148499076e335c9d98cce82a7024c0a98cd706e6333a0a9c2930c0a111421983a70126180c2f8851f02a6350c6108d17223600ac915917b026215046568d390a6610f44af89092822321a0a9c3a70afe054c88d90a5005a48ac8bd81311ebe0edc9d98d11194634c41f48ecd19d6348c63f812103f9054e1f98291051e0a141498c13180a15fc2a783e902a6165c3e587850f263d648c185bb08f2303c357908289330fcc149803725022a8a219c0930bc1068e0d188e311ca107e36588e688370a4414288df048e07ac43b43a7874e2f949618c5505220a3c049823718c6311c9da8f7718b90e9e04985f886e73ddc65f42998afe2e620fec25504b63f820d8c49d0cfd068e1b68cb882a70a441478285052614cc60940938bb6024c2ed81b102a6507462a41538be21774301941d034630fc10d854102a631a20d8c2850be2177482a85db0b66180c148825904ae062c0f58543273e068c1119093283a0b942e785d318aa06c452b8b2f0ad22cc20d8ca69081607845468a81151e1b4499d41a3a83a50520a9cc450a66054a0bfc567123d054e2ff85f1051e0a1412b825505ca19dc1bf86a516aa2c2c1738b3281b7102c5b94093a83a3172041c291051e0a141498c1303c22fea02cc4f306d202f436185fd089100fe1a980a90e1d00f601f82bb01b600fc94e803d06e205940bf8153064a0c9c19481a30362015402c863f26d5016601e8325007e0dc415d80d90106024c188805924e5068e0fe942e82ff00fc0a9803d064e0ca494e84c2807f054c01f803d064e0ca415d825502fe0dc4066902f0346130c14c8b7b0fc50a66261862f086a0e2c20b8bde834705fc06684310346095415d803d06220c9c0bf816506e2033401f902f034a06d4981815305324c2c53f42998c8641e43f1801b20ee42ec20d41a3807a0ca419383252606054c0bf837902ca090c0d8803f019a4c2c88d8e4f1c9219241c3841e82ff00f415d856d007a05fc1b9803f0c5e0aec12a829903464fcc3f14299871a151a0d1c2bb007e40bc04180930c5e45c400d417f857600f42b6803f0c5e00f4192831105760104a1e820082a700fc15d81710dfe054c0d68385052a07aa0a9c1710576036c205803d064a0aec0b886ff00820c444fa404186b20e1201fc041253a00f4192804112ce035404b8631007e05fc0a9927282ff00f4020809705760dc406b41538bee10ca06ac01f02fd010606a81710576035c06a81710082068c049867d04aa0aec01e808304da0a6437f8311064e054c99c8501074e126214cc6ff070a)) (q (ReplayFast.packedGroup 6 0x15b477d83b11e11191e2ae903303b63f1a2b6c54f0c8e362c77e856d2235191e3248bcd179e1b345dd456d8a9e10f45d98baf174e2ec436686b30c8e192c236856d12d605945a647b79afa37f41d78f7d214a446c8bd85db0bbe3b4c76c9033262a46bc0368edd17d2342a3bac21b21351d8e3508e9b07ba4e8239ad109181111d6324850708e91a7635086990bc11a0e3f08ef68ccb2f0c5e286d916a5198e93086650cc6102420183de883f107c55c86cb156d107e36986cf15dd09765798abb0db22bc2108c48f2551073e00b800d071a0f341ec83db039e1d8c12e8531042203841ca87830e36015c08085450a82404c3178627098e028c94a87228423383c0d68383039e3864108825d0a621d8c0d683d9079a4a5c70985190dee4e2a12ec1ad001a004c12e868306fa42ac15f804b1aa109760e78e190ec609747068fe50f0213f420f81ad07b200640068017187630dc1068edf111e386c19583250626424c42280fd119e08ac02980df020621746f290670aa6026a12ec69d0436097234ec00d003206b434e868306f91a7615b82bf03791a0e0d683db003216961ab83590409107e0e78e190a66385a12ec1ad07b6006400681bf062231f20e7c1cf071238441c685db1c2e386c2ab80e10a9e22442d5891c839f14c42d285df039e107c70b822104b916960d68c3b186e1a74341838284bb14dc70641ad8f6e1cd43b181ad1c1a169461d8c3701c20e543c1871b00ae0404123924504ba0bf4707821f0ee91ede3b18e19035a383410691210ce63f943c1871b0e6a169402b8241048e040418192451c1e097487a854511491dd634e83428e6b06b470685371c2d06b62d2800d00261cd40d681ab0eea0edc0278d508eeb14c41c6800d00260e546a887810e12091c027804b20f216ac2058e1720263fe42bd41ad9aa21cd43b187750a620e543c1871b002e06b407088871102015c0248101102a48f403a8de48eeb1694070824710c91cd62d280e10e6a30dc61d87b71c1e1dd41b68e1c8f6f1a7411081ce8eeb30ec61b8683043a073a3b4c221152d1cd61c48e111c32385c29983bb26c24ecc47787811c36091c20587090bba15ec48986dd1c3917661558a1c8b4b169470c8e170a66237c2a285d901c2086c44245d98b4a38641c68e0f0e6a385c29985d911be17749268627083d1d8e1c483b91c211cd62d28e19043222122d2c5a50c07038444245d9871238441c686031c3516961c48e11071a16942ec87351c35180e2ab86028b4b0f641e6838b07a630ec61b85a51c26108c46c8629085d176610f85d9083d1a0e341868f21651cd62ab8e170c07153c470441f8e6a180c20f8e0f1c3a0c1c10386771c32015c38a877d0ec60874706476387121d8c708441f8c06081c7078e1d06da0e0c39a86771c320e24708841f118a0be402b87150efa08747068763a2a6385a20fce0f1c3a0db41c188b10c06081c39a86791c260f641e6838d07160b2c3b481010216131c6f2842d207640b420f46039c1e38741b683830e6a19dc70c81cf0c06221220fc41f11c51cd670e8e0f07060db4472469d8d161a7485946ed830a08a49a142798c5609e2371d20d21311a2614a828703dd13be27792888cff07242dc81a8826b0d3c83481350cfb1cd43b04619822a3dba307c4812635181632e82ce84df44ac84340e1840e082c109820f01c233541d78f1519a6060416c86030c0a007c06a92f1037e09bc8598cd319aa386485283652235181607082131b31180e298821301c2334c1058f1519aa081c1218d991c32007c84e8fc91e8a3d2c1db83c12112153c79745ff9922019c65542d98b1e0b6463e457180d615c22fdcc3b0ece33022b8c021024a09b421580a2891300ac88a43ad87de12241ef40e181c214c4107820b040e090c02a83ad1b1a3834852823119d23c5c7fa92c327023c321d6d22d0b0e14c481192990a7e15c416c85ff076e176c1d683bb19a242cc2fd45ff8bfe334461d876721124574660854f19b117fe1ca87791f96161c94a805325320b64165902307c648b485985fb211217fc2a686031c224b0c6a8460387e60f7c23c80e50262446c3fa8d908bf7060470b85fb1b2d17fe2c39023245a42242a785db0302366c70d85fb803e4bc488d913121e115c694c83e30b0e32ec7908d8f1c1e007c8ae8cfd1f923c9478d83b726a10eb629e92990b0e408c1f1922d242215c46c78d9117ee0b641f69179075a106495445718a7a161c811921125320d7c29f8181245a007c9618f1b19820b649788fc921661f8c11b801b03ca3a320f8c3bf22a9038610385870bf617fc1058207041e07c42b886971e321a747878cb5245a161c3018e790c0a014c070847d041632d46c68e0d270a0edc95c460585ae080c0c487b68c0748b43458cb50d3a42cc33985870c06014c16b82030312181c2478e0d07c60fcc1ef460388fa04346c68e0d223604c421493a501c517fe103820b041e07c42b885872046060463a929925561c8c1af8053025217fc90481b9037e073400f86030d2e0c5c90091190bb608dc1f982451b26016c4e689d11ace367409886d123ad180e0e68343057e07ba2ffc2070416083c0f8857125564a642c391ff0bf515c62c38f0b0ae217ee1f185b08ae306042b881bf003e363a2b8d2990cce177c353455587ba463c8d341f187ca) (ReplayFast.packedGroup 6 0x91c536824115f2091456382a303d21a0c5bc86c9039a23dc0f79005170a1b645c385af0bc2198c28d85150806173c5b686a925820cdc0c1844f16e90a8e151899483d326343b7875b0ee61d2459f824115f2091c5368245158e07a44ae841305160b1c5c2846d08ce2de45b6845d16ea14548a24413839a07ac0d38b051326263a0f4c24115f2091c53681cd048a2b1c16281f5162626644c98b05034e07a4209499385ce264a4ccc2c50106073417289990aa628944ce8b051327264c5c29119170e07ac0c58542933b0b94198833313be18145c34999858a17a431e8b8513262c140d3827b03d303340f44993a64a062c0f5498d967e090457c824714da09145638993058a26344cac2a5160a069c8474993967e090457c824714da0914563895d055e26364c6898f83ea2c4a4c6c34706de0b9417382ed160a3fc45c34413834e4ad204ac2bf06fd021647b846108da11545b6895d16ea4cd49ae8643016a104c04a808523260a849dd83f4930b07d411e8af892ff0adc192837c92fb08f458981f515f125ee24084c482234c5c088872f0ec125e66da907492e3008c736496b8046044209ac0df026924761549328914b01ec03b88189023216c430845d10211d2e30d81910e95221e31c81c9007d2176054929e85e30bc41798a04907b0adc192837e9013031c01e47638c82076415046838db61b741238b87170a4464536425d883e097224bc3d52509052608080231aca014c0a48d81092e362c2ef85dd1b0e36146c482131eee15fc9c18d7f1a9e1f2c94091ab1b05125e3418d8707c6176c6a78d891b0a04040118d6500a605246c083f30ec6127424b849f077e0e4c3bc878510ba20f46c186b1101121766c292d70972360c8c18d7e90130fac3c087790fbe1e44270813100be1fd41128d7f0a9e170a3b1c3f300a6361408080231aca05246c08763081a0edc404883da5020f0a404c5111b061414402c42325191d8e28085150a22108c1df928c8d0704040118d6500a605246c082130cea20122aac1cd0aa5060e9fb91bb02e505260c18d7b07c2146c105855526fe3dec33986831b0e44841db81488d07360c2ef85db0b5e169c6c28d8b1b12412c29b86b115d515560c18d7b084215546c385df1b0a362c29b81e10c920efc2ddc5bb073115562108d7b23921e046a7851b0fc2360c6bd81ed0aaa361c2ef8d850c9e362c0f086490a0e2a122aac4fd07c23b7c6c486831d41060e0c18d870ec635f4107851b0aaa20249bf45558306361c3b18d7d041e146c2aa93a1101319cc402c7571b0920061db8f5e8eaf14cc1df8cf88aab11e424084b11b0615546c485dd1b16361432786770a0e50222aac57f07d61d5c27e8fef1b09060e3b18d7d041e2fbc5f8851b07c2177c2ed8d851b1636240c184210aaa0efc1c987791a9e1e441f98f5f0fc22f8c9518d8300b611e41f586b10a0e39ea0c1cd7d1b160db46c4802117e22fbc9bf8f7b09821a6c2d785a71b06412c88486b103062aec80581ba8ec7086c5f88bef0ec6361c1098571100219cc3468183152e14c42cd8d850f9e0efc5b7480184da4e841a183dd06ee324496d90228f3708848b94703890a483426346b384da4e6c3b4451d8e0247bc0bb44538a3a4c42011c10d0046040c0298d8108a6147c28a8eed0d6601cc21884271dea3bbc97b92788d673bd41db83c127923b8421391550f364a6a229c6b3076e0f047778ee1084e45543bc87851c0245ec77691831de6114c2ed8ef08d673804016cf5f005a42920a4cf5f1a9d008e01185910206014c039810102921c0c6a7851b0fc201cc34185e10d320de49d0817702f64e5c24291ef01b20b2438046838a361f846c183f317e22fbc2ee82350466362c8a48d850a0e0ddc324817b201e3ff45428247169d16561dc91548293040c0298023021601cc08081490d061acc7be842707321e043bc84fd10023d6423c85952741200677287ff877e1ede10993b28d673df41f0851b0d663d7c1db87b687970f2c8c147b78b66109c29983931db23b943bc869d1eb211e49d0414987c2146c240907107de43fc3148435203a0e2c2fe84f709ea052437090748d6714cc70246838206014c7be80230216040434183b7084e1acc2298e03214e3bea359cee9214e37fa229c3930ef21e143c08fdb22d6000c01286b31c1232b46578f01214a446c0a082131fb2114c76846b387261de43c2916b004a1dfc3cc85dd214238142b68e0a8d0742fc1ea83f127421a7476e464b8a0e4b12219c3d527410ec60f093f08047042c08180530f6e146c039810107620e241f68f7d17de36145f88d871a9e1d8c3509363006e1fd48ac81ed1af64e849ab85db0bbe50c40a081e1090a008c32786bf1b16061c2198377279d0ec6085810300a61edc1f0851b02020ec46bf8dff1dce446c8bd8f5f0d42176c0988ee30bbe0edc9d08ee9084e0e4c1f58eeb08f21de428386b122810ec61f0810300a6146c03983b11b0a3814959868322363d7c2ed81310bbe0edc780842707263c0c3bc879128010ec6085810300a61edc28d83bd0762381c35093630bb64d5c7018e090842460c3c3877b07250ec61de810300a6042c3f083b11df2109c8aa87790efe1e143cc91831e0a1774783856d8c924a6a1d8c51b0fc2040435085db0bbe4e849ab8483090a193c22086bf0c8e))) (q (q (ReplayFast.packedGroup 6 0x16a20bfc9b502fe23ba4dac563136926ee2b4856b11e526e647988f50d9623da0dac1b5113526ce4d9887c936f0e3400c800d242a18842a349b58ac223ca4d7c9af124d26ce43686d910f526be49286d911c126a646b88f30db223d24c6d26f052e035a447c3d9002e057c9ef433d911e0cf46ce488f867a0e24798833d0772223c1c58389131a143490e8441135d263619e83b9111e140479d85210846160c76391b9039d223e44783b9067a3d24070833d19ba337c1ec83cd07a6263433991130eae3d32447c33d13520f6c1e68019001a0e2c79d84231e921eec47f842f0c6218a431685b1037e3d3478c9187042e223a4d7c40b11d509ce00c800d0026005c139833711e926a64d48207067a004c1c48f31135e3d244d9821f1e9926ce7bb90a11e9d26be19e81ce9353020c4d48d0b040e0cf4006801319be367470e8fc921420edc20585e1144616bc4c68f3a935b1df48a949a9867a0e2479849a58c5606f213ec63104f9268625b80910861220620588dc85d30ba41738880932b18c421a498f879a0f4c3f2cb5108190cf61c4833d1b8a1f944c783c311d1263e19e87e5271a109c4c781211aed1f963f2833d07a60e241e190be8fcb1084006838b002e10c4801842f0c5218c44d0917d134a1f9419e801307a626540b2805b1ac526561ed83d9079a43d48688d628fcb0cf468587e51329269619e801307a63f5c6b149a1867a040408f8113132b0f6c00c83891b8a0e4c3c1871b132a015a4ccc455105123fe47d855512011eee006801325e915561c5838908da1154410926d11f110563138540867b26642aa8101001a004c1e98389082a047c21889a10f763f1c02d91db02c2057c46c804b2066091480288ff067a4fbc2b089008f7726642aa8415023e10c44d08101071a0e243dd85db1c8a39742ab8e630a9e23fa4d0c42708463aa220ac555001a004c20a816d0816013220ac9990aaa004c1e98415025a3f5c4d04415879a0f4c20683b713321554080800d0716004c066804b200a268402d91db0282105402b87150efa0e4c2108a9c9343342c1c48e451446393a4ccc555020200341c5801307a6146c85f812302420edc4cc89a100b6476c0a0815f0096401454e49a1882a015c38a877d22aa37da4ccc55502420e2c21a85eb097a048c1e990bf076e045c28d83db003226344cac20726e926361ec83cd271515561ec800d002e263468585552742146c4c78993019a026c19490248aab26544c68d0b002e26641d4899d1c72264c4d08ea927621554211840b11d126861c58389088204347d08f8f084e43e22aacea91d5e108c4f885030aa926760118e76933300341c58017019a4b224cac995071a0e243dd8e451cba176c73185570a9e211a3ddc3891c8a39743dd8e60932b003400983d307123f1c02d91db235e21044cc88432066211c8508994931b0f34006801307a60e2417287e5131a3f1c02d91db235e21044cc88432066211c750899587124c544ca84d3109926662058b68932b3ec47c9854f1f6926363f282e507b200340098017131a265406684150136012c72788331fe24e824cac993107e263c2138ea893270f641c58431086a18a49d0498f87b20f34934498d8712288c72247e58216041c08787e5021e041c1ec83cd00260f4c7eb8ef5217e146c1db84c10842083c17283db07b2006400983d307261e0c38d80570216041c08787e51fae428477a93a123e226162d785e08fcb0f641e683d3002e393c6fb8c6d1c16146c3f2497d9076231417c88e492cf40ac995891c92bb0a2c83247d795822afc22a8ac48edf042c96646b3824a1aca380c5ef27f11a0e16b821f2441198e25f80990989184604f91eb0135155623d928c882b083c68543458e921fb4326853504c10cc616285548363182c32d81b086330d6c0b0837c85f70afc83542eb86521bdc15b905e8547060410d92f084c7199c35541e98c5a4f6a0dac8ab0db222a20d2c1e7003e01447e782bb036d05ce20a842e81b30d6c1ac805e816b02f49f24085967e021458280d9034a2b1c05a8173170e0c0c17689df1626023c661898514d905ce19a841313be29b4175897c816b06945638085160a03645c28b79016a0ccc9998172816b06945638b85010a2c1405a87eb0f3e2cfc5bc86dd170e1c043058d0b06320cc458989df093a44120d2c245167d03665bc895d08da2e1205acb79016a11b44ae40b5967e2de436e846116da23dc15d8967012e02d4536933116fe06940da925501b102d62308b6d012e115405a8b74810b2e145bc808502e711845b640b5858a02d40b980d6810b2e1459f8b7908da257436e82a308aa2dd48e281e90c220ac413187470ee20212131c8f704c2098c0c581e100e629b4162922f0fad021659f81e90dba0ac41b78b3f068e2c4c12b834508da25740b98247010a0b1453642a3967e2de45c282b103d21fcc38686dd06de0d241a38af9162607d41228ac683d30bec1738ac7162607d41208af881b3115406c8b75009e00c49ae4183858a4954a0c80d881db03b41b0828e82e72cfc1238241048a29b457c8ac7054607a4364868316f2060c1638b850db22e1c2d781730a361aa20b9cb3f048a2b1c1238a6d04822be415181e90d062de40c182c512ba0b1c5c286d9170e0cdc0b9845d16ea32242338b6c88270ccc7f84183967e) (ReplayFast.packedGroup 6 0x5542328903034f4d7422c890e82ab24ac19e89a908de20aa053c093067a102c199409382b6024a04bc00d0716005c26a8623285a055415e8a0a8127018449789d5124e40ec80288c112420064006887d037a024a030c33d0db6025c03080a7035227745b385eb0ca2069a0d4c0a7012e01840d4815b081627cc11e89c316ce17ac32c866d26a619440e082711042116c47c4271871e209c2288908838321bc47488ef103e23ac46388f1055a071c30a80ab0c76103c1278347038108f647b8923071e24120d3c23d1226056e0ad81a6847b14c443a8019001a40ec4ea81bd1172024c48a41a98716188c0aa884b085d069e9ad89b682b716ac5074155871612dc50840a7812e01841209005048e219a047c38d071223c482c886e80c30cf436c836b1092279403088d30cda2d9c5214061814e0cf41b586d907b60064165865d05da05544ec8061055a0a944d988bf011e330c1014061867a069c199824f06d627940ad88610696004c1e9806106ce4c54274890d015a0b343af87050386285a030c33302da0dac00983d300c1069e199816d13ca0dac00983d30ba6018603081ac82ab0bb432e824f06d60cf436c833313ca056c053886106960abc05481550e0a058e0b185cd0ba626bc0e481b482c7070c19e838d0712157c4d781c9036a4c5426581370cfa0b320adc33d071a0e2431c863b135e24342e6855f09d20a543624155867a1b64053886105da0d2c3af902a814f0cf44f2833306d61b641c4836902c6278c4fe84ed00b247dc2e988d3121a26bc7db81b50aa2093c17681c9014e20a415780ab0e0a1d7c98b80dd016328540aa40a7867a0ccc4f284ed06d202c450a815a812f0cf436c836b001a005c0808303014e01cc141833313ca28cc04b809b22fa027413888d3068e06a4430836909da47dc0d341a98716037c0888495085d025e080833d05060ccc4f28a3300e60c0c36c83890352218419f834b012e4d7445f823d121a0a9499488d3015a1d143a78731099604da19fc07306060404006801701462404138849f11a60d1c06f81108507040400680170506135481d80a28507040400680171605069e4d781a70c72040419e833313ca28cc1b5807306061b641c6838b092a10b481688d3049e0d1c11e809710520abc08880df10c2278c64485d3121a06d405581c905060b1638580c4847b01cc1818101001a005c45f809b054a4ca43a2875b0c0a21840d4c36902ce46820d3c639067a2794199836b0db20e2c21790030c6247e45b388bf121a06d412682a526520d240e487450e1e02b443083692689029e0d381a9067e0cf436c8431014e0d8c45f40a7867a0ccc4f2836b06061b641c6838b0712093415293290e8a1a044ec935d121a10d431d85eb16ce06d41a4823d1366416416289af014e0724387468186060a94994874d0e160cf436c833313ca0e2c21a91f9121a02ac062433f82020cf419989e50db20f641e684c71202127c50a8dec8353069c0808a4508620e240d48e9f1d460eec19f87bb16a10cfe19e86db11da23a447b8ffd1386207c22888ea835304041c489f1093e0424482840b146623a473583bb1ce1069e0d4903b067a1b641b5833306c61a04480807713b2069c317891f04f70e3c51a41a785762794080836b071a0e2c81691a904f60cfc0d38a248d030e2c2a1c631086d0d8e08083d9079a0e2c4ca41a98606040419e86d906d60f641e6838d07160e245248495098a131c52289e5117e0934152861700ea27649ae890d086a18ec2f5862d16ce247c0da8349047a26cc82c82c5135e0724053870f0eb21d143fc87c30a8614e429b8681035219742d9836311a5029e05380ad01ae059c4304a49867a29242188ffd1149292e45c807b11f5292636c88bf00f610c448048a5914a22d403a8820948f277447388e50d9a2372522c3d9079a0e2c26386230869290e12081b4946b102c4d44a2194424402138c38d071606bc138902c94670f6400b80fd13fa03e24f2c9e50db21b4c4974995932a131a518c63f0cc228be04190b2945b18a41c5842e94570f6400b92189453241403d88c2944b091c4d94a0f871a283a510ca2112361b4c48b4a218dba1b544964a1f86ce174c94849c387160e244e14a1d866e006450dc323040528663178548942f016c11b4a1580260f4c02d805d0ba6497a509c24710f92846311842e941f18842a0484b867a0f641e6800d0716005c42584c70db2212426a903b0c46282e04d8434940b18a41c58434940714543a749a58032003431389a493bf0f6c00c89de94030ca47f6411b8232046c1c0930706ae2f524ffc84b10921b5c421430b87b6006418549fd89da1d3a4fdc3db0032080a4eac38d071227524fcc9f913f6246c365891893f71b4436b892e93f324ac49686cd122d27de188820293eb090c44249f3871a0e242e78fbe93df4fec0c6818f117527764ee892f0daa24624eec6db0d9e246a199c9dd12561b7448c431d86660c7410149eb889e241a4f3c8750daa480443f425b8c52096a4f2c92d0d9e24aa4f1c33d13ba1b64367925f1259277e18b832d0405277636c86db122d276641486d91039275e1ed801920be0dfc1ab820493ab17342ab49d3837e423a4e3c289201127162ed8556938713a422049c18c7e198485949b591c6158446f4543854a150a2d4cf67209e)) (q (ReplayFast.packedGroup 6 0xf6c00c8383022222a411c88930626081209ac23f022211bc40b4111a0d60a242e98a15230902b604b807500b200fc19e892d1372044445680ad0081044601f823f10fd02c622c8910815b0b04237882c815311bc40940a793de21dc434819310c9025e8458074812b07140e388a680eb018403a80a700ea0184049407580c20e2c1c48075012a110446d4095867a018447186d711ba102c22c89a880eb018419e88e30dae237403a88b10556093401f88e709d213b446d8857012e231404a881d00c211744714097815a01844718635067a00fc473838d071619b481691bd16ce16cc2e681b5135e0d4c0e487530f82482c22788df0c5a236204ac061007e239c19e88e30dae237427488db09da02544d080b0812b0b2c030809511c501d601f806111ce0cf41c6838b2076238c36b88dd00ea025c81680a909da0252058c44f11b102a6030803f11ce016481d88e3067a1b5c46e8075146602a4058885681530e2c1c6803f00c2239c04b902d2076238c19e86d711ba01d40988094812f018481d88e3067a1b5c46e86310c5e236413d88de80eb0cf451a8061012e01d446c40978716026425b854280eb018423288e280b3018402c8075012e029e46e8ffd103a193c23188d8812f00fc030807511ce01644e188db014e025c46c816d0151029e03a806100b2025c46c803f11ce270c46d83d9079a003400983d3002e20ec263849f022240ec0b388b10146016c053411191b202a6228881c814f01ec6f64075a116016619e80a70dae00fc030807511ce237402c866d0e9e46f44fe8b67099613a42d985cd10ae06d446d89af06a602b40e481370e661d041134059867a029c36b806100ea237401f88e7071202a402c816711b6117440e40a980c201d419e80a70dae237404a816d103a0cf403080a908de26a2054c33d0dae220204ac01707b203fc0308857118a197441d897d059e037c3af87610e921cbc4b58495093e236404a881d035222c421882ab00e64ca204ac34f049e00fc03088e7067a02a40b1925a80eb0cf405386d707b6006400983d300ea025408889f910860d740b0805b1e4e174c11b82030656271a088c635007e05a40b78171105e213441c880f031a069c15a85b30b9a20d442381c910ba1f0c11d823f241620cc41888450b5606ac2a24095807e0f6400b809502d205bc07c884d018a06ba04ac33d13f2210c33691bd062a2d9c2e685a9114608fc43a4075867a029c36b803f020201d41ab809513f2044406290da812b05a404a81f502d202540d38055112d0256080801707b203e41ed801903fe0d5c1898095035e21fc11f88ac80eb0cf405386d7007e04d446688d502d205c41ae885510360ad40d38899031a1734468823b110620f4457824d060e01d444387451239069e2e9818d8a2a3af209ac01702020f6407e833d014e1b5c1ed801907160f4c1c489fb040a0d6441e813513f2174c0888ebd02ea49b4837413585f20404053803f001a0e2c00b816902e2026c0c681a701be181409a875f0ec220643a4872f16ce0aac994896b0bd6229424a8436834f05c40b485d31d7a13a4408413585f2197405481350996174c75e418d85f2230c431882d00ea0d3c4b341118712059402c882508ba241a055c0df0046378a053c03f00c20f6c00c88e3125a0d7405382b7107a27dc1bf40a7917e0184471803f125a029c17282f3209e234c43d866d16ce08fc45440a780c2238c01f892d117e029c30b800d002602ac088882905522474130807510920c2c827887b009607846d94111922e0184471803f125a0d741ec83cd002e0b040b2816b06fe218407c8849098a127406288d3069e037c4b88073022103161ed8019018902ae03088e3007e24b41ae83db00321d143ad80ab10520b040b2816b06fe2184424860511a60316336831316ce07fa055c03f125a0e2406280a90156218402c890c818b1d34385806111c600fc49688bf014e245c1ae82a907120314039807900ea115c4808849121a10c482e812305160dfa053c16902de05c4430884910520c1c154807526521d143ad86051406234a01fc061067a1abc05389f9034e1b2c47181c1117e00fc0b4817102de2184414884901520aa403a830726520b143a6403f867a1b2c01f8357117e0064006801707060e141898315057e0b04449884910f606dc414809b031a01d473c403f867a1b2c45f865b0c6e0f6c1ec8019002e234c1a8838313f60cac42480fd007e21ec15f8041040900fe4ae82f3054e0a0c45481c5007e0e141ad886101be014a01fc24d050e0b04414807526521d1401f82710e1d0a0e15382f3049a0d644f98041124a0b040e3882900ea4ca43a2875b0e1e0b3c138c0ab10c2243427581568383029c030833d034e1b2c47186af13f20f6c00c82b70382010410282b706ae0c441c041c1856e0cf4365816902e205bc4308829109202a413881c111a509c632d838b07120be409a84cb09b6110448641c186ae0c441bf41a987161ee20d3c33d014e1abc1c481a9120624ac4fc800d0026102c4dc93ab034e01320d4c33d014e1abc4fc840b1372029c232892a82ab0b9411140a7a00e1abc030833d148e024e04b88d902b6102c46f838f11ad018619e836b00c21abc3678a4713ca102c04b815b11ea240c1c7892080c30dac0498061014e24ac19e89a90712) (ReplayFast.packedGroup 6 0x13c205806111ca023c5094061807e1bac37e8271125501660d9803f80c200fc02c808f10fa08fc45585d30bc106ce0d981cf0366023c1e683d30fca0e241c685dd0aae21e437d840b10f6159c43741b39aba023c03081b310fa089c00983d300ba016c11285dd050609ec4398dd91ba2376c26984cd09a215fc3c685748507004c8ed8d9684ef132c269827b10e5089e36488750df61bfc43d886d0c16090412282b10c9a219c43287e90eb607d4113886a831b1b244f988e111221bac37e8929124a182c99787e91006063442f8277261e07d446842778996134c13d890a84e3246422a824f121d06ce0d982470712263c20593ab11ad06ce37f898e836309c44468893112e4cc43f487eb10061e7c0c6885103660b9419381b1106509c6192822280c3177c2c8808f00b2018401f887d06ba090c11f8895115620f42d589f31182248449382a70322186c2b28523038e14ec3de873f03c5073e5a88389071a17742ab83cd07a6103437d89bb11e215cc49241b386b6003400b82b704ee09d41be83190c62202404e417f836605fa065c00d0026012c065803c839305c47e841a98c420034009854b009505fe1c68a18811f05fc047838b07122d44024840b0352243c2208445017a093c0a78a1f1156073c0bc8175209e0cac11d88948353023c0bf840b12322d440248457105505fe047838d0712416447a817f121e116c22c844d105624ac97e890282ff00341c5801320f20fd40268208811f0e341c4905903be0e2c02c85df0392102c28c851f0a26110402c86fb071a0e241388283011e2494479890d089a0e74480901302fe3cb2047c0590dfe1bec364838d059a023c46b88eb089e23a40d49013086222cc0bf82c4859b0164364845908ca236c48588f90ace06a421888b7058b01cc17f85d8850700340098389009a4eac40f427184e223cc22d890c84e3117423788ea84130a2c14d81ee839301641c58389041207241418271088211140a781ac857b23fc15e846708c6245a15ec825036a20a2138c2a920020af4411827110410af615e827108ae23ea15ec90708c623e2141c6fd0dd60aa4127c3d907160f4c1c48441049b111405e84fa83930f341e981c9081908261e683d3081a0e241048049078508261e9820900b2093c2ee83750026016c948824d1e4d093e10482bf00b20de412683db07b20dd437e83cd0bba177c00c80130632131412791db25220812127c2bf00b20de41ba83db003209ec127820284f70e2c1c480bd0891093e1ed8019044608140e6929103de050491f8960849b016410486fd06f20dd4375824f049a43a415e827b07160e24220424d80b2177410482bf06ea0de412685df071a020c00c838b0be617ac2a082e105050af61ec83d3027e13ea141c05904121bf41bc86eb057e0f341e9838907b2003400b828309ea13ec0a1831920ba131404e898705e90a0e02c820906ea0de42ee82bf049a093c37586fd0bbe0e341c4905907160a0c220890b1222241c48688a11212216c2dc856109b23eba141c3db003207fc1e9801300ba0afc1ec83cd001a005c18c932d098a21048918e99130d09361ed801900260f4c94881f500b648c48ed824c849f0164104837906ea1bac15f85dd07b60f6400c801307a610ec27a824f252207d402d9231049b05041269374849f0f6402c820908760de437e838b12c2093c90285eb20064e7421a424f87b208241e6838b049e410431884c5085d093e02c85df0bba0f641e982090dd610ec27a86fd06f20a0c036820f055e0f6c00c824f22450abe1c48d371a7634cc7bb8d0e85070a0c41684d310490ab649684d3122d093e1e9801300ba0f6402c82090dd610ec27a837906ea177c041801700da093c0b08117018232ac6e9867b1c8d093e00b923d13250826127817904120aa6154827a8557090445442a985062664412428388ba115c48b427b9046241c236890c849f01642ef86c901060f6c1ec838d07160e2431e82c720021b9c507824f0ce2181c304862505060a5c222827a85070f341e9840d16a2020c1ed828303d6423c9e3428382f2016436481e526ca09ee13d89111046236c47c88b700f20bfc7bf427b84e223ec22b882084e31144225882484c30904451424f858e18f40bc817b01060f6c1c68019001a0e2c127860714d6189488b89d303fd093e1639326849b004c1e9903102ba073402e423986be4a62113c65d068e0bb4166420987160e24867406180c20164472403f80b200fc49741c980922d420e2c3dd0ba100b60168fc883831ba450a41b588c215520d5c5870d05069e0918452832b0e2c1d641938a1e183a078c22901e100b65b4802c831b1b3418441638582405a057c0af178d04de1f090fe826b4d547b94111883213ba01dc3f7007503161ae902880b319cc02c40b1819e4652056d413218d02a61e88e36812f504c85b40758412492202cc07500b20e0c05683db0032065419e8097015201d402c80ad13f241ac15b8383018a0d02056c075067a025c05489f906ba01641ec83cd001a005c979883d20d60e0c4ff84c505820c4c04d80fd0e4502a6205809700ea016401f833d07b20e2c1e9838901520afc17d895d070a24b44dc835b09fe112405840a9812e01d402c80ad022221ec437906b058202a2088c135022208fc44e4135826a0b048354135826a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf407e8083007e05c44e081c7109a2414514807a838f0f6c1e6838d07160f4c12a83a71382181c85e8723109901de01e804102f600fc516881d1076003400b809d11b2126c03b8e7e80f7126c73f4041807a00fc020807b0c521a4c30f833d144206a40da88d908c2238a0dac6dd0367480415541a9807a288401f88dd2402098203dc041007e01ec0d481b1807a2374172803f071a0e2c364869701061a1c4e086410c7a246c48a8917069a0ac41b787730fda04cc2a08912826718342b0864c80f7010401e803f07b20e341c583d3071201ec09980830d0e27043218641211a031447085dd1a1e34cc2a78d3a826700f401f833d026641b401f407b807e01ec0d4c33d20da05c601e803f026728c451040fd8c7a18fc510407b808200fc1ec83cd071a0e2c1e9869701061a1c4e0829d211a10342ee807b0092403a03dc247048a018415740418082005c01f83d9221e03f483c807b0c561a9c065c5df04c501ee00b83d901fa00f403d883b048a090441981f5106901ee006803f145a005c05183d901f203f401e87210276032c099807b11b2112c46d4133916e112c45a407b85fa09141208de900f6227c0fa88888197003400b80a311ba22e40b882fd1bd101061e683d300821f92062c8db09a6239a03cc247048a0184209888b09a6225a030c06110fd010601e804100920314066898700f103160208049007a43ac03cc83b048e20c2020c3cd07a6103201ec3db003216940658041007a00fc1ec801700f21be41c1837f02d20adc0d980f9035220fc28d898680f300fc03c803d007e06c447d80c5120a04cc1bd82c3067a1b4448040c5808206c4734803f0dca03142ed86a8836306c401f8041026606ce0068017221906c6502803e835318a4006838b002e072425a809b086d06361ec80170cce1a1407e90ea82df00fc0b5c38b04b50556516803e8083010401f832f00f1037e04880958c520162020c03f0dee0cf40b7832f007a0104314861f11f6240436889052402413c44f823f10e1010601f86f7067a020c0b7803d1382010402c88fb120a1b44379890080b30e2c25e8436808300fc37b816b065e00f4006838b002e04848228cff01320bac444823b113d00f601f801900b2077c020862b0652412499182b7007a025409086f7208a1aa42d380a4812b010401f832900f31bdc1c1403d807e01048248421001a005c04e803d10120a5c37b8a0080830254210803f07b2003400b81551cd2028c06f818d00821c8c9f1872080831bdc1ed8019106e01e440782c10082277c82281fe831b037c01f86f7001a108400b81550146025473480590362063439040df807e1bdc0068421002e055405180951cd2016406f81b3031a06d482282c1035106d606f803f0dee0034210801702aa028c04a8e6900b20f640c6898701fa0b741bf418d83be0f6400c800d002e0c5c19680fd036e063473340df807e0034210801702aa028c04a8e6907b210a40d988a500f6059442980f9130e25c418b80df115d06ce01f86f7084202540aa8e6900b206c60d99045036106ce19681b1848620ca0b8ca4b108505560aa86f7007d05560aa803f065e005c0b882c102d64cf41c0835714b505c601f832f070605840aa842707a6004c02d805903be00340258d4c82ab00fc37b800d002e1084050816b007e046e1978382812b108401f83d9001a005c37c8095065e05bc25d81550256441c08d4095884200fc006801702e2412404a809d052e00f20b8c00d00b2108401f80170146032c0b881b1035306340d441b18df20e0c28d904482e300fc37c82c102e226320d4c1df003200340db8421002e028c009804b035220dc821880e8353077c00c800d036e22946b4418d83be006400681b7071a029c31385a70a91055601f832f02de12ec0974095a0921be40068017240628040b8809c80b3016404a82bf0d92275c065c9df007d025601f838d0716025443f863f0cc2032c43a80830c0e187c230887a812b016401f809510ea032e20580590d92023c43d846510dd023e0ad840b011e21da04ac6d10de621ea047c38f10dd018613b84d9109d016601f86f7067900fe030803f011e00340098059009641e40c680950df61bf40d493030a9618240aa80cb089621cc12388da819721d448988b911ba071c2b2819101950556047800d00260164025809525fa00fc37e8871048e2362065c2ff144d025604a808f001a004c02c804f007e177c0259079071a2434065840b122e404c225890081970254047800d10f6006448f8155019606f20aac08f012a21ec0c6856500c2184c0e3803f0bbe090c0658893117e06440aa8a26819701640478243047e091c44988a911c60d64065897e831b0254047803f031a21e449286fd048e23820c6c38d07124f4a04ac1b3011e003400980590096025443a907908aa21ca04ac2470366023c006801300b2012c83c803f071a0e242ee8557012a15a448a8455121502561c4838d007e17742ab8227056606cc030860b0d924cbc3f8873d0362078c0e38095122a090c0c641b1807e023c006801300b2177c37581b30c8a0184364804b031615140da8913048606440d888b8836b41e41c58455036a24243dc8191116d089e0d9808f001a004c02c804b20f223740e7c45511b506ce047800d00260164205804e80c3023c006801300b2) (ReplayFast.packedGroup 6 0xa5414381ea81332754030803f0cc2414c04189c1012a26945348ce900c200fc330905301062704315920107b6006405390450642081202cc07700b201ea049c8f3071e247a03cc03f0c4e01e203dc041081600f446b80610082024c471803f08ca01ea04ac40b008101ee0b588d880f300fc1c691d480ef05bc0204061807e1bd4020c03d007e018403b833d0dde238c01e806100ee0cf401f80410d0a1a4446e838d0716020c3038643039d01de01e8061007e020c03b8a2111c6270431481b280ef1b2401f861f00f201ec01e806102e2238c07e86c900ee010401f83d9079a0e3400c800d0716130426a817b01061a3481d9119141e22c40de886d11be0644785407b807a01840b888e30d9201dc020803f002e0b9435286671ffa01e441d91e502f6041c0294079807a018401f911910da3ff440e800d0026012c03b8a0f11be010400c8017097a40ec46c88b1037a028481c4077808200f401f83db079a0e341e98695067a03f4041910280c3018401e803f0196090488c8a212402228c36e88a880c3010401e803f071a0e2c19e86990d221a1403080831382181c03b84bd00f601e46019025086901e631e864300f2025417e88b708aa22fa04ac84908aa210203dc3d907a642343218ccb197601e404a82fd00f6213204ac8c309a622da03cc8b905fa210a03bc33d00f218f43218077031a23fa03cc079012a190c31e8960812b00fc02086850d2228ba03cc061008200fc348800d0716005c25e8a0a80c300fc02086850d221a641c6838b04aa181c321828d0c7a09e415483d9079a0cd48264059848e21c2020c0c5067a01e4020803f0dde1b840958059007a00fc1ec838b07a627ec076817909f6037c7dc824511262224227888a80b300fc1c6815b007e010419b85af0446062c09580c5067a1b8437783db0032003404a89a5037a098c35582050cb227cc02c8061048e21ea030c2b102aa026409987f100c21cf4494921710fd026623088fc80b3026402c4133a66204cc43c4061869a1fa440186b7048e018204ac03f00820cdc2d78223031604ac062833d0dc21bbc1c6838920b2104c04a89171236244c45c89150562158409981590fd20b9c3df88cd0cfe07d44514095807e104c1c6838920b2010419b85af0446062c103812b018a0cf437086ef00f200f404a866714d607d47fd817900ee0aaa04ac17f0562025445d88cf12460b9c8fd9035264905fe45f892d11a60a9417391fb223a3d4204ac2b10c1a025449488bd11a20b9c8fd83af068a1dca04ac60d056219cc2b0852302661fa43f887eb0fe6200c3d487470e1a14ec0bf88af254a01cc04a888f1192099440d417f868e0dbc17388c30cbe4c3c35a84d7099e3142095c0c5067a00fc37086ef008200f41c6838911c6239c09583370b5e088c0c5817f11be06a482c841311c222c44da91c50fd21fac3df875b0e8e19fc952889b00e607d409688c501ba0d4432f82d0835300f446f818b067a00fc37788e307b600644d2886d04c60acc99882050fe227cc39e921711c105fe01f838d02b7189c926412b808200fc1ed80191436031419e85df018a0cf4095803f07b600641318202825700f4442803f00320034313862b0d261a3c0df895a818b010401e803f07b60064364812b1442031490081fe825700fc88c803f0d92010406580c5007a27d443640c5866e411203cc1a900f200fc364803d010627045109119018a00fc065c241048e279c43340c582b600fc88c803d00320034009903b11623ff443688df037a012c0c88d8c80f3010403c80c5007d01e619e81a9007e032c020812b01ba0cf403c803d007e0f645ea86ef0dc2238c469892d068e197c168875d100e1adc26582ad04f6243203cc1a9008200f401f83db003205c404189c1018a04ac09780e100f20374039888d11ba246c2d782b1069a098c3558223119a19640c5820505a227cc3af89150e921fb49528133117205fc48940c587b6287203cc041035205c419e8083007e270406280e1036a01e4065888280f3225c097812b01ba00fc1ec82cb0cbe2f5403c875d240e0ba419a8099102a119c44441b5808204bc039812b01ba06a40b88083007e270406283d90b5e098c355822317aa19640c580790e8e1d7495281b5068e0b420dac03f115e104c123886a80f30ac4403846100f223541a686b70996134c13d88ca80f31dc4403803f068e0dbc173824f036a4c3c2698079116d06d646180991209031601f89c1007a0f6447381b50256037407088850b5e098c3558bd5118a19641a882d10eba201c98784cb04f603120dac03d007e0cdc30141718c8a05c20d8c5af044506a601f861f0c5206a40d881b3857a01de47f907900ed06c601e833d144200fc0d988e2835300fc315861f0c52010400680170d2604bc05088ff20f201dc0c6c9170896243203bc46113d5010601f804100ee18a430f82bc80ef06340208083007e270403b880f049e115c420407b87b20f4c321908d1996134c420407780ee00f4020817b010600fc03d8981198e0424515805280f70e341c5868700f5063603b803d008205ec041803f071a0e2c42181b1130201ee0c6860680ef00f401f833d00ee237403d817122320556123887480f700fc30f81a880ef0cf401e804102f600fc006801700ee055404e807b0c3e06d4510407b8daa)) (q (ReplayFast.packedGroup 6 0x4dc215803c893f078429b85ba893b192429b8bb689370f8424083ef069e41c2239c3bd0e0d11b629b81e10f920e5a095c48107de04aa232c53319090d061a08c9088c34b1c184445b88622e3a151c01f030208a415181bc88a7123418a444d884611ca18ac11906291126405930e886f2a5c2938f74885f19cc65e40f1830203c410d8d1d25d510b62c592ba86f7123406f42dd86f645ba03bc13b00ee456c08982dd07aa1752058c05b000e02c220ed299204e04ac1af91608633087494c9027234a0c64376835f1fd5106610785e48293041c0a4426b8042409c18c826b0321104e77f85371d9d103e01082ac87f718a480e43f7853632c207cd0770886123c07c43f58d621f6a0ffc10d1acd06260c481fe87bf37c48ef8e0487b74a541ee921a862b09b418a42b3853a0aca1ecc08900350f5e33d87190e2e13f47f384a718e10f4e00f8cab00950f4608385e2879b083c7bc40af8a0e0bfa004c0af001105ce8728e30813b45f40b9809c87631bd496a43ad87760ec20b4cffd207640147f99196815b043433a90ed1b4a1c5c1e393a280df086c091848723ba0b5c0379295015a16340b480a887570ddc1b882a087531c74235807c874f145c09f8e91022e0e9c05c81770dca13e21d3c481027e3a4490f80b927250e8e1df839d8a6645d21c7c20b00ad0e3689f918287170d048d2438983e6006a139c3bf04e50e06970925925dd0dfe2bf801285a30a7c168437d876e17920e0c18103810dee1448236832f078429a819686cb46bc92040a3a0ee0d9405143758bde1ab21b7c52b07690da68f9918286cb406c04d436387fe05aa0edc42d0856076a0ced2c703390d2e011834a86bb1d9c68c4359a5ca1afc33580de84bf121c095419b84be1dbc39c819a86af453498a91ca86a7085449f43518d623d5a08ac317138d01be08a806e867b187c19e434b9d4e042473a4341a04e08e611c9290859b0d2c0118e9e8553083c166418da66e0aa201ec481007902660c6809880f3051c03c425784ae0d020dccff30371023e1ee808e860b0c5c182434f8106444a1a6c1c102b90d2e08480231cd50d26087834883df0a3414e81ee86933b4c0848f6c834b007c02781a50fc50d1e083810b1cd50d165728ab10d9e2b8a1a0c66f083a181a19fc4bf0cc64c320dcd03b200a06e219ed03b0ca206e219ac3a913390cce4d589a70da2268a197c9d1139e1b2c4e6432b82ea43840bd432986d20162193d35f21f6283450442ff8cca2cec5e086cf169d0bb61768b0916550bb617682ff05e62c3a176caff05da2c02192ca9314b20bcc5284319830208740df419f833e006a18ac06900423404051430f94ba2a1c3678a8886170e8c02d4309803a0ab2049d0c50f4a024a183c3bf05d50c0e105820f1c3d0bf610a82ea85f70084136811f018e48ea04ac121019a007c2438069256e187464c809485f3043c0848dfc85eb008c4cd8de885d714dc8ba42e984424db2173c47d02121322170c2150bc90b6e00f80cd0ffa044c950813d160d0b4600e93be83c71604850821f0022078a05fc0bf088d0b3e09d8076859b043c18742c582620af61f3843d0a063e0a158d36705610ace14d8289005e01c40aa42b1a36e124c2f78546855f01ac0348492855b01a400d42ab883a01c2154cd6b021e35b2153c1490212511a152c10902910a0e0bb833102f509ee136811f247909e621691a684ef4aa40d6c2212779030613680210302162c10d8c7d05464ac495782d324a606f43f185ff035a02fc0604273884614cc1c840fb822a0b6c07d40a5848216c41af869b046e4a4414480a48013002493542558b0a0952138c41908810996243816a84c7121406f42618276186212dd16923a5095624580de849f089463d424ba1024ccc86641ab890e06aa120c587043e4ef20d5c11d035508f62979108844f12041fe80de81ff02e407f420180562fca0f1c23103fd0036006870283b7003439a41cf801a25e20c1c00d0305072600686e2838f003425641c1801a44c20dec00d06c906d600693ce817f003405f41b3801a50620d6c00d24a906a6006933e834300349a5419d801a0eaa0c8c00d07ad06360068bec82ff00341254171801a2bf20b7c00d24fd05ae00690b082b7003483d4159801a0fea0aac00d241d021e0068086826700348e6412b801a3f8a07ec00d0b9103b600681a081bf00341ef4081801a0202065c00d0339006e006801a818b042402940ab85a608b410040a7890612149549372813300340158181043a409c62583d6812b32ac89240938852128a047d1bf040502361ae86e523e901ee087875080f304c40a680e300a501de089933880c300340ea81db0035016600690f71b6a1b0a020c02300ad00fe6ed81e11b5100f600683e107de14341ef90cb211a02a200ccadf15ba159451c4017854e1d2a009d1c9201a309a006c03f0082018403d800d22320164123808e801b01dc03d8061067a025403c800d047a1b4c0498900801b01040e0800d007a146c0d6400d80ee0254030803f001a240474b8092801b01dc04a807b00c20cf4369800d00f208f2006c099012a018401f866120a6020c4e0862b008207040468673003200340098389018a1d3c82586c30a42176c05386890d5206fc8518b61002e0f6407f8859118e02ac13940c5808200f428a81ac814f) (ReplayFast.packedGroup 6 0x3bc6dd80d70b663f1c02d9231236e3efc1008f5f1b9246ec76b4201813235642d983f307c6177c26583591b9e1ac40778dbb235e141c21e840b175903be04c8d5901ae16cc01b923105a6075a06bcd93013313ec13f85b3214a035c04c8f8b1e6e2ce4077409981ae13ec852822507c6026479483c125864d3ca1a8f5f0a9a10ec0eb8f330a0211e41fa85df1e7502661f18d0d223604c41f985b30bbe45ec91980ef1dc23e3c7c3847f275a141c1f586b11f0a138474f87ab01321dec7ad91511f1103be1f99233214a4b0c169852b22f1035e27d911b02620fcc2d9839b09fe0f8c06b85df22f648cc8d7835901de08046968ef51f424ebc23f8f85075a3aa404c8f64840313ec06b84ff0bbe45ec88d839b235e16cc1f983e306b203bc2a790a526ee020c0a0802b286208047af83b704aa1ac468f8649075a3d7465583d302d22a440b2824716ad09562a7911b073646bc1f490a5044a2ecc5df85c30fb21dec22583928403446c8bd839b235e16cc85293770816059c97b84c681df0e6c7cd8fa7275a10f435893cb08162dd206bccc7198a13ec2d984ff04023cd42a78f3307c642941cd937700560fcca18911b01ae07342c380df091216cc0f5918105160b1c0ab849123de177c2908f3b0d622efc5e786dd16b1035e2d984fb214a0e6c9bb84ff04023cd406b854f1e660fcc015804b21de007c07781290e460952077c4fb0b6642941cd937709fe080479a80d721de00ac025801f0016446c2a78f3307e603ba12ac3e30b6609542ef835881df0f8c2d9858701be03bc24880f523de080c10f872104ab281c4c885df0d6207847b240d787c600ac1f99431214a446c059833102ae09549f080d705920aec2c380df01de03cc07a83390406006c10f80450e42262219cc1f305de0ce478e425580560fcca1890a50612074c8d842019e6a331c66284fb07e613fc1f182550b6642941cd9377005650c42a780e1075a3c3c00f82010bbe102c79d86c102d219245e78bbb15da1b342d78bcc89ff13ec13f8fa31e6e34a41dd8d27223604c485283f3005645ec9198f9d1de211fc7c283ad1d4a3d84550819089f709fc7258e131c9216cc1df84fb1c764b0c9aa843f0a9a0e1c2368e2289f716cc1d68e2300d604fa13fc27f0ffe392227cc3bf276509fe27c827f1e6a11cc794427f8b6616442f08083214a2ce428f8f5f076e446c0a083f3246645ec01594310afe341427d87b71a4a33a47778cab042633ac13f8ea289f71edc7cd44f9a14a089488d85910b6604d41e092c3269e1f742a69211003e180421c80bd0afe4e7c2cb87cb0f9e1e4c3be85bd07321abc08880b50886450c9c444f587e6446c1f1913501bd122665580b7091113be690900d0725136626c8174891718042f6853d0f3502961f18587043a408c94c8181014909362fe848b08ca093427a4465891619a406f433b88ca0cea0c4d0c90312181a267c47b1ea512a6086915687f31e94254431f87c212fa054c0a907150c662e185bf0da21b2c869419b8a6e08540cd407b80f6086216ec31f18de04a2169c3f9006e4a048ac87f5236e04449bd426b804209ac0198318827f007c1f1813f0b0e4a6481382dd2732065416984ce887f10fc16f40a78a361a84110941f02464d5c9d08b7b014d13b621083fa89d31b8427a44db884e3a9a26ac4230bc512ee29b81e114e5129e284919c8947192424f407b9fd201ea230c7ef269d116e039842508b505661f0815886e319d43ab42fb8cea430a056c213015909ee0668021023e0bec136827b284a027c308800f137e18a41e98371192a2cf222fc11f24450fee1de856c8717121c06f437b8562037a1a6c2131f510c6e1f084a28623117c1d9429788824fdc9ee40fd81fa13d2143c3e1026e0fec215426587e20f84132427987da0f04018846083431d540d04257a7a208dc14b828701ad08e613c80de83af0f8c2c3917880d70f8c2c3821d00d606048c483ef1eea13520d4c3ef06f506969de82790e4904ce1f7813283431de41c9406b80420f8c2c3821d2532409c0c0838b06be08e429e853f094e08dc64881b705360a7414481d703520684035808b04ae12ec54e413f803e08749169299204e060416e835f04720b5c11b834d036e0a7418d8311027e069226cd07306550b762c3821d2532409c0c0918906be0b7216fc01f078200c49a792c325a20b7c02644d58b0e04cc1bd84d483930fbc0e44369877a0da203bd42700ed05a600f816880df504c03744d787ce4e52168c47d0e590a4e14982d0896f3ff425b44658776119226ac21d17b513462479282869f16b41a74349892a0d2221fc3ef0a2a007c01892d107824d3c9618aa1081a125c21f83e30bc24bec2fc8fc2893704242f143b1819a048424d83b0899f0acc11b44cd92c202e4050413f881605da07fc13f091a03fa07dc49101f513260869228898f153c1de8b71170211744ac44bb8806037a07fd23901fe13ea24dc51b09020fbc846849a87630f8483883b10bc112de81d864f013d12d69e68d0a8433086402b44ad8aee1f1c3e287370f0a50847fb419d87824d3c0ce92c2894f4c0c80c90ae8947146497641bb830242bc84b81ba81ff46f407f442b8a1a25ea20dc01d08350b7e16f8fbc8393143409b81c912f5106e01892c307824d3c968852d1db6106c83b81b2807b))) (q (q (ReplayFast.packedGroup 6 0xdd61178183028e050c1f08193079a04b471a8d5d07623b6c1be8df0845f17740a141838bbe050a0a3c12d028617741b3414382860f840c14143828604b40a383e31c92392c1098e4f0a6602647268d590c920efc3ab822f02e638ec3ba83c10a8a4bdc5be4147825a051c7258e490a2a0fbc0a18d590132131c726840d1c760edc117c5331c9e192410993610eae1e040b987090eea15ec0f08e22828f04b41174143825a051c0c181431c9608be2ed8366828704b40a3818306ea08bc11582131ab204b46278c4d0a2a3f347248757074605cc080817b02ea050c1d54375825a051c0c18367813239320c1c3ef090205ac09585e0828f04b41f08b391ab104b685a8083028e145c1fe9281029e4dbc09686bb06ce437a096c517028e053c89c926507fa4a2c9b791db000e003c940917b036a2034164812d09ee0f0c24b412da3b6004400780070306051c0a792650bbe4a04096917b088a18041ba83c30ab64eac096913d22f633a41058ddb18f2122a096c1470a2e44e41fe84e1250249940a78c93251641fc0bb90dd25f6476c0088007001e4dbc0a7814724ca1f840da880d03060aec0db81f5043631bc09644e1828e145c8bd83fd09ee0f3c8ed803707863d7a19dc61f0d45078e6b18d5b0d62358209ac503246d02d609a8eaf1cae04340118ccd1f4101d66eb802d805a3ecc03a85db1f6901d672b8d3f026a3abc213802d1f663ec405a8f93077601d47b583930f021f7c8528225223634f41f4854f0b7e15f415184f5253101d672b81351d5e109c0168fb31f6202d47c983bb0a6e0e5c3c08fdb00ea342c0f183ad1f6902d672b802d1f660f8c852911b269e4b0c26385db2422180405a402d9cae34fc09a8eaf1a7a0cec7c983c1005a007c1098f6b0a72416c7d08f7d1e850cee7d88e57005611cc8508fb4826b395c09a8f9309c23ecc6eb90a5044a3ec4118833b1f6913867a18e57026a3e4c1f98d3f1a7a176c7d88fb51bae0334015911b286205041e983ad1ed504d672b81351bad13766338c6b076e0f0472280a51c9e122472b83ef09aa3872052ce451cba16cc26b839522a614c40528e2c89af391472e87790f0a460c0958e5689ab0f047228e5d0a9e0edc6338c6b0b66108c2448e570a2a03fc70584d5225e04243c087790bc61c243c291770486501226ac423076e160a263c3ed0f4d0fd61fa86db0daa2a52245cdd903da15149218da70a6e299a1b1c48b06c5128660a8c2b184a081628386490d620812220c3f3077b0d3c18f436f8bbe358a0ebc6b103ad0aa628d9062840b102c5e1908b200a4c645a98247061d07fe1bb811f101a07fc28f817a83ff0ddc1f9811f101a09a40bd809f01de400c02e926121e903c61f990be81cb02f40b78d9501ca366c2ef8d9d1b2e1ac428380f1017a0f8c0728d9b02de36541f58d5107e6075c6c8803722b21fd41128131040a1ec43ef81ff0a9a0ed408892a30afa1702102c4e109c611e421d836f254507fe6a89159044a03946cd816f1b2a0fac2e141d787d610f42a791830f161e243ef87af09ba138c1e3813123b21712078c0bd07c605bc6ca80e51b3635441f980f11b22075c6ce83590d62365c323854f077a2e0a0ebc5df017903c66a89271017a1fd408881d6817b03940b78d5101e207fc8ac87f524e250a405e84430c0248420ffc16f1b2a364421e80e51b3635441f9836501e2365c3238b7081e336641db80e501e2366a0b7c0e51b3611046c98d5107e605bc6cc8edb076e03c607093b31b2d03962c58d51046212846ca85dd1b3a05646c983f32142017c00380110262053410290e700a6176c16582071b3211f46a8814f17ee2fd40ff80e50e561ca427e876b0e2e44b4154838f0a62363c0788d8c8943354411883f30996300402f848b1b2204c40b583e117ba364a245c2312142017c008803312ae3f4c0ab4489804e44ba220c0e11aa207fc6cb83bf09a905463608151088107fe08080c5212207fa233c34515721b5457941a782460f8428d85e10d3a069c6978379090a1474091908b02f63ff497e925080b30d9c02c444da3de1b1c220c36700bd104604c8dcc87eb298c3668a60879734146a943559a0a33a215ac7a504e506962f78cf08053110422385ef05161952013c43d07ce0ee4211850308f61de43bf87850f221e647f3916b073e135c26e8471089a1284000802700520d5432d860b056a4d1c20887590a4a179a0bfc48b034a15c429f817e86730edc129431181c2015a14cc0e122e909fe13f894515b2119c564427f84fe250c22e8ace84ff1144227894a84ab2b545658451089e251c7fe8ae0849f0c443eb420187d64b62077c00f000e026a06bc3fd029a50ec62140998132364c04c80d71b96084c6ac80ef1b7600dc94092311b8e36041f5847f1b9214cc67d40ef8132035c6e58d5901de00947e391db044a371c1e58dc881df0fa41cd809901ae372c6ac938f01de1e1c3ec916b24ea371c21d814726de093c3d940ef8132035c6e582991b42084c6ac87130f9a1dec8c885950a6235b402b8f5508f2456c63a944681af02646ac80d70bbe03bc85a8dc681df02646ac83f307c6161c06f847901de36ec1f485df1b9e1ac41008025006600d412a83b70a0e10f4a06916a84ab132c04c80ef1b7616cc6e4855d1e3d080626580991ab20fcc1f1858701be) (ReplayFast.packedGroup 6 0x507c0d692a917ce1284078403f806e146c1f182a907aa176c1ee82e5042a048c2ef80251aa62ffc5fd8dab1af6050c0818d69043e1bb40559149101a50fa01bc5df004a00dc6d58da10a0a33a423d8bfd17f2354c1df848903724a1c6cf40378bb60f8c2ef8411031600fc2cf8193033600dc0b7419b8316066c9d584110a0a11ec3398804833710440c585a70bbe37746b18c2b1852062c345822107c602b419e8587255609ac8139299032646dc8858d8b054a35dc9098323062e10a4923855913d1062e11083e326b2177c2ed83e3015a104401f83f306b216740c980830a620884955902725320b6437680ab0596124c2fb914906ee099c87a811f0316362c1378d7683170a9423d8505012635d4358818b254e4eac0dc418b95ca09145a9403f9ac6141495592990682353c15282cb05a23532012c5df0336062c1a985b3004a35746aa80ff03c607b410581e1043e0d5c520402581fe062c0f6803f07c60fcc2c380df041600940cd818b00da374410f81e101ca098415881a2807f0d4c0128099007e0b4c1c74353804a082c2ed8d610822376c01f80570e2a1df40728d6107c602b46ea847b0a6e0e541be8800807f0e9c072402581ca062c056803f0bb607b40128d5d041607842ef821f06ae078c520402581e20edc0c581ed0bb6009201fc19b031635542ed80f1076e07b4012c025007d085628d8ccd27d235520cdc5df042a35740cd83f107da35841d68d568337176c10a8d631aba0f8c0c581ed03c203940568d5b03c60d4c0cd84111a9a048412f83590292265a1d5c5370a9e0eec2564215842a0ed407280ad1ba2176c6ea83ab006e48c40a48306876b062c2ed81ed076a0f7c07243b58bb60edc1df80e50bbe03c41da43ab831607b42ed80ad07564eac1efc02507be00fc3c184110e3629921efc5df031607b42ed802522a200fc1dacddd06a610421d5cdd1075a36f21d3c5db02020a94087813b0fea3dbc6db8db3075a36b201fc5df07c602b41f983590416062c078851b076e0e9c6ea8de1007e141c51c43a784160e9c0f0853722a228ec52090890efa16742da85b70f1e037a1d3c0ad1ba2377407bc6b10a0e2b92012c5df041602b42ed80f70b4200941d38131076a10441d5810102420bac6e88d8512be35c21dac2a500ae0bac3888dd11bba1e441d8c3eb099d0eae2ed85a10b5e082c07b802502820f8c1f980df015a120c078851b098610842f1814907620f0c22183b50a9a087c2368db2804b0fcc3fa805b004a0eac152841107632f8c07843ab841602b402b82eb0e2237446df878522d503de1f98ccd027648c4208805f001e094c0fa80f7059e04041758d7086eb102c2d7820702920bac1ba82070292015c38a877d0bc6108417580ad0bb60ec449f83ab26fe10421d8c21d1b450eae10e81f11ad10e9e056820707c635846ea8de11bb60fcc06f847906fa3d7c1db821f1b6e24fc208838b0292081c175821d1b510df60568dd5183e308c6b085010a3610441df848903724a1c6e14375843a36aa1b8c05705a71c5c7f3934c83730a9491b419387e6037a0c1c2611b0505be91882d282871a841f985df07c602b428d812306b2508c096c64f064d03fe056816e81bb02b421183bf07261e0c38d80e1062203947088253018a09e46f240ad81ba04b405685df1ac60fbc28a80ad07c610341db80dd030604b40a184230a120e4c2c1877f07be1e643248471087648e46a740dd8306050c09680ad07c614541f784c70bbe176c20680ff076e064c0dc8371084603721b8c49502120be47048dff1c0a09ec1d68dfa81bb0edc1c9877f1fce1e0438487df0bc608ec121850923c638246ff80dd1c0906e626a8e628327378c6fb847d02124ae20c1c12d015a0f8c28a83ef028601cc0c185db081a0edc129820b19d204fc6ae4183828610a4039812d015a0f8c28a83ef0bbe10341db8253040e082c0c184950862064c6b18d530a1219240dc8b928327176c1f184c7027e38820c1c14307de145405683e3081a0edc8a7877f1fce1e0438487df025a094c121823b0bb6177c086839b078603fc06e8e09094e398a06ec3b709ba0fa42a78182815b0dd406e91df03260df41098143025a0dc4214905b015a14cc72e43718426050c09683df06e237da1bec375032604b410986b923be03740a1837d021a0f7c27c8df486fb04b435c814304260e8c21185e3213e0ee46748d5d087e38fa0c9c12d06ea477c0a18495032639649ec83bf0bc64e641e64375825a0dd47038e05025a050c29982730f0213f410984f9225a38242ee8e0a86eb04b41ba837d0426050c08484230746178c1dc8e3f26aa35721bec12d06ea0df46af9355077239021bec12d02860dd408484950846178c1e6820b1c5209ec6af4375825a0dd46f9814308520df4923858304a614241e683791cc10df60968375077e396217ac46b05e90dd60a1812d06ea37c41df810904260e721bac14306331094032810504260b9c2f1805708d61c5417ac71d095108be2848df68327050c0968109021a381c8ef8df283070c642bc41478bba35820a1c183028e050c1f08193079a04b4117837505ea0ebc6af83b1077e17946f942f586ea08bc0c1814702860f840c983cd025a0bd427c8d6085eb0dd41178183028e050c1f08193079a04b47be83b11db60e9c1db82f50739)) (q (ReplayFast.packedGroup 6 0x1e746ae85070dbd028600680071abe03fc6ad8213280501eea1881551f8d01de15a934c801b003403b80a1042602c42088da10a7201ec8ba8c01271d01ee072800d016210441188c0d181601ec1f98007019e017c6b6813b004502c603d800701ea0a9405887e7017903d603b80a1042603fc02b87171fce03d49a68da281eb01dc211909e819f38cc11a823303fd028603d8c8b0162003420880770142033c94980e4819f033c6c483191ae9033e21180ff01f635bc18c8d82814301ec63a8531004209b410d8181191610dc01f9379192202c403b83f301fe001c104825901424ac429485410bde110c3b293ab042645d2050c689041207bc03d800d07e600fc07f8007045243c480781ff0142055c86a40b1801a104403d82e5000e03d41524077800e01dc6ef800d1b9603fc6e98c1b182e12246008dc080ef001c0068dcb0162039407f80071ba60fac23d8c1b183a305c03b82a5019e4d3424485030f4236c46e040cf81fe001c6e983b7018f11ec09a40b1800e00346e580ff1ba60fac2d980b11ae610a407f80071ba611ec60d8c170285025e28f80bc80f7003403d80990b66001c0678097018e015c152810f01eb02c408180bc818f03fc38c871109fa3f7ca1c806c812f033c006807b013203fc0038dd3075e043c1b8407b800e01ec04b8dde80f7003403d8007012f039411887f707e63004119805f027606bc2c482e280f703fc2088dd51b6e11ec087850300f50036003800d012e03940788ccd076e033c0638db71bbe05241ce8dda819f001c1e640c7801a025c0728ccd000e03c41db80c7075e052402b87150efa37641758da7000e3074072808301e20edc1f9803f07862f8c8ac87f52862455411487d31ae6033c090825a818f333407883b7276615fc07f8dd11b0a062c91381070e22086204bcf95001b003428d80e4801b0f8401f8007001a025c26184c10d3e25b406381a701c9031e873832122c9025e09180e4801b00341f0803f01fe001c60e85d7184a30445f5857f07d6084c8f68ceb023a2fc2006c3e107e600fc07f8125001a03d4072851b26ae479c2608083012e190c31f85d7184a1d9c6038c11279a30aa04bc4830d3e25b418e9263019e031c87880970642062207ac519249d025e241896d21e242e201fc097007e03d4210800707c205bc10981830bc602f428d8113199a05240c681a71b6d06361c9877909de3d6433984792715044e01f8007084205bc1098183017a146c1c9877907c2025c07a80ff1ab635842bf84ef033219cc08941838772025a0b7c09701fe001c6e980f51bbe10841dc83930ef21e148c18dd8812f039400380971b8203d46e1857f01fe36f41f58d57007e108466680f11afe0edc23f81a0812f00fc07a8421000e02f40b783b7034e0f342f181830316042c0a48ccd17ce35841e580971a99062e6db93b31b65060e01f80071abe0ebc666814882df4afc01f4113a43e353a081c2cf00ee0b5c60140b1800e104405e82a50202040c0c692310276003c973403f81ea104421080ff000e02c46ef8dd5042602f401f80570e2e3f9c894403f9ac23094208810d007e0a92058c0f50822001c0588d5f183a10c408980ff000e02c46e983eb01ea104423d8c1b182e357c21081438a0644a424492370f4237041db8db0816302c421080f5082203fc10980fb24f63742058c0f5082203fc00384310162356c6088113854a01dc05e4103821a3532058c3eb01ea104423d80b1042633ec2998d5c81630fcc08080f50822001c15280bd059e48c409d9427006a00cc02f80b106be26fc15040fb88f60fac2bf87971fbe0f2438d877900ae164c1cc40f581ca03ec11a823307fe03d421080ff000e040c4df89bd086238cc0ff828b0226451493893ab0bc60404153813b0161044e1db8be30bc648c4153410387fe03c45f183c31f8e016c2e78141228d03ee07a842101fe356c1f880fb1ab2177485f851b1ac60edc3278d5d0a0e19245708d63000e357c3ab84a30cee354c10d8d5481f7001c6af80ff1ab6108423d85dd1ac60bec3d1877d000e357c1398d5c81eb001c10382131abe42741058da681570d8407a8156807f01dc6ba403795c24c641a24007800e0392012c5850325001e2ed800706de001c6b080371aaa02b46ad80251aa61b24358821d204e4a641ab835f046e083c1b689c71575001e2ed8007082203c42ef83e3015a0fcc1ac8037007e02ac6d98db7040a342a055c3f30bb6001c2088ccd01e22f8c01f83c30ece016c28d83b70bbe00dc0128149041e178c2108441226a044494c8dab19d2141c1ba8254807f00dc0568025083a368a003c5df006e02b424a80ab0276001c3fa818d007e01b46eb8dbd0cf2108c28483f9225d00fe23d803e815702b428884950bbe00dc153803f1bae360c21185090156160a01fc5db0846140c9a692350f420edc1df83b90f22376c1008dbe800f0fcc056813b2462044c99c8069284e017c3fa80b1000e00cc1af81b5180e18cc5e98489182100de0568025006e356c6d18c0f1822177c1f9822100ea00fc6e381031ade09b421185090156160c6c1813b246203ec8ad82112411040e01b80ad004a368c6078c111ab60fcc01f8dc70bbe01d428480ab233a060a055c3bf1ba100fe110817f014d00de05683e30bbe00dc15483dd090612142ed86bf007e) (ReplayFast.packedGroup 6 0x4b0c14d80ad088e146c1f0802f0512045c8f4921f014a18a421a8417212a006c00f807d036601140ee81f525de0c0c3eb86ef285901f601d92c3053602b4223851b02f61bcc18b811506061a542a38e2704464f5a016c51b015a00bc14a829b024203347e0817503960c240ae400180764b0c017829505220a7414d8001005a02b485180cd1f820edc1e981cd03960c2403e836707e21774216407d8846018406385e304163892016c00100764b0c0178c35187238447098489077244bc70a87830e360384188806121521234184831502fa385c39d8e0c800300ec961802f052a0a4414e829b070e00049e88de51c22384c1e9810d077200b4706400180764b0c0568001016100b610585e2800302b41c3843100764b0c1df83930efe1e6403180011bd638f408680c680030efc1c9877f0f3200ec961829b015a111c144807d1bde000432b802d24f24dc4205877680030efc1c9877f0e3e1de43c280ad0a3e177472a854f22ee3fdc5c8800108ae12a203ec3bf07261dfc3cc8503018e10f41fd8b89021a147c6fb4063815a4b0c1b38e3b1c8e0fec2ee8e4e80c3031408480ad1c0630c461984891bfd00ee01d801d005e075418480a103a2153414a8291053a46649688fc1076e018c70b8e1100a6018470981371c2a10f41f3839f0f0e1c4c3bd831122a60e549b081071c1a14c470c86b31c1d018602983b7018a108c2c1809300c227a405c845513c1018e0ea81d1005e00ec00e8081009500ee0e8803b00a2018c1f0803b014201f420583c1053625841d284470c0206542e3855680fb0f040494063807602840e88289053601441e08063015a111c03e93d480c7384c0e8803b00a237941e083b7007602840e88289084a453c3bc877f0f0a1e6470b8e11186a30e42448e1500c6024c05e8e1d0a1219242058b92817b0f047088e17076e144c3bb843b22ee177470d4093851201f603e865680c7385c9b88e1d00c601f632a85ed27a5018e49a89650ade177495e8962807702840e8802f05120a6c9e880ad0126018c027801f00fa039405e8fb9088e17bc30084c70076151c32a83e306ce389c07a8df11bde0efc06340f5884a116c5b28469173502f69a780b1017a177432b80cf084e0eca072c4971f8a02840ec829507c247a418f84c1051e4f1a03ec06301264f44050810100fa444485f407d80fa39240868df080fb024c9e88063005e0744027801f015a0284144829b00fa111c263803b07c60d9c0868df51bce37cc1df821718f101f69a780bd0bba195c03e40bd8aae17b432a807d870e0eca031c09327a202b406180a103a2076414d83c1008a111c0308063020202d403e80b0816b0f840c384c080fb0f041db80ad00fa02f41bc80b501ca391c2838e4e81cb043411740bd817a04340878de8817b37b40858e3080fb04041e080ad02ee04c403e8e471c7610f41c38afb047e29ba03ec10d1bde2f746f54063808a018403183c1076e024c9e880ad0186028414d80bd00fa0f848f485dd27fd02f602280610782024c9e880a1053602f41f091e9030e01c4260831f0c02048c4e28700817b0114030806327a202b41e083b7018601f61c383930efe1c7c03e8ded185a30bc6f784891bd5024e9e8851f02ce05b47fe80bd012502d60568387072646b43bf863b0f3211dc32480b51c8a319c2448e4e817b0284056851b053603e49a780b10a3e0744017840b009e007c05e89db019e04347238e3b070e499a067cdf7070e49e205ec5450bb64af2058ce511c92315c62984891c7d024e9e8816d0a3e3ff428d8501015a02840e8802f08161024201804f003e02c405e89db1ca239246f88ce908f6500c2128093031e262a05ec5450b3a0dea058c023066a0e1c93c8df0815f187c32a40a183a2075401780a1003a05c402540a1814202c41e08431014a0f842ab83f1015e12ac0b540af88620fc42ee83e1051250dc14a85c70b9a0e140ac80df096238740578e1481630f040e8802f052a0a6c0568fc1086202941f0851b0aae0fc42e3838b02ba02c4030818701bd02c602280df096605d2050c02f0142428c21890bf07e202947be8556814b18042f68434814302840e8829505220a748cc93d081430744028409787720632014c3bb008631940038649012e395421e85071c36146c050816900523fcc7158537174902865bb8ba908024d0413883bc812f02b470d4043814a398a01fc0ad018a4f046f2400d80da02b47074007801a025c6a680e50162010c28c83e1001a00fc8f48147001a001c6af821301fe356c6a7857f19d5025e05880430a320f8400680071abe084c07f8d5b007e039409085dd1ac215fc1f591ec808700346ac80ff1ab6001c6af821300860a941b84043801a356404b80b1000e357c0218d5524fa051a04bc00d01423532021c3db243604641ea83cf001a354c0038d5f007e14e404b8673017a151402140bd8162147c0724097800e00346af80b1042644841db8097081902c600680071abe084c07f8d5b1ac602c46aa80bd1ab211ec33a8505094a2c446a78d4d07b6354c29c84230be102f6003800d016235546af8213007e02f428d93570ce61d5c6ae40b1801a357400680071abe358c058857f1ac219dc10980ff1ab624fc2998d590b3609943ea81490e360862058c007001a357c33b836d042603fc6ad85990fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x412c000839b00620edc0218e17005200ee9e68e148063002400185df0d420e0c98c85db209600041cd8e1700520eec0218085005b1ac470a40098072001c00e80030bbe02b409080cd005a409403986a109b20cac15b93c48003000471f80390082385c000c0030bb600240008039000e106c7214009800200e40048e4d000e390c06e83bf04f24d5472a80c5018d00262ed80028003002404c800107da16cc01c800701ba00740ce40019c2200e40039355188e02b40048e3b189238f4003847b0a060efc0009237021e018401d8e2e801300e400481210a3602b400183e3000e177c263802d204a391425b8e3d00e6023432540098b6600e4003841b1c21000e01880030072001c037851b02420334004902518b201cc03e9181264603bc7e0406f8006385a018c00300623922001c03100720efc0378e4b1c2614cc0568e47072a1e043bc80951fb61e14003836726aa38ec8b58003032e1774711808102e501be1df8039000e0074000806f1efa02b428d8121019a0a5c81280730ce61bcc4b0842107261e043bc8fdb0f0a02546308e531c8201f48b58e29288a508204ac2130ead01f601c851b204a0484066817506b607f4056801d012a41cc0ae82930fc6019c0cf80e680e700e428d9025024203340ba835b03fa02b400e83e126fe487c9d0907302ba0f54149829f00ce02ec0ed937d230101be70c83bf0a660e543c08709187630dc01c80e105324ecc70d82650bba014c70e81070c92383c2bd80c103c2383201fc3c1000d00c6037807d0062001a01dc039023e033400e806926924f1416a922502723fac8924031806200ec0568213000200fc035ce211c4a310461e8488807f108c01c80cd003a125429c91c9213e1e04080810f00c213f4a12806926921ff49e2912d027a04e44df92731fd644940bd845f0a3e342a01dc03900e63834708806b0846288c84f803f1c1d00c601c801d00624b0c1e0803b1fa901f60378213092a01f421180972152383c1eb8310812f001c049934f092a025c06283a31c2d025e01c826d0042046418a848d0145024e2118007092a00e4708806b0772288c2f18e0f08a6031203ec49500fa001c040c27b007101f60378213000e02b424a803926aa0b6c05882f9074501be01c8c5b18be38640568e5309123904020d355000d00e60378039008202b4709406f808202b46f28041015a385c08681f10f06018e38d83108083001c03180411bde30bc61684891bd60f04281803908620e1c6f883bf16c6379428f92f7019d018e020803900c639441df82530426082c70a8e5301423892031c10d2806031c109820b077e396467480b10bb60b7a020c0391c9200e41c38041077e0e4c3bf87990ef21e140038e4708c238ec1f3843d073e384c2a68062808300e41c38007077e388c29b83970efe1e6470980630a9a11b201cc039008201bc03e80811c3613e470b4081800e3df4040851b07c2109c0498e5b012e38fa049c51b07c20efc3ab83a3012619cc0808432810337d427c8df080fb00e4037804100fa02946f28def0a3637c40038f7d0bba37ac6fb936101021d5c3bf81010ce61e6427684c2814b029470b83bf0bca0e8c7078381004502961f883e10a3610341db8093884e45542f18781004613f490f842f071501be03e8e191ca637cc0378e59000e3df42ee842703e23904730877f0f320fea037ce531cbe39640038f7d03e20e34720404180fa084c1e680e10416394c6308df31c5201bc703802308fe0104109820b1c5206041e681231ca6091411d80071efa007c0048e41017e10f44d8918513950106630806f0046381c2c58c7d05963ffc393877d03e2396201cc007012601f41f080411c2e03840528e1107da0f049a78427077e17942f18e0f0202008c3508039090e503a052c0411c2e024c03e8e15084e07c43bf87990bbe0fec70e40418126146c7be80a51c7e16541dc87830e36010467480a7083238d2020c20b05c201049f48e34814b176c7be80a1014a390c2ef8028814b024c03e80a51c42109c1df81f1093e177c32484d6814b0eb4712838d03e102862ed813e812737940038f7d0bb637ac6f88df5075a04fc6f3408184260e8a03ec0ad1bca0384213850d09020fbc1f08e17077e4e2c2f1810124ae0a1c07e869c80d730d461c8e110912385202bce111c2e38341d68e1a805f391473183ad1c59000600080091c2e038401d92c31c220f840178e1908e60e8c70d81010eae0fc42ee8673030a08ac215842c805f385c01d92c31c2200bc14a8291053a0a6c2ed8e1b075a3834655902107a601ac12b400980764b0c5b081850a3602b4017829505220a7414d807d02ba00241e9817502f2040409189c7060645d42ef8e26801301f4016851b07c2020409180570012007c0228303092e3f149c581b123e1015e091810100764b0c14d80ad088e146c1f082890092079424b8303271645d425e80af1c4e16bc1274009820200ec96180090606178c02b84270e2a37ac6f389ad1be10026080802f0126081c8ba85310012006a049c1b7274e0352040c02d007600bc040809300920774050851b052a0a24148829d053602d40da40a1852a00b4159802f2159024e28d802f053642fc0279111226e06ca040c29b015a0a540ae851b02ee011424b8fc527420c1437b8203065a271a03ec02d0076) (ReplayFast.packedGroup 6 0x40405e81118082136a05ec01d019a012c04f8085057207aa05dc111022902be05d80af00bd00d601a80bd017105ae7c6843d1f3d056e00f815a80c7174c031415b81a603ca07ac0d101e705cc02540dd8c662f8424480f4814700ac068807a804b050c0a680a2800b09449c480390e461c84218808d01ba016c079814d0222123c0128039076e0e4c002803f02b604347408c73004e39f20adcf0f1e663ca40f0843d14dd03ce06e808d007e04ec079804b003e33942a28b8b09763c4421e8f0c81e70b24160840b14fe091c5a3856901022d12012c285051a009495482e881bf00ac046805b00ba1c840ad801f009e43340d2816b03e607dc00d807101e6101c06f416ba15e056e4ad82231306091c4cf4133811a097a051c5cb0bc100c6051802b003a056c02e81af227617cc2fe813302ea101401f803102d50176046802b00b905e6015801d071201720bbc40b02eb00ac00e805b00ba01be0278331000d013601f806e800f0134003404f809e001a025c04b000d0146028800681a7034c00340c98192001a068c0d1000d05ce0f38006809301240034047808e001a022c045000d03360668006803b0074003401f803e001a015c02b000d05061468140806f404401b413987ba0d3a039c4b300e500062838000825f04e4097417183c20eaa0b7d39f082503a602080e8801f01a4007414f829e0d62043c63d010d0516051814482db028c12641498b4605220b5c0a309310136015804c809f00ac027404b8056012a0b4c0a32119057605d8db881eb03d468a415981ea344a0abc0f51a1d055607a8d1a82a303d464b414781ea33ca033c08d028e163c3358142801f003c033811c829f11940a2406180c206a2096d25d262a017a067c3eb019d018605a80a300c207ec02f4123824604b49ab414d87c6161c0a1414b87ea0c3a0a4c529082900060eb8000828f1134000414582a200020a1c193000105060ff800081e303c4000413f844e000209ec441000104ee1b2800081af035c000413985ba000209acc01000104961ae8000823f4594000411d8616000208cc6ed0001036606c8000822f48c40004115a4820002089cb8d0001043e6668000816702cc000410ba8520002081d431000103fe0c8800081fb053c00040fb9a92000207ccd0d000103d63b3800081df428400040e5a292000206ecbe3000103567af8000819f4b6400040c1a1e2000205fc76d0001017602e8000806b00d400040bd8452000205dc22d000100ae015800080bf017c000405b80b6000205ccfc7000102d60a680008163050400040af828a0002051c3fd000102361f98000807b00f404680a314e100c6000803106c90296541845714f9028e2288a788087010c05189770db6254a051c6cd0daa254204dc00101de026c74e805a8143191c0004097812e02b428d8f9a812f3cd42868f3c812b29ec54784d315010246048893b12660bcc4984093800241740a79340812324f449c89371266134c2248f50807b00f449c408d88c6115c537403d807a24d2043c2c90aa501ee00083f300f502160008035039a3f1a02cc0010652016402f4081800240cc7e3407f85fe01fc36b86d10dba2d7a03fc07f0daa1b6c5e8407f96b61b345ae407d95e22bcc36b8ae480f308740bf841c80e712bc0af896080df12e4000406b8516466a031c6c70cd2098a030cc6f000100ce00080330296016a012c00107c612440124057a73e4fd47b0404392ea25cc367894e808308c4000403d889624da01cc001015a001c8dc872322364e240298039007a03842f183bf1d0500f6000813100f2475c1d0806505ea1c9a01dc0e120c23a1a01cc0ad0132000c79c4031829e1112017c07f00010086001800d80020f84113857d07fa1204286908d015a0034041869d12f60404003911b214a0a8c0708038801b0f84056800d024e00bc0e4400d800200841f0822707fa00340fb805c8043000428683e117c63d7a006c00107c2089c2c6803107fa1204286908d00760604010802d037606fc01580350066003201dc00107c2089c2be80ad010600f4080895b0073339401c8f15060e3d1201cc59700c61f52016c18100422f5c0164031882a404c8cf402f800214341f083fd090202b4093842b050e13a2016c087007900a636480ad0a8a33944ad8aa915ba142c3da8803261e2bac37384f327ad00363448fea8013000400483e107fe0d8a004c001214200041ff8be3217d000e00090a7000d000600380030bb6000401483bb001200e41b3802f005a020416d800c805b000c2ed800906ce00bc000839b005900be00185db00020e6c01780ad00ad00be0018001073600a42ef85db005e108c32483bb093e01aa006c2f9018e288c006402d81c2024a014c00900020e6c05880ad1c2d002600185df0012102c01492f7000d00a600185db0012100c2ef850d07c6146c205800107360ee402183591c2e00a4324802d17090026001808307c600e400483ef0902423411c800300120fbc240908d069e467a004c00700620024000839b00060f8c01c844704e24d0419f92ac80130104000839b0006177c2ed80090772010c70b802907c60d6401d40418062001c00185df00020e6c1f1803907aa100426284bf25ee02449a08954806300041cd80410c8609c40308401006101861a780028083000c2ef80090bb6)) (q (ReplayFast.packedGroup 6 0x31d42f0801b011606fc103805525c60f4465440558a660e443c08743049101160568d4102b22a74109842101de06346a2402380ba0104011404395ae134c5754023800203c4087803d034e01141db8055008633a403180231d6231e47594063a2ea178c29c924a808b0234015805b01620174041815b003e060402280c080ab0234015805b0162040c041895b006a0152021c00101e200f40d3808d0056016c058803f015a04ec081851b021e020c01a804300ab056c00f818101ca0116823801a80870edc2a2822300862b7456b90150896115c5748acd25fa2522021c5330a6e0ebc2f28e92807b0234015805b015a0004078803f0276017428d85df007a0124802814d0906010c04e8f6700e605ea021c08d0056040c02e80010a36176c01e85df01e2012404281df015a00fc09d83e100c6016c1db8083024205ec8c082bf1ece08740c080790ed21a742988045008603ec6a5836902a9010e0218122808b34cc69d935102ad010e2838043024a01548da404380aa03da01ec03d003a0334025403d800201dc0a68483006a146c2ed85df011a02b4078803f027600ac08183e100ba018c02d8083013a458401e800b03e6012c069815f02ca4b4c2a982ef028e341c25a806c807b0534046802b0206000428d8483013a4584087805b01620aac03b848508f2161c2ed85df026203c401f8081015a04ec1f0805d00c60edc00d804526ea081c2d585af0122010c6858071007a07842f28e9480870234015805b0002146c0a68485021e161c241809d26ea16bc05680f1007e040c1f0805d00c604ec04085df0bb601dc8b080b10556006c02282070b560244261816108f204c41db814b00fe010c1b9809505da0db423184571681025603680a503c23a2c7c28ec881230edc259864f04fa0194048806d012a02967c093cd1ee10256283849d0c920d445e14091864e02443248325176e159459a82f1161902467558507060210f41a3406580ea342c03285e51d6901960328091012a0c942b080a4813b508c140824080ef023410e8181083a3dd405340719d6a3e14781406585ee07840118e94804f020c046869b0b3e169c11e834e800302b4046802707c6177c015805b022e013409885db00020194038842300ee01d477b8f910a120ee42c140778846140c5ee8ee51f32478c8e083b080e33ebc5ee8f9680cb02647d24001804e02b40158117011a0f8c2ef804d0bb604ec02d8131077e000404c8f9f1de63eac7c6816b08fe141c1f38f850c92137c75387ab0f5a0074066877b0f2a012c1c98475200a108406d87768003009c056802b022e02341f185df009a176c02d813100ba089403280710a12108c1df83930b061e043ef8001018e48dc7718efb078a0f1c6844001821a0d2c16680011cdd01c605680270bbe00ac08b83e3009a023402d813100ca14241df801d019a012c042814d08f248dc080809d055e17cc2f581130c2101961df80750a06108c5ee85831dd5009e0328027005602640778fa8804f01c4015811700ca02b403b80af1df205bca01815b003e009a057c42302120b9c2f18503077e3eb203bc0ad00ca02bc046802b00b604c40818083006a01dc08480e502b6256c0a080bd04163da205ec503018e475c1df8eb0815f037469b40778056045c03b816e80e3108c03283990efe3f9c03880af00ca02b4046802b00b6045c0988ef917ba4d3426481051ce5009e0138e72815f01940388077811a02bc01a80830056056c08b8ca901c901c621183990efe3f9c0568083011a042489493ef1a6e082c7b48035015e056c0724065811a02f421180650056016c0988117003e056c02e80ad0426009c2188071009e0edc01f839304a6178c3bc8109059a1e4415e8e6e80e3023402d80b1022e040c2c88083010a0c3407285e90bea17dc31e854100e2032c5668ac904fe2b3c29980c308b2320480f8ca4804f00ac08b808d0206108c0568083019a05fc02583b7010a0e4c2f180e5021218cc64f815117b2009a032c0bd00ca038c05e847b0a061644046802b00b6045c098807719d209cc3bc8791057a0414166810b007e033a03bc0bd00ee33a2071c0bd00ca108c8e4877f1fce4d343bc879101c60dfc2c8808d0056016c162810b820a0b3409a834a820b020c046802b003a03340bf8103009600fc04281eb02820d22032c423015a020c04680650a7208348e4837f0f0213f489680750a3e00ac02e805b20b6041400e80cd02fe012c1db803f03be02140f5918119ea04ec14682c7050605f41ec8960820b01047564065815a019476580e38056045a032c423015a0234015805b0262042c747810501c6475c1d0806507521c9a085c0ad19ce020c0468175076e084c24d40bd815a0234015805d0132016c08b813102160edc01f80bd00820e4c3bf87990ef21e443c28fcb0b223e7c7798fa51f1a05ac1a6847f07460fec1f3916b09ca041c99d87fa817b0174020805d013200ac046810b0222033400e804b010a040c2c880831a560d34072815b0179042e0bf811502fe0234015805b0162045c081805d0106060c0c2815b003e1d8c003804f0216030c19893ad203e326a0c2c08d0056016c09881170132017405680411ec63e7c779820d12bd060e04c80411d4d05fe00e80cd000d045602e8099022102f604c805d084216441db805722ea) (ReplayFast.packedGroup 6 0x2fc06b8018800b002c0038005001e020c04686c9006e18fc012403780ba0104364800d011a00ac02d802900fe139c01b400d803a003201bc05d081207dc0a140298d922612007c005011a003c0bc4017802e0172002c005011a1b24016812d0e9e0042002c0030d9200d419b8029005e000c21886c9006e2d2c5a189c90da200145a34037800610c436480370daa1b745d089ed000b41b43299005000900de3648b970da62e4c802824714e100d600184310d9200b4290802f006a00dc5cb86cf172900de36a86db174500d65a58b490d9a2d0a017c003271100b60018038805300e4290400b8006001c04686c925e60e0c02a8045065a0b0c160800b005214841938021000b000c00280508053000c01c86c9011a011402a82c10041002e001808d00aa0b041c1831301b220f4979800b0072000c04f900300220512005c08d07060c4c008812c800f000c04686c90016008c0158103000e015402282c305820144025801d00720014290802900fa101c02c4029a3ea046c4d540078006023401580b901061b24003863f002e00e4012c029080e05d200bc08d0d92174c09640078006008c00586c9004a000c0058abb005a26ac011808d0056016c364802f002e43ac57284eb15b600d41238a410816001c22c8ac6806b1b2412e903b068500b6001800b011a00ac02d80830d9200b401c801715ca13ac56d803504ba18f40bb4035803a00d44a6804b200a117457840358de22684578844f15a500b6001802300161b24012c0170a422b9200bcabb0db62bcc55d86dd048e2bc488c8a408017000c0008003011a00ac02d80b900161b2402a82c1008a257400b80d90d5e0144025840b080e007401280050072054c1994017811a002c06c80830d9218f41618055006a0392005c6c9002e00dc802841f007a1b4c01680078006102474b900515d22b14041808d0056017402d802509ce001c19881670c8233442b18aec800f000c015808500ba00941ee808d00b6001c005801f03d60a2c1018001015500f600b86c9006e401455b8aad010602342378459005601744a08aaf00b6190c19840378d92102c0168ab10da21b3455b9051157100b636786d50da62b8c88c8ae0802f1abc3648017081600b436a8036805b1b2455886d10d9a2adc98c8ab8802f014400b86cf0daa1b4c1238a39147a1bc451f40178006023402886af0d9228dc015804f00b6007400f8039002e2adc368901102ce148200bc003011a2ab4015805b00ba02cc35780830d92021c1b981c303b22a7c55a856b005a2ac406a86cd07c6119c19d86a923660b9400b8ab2805b059c9dc4029811a053c35e81cf0ba613c402f4027811a0f8c2ed814e802300440774019800602b409740118022047a001c023000500367fe9005009500260e982ad27a1000e004802707c200ac07780d50bc200fc02e808d0206016c04180130006003409d8029023a4fac05b802d0076339400c403b803e0702016c02b0a8a03b400f804a8033023404183e100121784009801900532a2c1c584d10d22432200cd3eb00322e945c7845112dd006600c896308ae2e2a00cc463089625a2006c00907c203bc2f0808d00b61254265813f233e04dc03081f703f61a640a48127005a00a2001c00907c200ac077801300060184006401399aa33643ff8cd080070f8401580ef00ce009c06a803f012602041db808d00b600d402e8083001200f42a2804d003a011c0018f4506aa3d1a001c00919ca178409880e10006004c7a58f2f02e23c52001c00919ca0f84377943700d64e1c001822300860062009c00901c20f84573822303ee0c6c0a18053084211e401d857f002611cc786404d804e0f8401580d5007e0204004808d0106017401a803d0a8a4634081805b009a07e41c593eb00d6423c025404d803606f420b8089015201aa01ec02b00b6007c0c0801b037a003c079817303d2092a013c02b0a3203bc00485e0804300740254009807a0f940268021043e0464120853102ba06ac09585870d4200ac04183e5011a177c02e814300b60474242848300d64fac004829f12ba4aa40f583b70096007481790f502020a62010c02b0bb60f942c3812b026602342ef805d0142050c01a806700b6040c08e813b083a0e0c89a806b27d6002414f865703d60edc205804b001600740478027024e09d410385ab00fe0192004d3eb00d6001c028801f211d000e79e83bf07c2018c004813f090205a401580d5005e000c01f802102da177c09e80930389002601180831996002479f83e100063d042c38143090a120c03682771e22038479e817100e501b6011808d07c2018c0048f3f00e2014c0368107083a3c4417e8f3c80e303846658487071604e49c540098012008c0708f4127663cf2031c495004614340388f3f0006018c7a040718a1a008c03880091e8101c60468587038e01c2039c04d1e5501c6286851907c202342d9835900ea008c0708143071612bc029807100da0e0c1b685e5020e0cbc25b8e8080e30f840a184ab004614340708519011a090410f840b1fe602ec63b4063804603849d9809680ab03641c2404581b24b72011c00107c2146c07883b70056023402d80b1007a008c066801d02424f740bd908b009602148c0808302060afc07280450bea17a42a081df06d60174112810f015a2a7421080ef0302))) (q (q (ReplayFast.packedGroup 4 0x3a402a4019800a0062003c05d002200ec0038043005a056c0354019802a00640118cd48033004402e8015003e018c1db8023008e178c2118034802b177c000c05d0046000400c8015000d006601280230031000601280230032007c02e801100820004011801501c200c419c8062804b0174020802500520074013800180b60002013c20b004600c482d8537004d00a602e801100460054031402580ba010401f80230416009c0128171005101960988010809700ac025401180560042013c023004d003e046800e80c7020c03740038006037a030c08d010605d202fc003087100ce046803280b7000c04c40578006015a02cc0830aa5015604181b4809f000c391404d800643aa025c08d0205011e00193c2808b000c07c40438106030201ec003086100e60018128806f000c66340018002000c7d5403580063cda018c0011d1100a60008f4e804f00047a4402580023cc200cc0011e31005e0018f0e802b000466f4011811a016a007c015013645f4659400d803a032405140078106001a005c00301323ce2003c01d005603d407f400580460382000c02301c2000c000800b000e1b24002800f0022000c3648521002e00d4006807e8023000c822400f8d92003c016800d006200442f0808d0056016c3648027029a139c014807e801f) (ReplayFast.packedGroup 3 0x1400a800700460c4438b8fe708464d349f78f3f0a723c4200cc0330001001e00080b500210006011801100960054003800100d60fdc9f581eb00a200841db803d009e00e400c805f0846090c4c54019802a45d42f1842300ad000600080130bba00b403083b700320094211800a804b178c062800a8033017400080150026001c0168061007e0edc00e80fd0a26256c02180d104d2008416384cd08420e4c3c1871b0426011c18840138002005401185dd0025001e00c8213004600946688006804b0044032804b00ba008c00f83bf0a660e8c1ca8101018a013c026877901ea09b48e18fcb01ce002c0298037078e)) (q (ReplayFast.packedGroup 2 0x14080800b001e00342fd8bdd1995003e00a802300ba0014005810d005e39e4742837f00823a1a005c02b004603bc005400d8002006401580230096001c00e82ad00d2003403d80212446003a002c01500460c4438a877d000a005c0128034802f008c00b402580463f9484f83b707720114030802e800b) (q (ReplayFast.packedGroup 1 0xac00080110046005400c8013000a007c00480590576001c0b1806300920604857801b043603ac0014007805600040028181081d00160328023000e) (ReplayFast.packedGroup 0 0x1400f801300060004079400380ba0064021400180ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28931 : (runProg 6 (evenMask 217) (s28931,get4 s28931 0) p28931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h24 h34 h44 h70 h85 h88 h98 h104 h108 h116 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u6 (R u1 Z42 1) 6) 34)
  have u72 := (R u8 Z353 8)
  have u7 := (R u24 (R u8 (R u6 Z356 6) 8) 24)
  have u4 := (R u24 (R u8 (R u6 Z365 6) 8) 24)
  have u16 := (R u24 (R u8 (R u6 Z367 6) 8) 24)
  have u40 := (R u24 (R u8 (R u6 Z369 6) 8) 24)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u34 (R u6 Z1912 6) 34) 37)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s28931 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5181,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u120 (R u104 Z2043 104) 120),(R Z5985 u4 4),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2942 121),(R Z7062 u7 7),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z486,Z4320,Z486,Z486⟩,⟨(R u27 Z1369 27),Z5397,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2304 101),(R Z6220 u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3183,(R Z7197 u16 16),Z3183,Z3183⟩⟩,⟨⟨Z671,Z4612,Z671,Z671⟩,⟨Z1514,Z5601,Z1514,Z1514⟩,⟨Z2435,Z6522,Z2435,Z2435⟩,⟨Z3313,(R Z7393 u116 116),Z3313,Z3313⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5072,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1655,Z5780,Z1655,Z1655⟩,⟨(R u101 Z2729 101),(R Z6773 u4 4),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3639,(R Z7728 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,Z5251,Z1139,Z1139⟩,⟨Z2117,(R Z6022 u4 4),Z2117,Z2117⟩,⟨(R u121 Z2974 121),(R Z7086 u7 7),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z509,Z4392,Z509,Z509⟩,⟨(R u91 Z1393 91),Z5441,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),(R Z6277 u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3204,Z7260,Z3204,Z3204⟩⟩,⟨⟨Z710,Z4688,Z710,Z710⟩,⟨Z1535,Z5680,Z1535,Z1535⟩,⟨(R Z2484 u108 108),(R Z6657 u116 116),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3434,(R (R Z7440 u16 16) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z913,Z5093,Z913,Z913⟩,⟨(R Z1787 u33 33),Z5815,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u120 Z2783 120),(R Z6800 u4 4),(R u120 Z2783 120),(R u120 Z2783 120)⟩,⟨Z3742,Z7836,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z176,Z4160,Z176,Z176⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5326,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R Z2217 u108 108),(R Z6115 u7 7),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7142 u7 7),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z560,Z4464,Z560,Z560⟩,⟨(R u91 Z1426 91),Z5466,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2377,(R Z6316 u16 16),Z2377,Z2377⟩,⟨Z3259,(R (R Z7303 u16 16) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z755,Z4955,Z755,Z755⟩,⟨Z1551,Z5717,Z1551,Z1551⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6692 u116 116),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3540,(R Z7481 u16 16),Z3540,Z3540⟩⟩,⟨⟨Z935,Z5129,Z935,Z935⟩,⟨(R u104 Z1851 104),Z5850,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2830 u56 56),(R Z6853 u4 4),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3789⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4244,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1329,Z5371,Z1329,Z1329⟩,⟨(R u44 Z2235 44),(R Z6160 u7 7),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3132 121),(R Z7171 u7 7),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4536,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u85 Z1493 85),Z5491,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2406,Z6377,Z2406,Z2406⟩,⟨(R u120 Z3292 120),Z7364,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z806,Z5022,Z806,Z806⟩,⟨(R u91 Z1591 91),Z5753,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2649,(R (R Z6746 u4 4) u7 7),Z2649,Z2649⟩,⟨Z3595,Z7554,Z3595,Z3595⟩⟩,⟨⟨(R u24 Z1002 24),Z5157,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5942,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),(R Z6883 u4 4),(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1106 24),Z5190,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u120 (R u104 Z2051 104) 120),(R Z6005 u4 4),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨Z2946,(R Z7066 u7 7),Z2946,Z2946⟩⟩,⟨⟨Z492,Z4336,Z492,Z492⟩,⟨(R u91 Z1380 91),Z5402,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),Z6232,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3192,(R Z7201 u16 16),Z3192,Z3192⟩⟩,⟨⟨(R u6 Z680 6),Z4628,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1520,Z5636,Z1520,Z1520⟩,⟨(R u44 Z2447 44),Z6530,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3326,Z7397,Z3326,Z3326⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5078,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5789,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2740 101),(R Z6777 u4 4),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3647,(R Z7783 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4112,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1186 85),Z5278,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u34 Z2135 34),(R Z6026 u4 4),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2978 121),(R Z7092 u7 7),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4412,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),Z5448,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2355 u38 38),Z6284,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3208,Z7282,Z3208,Z3208⟩⟩,⟨⟨(R Z719 u70 70),Z4708,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1539,Z5690,Z1539,Z1539⟩,⟨(R u121 Z2519 121),Z6664,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3446,(R Z7455 u16 16),Z3446,Z3446⟩⟩,⟨⟨Z921,Z5100,Z921,Z921⟩,⟨Z1801,Z5820,Z1801,Z1801⟩,⟨(R u120 Z2791 120),(R Z6804 u4 4),(R u120 Z2791 120),(R u120 Z2791 120)⟩,⟨Z3750,Z7840,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z187,Z4180,Z187,Z187⟩,⟨(R (R u24 Z1223 24) u56 56),Z5334,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2222,(R Z6136 u7 7),Z2222,Z2222⟩,⟨(R u44 Z3069 44),(R (R Z7159 u7 7) u116 116),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z593,Z4480,Z593,Z593⟩,⟨(R u91 Z1430 91),Z5473,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2381,(R Z6329 u16 16),Z2381,Z2381⟩,⟨Z3264,Z7309,Z3264,Z3264⟩⟩,⟨⟨Z760,Z4960,Z760,Z760⟩,⟨(R u27 Z1558 27),Z5723,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2592 u98 98),(R Z6700 u116 116),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3566,(R (R Z7485 u16 16) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u27 Z954 27),Z5139,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5860,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u120 Z2834 120),(R (R Z6870 u4 4) u116 116),(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4264,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1345,Z5377,Z1345,Z1345⟩,⟨(R u44 Z2240 44),(R Z6166 u7 7),(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u121 Z3142 121),Z7177,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4556,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1502,Z5496,Z1502,Z1502⟩,⟨Z2414,(R Z6386 u116 116),Z2414,Z2414⟩,⟨(R u120 Z3298 120),Z7368,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z813,Z5030,Z813,Z813⟩,⟨(R u91 Z1598 91),Z5758,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2656,(R Z6750 u4 4),Z2656,Z2656⟩,⟨Z3602,Z7558,Z3602,Z3602⟩⟩,⟨⟨(R Z1036 u88 88),Z5162,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1970 37),(R Z5961 u4 4),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2930 121),(R Z7042 u7 7),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1110 24),Z5199,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R Z2086 u33 33),(R Z6012 u4 4),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z2950 57),(R (R Z7073 u7 7) u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z498,Z4352,Z498,Z498⟩,⟨(R u91 Z1384 91),Z5409,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),Z6237,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3196,(R Z7211 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R Z694 u16 16),Z4648,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1527,Z5663,Z1527,Z1527⟩,⟨Z2465,(R Z6586 u116 116),Z2465,Z2465⟩,⟨Z3372,(R Z7406 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z898,Z5083,Z898,Z898⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z5797,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨Z2753,(R (R Z6784 u4 4) u16 16),Z2753,Z2753⟩,⟨Z3665,(R Z7787 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4128,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1190 85),Z5296,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6105 u7 7),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2982 121),(R Z7122 u7 7),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4428,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),Z5457,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2361,Z6289,Z2361,Z2361⟩,⟨Z3219,(R Z7287 u116 116),Z3219,Z3219⟩⟩,⟨⟨Z724,Z4939,Z724,Z724⟩,⟨Z1543,Z5695,Z1543,Z1543⟩,⟨Z2541,(R Z6674 u116 116),Z2541,Z2541⟩,⟨Z3460,(R Z7460 u16 16),Z3460,Z3460⟩⟩,⟨⟨Z926,Z5107,Z926,Z926⟩,⟨Z1814,Z5830,Z1814,Z1814⟩,⟨Z2804,(R Z6834 u4 4),Z2804,Z2804⟩,⟨Z3755,(R Z7845 u116 116),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4196,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5349,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2227 44),(R Z6149 u7 7),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3100 u116 116),(R (R Z7163 u7 7) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z605,Z4496,Z605,Z605⟩,⟨(R Z1473 u21 21),Z5479,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2387,(R (R Z6336 u16 16) u116 116),Z2387,Z2387⟩,⟨Z3270,Z7318,Z3270,Z3270⟩⟩,⟨⟨Z770,Z5010,Z770,Z770⟩,⟨(R u27 Z1566 27),Z5736,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2616,(R (R (R Z6733 u4 4) u7 7) u16 16),Z2616,Z2616⟩,⟨Z3574,Z7517,Z3574,Z3574⟩⟩,⟨⟨(R u91 Z971 91),Z5147,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),Z5872,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2840 120),(R (R Z6874 u4 4) u116 116),(R u120 Z2840 120),(R u120 Z2840 120)⟩,Z3814⟩⟩,⟨⟨⟨Z455,Z4280,Z455,Z455⟩,⟨Z1352,Z5383,Z1352,Z1352⟩,⟨(R u44 Z2244 44),(R Z6173 u16 16),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3155,(R Z7184 u116 116),Z3155,Z3155⟩⟩,⟨⟨Z656,Z4572,Z656,Z656⟩,⟨Z1506,Z5507,Z1506,Z1506⟩,⟨Z2424,Z6497,Z2424,Z2424⟩,⟨Z3302,Z7385,Z3302,Z3302⟩⟩,⟨⟨Z822,Z5039,Z822,Z822⟩,⟨Z1635,Z5763,Z1635,Z1635⟩,⟨Z2663,(R (R Z6760 u4 4) u116 116),Z2663,Z2663⟩,⟨Z3615,(R Z7701 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5171,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5968 u4 4),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2934 121),(R (R Z7049 u7 7) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4072,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1115 6),Z5215,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u121 Z2102 121),(R Z6018 u4 4),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2954 57),(R (R Z7079 u7 7) u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z504,Z4376,Z504,Z504⟩,⟨(R u91 Z1389 91),Z5428,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,Z6269,Z2341,Z2341⟩,⟨Z3200,Z7243,Z3200,Z3200⟩⟩,⟨⟨Z703,Z4668,Z703,Z703⟩,⟨Z1531,Z5675,Z1531,Z1531⟩,⟨(R u104 Z2475 104),Z6596,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3378,(R Z7410 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R Z908 u2 2),Z5088,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z5802,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6790 u4 4) u16 16),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3697,(R Z7793 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4144,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1202 24),Z5320,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6111 u7 7) u16 16),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7127 u7 7),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4444,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),Z5462,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2369,(R Z6306 u16 16),Z2369,Z2369⟩,⟨Z3245,(R Z7296 u16 16),Z3245,Z3245⟩⟩,⟨⟨Z751,Z4945,Z751,Z751⟩,⟨Z1547,Z5708,Z1547,Z1547⟩,⟨(R u34 Z2560 34),Z6682,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3491,(R Z7477 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z931,Z5113,Z931,Z931⟩,⟨(R u44 (R u34 Z1820 34) 44),Z5841,(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,⟨Z2824,(R Z6838 u4 4),Z2824,Z2824⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4216,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5360,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2231 44),(R (R Z6156 u7 7) u116 116),(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨Z3105,(R (R Z7167 u7 7) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R Z615 u108 108),Z4520,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u85 Z1482 85),Z5485,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2392,(R Z6344 u16 16),Z2392,Z2392⟩,⟨Z3277,(R Z7349 u116 116),Z3277,Z3277⟩⟩,⟨⟨Z774,Z5016,Z774,Z774⟩,⟨(R u91 Z1584 91),Z5746,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2642 u116 116),(R (R Z6742 u4 4) u7 7),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3579,Z7521,Z3579,Z3579⟩⟩,⟨⟨(R u91 Z980 91),Z5152,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1898 101),Z5890,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2887 120),(R (R Z6878 u4 4) u116 116),(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3820⟩⟩,⟨⟨⟨Z475,Z4296,Z475,Z475⟩,⟨Z1356,Z5390,Z1356,Z1356⟩,⟨Z2276,Z6209,Z2276,Z2276⟩,⟨Z3174,(R Z7188 u16 16),Z3174,Z3174⟩⟩,⟨⟨(R Z666 u69 69),Z4592,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1510,Z5550,Z1510,Z1510⟩,⟨Z2431,Z6513,Z2431,Z2431⟩,⟨Z3306,Z7389,Z3306,Z3306⟩⟩,⟨⟨(R Z828 u72 72),Z5064,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1648,Z5773,Z1648,Z1648⟩,⟨(R Z2672 u56 56),(R (R Z6764 u4 4) u16 16),(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3632,Z7720,Z3632,Z3632⟩⟩,⟨⟨(R u85 Z1081 85),Z5176,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 Z1997 101),(R Z5973 u4 4),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2938 121),(R (R Z7053 u7 7) u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3880,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5184,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u120 (R u104 Z2045 104) 120),(R Z5988 u4 4),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u121 Z2943 121),(R Z7063 u7 7),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z488,Z4324,Z488,Z488⟩,⟨(R u27 Z1377 27),Z5398,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z6222,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3186,(R (R Z7198 u16 16) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u6 Z676 6),Z4616,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1516,Z5608,Z1516,Z1516⟩,⟨(R u44 Z2436 44),Z6524,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3317,(R Z7394 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z866 65),Z5073,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1656 u88 88),Z5782,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u101 Z2732 101),(R Z6774 u4 4),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3641,(R Z7729 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z4092,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5268,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R Z6023 u4 4),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2975 121),(R Z7089 u7 7),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z510,Z4396,Z510,Z510⟩,⟨Z1394,Z5443,Z1394,Z1394⟩,⟨(R Z2351 u38 38),(R Z6278 u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3205,(R Z7279 u116 116),Z3205,Z3205⟩⟩,⟨⟨Z713,Z4692,Z713,Z713⟩,⟨Z1536,Z5684,Z1536,Z1536⟩,⟨(R u57 Z2490 57),(R Z6658 u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3437,(R Z7441 u16 16),Z3437,Z3437⟩⟩,⟨⟨Z914,Z5095,Z914,Z914⟩,⟨(R Z1788 u33 33),Z5816,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2784,(R Z6801 u4 4),Z2784,Z2784⟩,⟨Z3745,(R Z7837 u116 116),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z181,Z4164,Z181,Z181⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5328,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R Z2219 u108 108),(R Z6125 u7 7),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7143 u7 7),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z565,Z4468,Z565,Z565⟩,⟨(R u91 Z1427 91),Z5467,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2378,(R Z6325 u16 16),Z2378,Z2378⟩,⟨Z3260,(R Z7304 u16 16),Z3260,Z3260⟩⟩,⟨⟨Z757,Z4957,Z757,Z757⟩,⟨Z1552,Z5718,Z1552,Z1552⟩,⟨(R Z2589 u116 116),(R Z6694 u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3550,(R Z7482 u16 16),Z3550,Z3550⟩⟩,⟨⟨Z936,Z5131,Z936,Z936⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z5851,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R Z2831 u56 56),(R Z6854 u4 4),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3792⟩⟩,⟨⟨⟨Z406,Z4252,Z406,Z406⟩,⟨Z1330,Z5372,Z1330,Z1330⟩,⟨(R u44 Z2236 44),(R Z6162 u7 7),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3136 121),(R Z7172 u7 7),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4544,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1496,Z5492,Z1496,Z1496⟩,⟨Z2407,Z6380,Z2407,Z2407⟩,⟨Z3293,Z7365,Z3293,Z3293⟩⟩,⟨⟨Z807,Z5023,Z807,Z807⟩,⟨(R u91 Z1592 91),Z5754,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2650,(R (R Z6747 u4 4) u7 7),Z2650,Z2650⟩,⟨Z3596,Z7555,Z3596,Z3596⟩⟩,⟨⟨(R Z1013 u4 4),Z5158,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z5957 u4 4) u7 7),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u57 Z2918 57),(R Z7037 u7 7),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u6 Z1107 6) 24),Z5191,(R u24 (R u6 Z1107 6) 24),(R u24 (R u6 Z1107 6) 24)⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z6006 u4 4),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u57 Z2947 57),(R Z7067 u7 7),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z495,Z4340,Z495,Z495⟩,⟨(R u91 Z1381 91),Z5403,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),(R Z6233 u16 16),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3193,Z7204,Z3193,Z3193⟩⟩,⟨⟨(R u6 Z688 6),Z4632,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1521,Z5641,Z1521,Z1521⟩,⟨(R (R Z2459 u16 16) u40 40),Z6532,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3337,(R Z7400 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z883,Z5079,Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5790,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6778 u4 4),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3649,Z7784,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4116,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1187 85),Z5282,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2150,(R Z6028 u4 4),Z2150,Z2150⟩,⟨(R u121 Z2979 121),(R Z7093 u7 7),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4416,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),Z5451,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2356,Z6285,Z2356,Z2356⟩,⟨Z3209,(R Z7283 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R Z721 u70 70),Z4724,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1540,Z5691,Z1540,Z1540⟩,⟨(R u121 Z2525 121),Z6668,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3447,(R Z7456 u16 16),Z3447,Z3447⟩⟩,⟨⟨Z922,Z5101,Z922,Z922⟩,⟨Z1811,Z5821,Z1811,Z1811⟩,⟨(R u120 Z2792 120),(R Z6805 u4 4),(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3752,Z7842,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4184,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1254,Z5337,Z1254,Z1254⟩,⟨(R u44 Z2224 44),(R Z6145 u7 7),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u44 Z3072 44),(R Z7160 u7 7),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z596,Z4484,Z596,Z596⟩,⟨Z1447,Z5474,Z1447,Z1447⟩,⟨Z2382,(R Z6332 u16 16),Z2382,Z2382⟩,⟨Z3265,Z7315,Z3265,Z3265⟩⟩,⟨⟨Z761,Z4963,Z761,Z761⟩,⟨(R u27 Z1559 27),Z5724,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6712,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3568,(R Z7486 u16 16),Z3568,Z3568⟩⟩,⟨⟨(R u91 Z964 91),Z5140,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1889 101),Z5861,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2836 120),(R Z6871 u4 4),(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4268,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z5379,Z1347,Z1347⟩,⟨(R u44 Z2241 44),(R Z6167 u7 7),(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u121 Z3143 121),Z7179,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z645,Z4560,Z645,Z645⟩,⟨Z1503,Z5498,Z1503,Z1503⟩,⟨Z2415,(R Z6388 u116 116),Z2415,Z2415⟩,⟨(R u120 Z3299 120),Z7369,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z815,Z5031,Z815,Z815⟩,⟨Z1606,Z5759,Z1606,Z1606⟩,⟨Z2657,(R Z6753 u4 4),Z2657,Z2657⟩,⟨Z3603,Z7560,Z3603,Z3603⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5163,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u37 Z1972 37),(R Z5964 u4 4),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2931 121),(R Z7044 u7 7),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4060,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u6 Z1111 6) 24),Z5201,(R u24 (R u6 Z1111 6) 24),(R u24 (R u6 Z1111 6) 24)⟩,⟨(R u121 Z2093 121),(R (R Z6014 u4 4) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),(R (R Z7076 u7 7) u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z499,Z4360,Z499,Z499⟩,⟨(R u91 Z1385 91),Z5415,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,Z6252,Z2325,Z2325⟩,⟨Z3197,Z7212,Z3197,Z3197⟩⟩,⟨⟨Z698,Z4652,Z698,Z698⟩,⟨Z1528,Z5671,Z1528,Z1528⟩,⟨(R u104 Z2469 104),(R Z6588 u116 116),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3373,(R (R Z7407 u16 16) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z901,Z5085,Z901,Z901⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),Z5799,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38)⟩,⟨Z2771,(R (R Z6787 u4 4) u16 16),Z2771,Z2771⟩,⟨Z3666,Z7790,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4132,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z5310,Z1193,Z1193⟩,⟨(R Z2166 u108 108),(R Z6107 u7 7),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2999,(R Z7123 u7 7),Z2999,Z2999⟩⟩,⟨⟨(R u91 Z546 91),Z4432,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1403 27),Z5458,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2362,(R Z6293 u16 16),Z2362,Z2362⟩,⟨Z3225,(R Z7288 u116 116),Z3225,Z3225⟩⟩,⟨⟨Z737,Z4940,Z737,Z737⟩,⟨Z1544,Z5696,Z1544,Z1544⟩,⟨(R u34 Z2553 34),(R Z6676 u116 116),(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3464,(R Z7474 u16 16),Z3464,Z3464⟩⟩,⟨⟨Z927,Z5108,Z927,Z927⟩,⟨Z1815,Z5831,Z1815,Z1815⟩,⟨Z2806,(R (R Z6835 u4 4) u116 116),Z2806,Z2806⟩,⟨Z3756,Z7847,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4204,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5354,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2228 44),(R (R Z6153 u7 7) u116 116),(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R Z3101 u108 108),(R Z7164 u7 7),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z608,Z4504,Z608,Z608⟩,⟨(R u85 Z1475 85),Z5480,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2388,(R Z6338 u16 16),Z2388,Z2388⟩,⟨Z3271,Z7344,Z3271,Z3271⟩⟩,⟨⟨Z771,Z5011,Z771,Z771⟩,⟨(R u27 Z1570 27),Z5737,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2618,(R (R Z6734 u4 4) u7 7),Z2618,Z2618⟩,⟨Z3575,(R Z7518 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u91 Z973 91),Z5148,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1894 101),(R Z5874 u4 4),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2841 120),(R Z6875 u4 4),(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3816⟩⟩,⟨⟨⟨Z459,Z4284,Z459,Z459⟩,⟨Z1353,Z5384,Z1353,Z1353⟩,⟨(R u44 Z2245 44),(R Z6175 u16 16),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3158,Z7185,Z3158,Z3158⟩⟩,⟨⟨Z657,Z4580,Z657,Z657⟩,⟨Z1507,Z5508,Z1507,Z1507⟩,⟨Z2427,Z6500,Z2427,Z2427⟩,⟨Z3303,Z7386,Z3303,Z3303⟩⟩,⟨⟨(R Z824 u72 72),Z5040,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1636,Z5765,Z1636,Z1636⟩,⟨Z2667,(R Z6761 u4 4),Z2667,Z2667⟩,⟨Z3616,Z7702,Z3616,Z3616⟩⟩,⟨⟨(R u85 Z1069 85),Z5172,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z5969 u4 4) u16 16),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2935 121),(R Z7050 u7 7),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4076,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1126 85),Z5219,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u121 Z2106 121),(R Z6019 u4 4),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),(R (R Z7080 u7 7) u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z506,Z4380,Z506,Z506⟩,⟨(R u91 Z1390 91),Z5429,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,Z6272,Z2342,Z2342⟩,⟨Z3201,Z7245,Z3201,Z3201⟩⟩,⟨⟨Z704,Z4672,Z704,Z704⟩,⟨Z1532,Z5677,Z1532,Z1532⟩,⟨(R u104 Z2476 104),Z6600,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3380,(R Z7435 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R Z909 u2 2),Z5089,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1765,Z5804,Z1765,Z1765⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6791 u4 4) u16 16),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3726,(R Z7833 u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5321,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2170,(R (R Z6112 u7 7) u16 16),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7139 u7 7),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4448,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),Z5463,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2371,(R Z6308 u16 16),Z2371,Z2371⟩,⟨Z3247,(R Z7298 u16 16),Z3247,Z3247⟩⟩,⟨⟨Z752,Z4950,Z752,Z752⟩,⟨Z1548,Z5710,Z1548,Z1548⟩,⟨Z2563,Z6684,Z2563,Z2563⟩,⟨Z3495,(R Z7478 u16 16),Z3495,Z3495⟩⟩,⟨⟨Z932,Z5115,Z932,Z932⟩,⟨(R u34 Z1821 34),Z5844,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R Z2827 u56 56),(R Z6850 u4 4),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4224,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5361,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2232 44),(R Z6157 u7 7),(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u57 Z3106 57),(R (R Z7168 u7 7) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4524,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1483,Z5487,Z1483,Z1483⟩,⟨Z2401,(R Z6345 u16 16),Z2401,Z2401⟩,⟨Z3280,Z7350,Z3280,Z3280⟩⟩,⟨⟨Z775,Z5018,Z775,Z775⟩,⟨(R u91 Z1585 91),Z5750,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2644 u116 116),(R (R Z6743 u4 4) u7 7),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3589,Z7533,Z3589,Z3589⟩⟩,⟨⟨(R u91 Z982 91),Z5154,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1899 101),(R Z5894 u16 16),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z6879 u4 4) u116 116),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,Z3822⟩⟩,⟨⟨⟨Z478,Z4304,Z478,Z478⟩,⟨Z1357,Z5391,Z1357,Z1357⟩,⟨(R u37 Z2278 37),Z6210,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3178,(R Z7191 u16 16),Z3178,Z3178⟩⟩,⟨⟨(R Z668 u69 69),Z4596,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1511,Z5551,Z1511,Z1511⟩,⟨Z2432,Z6514,Z2432,Z2432⟩,⟨(R u120 Z3307 120),Z7390,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R Z829 u72 72),Z5065,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1651,Z5774,Z1651,Z1651⟩,⟨(R Z2673 u56 56),(R Z6765 u4 4),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3633,Z7722,Z3633,Z3633⟩⟩,⟨⟨(R u85 Z1083 85),Z5177,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1998 101),(R Z5974 u4 4),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2939 121),(R Z7054 u7 7),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),Z3881,(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5185,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 Z2048 104),(R Z5994 u4 4),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2944 121),(R (R Z7064 u7 7) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z489,Z4328,Z489,Z489⟩,⟨(R u91 Z1378 91),Z5400,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),Z6224,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3187,(R Z7199 u16 16),Z3187,Z3187⟩⟩,⟨⟨Z678,Z4620,Z678,Z678⟩,⟨Z1517,Z5616,Z1517,Z1517⟩,⟨Z2438,Z6525,Z2438,Z2438⟩,⟨Z3321,Z7395,Z3321,Z3321⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5074,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1657 u88 88),Z5787,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u101 Z2734 101),(R (R Z6775 u4 4) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3642,Z7731,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z4096,Z88,Z88⟩,⟨Z1148,Z5276,Z1148,Z1148⟩,⟨(R u44 Z2130 44),(R Z6024 u4 4),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2976 121),(R Z7090 u7 7),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z511,Z4400,Z511,Z511⟩,⟨(R u27 Z1395 27),Z5445,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),(R Z6280 u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3206,Z7280,Z3206,Z3206⟩⟩,⟨⟨Z716,Z4700,Z716,Z716⟩,⟨Z1537,Z5687,Z1537,Z1537⟩,⟨(R u57 Z2499 57),(R Z6660 u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3441,(R Z7442 u16 16),Z3441,Z3441⟩⟩,⟨⟨Z918,Z5097,Z918,Z918⟩,⟨Z1799,Z5817,Z1799,Z1799⟩,⟨Z2788,(R (R Z6802 u4 4) u116 116),Z2788,Z2788⟩,⟨Z3746,(R Z7838 u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z182,Z4168,Z182,Z182⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5331,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z2220 u108 108),(R Z6126 u7 7),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3052,(R Z7144 u7 7),Z3052,Z3052⟩⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z4472,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R u91 Z1428 91),Z5470,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2379,(R Z6326 u16 16),Z2379,Z2379⟩,⟨Z3262,(R Z7305 u16 16),Z3262,Z3262⟩⟩,⟨⟨Z758,Z4958,Z758,Z758⟩,⟨Z1553,Z5720,Z1553,Z1553⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z6696 u116 116),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3563,(R (R Z7483 u16 16) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u27 Z941 27),Z5133,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1879 37),Z5852,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2832,(R Z6855 u4 4),Z2832,Z2832⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4256,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1331,Z5373,Z1331,Z1331⟩,⟨(R u44 Z2237 44),(R Z6164 u7 7),(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u121 Z3137 121),(R Z7173 u16 16),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4548,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,Z5493,Z1500,Z1500⟩,⟨Z2408,Z6381,Z2408,Z2408⟩,⟨Z3294,(R Z7366 u116 116),Z3294,Z3294⟩⟩,⟨⟨Z809,Z5026,Z809,Z809⟩,⟨(R u91 Z1596 91),Z5755,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2651,(R Z6748 u4 4),Z2651,Z2651⟩,⟨Z3598,Z7556,Z3598,Z3598⟩⟩,⟨⟨Z1018,Z5159,Z1018,Z1018⟩,⟨(R u101 Z1939 101),(R (R Z5958 u4 4) u7 7),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2925 57),(R (R Z7038 u7 7) u16 16),(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3890,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1108 24),Z5192,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 (R Z2059 u72 72) 104),(R Z6008 u4 4),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u57 Z2948 57),(R (R Z7068 u7 7) u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z496,Z4344,Z496,Z496⟩,⟨(R u91 Z1382 91),Z5405,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),(R Z6234 u16 16),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3194,Z7209,Z3194,Z3194⟩⟩,⟨⟨(R u6 Z689 6),Z4640,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1522,Z5644,Z1522,Z1522⟩,⟨(R u104 Z2463 104),Z6580,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3339,(R Z7402 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z894,Z5081,Z894,Z894⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5793,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6779 u4 4) u16 16),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3661,Z7785,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4120,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1188 85),Z5283,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2162,(R Z6101 u7 7),Z2162,Z2162⟩,⟨(R u121 Z2980 121),(R Z7094 u7 7),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4420,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),Z5454,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2358,Z6286,Z2358,Z2358⟩,⟨Z3210,Z7285,Z3210,Z3210⟩⟩,⟨⟨(R Z722 u70 70),Z4728,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1541,Z5692,Z1541,Z1541⟩,⟨(R u121 Z2529 121),Z6672,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3449,(R (R Z7457 u16 16) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z924,Z5103,Z924,Z924⟩,⟨Z1812,Z5822,Z1812,Z1812⟩,⟨(R u120 Z2793 120),(R Z6830 u4 4),(R u120 Z2793 120),(R u120 Z2793 120)⟩,⟨Z3753,(R Z7843 u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4188,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5338,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2225 44),(R Z6146 u7 7),(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨Z3074,(R Z7161 u7 7),Z3074,Z3074⟩⟩,⟨⟨Z602,Z4488,Z602,Z602⟩,⟨(R Z1469 u21 21),Z5475,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2383,(R (R Z6333 u16 16) u116 116),Z2383,Z2383⟩,⟨Z3267,(R Z7316 u116 116),Z3267,Z3267⟩⟩,⟨⟨Z765,Z4965,Z765,Z765⟩,⟨(R u27 Z1560 27),Z5727,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2594,(R (R Z6731 u4 4) u7 7),Z2594,Z2594⟩,⟨Z3569,(R Z7487 u16 16),Z3569,Z3569⟩⟩,⟨⟨(R u91 Z967 91),Z5145,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),Z5866,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2837 120),(R Z6872 u4 4),(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4272,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1350,Z5381,Z1350,Z1350⟩,⟨(R u44 Z2242 44),(R Z6168 u7 7),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3144 121),Z7182,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z647,Z4564,Z647,Z647⟩,⟨Z1504,Z5500,Z1504,Z1504⟩,⟨Z2418,Z6390,Z2418,Z2418⟩,⟨Z3300,Z7383,Z3300,Z3300⟩⟩,⟨⟨Z816,Z5033,Z816,Z816⟩,⟨(R u24 Z1621 24),Z5760,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2661,(R Z6758 u4 4),Z2661,Z2661⟩,⟨Z3613,Z7699,Z3613,Z3613⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z5164,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5965 u4 4),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2932 121),(R Z7047 u7 7),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1112 6),Z5213,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u121 Z2096 121),(R (R Z6016 u4 4) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2952 57),(R (R Z7077 u7 7) u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z500,Z4364,Z500,Z500⟩,⟨(R u91 Z1387 91),Z5417,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,Z6257,Z2329,Z2329⟩,⟨Z3198,Z7214,Z3198,Z3198⟩⟩,⟨⟨Z700,Z4656,Z700,Z700⟩,⟨Z1529,Z5673,Z1529,Z1529⟩,⟨(R u104 Z2470 104),Z6592,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3375,(R Z7408 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R Z904 u2 2),Z5086,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38),Z5800,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6788 u4 4) u16 16),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3668,(R Z7791 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1194,Z5311,Z1194,Z1194⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6109 u7 7) u16 16),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7124 u7 7) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4436,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1404 27),Z5459,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2367,(R Z6296 u16 16),Z2367,Z2367⟩,⟨Z3233,(R Z7289 u116 116),Z3233,Z3233⟩⟩,⟨⟨(R Z747 u16 16),Z4943,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1545,Z5699,Z1545,Z1545⟩,⟨Z2554,Z6678,Z2554,Z2554⟩,⟨Z3465,(R (R Z7475 u16 16) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z929,Z5109,Z929,Z929⟩,⟨Z1817,Z5837,Z1817,Z1817⟩,⟨Z2817,(R Z6836 u4 4),Z2817,Z2817⟩,⟨Z3758,Z7848,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z4208,(R u8 (R u6 Z261 6) 8),(R u8 (R u6 Z261 6) 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5356,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2229 44),(R (R Z6154 u7 7) u116 116),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7165 u7 7),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z612,Z4512,Z612,Z612⟩,⟨Z1476,Z5481,Z1476,Z1476⟩,⟨Z2389,(R Z6340 u16 16),Z2389,Z2389⟩,⟨Z3274,Z7347,Z3274,Z3274⟩⟩,⟨⟨Z772,Z5013,Z772,Z772⟩,⟨(R u27 Z1572 27),Z5741,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2639,(R (R Z6737 u4 4) u7 7),Z2639,Z2639⟩,⟨Z3577,Z7519,Z3577,Z3577⟩⟩,⟨⟨(R u91 Z977 91),Z5150,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),(R Z5882 u7 7),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2845,(R Z6876 u4 4),Z2845,Z2845⟩,Z3817⟩⟩,⟨⟨⟨Z471,Z4288,Z471,Z471⟩,⟨Z1354,Z5387,Z1354,Z1354⟩,⟨(R u44 Z2248 44),Z6189,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3172,Z7186,Z3172,Z3172⟩⟩,⟨⟨Z660,Z4584,Z660,Z660⟩,⟨Z1508,Z5525,Z1508,Z1508⟩,⟨Z2429,Z6509,Z2429,Z2429⟩,⟨(R u120 Z3304 120),Z7387,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z825 u72 72),Z5041,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1642,Z5767,Z1642,Z1642⟩,⟨(R Z2668 u56 56),(R Z6762 u4 4),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3619,Z7704,Z3619,Z3619⟩⟩,⟨⟨(R u85 Z1070 85),Z5173,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1995 101),(R (R Z5970 u4 4) u16 16),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2936 121),(R Z7051 u7 7),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4080,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1128 85),Z5221,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2109 121),(R Z6020 u4 4),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2956 57),(R (R Z7081 u7 7) u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z507,Z4384,Z507,Z507⟩,⟨(R u91 Z1391 91),Z5431,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,Z6273,Z2345,Z2345⟩,⟨Z3202,Z7247,Z3202,Z3202⟩⟩,⟨⟨Z707,Z4676,Z707,Z707⟩,⟨Z1533,Z5678,Z1533,Z1533⟩,⟨Z2477,Z6653,Z2477,Z2477⟩,⟨Z3415,(R Z7438 u16 16),Z3415,Z3415⟩⟩,⟨⟨Z910,Z5090,Z910,Z910⟩,⟨Z1773,Z5805,Z1773,Z1773⟩,⟨(R u120 Z2780 120),(R (R Z6792 u4 4) u16 16),(R u120 Z2780 120),(R u120 Z2780 120)⟩,⟨Z3727,Z7834,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,⟨(R u24 Z1206 24),Z5324,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2175 44),(R Z6113 u7 7),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7140 u7 7),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4452,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),Z5464,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2374,(R Z6313 u16 16),Z2374,Z2374⟩,⟨Z3257,(R Z7301 u16 16),Z3257,Z3257⟩⟩,⟨⟨Z753,Z4951,Z753,Z753⟩,⟨Z1549,Z5714,Z1549,Z1549⟩,⟨Z2574,Z6686,Z2574,Z2574⟩,⟨Z3512,(R (R Z7479 u16 16) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z933,Z5116,Z933,Z933⟩,⟨(R u44 Z1826 44),Z5845,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2828 u56 56),(R Z6851 u4 4),(R Z2828 u56 56),(R Z2828 u56 56)⟩,Z3783⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4232,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1307,Z5366,Z1307,Z1307⟩,⟨(R u44 Z2233 44),(R Z6158 u7 7),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z3112 57),(R (R Z7169 u7 7) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨(R u85 Z1487 85),Z5488,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2403,(R Z6346 u16 16),Z2403,Z2403⟩,⟨Z3283,Z7351,Z3283,Z3283⟩⟩,⟨⟨Z776,Z5020,Z776,Z776⟩,⟨(R u91 Z1586 91),Z5751,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2645 u116 116),(R (R (R Z6744 u4 4) u7 7) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3591,Z7552,Z3591,Z3591⟩⟩,⟨⟨Z985,Z5155,Z985,Z985⟩,⟨(R u101 Z1901 101),Z5910,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R Z6880 u4 4) u116 116),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩,Z3823⟩⟩,⟨⟨⟨(R Z481 u2 2),Z4308,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1358,Z5392,Z1358,Z1358⟩,⟨(R u37 Z2285 37),Z6212,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3180,(R Z7193 u16 16),Z3180,Z3180⟩⟩,⟨⟨(R Z669 u69 69),Z4600,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1512,Z5587,Z1512,Z1512⟩,⟨Z2433,Z6516,Z2433,Z2433⟩,⟨(R u120 Z3308 120),Z7391,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z830,Z5066,Z830,Z830⟩,⟨(R Z1653 u88 88),Z5776,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2700,(R Z6768 u4 4),Z2700,Z2700⟩,⟨Z3635,Z7726,Z3635,Z3635⟩⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5178,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1999 101),(R Z5975 u4 4),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2940 121),(R Z7057 u7 7),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z5186,Z1095,Z1095⟩,⟨(R u120 (R u104 Z2049 104) 120),(R Z5996 u4 4),(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u121 Z2945 121),(R Z7065 u7 7),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z491,Z4332,Z491,Z491⟩,⟨(R u91 Z1379 91),Z5401,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z6226,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3188,(R Z7200 u16 16),Z3188,Z3188⟩⟩,⟨⟨(R u6 Z679 6),Z4624,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1519,Z5625,Z1519,Z1519⟩,⟨(R u44 Z2441 44),Z6528,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3322,Z7396,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z872 65),Z5076,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1658 u88 88),Z5788,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6776 u4 4),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3644,Z7782,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4100,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1174 u7 7) u21 21),Z5277,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u44 (R u34 Z2132 34) 44),(R Z6025 u4 4),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u121 Z2977 121),(R (R Z7091 u7 7) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z512,Z4404,Z512,Z512⟩,⟨(R u27 Z1396 27),Z5447,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2354 u38 38),Z6282,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3207,Z7281,Z3207,Z3207⟩⟩,⟨⟨(R Z718 u70 70),Z4704,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1538,Z5688,Z1538,Z1538⟩,⟨(R u121 Z2516 121),Z6662,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3445,(R Z7443 u16 16),Z3445,Z3445⟩⟩,⟨⟨Z920,Z5099,Z920,Z920⟩,⟨Z1800,Z5818,Z1800,Z1800⟩,⟨(R u120 Z2790 120),(R Z6803 u4 4),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3749,(R Z7839 u116 116),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z183,Z4172,Z183,Z183⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5333,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z2221 u108 108),(R Z6134 u7 7),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u44 Z3066 44),(R Z7158 u7 7),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z592,Z4476,Z592,Z592⟩,⟨(R u91 Z1429 91),Z5472,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2380,(R Z6328 u16 16),Z2380,Z2380⟩,⟨Z3263,(R Z7306 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z759,Z4959,Z759,Z759⟩,⟨(R u27 Z1554 27),Z5722,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6698 u116 116),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3564,(R (R Z7484 u16 16) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u27 Z945 27),Z5135,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),Z5854,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2833 120),(R Z6869 u4 4),(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4260,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,Z5376,Z1344,Z1344⟩,⟨(R u44 Z2239 44),(R Z6165 u7 7),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3138 121),Z7174,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4552,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,Z5494,Z1501,Z1501⟩,⟨Z2412,Z6384,Z2412,Z2412⟩,⟨(R u120 Z3295 120),Z7367,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z810,Z5029,Z810,Z810⟩,⟨(R u91 Z1597 91),Z5756,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2655,(R (R Z6749 u4 4) u16 16),Z2655,Z2655⟩,⟨Z3601,(R Z7557 u116 116),Z3601,Z3601⟩⟩,⟨⟨Z1029,Z5160,Z1029,Z1029⟩,⟨(R u37 Z1969 37),(R (R Z5960 u4 4) u7 7),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2929 57),(R Z7039 u7 7),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u6 Z1109 6) 24),Z5194,(R u24 (R u6 Z1109 6) 24),(R u24 (R u6 Z1109 6) 24)⟩,⟨(R u57 Z2067 57),(R Z6010 u4 4),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2949 57),(R (R Z7071 u7 7) u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z497,Z4348,Z497,Z497⟩,⟨(R u91 Z1383 91),Z5407,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),(R Z6236 u16 16),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3195,Z7210,Z3195,Z3195⟩⟩,⟨⟨(R u6 Z691 6),Z4644,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1524,Z5656,Z1524,Z1524⟩,⟨Z2464,Z6584,Z2464,Z2464⟩,⟨Z3341,(R Z7405 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z896,Z5082,Z896,Z896⟩,⟨(R u34 Z1726 34),Z5796,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6782 u4 4) u16 16),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3663,Z7786,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4124,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1189 85),Z5292,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6103 u7 7),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2981 121),(R Z7119 u7 7),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4424,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1400 27),Z5456,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2359,Z6288,Z2359,Z2359⟩,⟨Z3211,Z7286,Z3211,Z3211⟩⟩,⟨⟨(R Z723 u70 70),Z4732,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1542,Z5693,Z1542,Z1542⟩,⟨Z2537,(R Z6673 u116 116),Z2537,Z2537⟩,⟨Z3456,(R Z7458 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z925,Z5106,Z925,Z925⟩,⟨Z1813,Z5829,Z1813,Z1813⟩,⟨(R u120 Z2794 120),(R Z6833 u4 4),(R u120 Z2794 120),(R u120 Z2794 120)⟩,⟨Z3754,(R Z7844 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4192,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5339,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2226 44),(R Z6148 u7 7),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7162 u7 7),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z603,Z4492,Z603,Z603⟩,⟨Z1470,Z5478,Z1470,Z1470⟩,⟨Z2385,(R (R Z6334 u16 16) u116 116),Z2385,Z2385⟩,⟨Z3268,Z7317,Z3268,Z3268⟩⟩,⟨⟨Z768,Z5005,Z768,Z768⟩,⟨(R u27 Z1565 27),Z5735,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2600,(R (R Z6732 u4 4) u7 7),Z2600,Z2600⟩,⟨Z3572,(R Z7488 u16 16),Z3572,Z3572⟩⟩,⟨⟨(R u91 Z970 91),Z5146,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1891 101),Z5867,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2839 120),(R Z6873 u4 4),(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4276,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1351,Z5382,Z1351,Z1351⟩,⟨(R u44 Z2243 44),Z6169,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z3150 121),Z7183,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z648,Z4568,Z648,Z648⟩,⟨Z1505,Z5506,Z1505,Z1505⟩,⟨Z2421,Z6398,Z2421,Z2421⟩,⟨(R u120 Z3301 120),(R Z7384 u116 116),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z819,Z5036,Z819,Z819⟩,⟨(R Z1629 u16 16),Z5761,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2662,(R Z6759 u4 4),Z2662,Z2662⟩,⟨Z3614,Z7700,Z3614,Z3614⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5165,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5966 u4 4),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2933 121),(R Z7048 u7 7),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1114 6),Z5214,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u121 Z2100 121),(R Z6017 u4 4),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),(R (R (R Z7078 u7 7) u16 16) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z501,Z4368,Z501,Z501⟩,⟨(R u91 Z1388 91),Z5424,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,Z6260,Z2339,Z2339⟩,⟨Z3199,Z7242,Z3199,Z3199⟩⟩,⟨⟨Z701,Z4664,Z701,Z701⟩,⟨Z1530,Z5674,Z1530,Z1530⟩,⟨Z2471,Z6594,Z2471,Z2471⟩,⟨Z3376,(R Z7409 u16 16),Z3376,Z3376⟩⟩,⟨⟨(R Z906 u2 2),Z5087,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u34 (R (R Z1736 u2 2) u33 33) 34),Z5801,(R u34 (R (R Z1736 u2 2) u33 33) 34),(R u34 (R (R Z1736 u2 2) u33 33) 34)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z6789 u4 4) u16 16) u116 116),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3670,(R Z7792 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),Z5316,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2168 u98 98),(R (R Z6110 u7 7) u16 16),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7125 u7 7),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4440,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),Z5461,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,(R Z6305 u16 16),Z2368,Z2368⟩,⟨Z3234,(R Z7293 u16 16),Z3234,Z3234⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4944,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨Z1546,Z5705,Z1546,Z1546⟩,⟨(R u34 Z2557 34),Z6680,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3489,(R Z7476 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z930,Z5112,Z930,Z930⟩,⟨Z1818,Z5840,Z1818,Z1818⟩,⟨Z2823,(R Z6837 u4 4),Z2823,Z2823⟩,Z3762⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z4212,(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5357,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2230 44),(R (R Z6155 u7 7) u116 116),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7166 u7 7),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R Z614 u108 108),Z4516,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u85 Z1481 85),Z5482,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2390,(R Z6342 u16 16),Z2390,Z2390⟩,⟨Z3276,Z7348,Z3276,Z3276⟩⟩,⟨⟨Z773,Z5014,Z773,Z773⟩,⟨(R u91 Z1580 91),Z5744,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2641 u116 116),(R (R Z6739 u4 4) u7 7),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3578,Z7520,Z3578,Z3578⟩⟩,⟨⟨(R u91 Z979 91),Z5151,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1896 101),Z5886,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2858,(R Z6877 u4 4),Z2858,Z2858⟩,Z3818⟩⟩,⟨⟨⟨Z472,Z4292,Z472,Z472⟩,⟨Z1355,Z5388,Z1355,Z1355⟩,⟨(R u44 Z2249 44),Z6192,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3173,Z7187,Z3173,Z3173⟩⟩,⟨⟨(R Z665 u69 69),Z4588,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1509,Z5529,Z1509,Z1509⟩,⟨Z2430,Z6512,Z2430,Z2430⟩,⟨(R u120 Z3305 120),(R Z7388 u116 116),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z827 u72 72),Z5056,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1644,Z5771,Z1644,Z1644⟩,⟨(R Z2670 u56 56),(R Z6763 u4 4),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3620,Z7718,Z3620,Z3620⟩⟩,⟨⟨(R u85 Z1072 85),Z5175,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1996 101),(R (R Z5972 u4 4) u16 16),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2937 121),(R Z7052 u7 7),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1130 85),Z5249,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2112,(R Z6021 u4 4),Z2112,Z2112⟩,⟨(R u121 Z2973 121),(R Z7084 u7 7),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z508,Z4388,Z508,Z508⟩,⟨(R u91 Z1392 91),Z5432,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,Z6276,Z2348,Z2348⟩,⟨Z3203,Z7259,Z3203,Z3203⟩⟩,⟨⟨Z709,Z4684,Z709,Z709⟩,⟨Z1534,Z5679,Z1534,Z1534⟩,⟨(R u104 Z2481 104),Z6656,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3417,(R Z7439 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z911,Z5091,Z911,Z911⟩,⟨(R Z1786 u33 33),Z5814,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u120 Z2781 120),(R Z6797 u4 4),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3729,Z7835,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z175,Z4156,Z175,Z175⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5325,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2214,(R Z6114 u7 7),Z2214,Z2214⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7141 u7 7) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4460,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1425 91),Z5465,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2376,(R Z6314 u16 16),Z2376,Z2376⟩,⟨Z3258,(R Z7302 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z754,Z4953,Z754,Z754⟩,⟨Z1550,Z5716,Z1550,Z1550⟩,⟨Z2585,Z6688,Z2585,Z2585⟩,⟨Z3515,(R Z7480 u16 16),Z3515,Z3515⟩⟩,⟨⟨Z934,Z5127,Z934,Z934⟩,⟨(R u44 (R u34 Z1832 34) 44),Z5846,(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,⟨(R Z2829 u56 56),(R (R Z6852 u4 4) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3784⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4236,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1324,Z5370,Z1324,Z1324⟩,⟨(R u44 Z2234 44),(R Z6159 u7 7),(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u57 Z3118 57),(R Z7170 u7 7),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z621,Z4532,Z621,Z621⟩,⟨(R u85 Z1488 85),Z5489,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2404,(R Z6348 u16 16),Z2404,Z2404⟩,⟨(R Z3290 u56 56),Z7352,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z804,Z5021,Z804,Z804⟩,⟨(R u91 Z1590 91),Z5752,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,(R (R Z6745 u4 4) u7 7),Z2646,Z2646⟩,⟨Z3593,(R Z7553 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z989,Z5156,Z989,Z989⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5930,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R Z6881 u4 4),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,Z3824⟩⟩,⟨⟨⟨(R Z484 u2 2),Z4312,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u27 Z1362 27),Z5394,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u37 Z2291 37),(R Z6218 u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3181,(R Z7196 u16 16),Z3181,Z3181⟩⟩,⟨⟨(R Z670 u69 69),Z4604,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1513,Z5591,Z1513,Z1513⟩,⟨Z2434,(R Z6517 u116 116),Z2434,Z2434⟩,⟨(R u120 Z3310 120),(R Z7392 u116 116),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u65 Z859 65),Z5070,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1654 u88 88),Z5778,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u37 Z2703 37),(R Z6770 u4 4),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3637,(R Z7727 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5180,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z2000 101),(R Z5976 u4 4),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2941 121),(R Z7059 u7 7),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28931 ok28931)
