import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s37809 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358756543) (lf 57349) (lf 57349)) (node (lf 59927477755949) (lf 878300894658461736) (lf 59927477755949) (lf 59927477755949)) (node (lf 1026937276964839618) (lf 131954818400286) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443547845) (lf 120959433146436) (lf 16443547845) (lf 16443547845))) (node (node (lf 1812127763) (lf 3178785) (lf 1812127763) (lf 1812127763)) (node (lf 434227) (lf 123158724870211) (lf 434227) (lf 434227)) (node (lf 22549364817) (lf 1035951073020133472) (lf 22549364817) (lf 22549364817)) (node (lf 1941739) (lf 7305793455477668479024) (lf 1941739) (lf 1941739))) (node (node (lf 981886983952629915) (lf 3260753) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845873339) (lf 1144001176435408926) (lf 16845873339) (lf 16845873339)) (node (lf 14832853203) (lf 1466448) (lf 14832853203) (lf 14832853203)) (lf 1153054011731837160)) (node (node (lf 123705863938193) (lf 3309953) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575583) (lf 1008916277895102488) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 127552476479496) (lf 1843297) (lf 1843297)) (lf 8389615723))) (node (node (node (lf 4764803079) (lf 70926889590849) (lf 4764803079) (lf 4764803079)) (node (lf 1360147564766552102) (lf 109964250415148) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 110514274869385) (lf 8265105207707556298792) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526567) (lf 15838576720) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14295670941) (lf 3244337) (lf 14295670941) (lf 14295670941)) (node (lf 516153) (lf 1135023667417153620) (lf 516153) (lf 516153)) (node (lf 64327672045637) (lf 8486511197877514797142) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104127639781) (lf 891820483728162884) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14832378013) (lf 3391845) (lf 14832378013) (lf 14832378013)) (node (lf 35738221977629) (lf 1144019868133081152) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839366271999406669852) (lf 15838666860) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2056371)) (node (node (lf 15302230184) (lf 116561319952468) (lf 15302230184) (lf 15302230184)) (node (lf 70922862534689) (lf 1117024659184746520) (lf 70922862534689) (lf 70922862534689)) (node (lf 70925010313249) (lf 8707854069482969071624) (lf 70925010313249) (lf 70925010313249)) (lf 9372081034554964132026))) (node (node (node (lf 1188972293469052932) (lf 141304224751809) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16040583343) (lf 878307492533633076) (lf 16040583343) (lf 16040583343)) (node (lf 1679555) (lf 1080987067414741036) (lf 1679555) (lf 1679555)) (node (lf 132506789404901) (lf 140753327095916) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14429642899) (lf 3391803) (lf 14429642899) (lf 14429642899)) (node (lf 2023591) (lf 1035953271707844708) (lf 2023591) (lf 2023591)) (node (lf 122609976631447) (lf 1144050660901109880) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826438291503) (lf 8707908145663846449220) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122608365609119) (lf 3162479) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665309) (lf 1035951069262037088) (lf 103916399665309) (lf 103916399665309)) (node (lf 8265136760400524181660) (lf 135800424103968) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 16712114405)) (node (node (lf 26940786663433) (lf 109964250251288) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728433) (lf 900822190524940316) (lf 141300197728433) (lf 141300197728433)) (node (lf 15504023779) (lf 96767761055776) (lf 15504023779) (lf 15504023779)) (lf 141304224768189))) (node (node (node (lf 11745239175) (lf 3547567) (lf 11745239175) (lf 11745239175)) (node (lf 132504104607919) (lf 1144021520219095098) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376005711) (lf 1080987068354265146) (lf 6376005711) (lf 6376005711)) (node (lf 136905372803241) (lf 8191237162221244547104) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12416393353) (lf 3227973) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 1008889889079164952) (lf 12416622745) (lf 12416622745)) (node (lf 8120967193) (lf 11811577904) (lf 8120967193) (lf 8120967193)) (node (lf 9372026984762366017742) (lf 1153049056546455632) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10625756950164884652056) (lf 3473785) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401632412) (lf 7895918115857467949080) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 105784551419033653416149022) (lf 1112519962998456388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2023655)) (node (node (lf 15637815465) (lf 1035935127148740636) (lf 15637815465) (lf 15637815465)) (node (lf 811075) (lf 1080987066340999196) (lf 811075) (lf 811075)) (node (lf 13134604257418583777348) (lf 122057602613296) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 9445872513900345000124)))) (node (node (node (node (lf 90119) (lf 9445881521099734106302) (lf 90119) (lf 90119)) (node (lf 1548461) (lf 954870334661230632) (lf 1548461) (lf 1548461)) (node (lf 12027664488512300269574) (lf 9150548917749667250206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029942616135) (lf 130855037943876) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1728659) (lf 3293473) (lf 1728659) (lf 1728659)) (node (lf 1466515) (lf 16107765771) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 131956697792612) (lf 14430150867) (lf 14430150867)) (node (lf 1925347) (lf 8707746005082144538672) (lf 1925347) (lf 1925347))) (node (node (lf 33537319477275) (lf 3211609) (lf 33537319477275) (lf 33537319477275)) (node (lf 16845856923) (lf 131952939237420) (lf 16845856923) (lf 16845856923)) (node (lf 16846151899) (lf 14765416540) (lf 16846151899) (lf 16846151899)) (lf 1153054011597586608)) (node (node (lf 123708011454617) (lf 16107724811) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 8265096191712208519192) (lf 17114325179) (lf 17114325179)) (node (lf 53332690051105) (lf 7231844327605877866504) (lf 53332690051105) (lf 53332690051105)) (lf 8523833435))) (node (node (node (lf 10134560903) (lf 141304359002361) (lf 10134560903) (lf 10134560903)) (node (lf 16040468655) (lf 131954482970668) (lf 16040468655) (lf 16040468655)) (node (lf 110514207752328) (lf 1080987067146305576) (lf 110514207752328) (lf 110514207752328)) (node (lf 9076843046387410583718) (lf 127558113624156) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 116560313385106) (lf 3375413) (lf 116560313385106) (lf 116560313385106)) (node (lf 1515699) (lf 131955758227542) (lf 1515699) (lf 1515699)) (node (lf 134705007206597) (lf 9150621006130030886998) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104396091565) (lf 8781541999571487998020) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1302559) (lf 3408231) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 126457260146790) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890978005) (lf 15972884590) (lf 123709890978005) (lf 123709890978005)) (lf 2007157)) (node (node (lf 1368103) (lf 125357412974692) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241696) (lf 8264852999531353325596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70925010214945) (lf 87971265249306) (lf 70925010214945) (lf 70925010214945)) (lf 68727732019261))) (node (node (node (lf 110511187370119) (lf 141303956250849) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622121) (lf 131954483036212) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794255) (lf 954873083842953262) (lf 1794255) (lf 1794255)) (node (lf 136905372803303) (lf 882790194729222170) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7895918115861830975622) (lf 3195197) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 1144039662764933220) (lf 4362543157) (lf 4362543157)) (node (lf 1108003719927611542) (lf 9127780360) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13503584176538449985582) (lf 999907975236288582) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 122608365592731) (lf 3342703) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138605) (lf 1144037460319125600) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298167940976408625308) (lf 1112516663121346608) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16980549845)) (node (node (lf 57728186064937) (lf 1035935126880305176) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197695649) (lf 7896071240443822080028) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 10738073632) (lf 1876069) (lf 1876069)) (lf 141304224719085))) (node (node (node (lf 13892837511) (lf 3227913) (lf 13892837511) (lf 13892837511)) (node (lf 132503030833321) (lf 963877535526600768) (lf 132503030833321) (lf 132503030833321)) (node (lf 7449862223) (lf 1080980471687053376) (lf 7449862223) (lf 7449862223)) (node (lf 9150666052579047833768) (lf 891800692518862880) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 32437673631771) (lf 3162439) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 954848892573876252) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248956256280) (lf 12616958003) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 9372026984762097385646)) (node (node (lf 88521357631641) (lf 3277179) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592315) (lf 7895963151853741735960) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862871) (lf 135805256138832) (lf 140202833862871) (lf 140202833862871)) (lf 8658034793)) (node (node (lf 128105521225897) (lf 1144021518205829148) (lf 128105521225897) (lf 128105521225897)) (node (lf 1859779) (lf 9150611967044938924060) (lf 1859779) (lf 1859779)) (node (lf 130307497681093) (lf 140749300564016) (lf 130307497681093) (lf 130307497681093)) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 2105473) (lf 1204359) (lf 1204359)) (node (lf 15906250925) (lf 1035935127954047016) (lf 15906250925) (lf 15906250925)) (node (lf 127007083520135) (lf 7822257249148155150376) (lf 127007083520135) (lf 127007083520135)) (node (lf 108203214782563847118798886) (lf 122059079008326) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12147957907) (lf 3424553) (lf 12147957907) (lf 12147957907)) (node (lf 12685090997) (lf 138551887888451) (lf 12685090997) (lf 12685090997)) (node (lf 14698569875) (lf 139654084493438) (lf 14698569875) (lf 14698569875)) (node (lf 59930565189677) (lf 8781650074967428808752) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10478164998020239958042) (lf 3277149) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738222026797) (lf 954865385248292922) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675162) (lf 14899634270) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023669)) (node (node (lf 8265006124671624773776) (lf 107213659177000) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1581121) (lf 9371900836136794882072) (lf 1581121) (lf 1581121)) (node (lf 70925010329681) (lf 8117414143935113560072) (lf 70925010329681) (lf 70925010329681)) (lf 16980599019))) (node (node (node (lf 1368199) (lf 141304358969585) (lf 1368199) (lf 1368199)) (node (lf 131404458762415) (lf 878307492130979886) (lf 131404458762415) (lf 131404458762415)) (node (lf 127556839309448) (lf 1117024660258488360) (lf 127556839309448) (lf 127556839309448)) (node (lf 66527500755045) (lf 127558247841886) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2080579607) (lf 3506485) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 1026943873429831776) (lf 2023609) (lf 2023609)) (node (lf 1098999269653364932) (lf 1080990369439334496) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298240007368016167116) (lf 1044942872669454404) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 52228882915351) (lf 3309929) (lf 52228882915351) (lf 52228882915351)) (node (lf 95507501207548606221221916) (lf 131955623592020) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123709890928845) (lf 1112496870435356698) (lf 123709890928845) (lf 123709890928845)) (lf 8121131061)) (node (node (lf 11745435815) (lf 16107724944) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421857) (lf 900812294920142876) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345474209) (lf 108861986488346) (lf 141302345474209) (lf 141302345474209)) (lf 68727329366109))) (node (node (node (lf 110512261177481) (lf 9482770506747171700960) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369129474381430824) (lf 878307492936286266) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1925339) (lf 1080981570393391156) (lf 1925339) (lf 1925339)) (node (lf 128108608430249) (lf 1153006175592775706) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2214797321) (lf 3375425) (lf 2214797321) (lf 2214797321)) (node (lf 4362543145) (lf 1144040762276560998) (lf 4362543145) (lf 4362543145)) (node (lf 8120885333) (lf 10335182874) (lf 8120885333) (lf 8120885333)) (node (lf 132507192090799) (lf 8781650087062056714310) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1318945) (lf 3424627) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 136355549151352) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825498701911) (lf 1112496872717058108) (lf 69825498701911) (lf 69825498701911)) (lf 16443416757)) (node (node (lf 10920940896786848227366) (lf 1144021517937393688) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 9445602264933595545760) (lf 1026930676673052700) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930430971973) (lf 129753110380576) (lf 59930430971973) (lf 59930430971973)) (lf 141304224653501))) (node (node (node (lf 113261375897744) (lf 3162395) (lf 113261375897744) (lf 113261375897744)) (node (lf 106114751733905) (lf 131954280783936) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040845519) (lf 1117024661869101120) (lf 16040845519) (lf 16040845519)) (node (lf 7315742819) (lf 1044923081460154400) (lf 7315742819) (lf 7315742819))) (node (node (lf 85232590957988797898440714) (lf 3293511) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 131951865495580) (lf 1531963) (lf 1531963)) (node (lf 8255152219) (lf 13153894451) (lf 8255152219) (lf 8255152219)) (lf 132507192107185)) (node (node (lf 106113677910169) (lf 3473789) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341807) (lf 1080958478769815576) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579551) (lf 87970057289736) (lf 140202699579551) (lf 140202699579551)) (lf 141303956185273)) (node (node (lf 15772016813) (lf 963877533244899358) (lf 15772016813) (lf 15772016813)) (node (lf 1459221259480481796) (lf 1117024659453181980) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 130307766132933) (lf 120958896275516) (lf 130307766132933) (lf 130307766132933)) (lf 69826438225983)))) (node (node (node (node (lf 4630585349) (lf 70927023808609) (lf 4630585349) (lf 4630585349)) (node (lf 61027123601455) (lf 1144021519011135528) (lf 61027123601455) (lf 61027123601455)) (node (lf 8486430125394151096454) (lf 131954818482216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 140750776959046) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14295670931) (lf 3440943) (lf 14295670931) (lf 14295670931)) (node (lf 1548469) (lf 1008922877850550356) (lf 1548469) (lf 1548469)) (node (lf 5704933445) (lf 1080987070099095636) (lf 5704933445) (lf 5704933445)) (node (lf 1639370194860933164) (lf 8560172059089269456956) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12684861595) (lf 3277151) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860085) (lf 109964048859200) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 15570231400) (lf 53332555767837) (lf 53332555767837)) (lf 2007219)) (node (node (lf 15369347241) (lf 107214867136570) (lf 15369347241) (lf 15369347241)) (node (lf 35738221944865) (lf 9298122867041077215256) (lf 35738221944865) (lf 35738221944865)) (node (lf 8657838173) (lf 891787498379329544) (lf 8657838173) (lf 8657838173)) (lf 17114816731))) (node (node (node (lf 1122313) (lf 141304358904001) (lf 1122313) (lf 1122313)) (node (lf 1564847) (lf 131954482987054) (lf 1564847) (lf 1564847)) (node (lf 647179) (lf 1080980470344876076) (lf 647179) (lf 647179)) (node (lf 1621361843598311524) (lf 129757942218856) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10671562903) (lf 3424567) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 131956429316192) (lf 1564839) (lf 1564839)) (node (lf 5839052823) (lf 1080990369707769956) (lf 5839052823) (lf 5839052823)) (node (lf 9298226494919463764140) (lf 8707854102468317904964) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 122606352326811) (lf 3244397) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187765) (lf 1035945571703898198) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103322218653) (lf 882793495881351200) (lf 139103322218653) (lf 139103322218653)) (lf 7852564565)) (node (node (lf 15503581351) (lf 139651064135806) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171377) (lf 9150341751067296202780) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589668512) (lf 127553684439066) (lf 140752589668512) (lf 140752589668512)) (lf 114852675792889672658288700))) (node (node (node (lf 900812294115631238) (lf 9482770504547611443392) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 106114751783081) (lf 1035935129162006586) (lf 106114751783081) (lf 106114751783081)) (node (lf 15906611405) (lf 9372062981116543303732) (lf 15906611405) (lf 15906611405)) (node (lf 136904835899593) (lf 7231970441589584003104) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893321) (lf 3522881) (lf 10268893321) (lf 10268893321)) (node (lf 8120639529) (lf 1135043458626453624) (lf 8120639529) (lf 8120639529)) (node (lf 8120885273) (lf 10737836064) (lf 8120885273) (lf 8120885273)) (node (lf 140203907735727) (lf 1153042459476590672) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 35736342732825) (lf 3375481) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971869) (lf 1144050654458658936) (lf 139100905971869) (lf 139100905971869)) (node (lf 52232909938719) (lf 1112510067393658948) (lf 52232909938719) (lf 52232909938719)) (lf 974951)) (node (node (lf 15637749927) (lf 109964250284060) (lf 15637749927) (lf 15637749927)) (node (lf 1597507) (lf 1135017067730141212) (lf 1597507) (lf 1597507)) (node (lf 13134604257418583777378) (lf 107763951239216) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 139104664395965))) (node (node (node (lf 11879587985) (lf 3522845) (lf 11879587985) (lf 11879587985)) (node (lf 7084346957107568115856) (lf 1144021520621748288) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 184724396580942) (lf 1026938376207237206) (lf 184724396580942) (lf 184724396580942)) (node (lf 13355992209000642732130) (lf 9445723845626832846880) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 120409073901723) (lf 3244363) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819341499) (lf 963857191340261406) (lf 12819341499) (lf 12819341499)) (node (lf 6376087579) (lf 13288128563) (lf 6376087579) (lf 6376087579)) (lf 141303419347177)) (node (node (lf 123708011454623) (lf 3408255) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341871) (lf 9150368770466037219352) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161194654) (lf 108860778528776) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1121531563521933496)) (node (node (lf 128655344124076) (lf 1116999920575774750) (lf 128655344124076) (lf 128655344124076)) (node (lf 125908377247941) (lf 7822176178857304195102) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 130854501072956) (lf 15638241477) (lf 15638241477)) (lf 141304358985967))))) (node (node (node (node (node (lf 90117) (lf 140204578824415) (lf 90117) (lf 90117)) (node (lf 1450157) (lf 878304193193394216) (lf 1450157) (lf 1450157)) (node (lf 1630279) (lf 1117002669354844190) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 122058944790596) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5570224147) (lf 3211553) (lf 5570224147) (lf 5570224147)) (node (lf 483379) (lf 123158725681248) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 131956429357152) (lf 5839167571) (lf 5839167571)) (node (lf 16040943843) (lf 882802289357127728) (lf 16040943843) (lf 16040943843))) (node (node (lf 981886983818403986) (lf 3293521) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 138001394393243) (lf 109962438246440) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846135515) (lf 974928) (lf 16846135515) (lf 16846135515)) (lf 1085498367919587504)) (node (node (lf 123708011454621) (lf 107215269134347) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114341567) (lf 131954818351128) (lf 17114341567) (lf 17114341567)) (node (lf 6510338141) (lf 129751499767816) (lf 6510338141) (lf 6510338141)) (lf 8389615707))) (node (node (node (lf 4764917767) (lf 70926889394241) (lf 4764917767) (lf 4764917767)) (node (lf 11879702695) (lf 1008913530458210348) (lf 11879702695) (lf 11879702695)) (node (lf 128106595147913) (lf 8486466136592473571368) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143297191) (lf 15972810832) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 98966516727954) (lf 3260721) (lf 98966516727954) (lf 98966516727954)) (node (lf 466967) (lf 1008923970718318603) (lf 466967) (lf 466967)) (node (lf 121510330785989) (lf 1080987070233313366) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104396091621) (lf 8191246189211708604484) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 121508719763613) (lf 3457381) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 116561655496788) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441861148) (lf 16577822828) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1859795)) (node (node (lf 15302295720) (lf 117660831580246) (lf 15302295720) (lf 15302295720)) (node (lf 70922862469153) (lf 9298275989428408090648) (lf 70922862469153) (lf 70922862469153)) (node (lf 8657838161) (lf 8781641045777941495816) (lf 8657838161) (lf 8657838161)) (lf 2072701))) (node (node (node (lf 84122371432583) (lf 141304224686305) (lf 84122371432583) (lf 84122371432583)) (node (lf 1450033) (lf 109964250480692) (lf 1450033) (lf 1450033)) (node (lf 1794253) (lf 9371954890327439704108) (lf 1794253) (lf 1794253)) (node (lf 136904835916005) (lf 140753461313646) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10671546503) (lf 3440955) (lf 10671546503) (lf 10671546503)) (node (lf 2023575) (lf 131956697751652) (lf 2023575) (lf 2023575)) (node (lf 122609976533143) (lf 1144052859924365436) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826438094895) (lf 8781695121958818873412) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671579287) (lf 3211631) (lf 10671579287) (lf 10671579287)) (node (lf 139100906021045) (lf 131956428898400) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976811344028) (lf 1112496871911751728) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 16712114389)) (node (node (lf 57727649128487) (lf 954870333587488792) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197728417) (lf 8412553052910864777244) (lf 141300197728417) (lf 141300197728417)) (node (lf 15772459235) (lf 103364830920736) (lf 15772459235) (lf 15772459235)) (lf 139105067180253))) (node (node (node (lf 11745353873) (lf 3383707) (lf 11745353873) (lf 11745353873)) (node (lf 132503030849681) (lf 109964048228416) (lf 132503030849681) (lf 132503030849681)) (node (lf 7449747535) (lf 1026930679088971840) (lf 7449747535) (lf 7449747535)) (node (lf 132506789159081) (lf 8560172043696106668064) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 101715631349897) (lf 3260741) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 131951597060120) (lf 16711622837) (lf 16711622837)) (node (lf 1549304248956272724) (lf 12013928496) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9372026984762366017710) (lf 1153052355081388112) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10625756967207516225564) (lf 3539321) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298010295745849426076) (lf 1080950782188306456) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 105785658228184424664121374) (lf 108863664291910) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2023639)) (node (node (lf 12416524425) (lf 131954482839580) (lf 12416524425) (lf 12416524425)) (node (lf 1614019) (lf 9150593952646429409308) (lf 1614019) (lf 1614019)) (node (lf 130307766132963) (lf 127555160834096) (lf 130307766132963) (lf 130307766132963)) (lf 9445872513899808129212)))) (node (node (node (node (lf 155655) (lf 9445881521099733975230) (lf 155655) (lf 155655)) (node (lf 1941677) (lf 963877533915988008) (lf 1941677) (lf 1941677)) (node (lf 12027736546106338197510) (lf 1080987066475216926) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273252903) (lf 140750642741316) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403111059) (lf 3326241) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 16107765827) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 131956832010342) (lf 14698586323) (lf 14698586323)) (node (lf 2056427) (lf 8781532981377116962864) (lf 2056427) (lf 2056427))) (node (node (lf 51129505521691) (lf 3227993) (lf 51129505521691) (lf 51129505521691)) (node (lf 9224227824150620029082) (lf 131953073455150) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070875) (lf 14764925020) (lf 14967070875) (lf 14967070875)) (lf 958563)) (node (node (lf 123708011454609) (lf 107212585435160) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819226783) (lf 1080980469002698776) (lf 12819226783) (lf 12819226783)) (node (lf 6510338129) (lf 7305631303900850290696) (lf 6510338129) (lf 6510338129)) (lf 8523833403))) (node (node (node (lf 11208302727) (lf 141304359002353) (lf 11208302727) (lf 11208302727)) (node (lf 11879702695) (lf 1116999921515298860) (lf 11879702695) (lf 11879702695)) (node (lf 1044945627757707400) (lf 9150593959243499175976) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 129757136912476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 116560313417874) (lf 3391797) (lf 116560313417874) (lf 116560313417874)) (node (lf 1564857) (lf 1117010368419266646) (lf 1564857) (lf 1564857)) (node (lf 14832804037) (lf 1117024663345496150) (lf 14832804037) (lf 14832804037)) (node (lf 132507057627309) (lf 9445624786226239815748) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 18144022454295) (lf 3457383) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810925) (lf 16107765904) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890977949) (lf 16577839214) (lf 123709890977949) (lf 123709890977949)) (lf 8389599349)) (node (node (lf 3154452519) (lf 126456924602470) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288176160) (lf 8412426952121298173980) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 141302345490653) (lf 96767358402586) (lf 141302345490653) (lf 141302345490653)) (lf 70926889492573))) (node (node (node (lf 110512261111943) (lf 141303956250817) (lf 110512261111943) (lf 110512261111943)) (node (lf 35737416605737) (lf 1116999922052169780) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925327) (lf 963880283097710638) (lf 1925327) (lf 1925327)) (node (lf 132506789404873) (lf 8117450182627737239578) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1253401) (lf 3277117) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 131956831969382) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553853078) (lf 16577003528) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13503584176538181550126) (lf 1071965570347958342) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (node (lf 106115557138589) (lf 131956697333860) (lf 106115557138589) (lf 106115557138589)) (node (lf 1826911) (lf 882808885621522483) (lf 1826911) (lf 1826911)) (lf 16980549813)) (node (node (lf 57727649128457) (lf 131954482806808) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197630113) (lf 1080969474154692636) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731139264581) (lf 120957017227296) (lf 57731139264581) (lf 57731139264581)) (lf 141304224719069))) (node (node (node (lf 95668115996806) (lf 3260681) (lf 95668115996806) (lf 95668115996806)) (node (lf 106114751766673) (lf 1008913531800387648) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972615) (lf 8265105220901695832128) (lf 14966972615) (lf 14966972615)) (node (lf 9150666052578913616040) (lf 8781541979780278698016) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 85231410240267290920763402) (lf 3211591) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416524441) (lf 963856091828633628) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 12617932860) (lf 1794139) (lf 1794139)) (lf 9372022478413690945710)) (node (node (lf 88521357631633) (lf 3375485) (lf 88521357631633) (lf 88521357631633)) (node (lf 4362592303) (lf 9150341748868272947224) (lf 4362592303) (lf 4362592303)) (node (lf 123710025162911) (lf 140749501890640) (lf 123710025162911) (lf 123710025162911)) (lf 113643749955258445950943288)) (node (node (lf 128105521160329) (lf 878294296917508126) (lf 128105521160329) (lf 128105521160329)) (node (lf 1613893) (lf 9371972895929856196636) (lf 1613893) (lf 1613893)) (node (lf 15906676963) (lf 107764756545596) (lf 15906676963) (lf 15906676963)) (lf 70927023726687)))) (node (node (node (node (lf 1597575) (lf 70927023841401) (lf 1597575) (lf 1597575)) (node (lf 130304812916909) (lf 131954482937896) (lf 130304812916909) (lf 130304812916909)) (node (lf 127008023044231) (lf 900825489865179176) (lf 127008023044231) (lf 127008023044231)) (node (lf 108203214755541699262988326) (lf 127556637229126) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14295441555) (lf 3457321) (lf 14295441555) (lf 14295441555)) (node (lf 12685090997) (lf 138551888470140) (lf 12685090997) (lf 12685090997)) (node (lf 8043744303020015894674) (lf 8265105231896812109908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68726792478765) (lf 8781713125362212110384) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10805813403) (lf 3293533) (lf 10805813403) (lf 10805813403)) (node (lf 35738222026781) (lf 1008908580776837178) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 16577708126) (lf 1810525) (lf 1810525)) (lf 2056437)) (node (node (lf 8265006124671624741008) (lf 107213927612460) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356260913) (lf 8265105198911463276568) (lf 35738356260913) (lf 35738356260913)) (node (lf 53332689952801) (lf 7305793433487435923464) (lf 53332689952801) (lf 53332689952801)) (lf 16980599003))) (node (node (node (lf 1630343) (lf 141304358969569) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 109964250431534) (lf 16040468655) (lf 16040468655)) (node (lf 647235) (lf 8264925065921484406828) (lf 647235) (lf 647235)) (node (lf 57731273498665) (lf 129757271130206) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5838675991) (lf 3522869) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 1035951072684589152) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 1117024664016584800) (lf 1761367) (lf 1761367)) (node (lf 9298240007368016167084) (lf 1071964470836330564) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86441664369572614550798358) (lf 3441003) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95509714830349899919687724) (lf 1135023663994601556) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 139103322218709) (lf 135800021450778) (lf 139103322218709) (lf 139103322218709)) (lf 8389566565)) (node (node (lf 11342766215) (lf 136352529252472) (lf 11342766215) (lf 11342766215)) (node (lf 106115691323553) (lf 8412471988117571960860) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589668572) (lf 10335420442) (lf 140752589668572) (lf 140752589668572)) (lf 68726792364093))) (node (node (node (lf 110512261243017) (lf 9482770506747171700928) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369129474381414440) (lf 109964250529850) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1053962173398220994) (lf 1080987067951611956) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 136905372803301) (lf 7231916398394055458848) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3825475609) (lf 3408193) (lf 3825475609) (lf 3825475609)) (node (lf 4362543129) (lf 136355549569144) (lf 4362543129) (lf 4362543129)) (node (lf 5839167513) (lf 12013748250) (lf 5839167513) (lf 5839167513)) (node (lf 140203907735783) (lf 8707908146763358076998) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18144022470681) (lf 3473779) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472861) (lf 138554572406908) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690001951) (lf 1112497972765573188) (lf 53332690001951) (lf 53332690001951)) (lf 9298276040562678857908)) (node (node (lf 10920940896786378440712) (lf 878294296783290396) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 9445602264933595480224) (lf 1035937875927810076) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 64328477483077) (lf 130852622024736) (lf 64328477483077) (lf 64328477483077)) (lf 141304224522429))) (node (node (node (lf 113261375897734) (lf 3195163) (lf 113261375897734) (lf 113261375897734)) (node (lf 132504104607913) (lf 131954483134528) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827023) (lf 1135039060378615872) (lf 1827023) (lf 1827023)) (node (lf 8255283307) (lf 1071944679627030560) (lf 8255283307) (lf 8255283307))) (node (node (lf 85232590957989897410068490) (lf 3342663) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11585104751533025091634) (lf 1116978479159509020) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869851) (lf 13154803780) (lf 6241869851) (lf 6241869851)) (lf 141303419363561)) (node (node (lf 123705863954585) (lf 3539325) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 9150359763266782461976) (lf 4228341791) (lf 4228341791)) (node (lf 140202699514015) (lf 96766150443016) (lf 140202699514015) (lf 140202699514015)) (lf 1153058410315284712)) (node (node (lf 15772115117) (lf 1008913529518686238) (lf 15772115117) (lf 15772115117)) (node (lf 117111747322053) (lf 1135039057962696732) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 122058407919676) (lf 15906709733) (lf 15906709733)) (lf 115457138711704186634747998)))) (node (node (node (node (lf 1105927) (lf 70927023808577) (lf 1105927) (lf 1105927)) (node (lf 1360121175547961382) (lf 878300894926897196) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 8486466154191170060422) (lf 7896161319033439420456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 14764703824) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12147990681) (lf 3457327) (lf 12147990681) (lf 12147990681)) (node (lf 16443220149) (lf 1035944475614822484) (lf 16443220149) (lf 16443220149)) (node (lf 6241820741) (lf 9150593983432754987092) (lf 6241820741) (lf 6241820741)) (node (lf 1639378441399517228) (lf 8781532987974186729532) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14832345243) (lf 3318163) (lf 14832345243) (lf 14832345243)) (node (lf 68723570860077) (lf 1008911879311720512) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057693) (lf 16577790056) (lf 68725987057693) (lf 68725987057693)) (lf 2056439)) (node (node (lf 15369412777) (lf 107215269789760) (lf 15369412777) (lf 15369412777)) (node (lf 70922862567473) (lf 9371909843336049639448) (lf 70922862567473) (lf 70922862567473)) (node (lf 6510321697) (lf 8117459179931387346952) (lf 6510321697) (lf 6510321697)) (lf 17114816699))) (node (node (node (lf 1188963496369373188) (lf 141304358772929) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16040583343) (lf 1116999921649516590) (lf 16040583343) (lf 16040583343)) (node (lf 876635) (lf 9150539918246993887276) (lf 876635) (lf 876635)) (node (lf 1621353597059760168) (lf 130857453863016) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10268893319) (lf 3473719) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 1117015865977405536) (lf 1564823) (lf 1564823)) (node (lf 52232641470535) (lf 1117024664285020260) (lf 52232641470535) (lf 52232641470535)) (node (lf 9298240007367613317292) (lf 8560289157077627813956) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10805829783) (lf 3260781) (lf 10805829783) (lf 10805829783)) (node (lf 106115557187757) (lf 131955757809750) (lf 106115557187757) (lf 106115557187757)) (node (lf 121510330736797) (lf 1112496870838009888) (lf 121510330736797) (lf 121510330736797)) (lf 7852564533)) (node (node (lf 15503515783) (lf 878287699444989976) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171361) (lf 900814493943431196) (lf 106115557171361) (lf 106115557171361)) (node (lf 140752589652128) (lf 129752707727386) (lf 140752589652128) (lf 140752589652128)) (lf 114852565098911132447113276))) (node (node (node (lf 900812294652502150) (lf 9482761497348356702400) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318524493969) (lf 131954483085370) (lf 97318524493969) (lf 97318524493969)) (node (lf 129757137707204) (lf 131954818629690) (lf 129757137707204) (lf 129757137707204)) (node (lf 136904835899561) (lf 7305793446681575456800) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 88520954929289) (lf 3547567) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639513) (lf 1144050657881211000) (lf 8120639513) (lf 8120639513)) (node (lf 8120967253) (lf 12013797408) (lf 8120967253) (lf 8120967253)) (node (lf 131407411994799) (lf 1044957166320730192) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 53330676293661) (lf 3408249) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905906333) (lf 7084252369413516525592) (lf 139100905906333) (lf 139100905906333)) (node (lf 69825364451359) (lf 1112511166905303108) (lf 69825364451359) (lf 69825364451359)) (lf 974935)) (node (node (lf 128104984289447) (lf 954870333855924252) (lf 128104984289447) (lf 128104984289447)) (node (lf 565315) (lf 8412670146501176623132) (lf 565315) (lf 565315)) (node (lf 13134568226422340206660) (lf 108863462883376) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 139104127525053))) (node (node (node (lf 97317584773257) (lf 3359007) (lf 97317584773257) (lf 97317584773257)) (node (lf 8855301943827497320616) (lf 116561655914580) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 22549241934) (lf 131955758268502) (lf 22549241934) (lf 22549241934)) (node (lf 16040960235) (lf 9445732852826087604256) (lf 16040960235) (lf 16040960235))) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559963) (lf 1008893187614048286) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107586587) (lf 13289021510) (lf 6107586587) (lf 6107586587)) (lf 132507057856689)) (node (node (lf 106113677893785) (lf 3441023) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341855) (lf 9371756720948718764056) (lf 8523341855) (lf 8523341855)) (node (lf 9371954918371161129118) (lf 9127460872) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1153058410315186360)) (node (node (lf 15704998060) (lf 1135014319085289502) (lf 15704998060) (lf 15704998060)) (node (lf 954875284611965122) (lf 7896071241543333707806) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 134706081079493) (lf 140750105870396) (lf 134706081079493) (lf 134706081079493)) (lf 141304358985951))))) (node (node (node (node (node (lf 155653) (lf 140203773386943) (lf 155653) (lf 155653)) (node (lf 12685025453) (lf 878307491728326696) (lf 12685025453) (lf 12685025453)) (node (lf 56630687883271) (lf 7896161313535881281566) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892455) (lf 127556503011396) (lf 1892455) (lf 1892455))) (node (node (lf 1237139) (lf 3244321) (lf 1237139) (lf 1237139)) (node (lf 1482931) (lf 125357748936804) (lf 1482931) (lf 1482931)) (node (lf 6107603027) (lf 1117015866312949856) (lf 6107603027) (lf 6107603027)) (node (lf 16846282987) (lf 8191237171017337569328) (lf 16846282987) (lf 16846282987))) (node (node (lf 981886983952621714) (lf 3342673) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325083) (lf 1008898685172187176) (lf 12819325083) (lf 12819325083)) (node (lf 14832853147) (lf 2023504) (lf 14832853147) (lf 14832853147)) (lf 1153054011731837104)) (node (node (lf 106113677861009) (lf 13423370251) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819325103) (lf 1117002668952191000) (lf 12819325103) (lf 12819325103)) (node (lf 53332690051153) (lf 130851011411976) (lf 53332690051153) (lf 53332690051153)) (lf 8389615675))) (node (node (node (lf 4765048839) (lf 70926620958785) (lf 4765048839) (lf 4765048839)) (node (lf 12819243183) (lf 1035935128222482476) (lf 12819243183) (lf 12819243183)) (node (lf 128106595131529) (lf 1080981569588084776) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266394310) (lf 17180917840) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 116558702772370) (lf 3309873) (lf 116558702772370) (lf 116558702772370)) (node (lf 516119) (lf 1008923977362178134) (lf 516119) (lf 516119)) (node (lf 14832804051) (lf 9150593984532266614870) (lf 14832804051) (lf 14832804051)) (node (lf 132507057823949) (lf 8560181070686570725444) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14832607389) (lf 3539301) (lf 14832607389) (lf 14832607389)) (node (lf 35738221912093) (lf 117661167124566) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492372788973043740) (lf 15972810803) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1728691)) (node (node (lf 15302295724) (lf 123154966773771) (lf 15302295724) (lf 15302295724)) (node (lf 96716463925156082222497824) (lf 9372062965723380514840) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6510223393) (lf 8781713103371979554824) (lf 6510223393) (lf 6510223393)) (lf 70926889607277))) (node (node (node (lf 110510650499207) (lf 141304224686273) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189365801) (lf 1008913530995081268) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925325) (lf 1080989266438029356) (lf 1925325) (lf 1925325)) (node (lf 128108608659657) (lf 7231970438291049119770) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14429708439) (lf 3473723) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 1117018065000661092) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108007568553951430) (lf 9127223304) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13503584176538450182222) (lf 9445804930211334963268) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (node (lf 103916399599773) (lf 1117015862554853472) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298167940976811278492) (lf 1112497971423395888) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16712114357)) (node (node (lf 57727112241161) (lf 963877532842246168) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115288670369) (lf 1080966175619760156) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 107762877497376) (lf 15772475619) (lf 15772475619)) (lf 139105067180221))) (node (node (node (lf 13892837521) (lf 3178761) (lf 13892837521) (lf 13892837521)) (node (lf 106114751766697) (lf 109964250579008) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989319) (lf 131954818678848) (lf 6375989319) (lf 6375989319)) (node (lf 136904835670185) (lf 8781532972581023940640) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 828750302635278472) (lf 3293509) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526441) (lf 756690508969213980) (lf 12953526441) (lf 12953526441)) (node (lf 1549291054145634328) (lf 11812134960) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8855513644349823500462) (lf 9445732885811436437596) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10625756967207516225560) (lf 3187075) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808193998979228) (lf 9150296712871999160344) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 105785658228184424395685918) (lf 122057803939920) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 2039929)) (node (node (lf 15637881001) (lf 1116999920441557020) (lf 15637881001) (lf 15637881001)) (node (lf 1630403) (lf 9371954881531346681884) (lf 1630403) (lf 1630403)) (node (lf 128108474425541) (lf 129754184122416) (lf 128108474425541) (lf 128108474425541)) (lf 9335178535360133824700)))) (node (node (node (node (lf 548871) (lf 9445881518900173848766) (lf 548871) (lf 548871)) (node (lf 15906349229) (lf 1008913530189774888) (lf 15906349229) (lf 15906349229)) (node (lf 113812943986823) (lf 1080958479843557416) (lf 113812943986823) (lf 113812943986823)) (node (lf 61029808365639) (lf 13288210502) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14161207443) (lf 3375401) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950966136882) (lf 16107765955) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698602707) (lf 136355549610104) (lf 14698602707) (lf 14698602707)) (node (lf 1941613) (lf 8560181059691454447664) (lf 1941613) (lf 1941613))) (node (node (lf 51131384569883) (lf 3178845) (lf 51131384569883) (lf 51131384569883)) (node (lf 1548349) (lf 131953476108340) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 16577691740) (lf 14698569883) (lf 14698569883)) (lf 1007715)) (node (node (lf 7084274890716363292816) (lf 107212853870620) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114325167) (lf 9150539907251877609496) (lf 17114325167) (lf 17114325167)) (node (lf 8657838175) (lf 8117288043145546956808) (lf 8657838175) (lf 8657838175)) (lf 114248139091603012690067514))) (node (node (node (lf 13355786375) (lf 141304359002337) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221927) (lf 1135014320024813612) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044945627757707400) (lf 1080989266169593896) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870067985174806694) (lf 130856648556636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 116560313417880) (lf 3424565) (lf 116560313417880) (lf 116560313417880)) (node (lf 1515687) (lf 1135024766928781398) (lf 1515687) (lf 1515687)) (node (lf 16443482325) (lf 1135039061855010902) (lf 16443482325) (lf 16443482325)) (node (lf 139104127590605) (lf 990899676335702084) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 34636831121435) (lf 3539303) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810909) (lf 136352864796792) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766869) (lf 17181335680) (lf 139103053766869) (lf 139103053766869)) (lf 8121131109)) (node (node (lf 6912548903) (lf 16107307019) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268019740704) (lf 1080950782456741916) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 123710025212065) (lf 103364428267546) (lf 123710025212065) (lf 123710025212065)) (lf 70926889492541))) (node (node (node (lf 92919001391241) (lf 141303956119745) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369121227842879528) (lf 1135014320561684532) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1794243) (lf 1117002670428586030) (lf 1794243) (lf 1794243)) (node (lf 132506789404841) (lf 8707745992987516633114) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214797335) (lf 3309885) (lf 2214797335) (lf 2214797335)) (node (lf 3825639449) (lf 1117019164512288870) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 792708304630841352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192090855) (lf 1153030364848586822) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14966841503) (lf 3359091) (lf 14966841503) (lf 14966841503)) (node (lf 139101174472885) (lf 131956831551590) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701915) (lf 882808893070671932) (lf 69825498701915) (lf 69825498701915)) (lf 16443547861)) (node (node (lf 57728185999369) (lf 1116999920173121560) (lf 57728185999369) (lf 57728185999369)) (node (lf 7121298999747529801888) (lf 9150449837458353291292) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 59930162520133) (lf 122056528871456) (lf 59930162520133) (lf 59930162520133)) (lf 141304224719037))) (node (node (node (lf 113260302041222) (lf 3326217) (lf 113260302041222) (lf 113260302041222)) (node (lf 132504104607917) (lf 1026927930309902400) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040714439) (lf 1080981571198697536) (lf 16040714439) (lf 16040714439)) (node (lf 1925227) (lf 990879885126402080) (lf 1925227) (lf 1925227))) (node (node (lf 85232590831888008332066826) (lf 3227975) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622825) (lf 1008892088102420508) (lf 16711622825) (lf 16711622825)) (node (lf 6376104027) (lf 12617441340) (lf 6376104027) (lf 6376104027)) (lf 132507192107241)) (node (node (lf 123705863954589) (lf 3391869) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592287) (lf 7822194189957278826520) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862815) (lf 140754065293392) (lf 140202833862815) (lf 140202833862815)) (lf 141303956283625)) (node (node (lf 8560118009301034123400) (lf 878307491057238046) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1459221260487139394) (lf 1080990364875931676) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15369789637) (lf 108864268189756) (lf 15369789637) (lf 15369789637)) (lf 69827243663455)))) (node (node (node (node (lf 1597587) (lf 70927023841377) (lf 1597587) (lf 1597587)) (node (lf 15906349229) (lf 1116999921246863400) (lf 15906349229) (lf 15906349229)) (node (lf 8486466157489772093634) (lf 963880282695057448) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407277777123) (lf 129755660517446) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 12147990675) (lf 3522857) (lf 12147990675) (lf 12147990675)) (node (lf 1515701) (lf 139651400097918) (lf 1515701) (lf 1515701)) (node (lf 1744981) (lf 1080981572540874836) (lf 1744981) (lf 1744981)) (node (lf 68726792429613) (lf 7305793462074738245692) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 103914654638235) (lf 3162463) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311931) (lf 131953878761530) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294557) (lf 15570108467) (lf 51133398294557) (lf 51133398294557)) (lf 2007267)) (node (node (lf 8265006124671490523280) (lf 107214061830190) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738356162593) (lf 1080981568514342936) (lf 35738356162593) (lf 35738356162593)) (node (lf 70925010329633) (lf 8707745983091911983112) (lf 70925010329633) (lf 70925010329633)) (lf 16980598971))) (node (node (node (lf 13355901063) (lf 141304358969537) (lf 13355901063) (lf 13355901063)) (node (lf 1433767) (lf 1008913530592428078) (lf 1433767) (lf 1433767)) (node (lf 745551) (lf 131954818514988) (lf 745551) (lf 745551)) (node (lf 66527500754985) (lf 130856782774366) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5838725143) (lf 3359031) (lf 5838725143) (lf 5838725143)) (node (lf 1466535) (lf 131956428505099) (lf 1466535) (lf 1466535)) (node (lf 5839151175) (lf 1135039062526099552) (lf 5839151175) (lf 5839151175)) (node (lf 8855504637150434525356) (lf 1153029265336959044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10551960982613844549654) (lf 3178861) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 95509714830349899919622172) (lf 1144030863249358932) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123709890928797) (lf 882793492458659872) (lf 123709890928797) (lf 123709890928797)) (lf 8389566549)) (node (node (lf 15503532199) (lf 138551552508028) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744817) (lf 8486258964412544385052) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709958095008) (lf 120956614574106) (lf 123709958095008) (lf 123709958095008)) (lf 114852675792889672658419804))) (node (node (node (lf 756688309946753158) (lf 9482770506747171569856) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 106114751783085) (lf 954870335869190202) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832738501) (lf 9371954894725486215220) (lf 14832738501) (lf 14832738501)) (node (lf 132506789388489) (lf 792721500716531744) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10330428900450345598984) (lf 3440961) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120705081) (lf 138554572824700) (lf 8120705081) (lf 8120705081)) (node (lf 8120967255) (lf 10335739930) (lf 8120967255) (lf 8120967255)) (node (lf 132507192058031) (lf 8781713137456840015942) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 35736342749213) (lf 3539315) (lf 35736342749213) (lf 35736342749213)) (node (lf 103915996946589) (lf 139654084034686) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825498701855) (lf 107764152664132) (lf 69825498701855) (lf 69825498701855)) (lf 991351)) (node (node (lf 11879653543) (lf 878300893853155356) (lf 11879653543) (lf 11879653543)) (node (lf 9445602264933327044768) (lf 131954818383900) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 64328745918533) (lf 140748226822176) (lf 64328745918533) (lf 64328745918533)) (lf 139104664527069))) (node (node (node (lf 10805715081) (lf 3293467) (lf 10805715081) (lf 10805715081)) (node (lf 132503030800529) (lf 1116999922857476160) (lf 132503030800529) (lf 132503030800529)) (node (lf 1958095) (lf 1144046259633373248) (lf 1958095) (lf 1958095)) (node (lf 7449960547) (lf 1153009474127659040) (lf 7449960547) (lf 7449960547))) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 1134992877669023772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087635) (lf 13154312260) (lf 6376087635) (lf 6376087635)) (lf 132507192074417)) (node (node (lf 106113677910161) (lf 3359103) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341883) (lf 7822203197156533583896) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161194702) (lf 103363220307976) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445854497302812360888)) (node (node (lf 12483674284) (lf 1035935127282958366) (lf 12483674284) (lf 12483674284)) (node (lf 125907840344261) (lf 1144046257217454108) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644037) (lf 127555966140476) (lf 134705812644037) (lf 134705812644037)) (lf 115457138711704186634747966)))) (node (node (node (node (lf 1543577607) (lf 70927023611969) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567662002214) (lf 878304193461829676) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8486466157489704943750) (lf 8265096200508301541416) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 14898937936) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14295474329) (lf 3178801) (lf 14295474329) (lf 14295474329)) (node (lf 16443220149) (lf 131955624009812) (lf 16443220149) (lf 16443220149)) (node (lf 7852499029) (lf 1080990368634028116) (lf 7852499029) (lf 7852499029)) (node (lf 1639378441399468076) (lf 9445615774628938547260) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 121508719730843) (lf 3514795) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 131954281414720) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 15838576691) (lf 68725718556701) (lf 68725718556701)) (lf 2056419)) (node (node (lf 15369412781) (lf 13422952459) (lf 15369412781) (lf 15369412781)) (node (lf 70922862567457) (lf 1080987066072563736) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010313297) (lf 8707754990291166740488) (lf 70925010313297) (lf 70925010313297)) (lf 16846250171))) (node (node (node (lf 1188972292462395396) (lf 141304224751857) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1958063) (lf 1135014320159031342) (lf 1958063) (lf 1958063)) (node (lf 12175328519692063621130) (lf 1080981569856520236) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1621361843598311464) (lf 140753058660456) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 14429659287) (lf 3522871) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 1135030264486920288) (lf 2023615) (lf 2023615)) (node (lf 52232641372183) (lf 1117024664419237990) (lf 52232641372183) (lf 52232641372183)) (node (lf 1957999) (lf 8781650085962545086532) (lf 1957999) (lf 1957999))) (node (node (lf 12819112095) (lf 3309933) (lf 12819112095) (lf 12819112095)) (node (lf 106115557187741) (lf 1144031962760986710) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053717661) (lf 87966299349024) (lf 139103053717661) (lf 139103053717661)) (lf 7852433461)) (node (node (lf 1035923583082487942) (lf 878294296514854936) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 141300197728441) (lf 900815593455075356) (lf 141300197728441) (lf 141300197728441)) (node (lf 6913040483) (lf 130852219371546) (lf 6913040483) (lf 6913040483)) (lf 141304224768237))) (node (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 132503030849705) (lf 1116999922454822970) (lf 132503030849705) (lf 132503030849705)) (node (lf 1695823) (lf 8486457139288823463994) (lf 1695823) (lf 1695823)) (node (lf 128108474212521) (lf 882793493264105504) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10805780617) (lf 3178821) (lf 10805780617) (lf 10805780617)) (node (lf 12953526453) (lf 1144052856904466556) (lf 12953526453) (lf 12953526453)) (node (lf 6510256153) (lf 10738393120) (lf 6510256153) (lf 6510256153)) (node (lf 140203773485231) (lf 1071978764487606352) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 53330676293657) (lf 3424633) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697964) (lf 7822122132363240767512) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825364418591) (lf 1044942877702815812) (lf 69825364418591) (lf 69825364418591)) (lf 2040055)) (node (node (lf 12416589993) (lf 963877533110681628) (lf 12416589993) (lf 12416589993)) (node (lf 581699) (lf 8265105201110486532124) (lf 581699) (lf 581699)) (node (lf 13134604255219359170628) (lf 11811815472) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 9445872513900345131228))) (node (node (node (lf 96767761850504) (lf 3440927) (lf 96767761850504) (lf 96767761850504)) (node (lf 8855234388183685070992) (lf 117661167542358) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 184724396580942) (lf 1117010368754810966) (lf 184724396580942) (lf 184724396580942)) (node (lf 15906726115) (lf 8781695102167609573408) (lf 15906726115) (lf 15906726115))) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 138001528627387) (lf 131951999713310) (lf 138001528627387) (lf 138001528627387)) (node (lf 8255135771) (lf 13288529990) (lf 8255135771) (lf 8255135771)) (lf 141303419347121)) (node (node (lf 123705863938201) (lf 3473791) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575611) (lf 1080969473886257176) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918370892693662) (lf 120955406614536) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2056315)) (node (node (lf 15704998062) (lf 1144021518340046878) (lf 15704998062) (lf 15704998062)) (node (lf 1026932878649893058) (lf 963880282023968798) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 108864805060676) (lf 16443613413) (lf 16443613413)) (lf 141304358887647))))) (node (node (node (node (node (lf 548869) (lf 9445881521099734106334) (lf 548869) (lf 548869)) (node (lf 15906250925) (lf 109964250382376) (lf 15906250925) (lf 15906250925)) (node (lf 12027736550504854511682) (lf 9150539910550412492830) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731273482311) (lf 129755526299716) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1269907) (lf 3277089) (lf 1269907) (lf 1269907)) (node (lf 1532083) (lf 126457260564582) (lf 1532083) (lf 1532083)) (node (lf 102157552558725185994768402) (lf 1135030264822464608) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1958123) (lf 8560172052492199690288) (lf 1958123) (lf 1958123))) (node (node (lf 1286173) (lf 3227987) (lf 1286173) (lf 1286173)) (node (lf 16845889723) (lf 131952670801960) (lf 16845889723) (lf 16845889723)) (node (lf 14967070931) (lf 14764703795) (lf 14967070931) (lf 14967070931)) (lf 1153054011731804336)) (node (node (lf 123705863905425) (lf 123158389325835) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325087) (lf 7896161310237346398232) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329693) (lf 140746616209416) (lf 70925010329693) (lf 70925010329693)) (lf 8523833451))) (node (node (node (lf 1122439) (lf 14167680482238421270592) (lf 1122439) (lf 1122439)) (node (lf 1450159) (lf 131952938606636) (lf 1450159) (lf 1450159)) (node (lf 127556839325892) (lf 9150548923247225389096) (lf 127556839325892) (lf 127556839325892)) (node (lf 9076870068535266394278) (lf 122060555403356) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 954862087519273106) (lf 3326257) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 93696104730989123072213014) (lf 1035945575126450262) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 9371954913417183887446) (lf 14295916741) (lf 14295916741)) (node (lf 132507057823917) (lf 8707755023276515573828) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 990895282853224602) (lf 3359079) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311917) (lf 123158725263456) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492374438441811996) (lf 15973376110) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9224480056518695862450)) (node (node (lf 125356406571176) (lf 123158389719136) (lf 125356406571176) (lf 125356406571176)) (node (lf 96718788228421268288241712) (lf 7895918118056491204636) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8657838113) (lf 9445795890026731372552) (lf 8657838113) (lf 8657838113)) (lf 68727732019293))) (node (node (node (lf 92919001325703) (lf 141304224555201) (lf 92919001325703) (lf 92919001325703)) (node (lf 35737416622125) (lf 1035935128759353396) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695939) (lf 9150422825756193669166) (lf 1695939) (lf 1695939)) (node (lf 128108608659625) (lf 8117414153830718210074) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14429642887) (lf 3506491) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 1135032463510175844) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 12013600776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13503516619794991923246) (lf 990900775847329862) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14966579355) (lf 3309935) (lf 14966579355) (lf 14966579355)) (node (lf 139100906021021) (lf 1135030261064368224) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298154428528259072156) (lf 135801497845808) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16980549861)) (node (node (lf 31339370061833) (lf 1008913529116033048) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197695665) (lf 900825489059872796) (lf 141300197695665) (lf 141300197695665)) (node (lf 1053968771944571074) (lf 108862389141536) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 139105067049149))) (node (node (node (lf 13892968593) (lf 3211529) (lf 13892968593) (lf 13892968593)) (node (lf 97318390276241) (lf 954870336271843392) (lf 97318390276241) (lf 97318390276241)) (node (lf 7449731143) (lf 1117002671636545600) (lf 7449731143) (lf 7449731143)) (node (lf 9150666052579048063144) (lf 9445615759235775758368) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 864776900026302492) (lf 12953526425) (lf 12953526425)) (node (lf 1549304248956272664) (lf 16577331248) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 9372026984762365821102) (lf 9445795942803289505896) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10625756967207516209176) (lf 3219847) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564735) (lf 7822176175558769311768) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 135804584968272) (lf 123710025195679) (lf 123710025195679)) (lf 8658034805)) (node (node (lf 15637749897) (lf 1135014318951071772) (lf 15637749897) (lf 15637749897)) (node (lf 1728707) (lf 8486529180390187106332) (lf 1728707) (lf 1728707)) (node (lf 15638241507) (lf 130853695766576) (lf 15638241507) (lf 15638241507)) (lf 9445872510601273245884)))) (node (node (node (node (lf 548883) (lf 9408965512754617893054) (lf 548883) (lf 548883)) (node (lf 12685025453) (lf 1026927928699289640) (lf 12685025453) (lf 12685025453)) (node (lf 127008023060679) (lf 8264925063722461151272) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029808136231) (lf 120959567364166) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10537345171) (lf 3408169) (lf 10537345171) (lf 10537345171)) (node (lf 1387172460663054386) (lf 136352865214584) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14430134419) (lf 138554572865660) (lf 14430134419) (lf 14430134419)) (node (lf 68726792478821) (lf 8707863098672456384560) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 51131384602653) (lf 3195229) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026805) (lf 1144013271063314484) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 14898937907) (lf 16846119067) (lf 16846119067)) (lf 111830139851395718072385586)) (node (node (lf 8265006124671624773784) (lf 107212988088350) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325151) (lf 9298113859841822457880) (lf 17114325151) (lf 17114325151)) (node (lf 6510338081) (lf 8781370829800298774536) (lf 6510338081) (lf 6510338081)) (lf 17114833147))) (node (node (node (lf 1237127) (lf 141304359002305) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 1144021519279570988) (lf 12819243183) (lf 12819243183)) (node (lf 127556839325832) (lf 1080990365681238056) (lf 127556839325832) (lf 127556839325832)) (node (lf 1908841) (lf 140752253354076) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 3473717) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 1144031966183538774) (lf 1515671) (lf 1515671)) (node (lf 16443416773) (lf 1080989269927690336) (lf 16443416773) (lf 16443416773)) (node (lf 139104127590573) (lf 999906875724660804) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52229017165851) (lf 3211625) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 1008922874427998292) (lf 68723570745373) (lf 68723570745373)) (node (lf 121510733455517) (lf 17181892736) (lf 121510733455517) (lf 121510733455517)) (lf 8121131093)) (node (node (lf 6912598055) (lf 16107307075) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228420168508112928) (lf 9371657643955939688476) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 141302345490593) (lf 107762474844186) (lf 141302345490593) (lf 141302345490593)) (lf 70926889361469))) (node (node (node (lf 110511187435657) (lf 141303419248833) (lf 110511187435657) (lf 110511187435657)) (node (lf 1369129474381430828) (lf 1144021519816441908) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1925315) (lf 1144024268595511348) (lf 1925315) (lf 1925315)) (node (lf 136904835915977) (lf 8781541976481743814682) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 31338296188937) (lf 3350935) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639541) (lf 1135033563021803622) (lf 8120639541) (lf 8120639541)) (node (lf 6510272597) (lf 1112497968739041288) (lf 6510272597) (lf 6510272597)) (node (lf 140203907735787) (lf 9445723866517553774662) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8191210140627843104918) (lf 3391859) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557073053) (lf 1117019161089736806) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690034719) (lf 882808889044140092) (lf 53332690034719) (lf 53332690034719)) (lf 16443547829)) (node (node (lf 10920724719606218145800) (lf 1135014318682636312) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9445602264933595545776) (lf 954873082634993692) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 64328745951333) (lf 127554087092256) (lf 64328745951333) (lf 64328745951333)) (lf 141304224653533))) (node (node (node (lf 113261375783046) (lf 3490073) (lf 113261375783046) (lf 113261375783046)) (node (lf 132503030833297) (lf 1035935129564659776) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695943) (lf 1080987068756918336) (lf 1695943) (lf 1695943)) (node (lf 7449976939) (lf 999887084515360800) (lf 7449976939) (lf 7449976939))) (node (node (lf 85232590957989897477251082) (lf 3260743) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622809) (lf 1026906486611935260) (lf 16711622809) (lf 16711622809)) (node (lf 6241869907) (lf 16577429564) (lf 6241869907) (lf 6241869907)) (lf 141303419363565)) (node (node (lf 88521357598865) (lf 3416479) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523358271) (lf 7895981166252251250712) (lf 8523358271) (lf 8523358271)) (node (lf 122610245099679) (lf 84671522357256) (lf 122610245099679) (lf 122610245099679)) (lf 136905641238713)) (node (node (lf 12550791341) (lf 109964250300446) (lf 12550791341) (lf 12550791341)) (node (lf 1459212463387459588) (lf 9150620974244193681436) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 134706081112293) (lf 12617121852) (lf 134706081112293) (lf 134706081112293)) (lf 69827243663423)))) (node (node (node (node (lf 13020315782) (lf 70927023841345) (lf 13020315782) (lf 13020315782)) (node (lf 1433647) (lf 1135014319756378152) (lf 1433647) (lf 1433647)) (node (lf 7896134315035445444742) (lf 1008916278968844328) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608643271) (lf 130855172161606) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14295474323) (lf 3408175) (lf 14295474323) (lf 14295474323)) (node (lf 16443187381) (lf 963886881576763476) (lf 16443187381) (lf 16443187381)) (node (lf 6241820755) (lf 9150548947436481200212) (lf 6241820755) (lf 6241820755)) (node (lf 1639378441399517284) (lf 8117450201319434911804) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 121506840682651) (lf 3211615) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064504365) (lf 1116994971833925690) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057749) (lf 15570722920) (lf 68725987057749) (lf 68725987057749)) (lf 2007251)) (node (node (lf 12148121769) (lf 107214464483380) (lf 12148121769) (lf 12148121769)) (node (lf 35738222010417) (lf 9150548914451132366872) (lf 35738222010417) (lf 35738222010417)) (node (lf 6510321745) (lf 8781532959386884407304) (lf 6510321745) (lf 6510321745)) (lf 17114816747))) (node (node (node (lf 13356032135) (lf 141304358904033) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 1035935128356700206) (lf 16040452263) (lf 16040452263)) (node (lf 876623) (lf 7896161321232462676012) (lf 876623) (lf 876623)) (node (lf 66527500738601) (lf 140752387571806) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10268893331) (lf 3408183) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 131956428505155) (lf 1466519) (lf 1466519)) (node (lf 6376054855) (lf 1144046261780856928) (lf 6376054855) (lf 6376054855)) (node (lf 9298240007368015970476) (lf 8560280149878373056580) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10805829787) (lf 3195245) (lf 10805829787) (lf 10805829787)) (node (lf 95509714830349899516968988) (lf 1008923973939626070) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709890863261) (lf 882803943993278496) (lf 123709890863261) (lf 123709890863261)) (lf 8389566517)) (node (node (lf 11745419399) (lf 139647641436171) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744801) (lf 1080956280014962716) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564941984) (lf 122056126218266) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 114852675792889672658419772))) (node (node (node (lf 900803498022609030) (lf 9482770506746634698944) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 132503030849709) (lf 1008913531397734458) (lf 132503030849709) (lf 132503030849709)) (node (lf 15906480325) (lf 1144046258828066868) (lf 15906480325) (lf 15906480325)) (node (lf 132506789388457) (lf 8117360113933724549152) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10805780631) (lf 3473729) (lf 10805780631) (lf 10805780631)) (node (lf 3825541145) (lf 139654084452478) (lf 3825541145) (lf 3825541145)) (node (lf 6510272537) (lf 16577151002) (lf 6510272537) (lf 6510272537)) (node (lf 140203907735759) (lf 999920069864292432) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 35736342749209) (lf 3252619) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905971885) (lf 1135043455203901560) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451415) (lf 135802840023108) (lf 69825364451415) (lf 69825364451415)) (lf 1040503)) (node (node (lf 11342766217) (lf 878307490923020316) (lf 11342766217) (lf 11342766217)) (node (lf 9445602263833815416992) (lf 1117002669220626460) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678076773038304280644) (lf 103365904662576) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 139104664527037))) (node (node (node (lf 11879456905) (lf 3490077) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 1135014321366990912) (lf 132504104607889) (lf 132504104607889)) (node (lf 184724396580942) (lf 1008923977697722454) (lf 184724396580942) (lf 184724396580942)) (node (lf 8255299691) (lf 8191345248612301635616) (lf 8255299691) (lf 8255299691))) (node (node (lf 102815008776339) (lf 3195211) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104751532957909018) (lf 954849992085504030) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8255168603) (lf 16577495108) (lf 8255168603) (lf 8255168603)) (lf 141303419363505)) (node (node (lf 123705863954577) (lf 3383707) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228243487) (lf 7895990173451506008088) (lf 4228243487) (lf 4228243487)) (node (lf 8265145767599913156766) (lf 107761266884616) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1153058410315284664)) (node (node (lf 15704899756) (lf 131954482855966) (lf 15704899756) (lf 15704899756)) (node (lf 125908377215173) (lf 9298275991627431346204) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 129754989428796) (lf 16443580645) (lf 16443580645)) (lf 115457138711704186634616894)))) (node (node (node (node (lf 2617319431) (lf 70926889590881) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567662002214) (lf 878307491996762156) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 128106595147973) (lf 9150539916047970631720) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143526599) (lf 15570108496) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14295670937) (lf 3211569) (lf 14295670937) (lf 14295670937)) (node (lf 2007221) (lf 1117009268907638868) (lf 2007221) (lf 2007221)) (node (lf 7852433477) (lf 1117024663211278420) (lf 7852433477) (lf 7852433477)) (node (lf 139104396091627) (lf 8781541995173441486908) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12684894365) (lf 3375461) (lf 12684894365) (lf 12684894365)) (node (lf 35738221977645) (lf 1135012668878323776) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492374438441861204) (lf 15839158380) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2056403)) (node (node (lf 12081004712) (lf 13423370384) (lf 12081004712) (lf 12081004712)) (node (lf 35737953509409) (lf 9150593950447406153752) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332555735073) (lf 8781541966586139164680) (lf 53332555735073) (lf 53332555735073)) (lf 16846119099))) (node (node (node (lf 1188972293469052934) (lf 141304224751841) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16040452263) (lf 878304193998700596) (lf 16040452263) (lf 16040452263)) (node (lf 1695949) (lf 9150548925446248644652) (lf 1695949) (lf 1695949)) (node (lf 1621361843598295080) (lf 130857722298476) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 10671546515) (lf 3359035) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 1144037463741677664) (lf 1368215) (lf 1368215)) (node (lf 122609976631495) (lf 1135043461646352504) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438324327) (lf 9445732872617296904260) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14966595743) (lf 3342701) (lf 14966595743) (lf 14966595743)) (node (lf 139101174472891) (lf 1026943870007279712) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344076) (lf 87968916832288) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16980582645)) (node (node (lf 1384489) (lf 878307490654584856) (lf 1384489) (lf 1384489)) (node (lf 106115557105825) (lf 1080959578549895196) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181475939) (lf 140747824168986) (lf 7181475939) (lf 7181475939)) (lf 141304224768221))) (node (node (node (lf 10671497351) (lf 3514795) (lf 10671497351) (lf 10671497351)) (node (lf 106114751783057) (lf 1135014320964337722) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436465223) (lf 9150539925943575281722) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803273) (lf 8117450185926272122912) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12416458905) (lf 3195205) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 109961364504600) (lf 12416622761) (lf 12416622761)) (node (lf 8120868889) (lf 16577200160) (lf 8120868889) (lf 8120868889)) (node (lf 140203773452463) (lf 1153043558988234832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10625612834976808796184) (lf 3449251) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697948) (lf 7822131139562495524888) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105785658228184424664186958) (lf 1112516664463523908) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2089207)) (node (node (lf 11879653513) (lf 1008913529384468508) (lf 11879653513) (lf 11879653513)) (node (lf 680003) (lf 9371909845535072895004) (lf 680003) (lf 680003)) (node (lf 13134604257418382426180) (lf 120958090969136) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 9445872513900345131196))) (node (node (node (lf 1204243) (lf 3490079) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497287824) (lf 123158724870155) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 184724396580942) (lf 1026943873765376096) (lf 184724396580942) (lf 184724396580942)) (node (lf 16846266603) (lf 7231970450385677025328) (lf 16846266603) (lf 16846266603))) (node (node (lf 981871590655615122) (lf 3244369) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685107355) (lf 1116979578671136798) (lf 12685107355) (lf 12685107355)) (node (lf 14967087323) (lf 16577511494) (lf 14967087323) (lf 14967087323)) (lf 141303419314353)) (node (node (lf 106113677893777) (lf 3539327) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575599) (lf 963880281621315608) (lf 12953575599) (lf 12953575599)) (node (lf 9371950412022486253726) (lf 122054918258696) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 8523849851)) (node (node (lf 1417261) (lf 878296496611885096) (lf 1417261) (lf 1417261)) (node (lf 1026937276696404162) (lf 1008916278297755678) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676933) (lf 13153992772) (lf 15906676933) (lf 15906676933)) (lf 141304358887615))))))
set_option maxRecDepth 524288 in
private def p37809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4246d84fdb9b6210dc7ed900f887210d48078934a023259c487500f92ca21c4077823d1fd1402e3798ed58d0e1b9a735c4a50991393e23184371daa39ac727869b0732042449b8967110616940b14feb8b9210027eecded08ba3f747f68d7908c23fac8058e10a01b08f40384feb88c63a7c7f58e18a017118c2308e9f1fd63f7480585af08c6117470b87fd0af615e4226844308a2142c3b18e1508ba10dc21a869b127224ec7078db112ae251408688e11222149424a823d00e61b9c37580310de6384c7a98f1f080237f2805c45d1c2e38647fc8e109fbb118c74f8fdca0131694240500792763c6c29150058d0e114a801c4ff0af53f76121845d1b8e0e647ee8967113e093c10b900180e23ffe0398ffd804e01f27fcc4ff0ffa3fe27fdc4ff1ff316ac2bd4e9f83fe3fe47fb8e9e9ff307fc1008ed51fef08f47fac68703ed3fce2d484809fe3043c2914fef810e1f9a7f6c02700ea01b27f5c4371c2a1a6c49b896711fa3f927f4c2f11fcf1a1c0fe4fe58b4612027f1c0871fc3142c07f4fdf84021a6a7eec937086e3f6e34d8e149fb312041298fd79f4e240a7eac7630ebe15fa7e9c443087e3f463b1875f0ae93f3e0a6838d00e53ebe37a86e49d9f078c02d4e679cce165c7d785a308aa38ba733c5a31ccd3b1603c8ebf846601ba733cecf1f5e11842318ec51d7e3f3c2d28e669f9f00cc21f8fcb827e3ec23b7c76f0e4d3b3e2cb8faf08be3b3c2d18eaa9d9f3ebc22f84550b463b3a1a5c0a5069602a27d7cfaf08c61604221843f1f96115470487fd0af604fc7e6c5a51b893f2e7d784630b02110c21f85971c5a16943fe8dcb027e15ea3e6c7fd0af51f063e087cd0e4d3f26016842108313f1e10483649f6f08240d04faf9f6e3eba7e2c20f04f13f0e34d893d12253f061db83c905893efe2208fbd8512005a7ddcf9d1de93ee62cb85a51ced3ede23084551f6b165c7134fb38c32107c20c4fb1847a01ca7d7c4611c053eb63d1869a9f57216c36c88549f5308f40374fa7923622927d2c13f0aed3e867d08fa30b16165c7724fa39f423b642c18ede9f4316342d185991dad07ae0f580e100b53e7e22a84ab07f53c6622c8f189f3b04ec09e82c49f3706b47744f998b3e120249ec91b127915f617580e48af315f422485789f2f03042634f518ebe0e247a8480b8ebe202a7cac087002d3e4e2d685449f23237c47e4f8f85c6028a7c6c383079d3e2e1a480a29e4f1d747934f8992ae21a23bdc75d05d2197c3bd4f678eba1dea4bacf6712e93e1e4b389369e1f1d747874f8585de3c3a7bec6611ef93e0e1c1883907a90bd614180e905e93e0614182f49eff25dc4ba4f7d8eba0bb43ba4f7b85760f527bcc17f07a5237e4b388de9e4f19947934f77891213227bac91512ca23ea456c95f115922fe4bb88be9ee719347b8c1b50c513dbe2f187269e9f1d741768f4e9edb1d7432d87749ed71d747a7487d85060dcc074875505b602c443e4f2b8cae0692459c2e5070609cc1e7487d82660a9c795887c90c32184459428d85020a327b4c75f0f1e201a7b3c97712b1224e4a588929ecb1aa43f1495d92be25727b1c78f0fbd3d86449894b12c13d7e455895a9ebb09bc3844f5b92ce220a7acc74b0fc1236643088d89eaf1704301492b929624aa7aac75d0e823d4c1568774929b1d743a282e30ee9218e431894d0e1d3d4e2e08628915725bc4554f518f36202a45ac863116a0a9a448c95f1121249e4bb89269e9f1cfc3ba47218e420b12437c78f0e4d217e42f886e9e9b0a1c3af879b0e4d3d2e1b88f498f0a0bce14182f29e8f249c4bb888c9e8b1e3c4044f438d0207da3f3c50501fd1f8e3f387130fc53d063b180bd0912131a79fc75d0e822e32782c75d1e7d2e961b583ad054e3c1446843d78eba2e921e9c3d705560f4a79fc2ed0e861de265fcc71197e205c6604f3d824212ac2a04f3b82723ce604380fe9e6f1d343014f3590760e0c40543c785d607b21dac3c7076a0b12498cf1f0ba2239431d885d90ba24c2799cf1d1e3e24e4798c95711c13cbe15c83ce9e5b0ba43bd490991be259c484421f843e0a9c44cc8991e57257c45c441987ca1062794c75d1e4f0bb43bd4b9f973e0aec4064c2b8e261c7c258489b9296226a610c0bd01c92e7e3af84c70e3e201a5cbc1b50c552e36176877897132e245c68b97099e2e7a60ec2ef0ef52e96177877897272e4c6138c2b099e307a5c9cb931842134460e4b9389aa136c60d4b8997362e4c2688b889737135426d8b8697232e945cd84d117213c960dc85c10c4d3c8e3a087729df301b4037805900ae03141c582eb1df13c8611486e49e3f0f6c2e8801907e13c762e886989e3725144884f198d02114a78bc67b08a53c5606e80a29e27142c2294f11804200f2787c73f0eed3c36113806e9e170b9c1ea4f0992de253a474c96511d13c1e15388a91e0b25dc45a4f0383ce016277ec38f0f1e3bf206dc0db05890a964b2887085470a8c15283a89e03145c39a87b89dff0da4141831105e53bf63af856d105a202a047c08f002d3bee23886e89df31d840da82c49def0e243cd830a9deb11d40394ef385ce06140724ef18ebe1b7c777c1b90c5930c665e863318613bb60da862683d302f426341db83d2076c1624ca98eb21d6c6544c4786d20dac6234eeb806a1072774c5bd0c21) (ReplayFast.packedGroup 6 0x41961f183fc9d3b3a5c3d58e9ca0c707f477bc2871ded41865358a79103229d2488c911128a238a82fc01100d94176713810d1b6d416e09b8feea0b31e6440550578f661a6a82ac5c90345410611c82c4a05b009c02a501d8ffe090437350158a8a15043ca874920a90c2e143838706153f8e7f18109021e36d2805c0111fd708f477a4fe39b9604346d44fd38f662c7a727c71d0d0a18a43754d6b8b42148a681c287061513263b184c8925f0e6412748e181a200ea29bc68b0e4d020629b845f1bde020429b846508be238409f8e1c91c314dc0408e4f08ca117c470892f1c3a041c70d810d1fc636ca497c92f1c3a388422e85ad09fe3fe42bd8e250442117421b87ad0d3624fc68188a7919e229a681cd01020e0884127821700e6004407f8ef7202d24de14a819e925f0e6c22e8e1d1a06386c712810d0f9a142c6d948e18a6e117c710853711c224bc7278221086e3f4c49b492f88be119470e845f1c9e11747fc8e21044210dc49789378d3624dc816893a925f117c3d68e2491c311740408fed0a6e117c6bd853708be119470e85371c9e117c1108d6b07360e447e98e21010214dc22f845d086e10d434d8937127224ec4b38957128a24bc47089111c36149424a8e250b5e1ff43e6844d088614247f587e50e8e1cfc42c86f31c3e3c7c2008dfe9fd7215c42a86f30eca387c0e58f1f0c7e3fac6ff4fd388be3f4c3d98e209fa7117c70d4d6b88ca117c70e839b08be340e22e8ff91c49253e0f180e100a9232e2e4863e810314dc22f80811bdd21c64a7870e814f1ff480540818a6e119422f8e1d0a6e117c710853708be02046e48d03073210dc21a82011ad604a40a381271c361ecc34d8935126e24ec4b28967128a21c444188cb122240740534d6b8a6e117c2338e230486117411e900090ff247443f4d03821e386a219c4d91791020629b808108be388422f84670b0241042d58dc90732090c22e8437040210cc09481471c4a1eb434d893712ce220c4448439821236ca219c3d3200210cc08381091fde36ca219c23d1dc61c143d68bcb0a7231ca040c53708660202110c1ff1fed0206820845f09fe3724710839908be10dc1008d6b0252051c71287ad0d3624d449b893b12ca259c4a28871113e232c129824f1a0636cc08481ab08ce10e421a8335066e0a0c165837101da02041104d6b84020e64121846708be117421b90010af6085c6b587ad0d3624dc4b390149ad73b8c6b586d91fa522661f184251f3d10ce29b845f08663882110c2a71132088282ac4a520a73e4c39344338a6e10cc820c46508be3872219c537040210dc820869b1c9e24dc4b3889f08be11742198ff90f7e05340a38dc90732093c680821706163f9a053c439086a36cc08480ed066e057c03f828b0196029a727c46708be388a219c53708ce117c2198e4ea0a3172434c50418a6e41043d1846708ca117c70e8e4f88ba393c71150418f46119422f8e1d08671154100846708be090c22e8439086e10d42198dc91c4637fc7fc90410252051c3798db31c3e04242e88f1d126a24e44b2895710e22384076800507e141063fe9040a09f166c290504d90061c9a825c0d1007d41262c780d102c1411e80888fca08b051c7f15043926e259c47e504190ae214417483cd029a09042bd84510dcd393e7fc814b1c9d14de29b8deca07f0f8c22a90049fa708f434381fd20021b9c0a38ef6808311547e9403f8082000401f48a185760f32434c86912ae22827e9c3e31fa614fa81ec4a909462292809c4ab201f0f8c200500d871e202a7e9c4a9094639aa7d8c8df11053e4e1f4868908a53b5611e8ed49eef13fc7c94ecb920a222e467888a9cd722942294e4f89fe16ac3fe853f0aea2b9e3b18f76914b1a1434187268a6f393c29b88a48f9b04fc3e648a59c2a1ecc70748898732058a29bce4f0a6e222476587a309fe16b4090854491133b2c29b8e0d1c2a393c3d684630886117409f8e190f9a385a29bc5371d9514ee16e83cc8a6f383470a8e4f0f5a118c29b87a308ba13fc67f8e191c2e16ac7fc87fd0a7e052c73545379d963ec470690131c2a14dc5788dc704860e6457383d3109e169457645378a6e3f4c29d84632032117421b8dc70732385c8068129029a051c0a5900f0d32172411e806f002200c481e80a90196057c444891b114a094c0df81a2a07b0a147ed503b83463f6e14a82c49f633b2c7068e1508c6090c809807d004e115472787ad1f62385a765cfdb1c193b267688ecb08d23b22768c46308c23b427d8d0191f6204a40318147201e386421b844508ba1ff46fe86e71e3a1bcc7094fb188ba3ec281cc5090d0a114a81bc1cb00791f362d787cca06b20142bd50338e2a1c743f24f3d88aa3cf2818c7490e4d40be1f48726a05b259c4a28687113e232c1278335042e40a2815c0d102cd40a617881fca04f227c464c9671191409617383cca0470b941e75021852a02a280fc0dd00ad403e8078db0a03b12542925013a03a051c8098dc6a03b041c6e38fe32025393e7278e0ca03725144655019840238527eec495014a032c01d4e4f9fba1184727813f1c21405e11e8fe69c9f393c6f64e6b9cd615d2727ce4f1fb711847084e9f8de61fe43734887928a221a727c4631d3e3f7409481471c9e3f6c6e35015913e093a7edcfdd0252118c74f8fdb2027)) (q (ReplayFast.packedGroup 6 0x1c9a8a4c4592291455e3e786b6a2ab08e40395153853e12c28a8cedd0e4e19fc229514f8be2404a8a6c8f5122d452e1f1845708a5452635a86b90f9e1c1a7eecfdd07dd451e28783090205451610386b4a287115c2f89064a23b115c88e514185c61dda89fc089092544d689a803ca27b19ec851513b8416068289cc5030a0a340a89bc1ff226b06fc0d051338d02081c0fb5131826e01ca897c4570bd217ec1fb8edd0a8e1a84229512d8a1a1c9a1e2c079203a08cc83b813d02763e740ed83c504fd44ae11e90b2a25324a449085d8a24f116435890698faa1f0c76e90690e4d449609b90d6a063122c81850f58d02081c87a51238bfe404a890c5090e4d19e647c8678a23f11643e786b0a23b17fc83250ef81ba43ba818c7932061446e2ff900e901f216c42c878f101d4466037816b00e5445e1c4879b101d3dbe2f78f6ea22b170431351138bb223de49188f6a22324ac153510f80da00bc162510d8912131a885c67b0dda1ad2884c227216503c627980f081b7038c06d510788120fbc882c8e911b9440e474840aa203085c85950ff870a340a87ec56121f7246447750f98e921f8287bc8e910c943d622b86fb0be21ad2879c69912723cc41f850f183ce0152877c421005a015a876c79f061543ae16280bf0186005a874c7ab0d39439e0f281a0a1cb0e440c750e38dca1bac3798f509e2711c478950e19a0641c286fc7ab0d35437625b886511d2102286dc7f711f225ea86cc8711251435e0898f38a1ab1c7c26450d388de00cc10b8072a1a3126c1f750cf894e1c9a866c61f0b8d432e34d843b0a4543260898f96a18f17b43008726a18b236438750bd854a13cc85e80eca187104400b50c1892a148285fc2a509e603c485ec00f117542ee304840aa173102c363894711e142de30281bca11f0ecc847501388aa404a85ac41f119d42c606b80df0589416e2368416a06b179c30a85c6a03b01e4119901588ea01c27fcc46f00663ea27d9c4b308113e6e237803300e53e5e04380a49e7b12ac22a8f3d0802403c28085030bda1c9a77cc61b03793ba625b84089dab079c02d4ed18c32106248ec03312393b26237803300d93a7e22a90649c9f00b45cfc3e5002d2e6e14390149303009c77c49778e36393a4b7c45f08f521f60a9887c92db080c858496988ea40724b3c6851d3d1f3623a87cc92cb11c481a495f8eb23e6a4abc75f173d25562708b9a92a71d6477446138eb2184a308c7590c210fbe1ed83ee87db0f6c1f643f187b60fc217bc28305ed1dae3aa876a8fef1d5c3fb47f38eae1fca3fac7570fe903ce02e80f281d7017407540f180ba03c2077c05d01dd101e1ee840688170f7420549518c623232076c05d01d90a3e140828e88130f74204494b8226416a4a0c9411d91251623a8ed49283117c768491d88da3eca46dc4711ff1225646d889490f3236c43c48f992be23e245cc95f117123d64b388f490ef247443b49239296248a438c96f10e124ce4b7896c924325bc49048c192de230243dc97710f5246e48d8980919b246c466478d928a1e32243c957090d242e4ab890a91db255c47648bb92ca22ea48ac9651281241e4b289148f1b25a43c6470f92aa1c3a47cc9510e1d23de4a9870e8cf324cc33c4487920e121a21ec8f9087923d647b843c917723d421e42a791760a9a45cc8b9054d22de45b82a69f0b1d747c2477b90961dea7b8c7611ee13dce3b08f729edb123c7cb4f458ebe3d127aac2ed1ed9190e3218f549ea71d847a948b3907222ca79ac75f1e6930763ae8c1c9e471d747914f2d8eba3cb25c6c75d17193c963b08f24972f1d845cb441d87ca107220ac3e508293bae1f28eea900f1d7c403480f8ebe203a404c75f1011124e1f384928ef31d743bc47758eba1dd23b9c75d0ee50fee1f183fa901b1d7c40647778eba1dda314c7610c513bbe3b08eee8c5b1d8431646258ec21892776c7611dd9189e3b086268c571d84315441b87ca106a20bc3e5082d171e1f485c687ff0f8c1ff41e98ec607a2262c763098913363b184cc898f1d8c26344cb8ec6132a200c3e3080141de23a9076a167082c7a14f3f8cb63cfa654c755195142c603c8227026e01c422581f6a15f01e4786c03308de3c3248cc945123142b610181f6a1570b1406f90a9852a028a433c8df10cd429e10181a0a14b07840d0440188aa12a43008400a14711b42294edd8a063b72850c76916a1427e0ef8054a13b10fc2248540a13708ac16249479236251a84cc5e50bea1c9a84bc45507fb0f8c21783fca12b080c11381f503ee112c345830b00e1424e3f586c89f3f0f8c7cf4fa588e613fc2d68fa49d7f11d475f5091824203740ca508f878a00aa846c79503f500ae014802a9f3f10bc7cf508b83be0682015c02b0589422633786c8a10f182431c4f479e8e0742467c3e31f3d21b6467886c8fcf045c3f350858b2211f2841c7470fbd4206343822903ed41fe3d98522a0fb03442cd8166a0f700844704f09854e1c3c78488b6a0f307941625077806208fc037507585ce028a839c14305893b7628087269d933b2423284671db910e621c8dc8917b0a9c46d88bc90e7259c43950718d1207f27adc2c5006208d4039490f9eb6243a837c66b0cd21704316506d9b8636b40858df0a0d7072c01f4b1f87461eac58f506987ce114a833c1ff1e39) (q (ReplayFast.packedGroup 6 0x8dc3778d69256a3f9a11bd229253a1414281929918fa0edc9538fe7046e2c0c6b490b096071bcc94e85050a064a6494b8fe7171248a463e8185076e0e4495792b3254e03747f38237078e10c4581844909fe3d0421884151fce08dc10b90b1193632925fecbff180613545fe52b389564aca95cc50508a2112495bcfe71dee1baa05bc0bb016e005a95ac23721614ace95385010a06110c80790c7047a4a3a958cd691db94abe951929d2452140c2828543253205ec63e52ad9f2211e2955c01900754a9e1439016a54b0a140d1529da4521d74177929d01ae1de437992a5254d4aa632c81a2a54f114411e89691fce0a1c16252a588a2112430d82370dc94a8e09192a18fa6150a94fc12307861f4c1af529d8f961d0c11dc1210a85036e11b823b01b548a60909228a537113400b52999dee494442a529787961bdc42d52958ba20fc2949c6ef24714a362f18edc90cf219c7884b0396522c0c31a8b2ca45348a4104928ca523187c20e4c01885e38c470984b71802387a947c45108921d843af86eaa51b08f422881f6a51711440fd4c7d9f563f9a63bc38b070e3f9a5c2c77f24961ee4499897896ff2dfc63b8b8109aa2e1263bc4d909ae32125bfcc7716fe138463e52898b164a1e230847ea50b3e4423d528380a2068a8e4c73123912fb631a8bec92d722fc4b54d6988a211246a4c7610ebe1b82652cd691926352264dc451192f07fc0fd4c93849e02047d391e898b7031c06080169803162c63b4bd598b62f540748c0097131b7c36a885092ab2e244aa8c9309ae134c64d4c93992e1374652495589be255426c8c92a3b302b4052828523b14a0660c8c890c6e323263cc4b71bc13056317842d03da31f463c8637182948a62818505047a48a40c79251202d49fe33784631175159609484b30ac947fe8ff847ca4fb240423e504f89da118447a45498216413a2a1c5430886152293dc59708f149e61828309101126062108980a4ef1a040fd527585fe07ea939c021081149c62cb849b08f249be7c883eea4db021c935c2ff020549a6823847ca4cf06b431981d2a4cb067c0d086531299498e406880705562e3638987768d7719945c646b38d66111435d52618372189a79ac78f0ad23cd23c8c7910f26114a92fc3790fe949763188952a4b7090409e80709da3108c0168ed0a4b30f8c22a84529e0b3cfc78283fea4af216442b873f1719495634390aca4a71e3c41687dca4a30df4681524f8e6a14743dc524d806611bc037524b8efe1fd2924c82b071a1b647a252478f2a340c1c290b2a48b205c921c36f0751490638987170ad2131c15d880aa47f1b4c406523d86da0ea291dc0f5061548e633d86b6a46f1e3c405523589fe11c422952338bf24292918c46308f547ee1ee91fa9df71ff477d522f8b9218ea916c0212457489c85d5229a1da3f9a84ac96d2129489e8f8896ea44b080c22885050a0607dc0fd82251a05488e2ce8476a4431e8c29f521f917624d434d521d912622ba8e1d1c31e7148560e892150bb10f1637a83c4a43713fc8f7521988a21ad290bc1170a0a150290ac921111d484e2288540a423129c8ac50cf895e433a907cf8920f548368fb8478a4173c6c28f4f3b82263cea904c75d0ccd442e2f8910aa40f11cc09f806ca40b1f3c2d8854508a21ac2901c5f9201d480633f867d0952128c39351ff917623ea8fec59f08f147ee85d866f239947e647d8476a3ef21b448251e3a3c6102a8fac7cf0a7d47ce2ff9096a3e323b447f51ef88e615da8f6c699208625ba8f5d13f114947a6481847aa3cf13cc47a51e5827e40728f1c6331e213b3e0708ecea3970f948e551e18c3a0b12868c01921a1477e33d86e6a3bb00e48edc8cf202617e421751d9810a0b128ebc94f058947560f180549223126c827891107dd474e88283f0a3a3052c03651bd8a1246f28e7c5090a0e46fa8e6c8ed08793f7600c8fdca28710948a151cb88da39aa4c0c46f005a10644c08416a3930b3c3b551c78a8a15043a487910e4d47163cd83891011470e1c38102a38324cc3db51bf8bd217ec39351bd8d16114a8ddc5f90345413e24d904ea373108446751b7829a40028dac04f014946ce06284caa363032c02d490987de242427251af89fe3c628d6c4691175426e036909b00dd46ae11f8241058946a62529158a29344ac8a451a78252469617880eaa08308d482051a382960534162509b8716426a8d0c48f0991467e0448016a33b046c0438102a1bb41ec010846521b945de055814322ed13062608492a33702248ccc4bf0925465e2fc9012a043032c810519583fe1a628c9c12f09f203b28c8c02f00620b128c7c4430a1e14348c6d0c7201d42ee23390baa0e70514839518b88de0f9478c5189a2b2114a8c3c441002d46160d68f4712bd460e18282c487430e843fb4f13914a3c4a8c0c6e70c821baa89ec3e522793e5e08d8f96a2ff00dc162517d8cde1a623eac4590faa12b42a3517b8cf63c4a8bcc4210956029405580b922ef0b8407251758d0e3c4a768c46d1da145ce013807500ad45063a29140a2e312dc8ae516f81461d44052516d8f2a0c2a8b5c1ff03e945a609f84731fd9459e03a847520ee3e747f6516580ea009c8b1c4751f5145862d88544a2bf12cc302841c9d8b11d4762515d88ce1824203515b810e393a8acc67f0cfa) (ReplayFast.packedGroup 6 0x42c40c653a3922a23ea849c46921254e8606c902ca73f1fac5aa535fa6be23ea8bcd179119d42fe02e90bea17b017485e53479ed24d1a9a2c733268943f623290fca73b117c8fe520588b24812911c46324453d7e1678f5e828316bc0a040bb8b6202ea84ac0792129121e1ef8486a6f308349bc46e987021ba299cc2cf26714cae1b7932aa6470dd499146138c66184a93ac20924e94a462369290a54716c49515233840648ca923c343248d496e23a925a92bf18cc4af4fcf88e63f3a95ec68125794e6e34485c6a73302f457350358d0640d27b6c7631ed93d563a08f54a72f1c9c14d81a4a72b4e4c23d531f88b24c7a9bac20b26e94e4e7c883f0a723108c31691410ccd4e3e23583e5235d4e363ed937aa71713b42b0528ba4da0bfc102928a9ddb1d3c30146478b82191c77652fb810e4bea9c4c4ff270f16b42a053858bfe06829c1c5f907fd3fbe08d8feea70320fc7c2537f80424aaa9bec45f25614dee282811d0a8d089610282f9044a07d29bcc68105f207e29bbc58f096e11942b0537583ce4dce2f981a0a6e30bbc3bb536f8c122d329b6d0a9079d4dae0488016a6ab11849aa4fdba6923f6a9b4c4b309cd40be1f3902ea6cf239c436907aa6cb00649384e6b8e861dca294c3e3094614a473553638b9245f29b0c68b06154d7e1ee84ed08ca22ea342c6e50dc60e3c342935d8ada202a79dc50b1e754d6e22b900ea6b323fc5ff535780423ba2934c52108c249a294bc079252d446e22b911aa1db10841fd40f981f243b29aac59308f14d4e0438104a6a3122426251ad89da46b29a7c5c920254d364bb8d028dd305c463e46e38dd2112c3714f5fa6723d7c8e4534b810e03f29a4c3e5006e005a774c4651dd14d1e4068f5107060d8292ac22924a91ee63c287b8a0db3f8c8365345864e1a543db53438e5a18dc9a0c2d90ed54cfe45f8f48a67b1cdc146533b8cc23ca299cc73105194cde42082e91e1d4cd629c85baa6671cfc3b95331915a0a32997c7851f014cb61c6880ca657205c994c77f0fed4c9e79481a2a64b4b3c35a53238f161fda171c74505c61de2990c7d10d6d4c7e3ed86b6a63b0f941f38c78a637269c00b531990523c3a98bc2e9106a3e3298ac45124d94c4e3f484b30ae920063a183d6828320040a0857aa6230d3c1e9530f9fae093a986c07522ce038c0f1902ca6170a440f1819ea61316042bd53078caa0682982c24d05a2093a981c0570cc60152935c50524d51f663ec8726a6030a640d352ff858a410417c81f4a5fb3bdc2bc52fb85fe03f2936c11924d94be62a2854108a61f643e384a5205d4bde14881e5033d4bd631182c4a5e7113c375507d873241f2978c641083143de01090f712dd4bbe0ff81f6a5db1a1c37552cb8066240c965894708761b12975c4630b3a1ebc91190470a454ba625b8b36a5cf08cc92652e5870611cc40652e38a6602aa5cfc087173d4b864a68f2303454b7e23392b0a3ef170431250f7a3ee00f2788c0211e2243dc85d52dd821e222296dc299033d4b6608c9044a5af047c1e18364a5ab075c0cf52d3810a036405452d1842a1a0493a52cf8bfa17ac39352cd88e601b2965c46f120623ec4a389070ac6157c09484b300e6107410b86050d954b260c0816d1d914b1e039817700dd4a1e2c292869ccf11ec7338480a433110c90c52c585060dcc45e4613835a16f43094faf88ea08cc7d752c388ea00cc30f8418a3c7006447e88fb11fe237c4748f8923c60fc2960c46308f94afe17f81f8a57b082c0fd51138cde19dc8895285a50a4a5295dc39904a543f601084b721fa102295cc4f3021603b283fc10f0b1213b483f52b5a0861a62959c01907dd43662de85d10ce643644a9469f88b2114434f8546a563008420552af8bd217ec76e853e832701b40c9802f00623f0294fc8e5127a1a5a94ec0c5098d4a662f986b298c716940688c62a52f04fc764528f883e17e483251f589fe16ac8fa517f883e41925c0c56b170100d601a917ea4fb05bc2bb447f8b4611fa914c4ff08d615d2811c2712045428e23384089f57221c93e4d6984be07da666c3e5214532962de8f08993700cc237841698fb0b9c1e84c79817a1322633c2bb05560392631c03f1f1223fc2404aeb95e62ba42688aea989b483401d4c4ba3923d7c1474c4995e6136c5764c158816304e8f8847a980709ac1e94c0188be2ffe2d28478974b1d2c3a381a2972711548074b898fb61f643014b25824a02b2591c5330e921f7246bc56d071e2032310c75505b602c445c40938126005a296c0530cc610ba11bc287050a4a7a06dcc791bb502ee22892a7046e1f2c05d86f3206a4ac205dc2370f9614b495992a7253a48a42288449017606141e4882f108a35a437086e71dba187c06d91ab085602f45918b2d09a22c9205dd229046e1f4c3e58c13180614b495992a7253a1404281850509fe11240a888110d7a037411e9017251e4ae40398d031dba18842e0861f01760aac1b383c7099a10ac5c48c0117fe30545c988d71749304e28290ed202d300e2828451089208a437b8bfd9fce3bdc3734ba58eb62e4c5fe81ab05a2092405a8ccd1749235e0d581cd03960eb410e889b11ad2ffe6338c630c6e304a5c4cc49189a13446254237a53a114411b83c31f562c0e10481f6846f4a7495392290a06141494c8c7d076e)))) (q (q (ReplayFast.packedGroup 6 0x109c0138d171d9e08f48208703010a2a3400b4ecb89f60fac21380271d9617448338dc720521c0c6e992ef991218248fb8c8aa053117c7fb8ef503fe04a44b7928511fa23ec000902911d23ba46d481471b99419e76585d109f60fac213802725de117c4b7928511fa23ec00088df11d242ec204840b07da181424a90670e06169477484d309a2126c6418e351706323471685ab1839419e23a8ff70d0e3bd47f382090dca1bac384882b0f363bdc41b87fd2476050c9f3854320ce2a0a977cecb0ba213ec1f58427004e33ec2d2900911fa3e1c76790d30e06385c9778a8d22fa112c00b81ff200207d49f193e0a1a7009c7fb8ef503fe082409491b11bd93b2e27d83eb084e009c1ed8dcf1a2e3b2c2d288fb120a222c9ef87031c762a34544866f002e021c0428db9278e38c423984fd2002434c6fa53df804e3fdc77a81ff02524f7a8f4c66f0c121b1c4a391e8a84701bc223844b08e6005c0fe806b27c302fc9f0542184124b6aa0fc12f281d4bbe70b92ef22f94a561048ff6a0533e1c43988df1e3a4a5421d866d000a40a4079541b8fd24222077c10901dd4f7e01391b11bea08247fb8703186946c6482888b12063e9c1cc92bb02ca06fc8d851d7a0e63fba8add3a1029d419e2c98fb889f70f949ee846f004e13ec6e091d71bce118c8ad8de10b4a11dc47e8f871c9e021483391b7884607ac8db91e0a0cf37946f3866f07d6378c83393dea82f12541f651e1884607ac8f08418a2b713ec6f291d71bce19bc2318dc107b64d5447d93c522b636aa8ebc4fb1b8237947688de30ba2169424088fd11be4a541f68005092a126c6ef83e527ba3f6c6d588731fee08f410490171f36375c1788129021203aa27dc3e527ba11bc1ed84fb1ba216948eb8e3f246223f448188fb120a3e9c44594171c9e021404384fd1b7637dc1cc940f02523e6c10b9041049e07fc49b541790e616947198e4f00fe021c6dd805d025e13e49e3940f01e619b46fb82f1282b08240fd51d789f637442d28481120a222c7fb8e4f047a08240438f9b1bee36ec869c129281d253e013814b00c6475a43ac02700c6253c83944fb89f621d4472890321a63b44a0a50d39d964a5400290d3282b48c49f5d0091ba5434e804915b1b521a1c11e8f9b03fa04a4178847b086a03ca765d0091b9d13ee1f293dd08de009c27d842303ce105c20c805b0c3a02f476581eb27dd3b2e27d842327d513ee49e94150e06505c7d383e527ba11bc1f584fb0ba2393c042808709fa4f7c0ff917d1e3a374c21b85a508f63b2c86953df9c9e02141f293dd126e4f8c8208f9a926f078c49b50d39b7a37e41008399281e093c68cc12921a513f6104941a89f70f949ee846f004e0f6c6e78e3b1c9e16948048085010e23ec4828db91116017493f84fb09fa34648be81ff0402506c6fa4d198cde118c68a8d1908de100c2e485d50b9a21c4494941d1bea080495d8399281e184c09493dea83b08249d5541b85324c2c96a93eea7c7009c0a6814b058a41040eb81bd27c60682a0bc85d07b6505c6e98dcd08c619bc7279289010e23ec9e28da8a82f11bc01383db0b4a120447e88fb11be505c2e883ed1c9e3db420e84170c0a18e426884df28332cec0278b94a82f38c471d8e4f08c219bc04393c51b7150569f2802708de0f949ee940d25ea3b441f5915b1fee1a1c11e82091f363f9c77b8d0301f21bac4a291bd2827103c384845b0b5615d2a08c2991649503e0848888a5eb105c20c8ecf09864bd2a06c14d281709047cd53e588de393c11e8f9b017e4f927edc11b1fde021c0558143028a3f6a9eac46f27a950263fe8944a0af080482b505f88e6051c82f8104a80f1eb434d54059eda005a7f4cfe901e550062799400a8071ff43798944a43f19bc90f54018216148230dd0730c364ff29ffc241029a3bd29fed07300c606f29fdc05d09e647f49fcd27f11f541e60ec9078a61347f485e88fa928719bc47e894325821b243f49308a7ef14142a353f585fe08240fa53f3825e13e42b053df80e6085c9ef4fc3a0fe1ecc7e152c5a58a1c3a9f8c0870232028a9f7c2c5236f41048db53c580ba4f129a9c50b26a54fb68e38452a7d700cc23784171eda393a9f4c2ff029d4f9e00b93e5847a3f9c80080f718ee053a622cff70e064f8c0d08c4503ae078c10092ff1bdd4f8e2e091150c061d3c96a53e1870e03dc0a752b5a56a4d529efc24f0d8e245444e519d8a0a46729eec0271f794f6e14281a4a7b3077414a81a6a26b006c89a51d1805e47429ebc75f0ec604fc2bf509b8062426a9eac7610ec600cc20e4101826e040234fc4590d661a7c35c53d388c611fa816c0dd2059451634091449cf716142ce8e7aa7a31d8420e53cf884e01628a8c45922a14f3622c86b108a214fa9e5c46724e54f2601091e2a7274e4c9aa53c788c24f1627c88baa5331bec94c53c3850a0a1c1b153c185120a1c08153bf817e02e40514ee58b2616a477253bda28e4eee81780168ac704a43f48562a5bf182496f53b9824a151a9dbc08702320a64055512d8a1e44b280fc02700ea407a87fc1fb21fe07da9dac1a5248e1ae29d9c29520814ec60a38fee9f230fbc7c88480a75f047c09b92faa75b23f494353ab853206929d4c473027e01c29d3c47300e5443e7ce910ea74b1d8c06282c4a4131d84904418d823e) (ReplayFast.packedGroup 6 0x237c47a888b09e6503c71584f51bed0e860138ef5025201946e884fb1c2a25bc47d8907074210ec33c93771c6519e66f28e1512de009c77a81291a3e052c0a681471b76186ca1080ef1bed186e0f181d7058912e63c386788743019427d8e1512de23ec0138ef508be347c1ed83a103c6075c8398dbb278a468c71943a180ca37946e884fb1c2a25bc0138ef5025211d40378d1f1fee50847f381ff1bee03bc6dd81470286021c07a83091c664f9c2c9902f2362013c8b740ef920a222c2d2940e80cb019407783a10cde08f46f343a181de3b2c27d80651b820e846f384b9046a079c6ed845f1bce11ec47e82171206251c2d286c90fd23e1c67182390c360b1414a8937034607fc828461b804e376c22f847b11f623a447e88df01b202149d093df00b6005c03384b307ce0fa420484c5000249c47c883f11bbe12542e48ffb25a61c149c844b99bb6117c23d88fd1f0e338c013806321e202e425c9040874308f4077c06509f6376c22f8dc10b4a11e447d88e91d960f6c0778de70cde0e8480084731bc23ba49e280011b5649c47f78dde8743117c2d2847911fa237c0778de70cde241444588fb11d2240c4a38f8703ce3394670802707b604a425c8487035206f4302840b080e1b1c36280010012008c25a84b706f23e441f8927f093e134c2e6878911f221c40b2897b074222da25cc66f03ce009c767829501c243c494185c9232a067a243cce320e6121a077c8fb120e23f443981e7004e3bd409484b908764ddc6f09421028e3f9c6eb8dab05e203ba25cc02708ea01bc0f38ef91dea23ec1ed84b91d9e0a54070942725061a1c32a86e489eb038414a8b25092a41541f644b999c6186c243cdab278a468c6f041f1895a1c9a041c11902050196833845f1d960194041847b047a374c337821719b6079c22f802711fa240c7c389470d921b1c3f486052842370c100917d0d3617243d187b3034606849cd8dcb052a0a7c0f881ef20823b743d080852775020e0328cdb19ba336476581e720ce117c01383db0106374c337896f11fa240c47d8f87128e23a4a108dc3040245f434d85c90baa17343d487b30f5a068c6e58295097218140de91d7090e36a4800805d278e11cc6e644b9880e1b1c36284b5096e086486d448799b6475c6d4805d278e3734239923a8107079c22f802708ea3bd4037847b11fa23247fb86871fce31dca1081ff05e2434c77b8d031b8646044b381a31baa0a2c1cd87ad0665019676581e720ce117c013803908f623f448188fb11fe3e1c46f8fa7128e23a40328217047a24bca108ce91bf233ac6768235047219bc36486c701a6020c1cac1ff034224dc2e4904107e2036404280011f660322041c60f0c1a19bc1269305049e45f434d9267072a0e8c2ea877f111a3dfc45a88630fee12e424c808309ea121a069c063129e21d48ad4065a0ce117c23d88fb120e23f47c38ecb03ce009c88180652002111c225847327ba07dc0fe801703fe021c04480850b4a034c8be85c903460a5414f809100b6509c0de939b060f0b14183872681a738d46de80cd896e4fca032d10320ce117c23d8905111623ec47488fd11be3e1c76581e7004e04a48f485a500ca17241f883ed0002126c2048ee909a605941cc83a31bf237c46f98dfb22fa16ac1258247181d01962d2812908be11ec482888b11fa3e1c0f38027034606841428295053e07fc9de866f0d361e8c03280cb0122027c04d81652536005c1cc8447088201bc2a3804f1be2126c53d40658b4a04a422f847b120a222c4818fa711f6079c317802700720f6c878805b00ca509c0de93fd284a0e6495d940f049e05940d58cd519a2086406980cd116a22340e9542791f623a447e88df0c0a193c325840b080e00041f784d309a22e82a12d0731b5a01749e3923b1be54ef66fc940f111236f40838087277948ee0a593eea3d3117c23d90b791f623a447e88df04124bdc0fb81f50342113c14383870b92005c1f880bf00020b1485b840aa2073b2c0f3802708ea3bd40378ef9252a1a1c7f38c77050e434c77b894523021bac0d1864b052a016c05c82c4a1a70a1c0f380270c36038430d80f701ea42a2833c4fb1b8e3b2c0f39067042e08f470b923112063e9ca108ded125f080449750679d96079c27d8dc7004e0f6c8338e1708c619bc91888fd11f624147c3888b0b4a50846f682010d36434c3d990011c1e11cc7f78e11278a36c2869c39919f604a4a0792dd111205946d88e0f020e032c8ce80f7061245bc9dd50679d96079c27d8dc7004e11d477a806f02524024482888b1fee3f9c1048ded0b4a434ca078889009e36c4083906701ee028a833c12919f60a6414a8ded0c36503c6d84ecb9d96378c27d8ddb08be419c10b823d23d2379a833cde30ba2009c8338de708ea3bd47fb868712de40a47f381ff041223f43028dd71f0e237c37286eb0d3a0fb4384882b0ff21ecc24a88372476150c6ef50678c1240a622f896f250a23ec00091029d9713ec1f584271d9640a48338dc7047a08d43818dd30c56182464550679d9640a42e884fb07d6109c013906708be25bc94288fb000223a485d823d0e06349c5468ecf27c7005c0429040a7bf036404280c8a0cf0fac213802719f6402411e823511fa1c0c70b8f87151a45f400b81ff0402021449b92ff1bd940a676584fb07d6)) (q (ReplayFast.packedGroup 6 0x26de05f80231b0a19bc03e83db179626dc622d2f71b011e0e225847324ea1e0a5e5ccc7058a41cc8e88d6f1afe2f1e02e93c6936f008c03e83eb0c5e1c0c2acc431165505166c2923111f623a44818fa711fa19bc231807d07b649346bc9423003642ec204840b1b020514800844b08e607dc0fe8d7f0412445c6ba85590d8224ba2acc9b71602156447a4145806200bc91888fd1f0e23ec3378463198e0f6c0a282c520f2508414a8d75034608049b14145829a05143c1cd7f278a35ba07ac447089611cc0fe93e1002d03be05f802300fa03bc6b8823d01e913ee438892912bd03d600c8cdd19b211d435e83db249a01bc6e3801b12de117c87b91e311fa23ec0df81c11b9e3e1c46f88e925660fc495892730e7217242e6895f0906068449490d903fe21c434d87830f4a23d46ea86f3135903be11e802300fa41dc23a924d00de4004008801b005e3fdc63b8fe703fe08241438081058a11ec47e88ff11be3e2407792b32556125481040ef92063e9c47e88df025235d495d80ef037e0a546b781a301ea1724a0b80aa817f008c6c180191bca374403e8bc71c7e48c447e890311be3e9c1f885c909f638541f28033249a3b2410b8239046a347c00b80bf058a0a446fb8399049e44dc128429184120a440d244fb803213ec9184bc78046360c6e8807d047a493470a84fd803225bc27dd20f11fd0bae14c83ef07e212542e4941105d6068a011c0231a0a008c9ea802707b6348c67f845f08f623ec482888b011e34ac33784fb1a264f1466b84fd164b4c5493a44fd87b6117c6738cdf08f623ec9e28cd7057a0ac43b18cef079a0e640438017096e29a227dcd231a5619bc9ea8cff08be11cc27d8fd509d6142c45d805d19ad13ee2398d2b27aa33fc22f8ce71a46337c3af875d057a0ac43b18129028e335c02e93fb24fe343427585750b561c141ea8d2f074613ec63684d918e1023e23a875f0ec208f497640238046023c6ee43098fd21baa04ac07f1fd1023e0118d01164a009c1f583db011e388c337809508de393c1848f6d1c3a107420b84690846387c2e88085010e31146d981ff278a24d478e43099c9e11bc6808dc9004e021404384fd1b6637bc18491b71c3d0c2610085d11e3a24e449d893f1e62221c45383ed06123e6c10b892e861304a40afc3990212503c26e815e812b2c94011808f1c4619bc6808dc9004e0f6c706846718d6079c04a8e1d0b1e12dca108def04023f0c70d889d1b66021c8ce811b002e0c24817829f22de12b498e8aa914fa2a9432a87050cbe210c3a9489d80ba3352444d1d70236034e07090a8812b008c592808f1c4631ac0f38e0d08ce19bc6808dc908e650846f782010732025410b82350472034c127889f113a3e1c48a869b0d921ecc3d687e91c363fec712409583ce50846f7839908e6009c8008129029a051c21c88890b92068c14a8095079a016c04d8bc691130804233866f21e645f40008935127224ec4748f31110e10241f684cf111102562399001029a052ca10829527de0f340de864b14e62f2c04a801698d7383471183eb1c3e109c38185d125dd023e011808f27ca009c768823d1dea11d41f28d0107d650340a581470c364bd43438fe7284203e477b9005128a504c375408f804638340478cd11c3a12dc11e8dc91c3a163c0f38475004e3bd40378fe7284231dc8698d031bde053c4b38399018a16e41e98c6a99ab13e48a693f299a3008c04781e708ea3404013823d1fee1a1c7f38ef51df208240a5814727de3bdc4a286eb0c963b3a047ce0d08ea009c1f58427047a3bd40478e1d096e3fdc7f3820927c2334400b8143099629f2047c027047a3bd46808dc9029605340a3861b00b60384a108def079a0e6421c8bc714ca023a668cfe718ee340c77b814f057e25da607c35503452c960118e20929f13cc93f48b7896e2aa243ac4d91551015e02b90f1084d1e261c0834f079919e61918f5e8ba7022c00b45cb9ec2074a27dc3a30b52059227ac289050a02a21d0c47b072b3f5c126433790e64ae206cc0d9010a0292076c0271fd5019625b8406804b03841498b24804701946f28dd109f638541d08e3f004603b4012821703ce379471f923111f623a44818fa711fa237c22f8d1f004e50846fb8399072a093a012cdd1246223ec48388e911fa237c11a802481db008c0328de51ba20e8471f923109f63854076900108e638cc2c988fb120e23a422f84b70f123ba2076c1e7246223ec48388e911fa237c22f8027025200940de8605080e42dc6fb80ef1b76051c19b402588be0094719859308be347c25b8ee927e600046dd83ef20e6021c24a829501c202a2012c4f5087619e2011c065074238fc91888fb11d2240c7d388fd11be232443984fb1c2a0fac71c87030c1242ec8ae80010016008c01283f107de172c2e9848301da08d43158427191503b670a8de501da4004239833681db172470a8e3f1c7237440768337896e38ca076c1291a3a348468f814b029a051c30d8dbb0342068c0ff8209051637dc1cc92bb0212093c19b81c901da08643c18f08874308f41d04789a7e600046dd92711fde38aa2a4c8db1c8113d60f381291a3e052c0a68147058a36ec2d2847911fa241480888df1116503c6fb84f50a9238aa33cc1e70252347c1ed814b029a051c1628dbb00ba169423c88fd120a) (q (ReplayFast.packedGroup 6 0x24bc0af888711453ea686c941090d70e0c40642eb803a008c6bd8dc9003201f47d49001004601f483b8475003a37746bd8dc90032341468083ef092a432c8e8902110d6221c06890d11c36436ca068ec91fb60b140948db305d6057c6f750db87d610a40408adf21b30bac07250cb9c3a119486c5021803a008c6bd807d1b9203448105001803a008c6bd8dc9003201f47d49000a0cf50846f75001803a419c0118d7b1c4201f478f900110ca23a486590d99ff23832865d0cb2561434e10492b6a197387c23a8605216f1a1c11e90a9a1c6405a800c01d004635ec80090d11c35400600e80231af600641f7849507e2172483384751a0a340403e83eb2002006c010806f00da38341208fad018a3f6c0a75001a0ee11d46828d01007a06fc0d1829523ae08f47f3900100de0e1c017814ea0cf008c03e801d1af6372400c90671f53239c43688e108ea3ea2833c475004601f48e8801d1af6372400c83eb07de0344810886511d23fe482acd7b1b920344706842924e62b7c2688b2d81ca0bbc5965021803211d401d8fa980363ea27f4c4b324e53d1e00c9284819f257c0d680cf1e8d3f5e79893589f674e6c3934fad882e107430c84309ec3188c20e4f098936165c7c84ecb92de051622f88fd11f623fc46f88e91f1205149594ced88621062672c087029d337666e8ce18b2e120266ec8fd11be434266ac08525fd158e23a823d128a158c0394cd1a08207da610cf6d015602941708c2098d707fc7d64c45801246b25e5c20125752f1e2e490f29643008459049b782524b7200fc1c1003d253e08481668fdf23fc91844f789ee15ea3d4c05d129d1e361d187eb104d175610087b30b9b19bc34d44f78fd2085c36444878b5614fa05fc2010f66043c86540698876237c80883ed0d1e147a00fc5bd2252184200ec023003a4f546658cdf09fa33fa00ec02300d235cc00c8dc119ca338405f83db003a1174237847308ea4a146ed8de11bce164c9aa93930cde3e4448188fb11fe24042ea85cd21ee4f1424a894711d23e246d592b124e64dfc0d687ef090602cc06786c903a24edc4468dd7116a218c1b887a909ee1e3200ec02300d235cc00c8dc119ca338405f807d07b626dc6f384630cde11ec94288fd120623ec47f88df128e23a47c483f10b92173400e801b006200cc01e8ddb037e4ac43f781a30d920a5410b84872001007600c846308f623f446f83f1120a222c47f890b1f12240c4a38ce519c201bc036821702521b1c36486050fde376c20e84b301a2169447084e7007e059400e801f05b2184c1b791108fdf0064231847b11fa237c1f892b30e7223fc7c488fb11d243dc939937f0c1e120c05980cf03a2223445a87ef10c526de03480231ae6339467080bf00fa1af483b823d249a01bc8008ddb0036117c4db847b1643117c00c88fd11f623fc46f88e91f124acc1f892b124e600f439c81ad090643624dbc6bd0032117c942845f00320f6c87b896f11fa23ec46f88e9090e0fc495882c723091fc69a1833192562582183c01920f503be2b585b880d302fc011807d01de01a466c8d7119ba374c00c84630cde48c447e890311f6237c4a388e925660fc439c85cd060e085c36386c9136e0cc423784731b8e1fc46e649b781de01a40118d71006626dc6e3433181de01a46e980231ae248c405f84630cde01f418383db11f623f446f801907e208d411c85c9250a373c036833103ca1e224dbcdd30f0748c447e88df256623fc7c488fb11d2118c0a2433199b60b1483991d11b522f1c6e6430788c648c447d88fd11be4acc47f8f8911d249346e38145a4e6134c9bf406981de02fc0a2801900d2085c18384630cde48c447e890311be3e9c4a383f1125e1b1c36485cd066211bc4db4331828a01a4011807d017e03bc10b8239046a0c1c91888ff1f12240c7d3892f11fa237c00c83f10b922c84231866f128e1b1c30288fb250a0f6c3c1806d083a03141988df519d641e43c49424866300641984b218032006c0179135007a08240df8ceb2766068a4dbc759003248c447e88df07e21724959873911f623a42318473283a37b46748df30fe343dc939860f0fda1fc425e81c709063c223c1c1450032008c03e80bf01de01a410b8235060e48c447e88df07e217244818fa7125e23ec33783db00da1e0c6f68ceb21ee50940df8789852a068a3c1c0bf01de05140348217060e48c400c88fd11be0cc61f885c928390c1e9f5801911fa240c46f8fa707e224bc2e480f5a83a37e2034c145003203bc05f802300fa49343c188fd120623ec47f89051192237c7d388e91f12222c95983f10b9226dc034900100d611242258011003600bc018913503fa00f40ff820905e206fc0d1828b01ea37b47ee8399020e0cc207ac28708c6125495892730c0a12cc14a829f2736124c183406980320fc42e4924d025203d4008801b005e00c40349135007a08240df81a3050a1e246f68fdd052a0e6408393ef02c6164c708478980320fc42e4803d037e068c14282090cde118c47483db25623f7414a82c50f1250941c78399125e1b0459040f581ea01ba4dbc0190f0623fc7c4907b1c2d1e0e4b792311c2d051607780bf004601f41ed8cc71b0a118c3379231120623ec7d38947028a085c49786c71aea08e411a82090f0626dc764806d1af200bc3048c452081) (ReplayFast.packedGroup 6 0x103c23f8f090edd11fe7848e0e881f01a400e811708ba118c22f846108fe10dc24c83e500664f5427b8e35027e3e942d684ff09863e6c2bd82171f9e16fc44f88fd1fca390c3fd840f11ca24f409085490126063c1c883c3049e08046fc4549a54615242a1440f9f36349c9ea801925663c7c1f884951c7617244a58121254641e46de85431a0620a4924840f17a916fe69380191f0e237c9598f1f07e2125471d85c9024241e42a18fb70a931e8c7ef8df889ef0074034811708c6117c230845d08fe1264019843700720fac7d684f711ca3cc449e88ff0902160425c823d1dea446409d84c70912150c3d18fba89ef00740348039022e1174230846308be12641f580331f5a4f5495984950b7d126601c83eb1c22385c09f849911b634447f28e1888ff006471f8e151c6604fca068f9b08fe3c24715447f827e00642d688db1c82168c7f28f911206125448d81211f52152208bc069003200741ed847f08f623ec08b8b2124e238b433784f7028a383c9e283e500663e546da44f780324a147148d0908f623f446f83f10b9213dc1f2803327aa389c09f8f9b047208d400b8085058a41e43c44b21822e01a401c83eb08ea2c842a58c8707ca00cca028fac990f13dc23d4b21822e01a400c847b003a13dc938876f8972389a27bc01924e20514707411788fe01a400e84f7190e1dbc019847b11fa237c00c8903128e4acc1f8854b27aa11bc1f28495022e085c590866f0d8e1814a02841c9643085c2e4847b12063e9c47d83db1a4e252c0908dbd278a1a441268239046a06fc858878923b1045e237847b11fa237c95984951f0e23ec1ed92c700e644649268543022e05bc3d18b210cde4f1434d9411040236b23b7c01d00d211fc27b8c8708f623ec1ed876f1c2e19bc9e2894b1b611dbe3b78068990f11ec688847508f623f446f92b3092a3e1c47d803907d61dbc6438fad0b1608f42598475120e3bd496391190252150c2b087a308763eee110869a9f6708f48698ff6990f11d400c88df07e200e41f583db0852162c4a58db1278a08f47fb82090d1e3bd49638fe722da321a3b7c14508f513de23f8069003211ec47e88df07e2172495984951206251c7c39285003a0514688876f09ee3ecc71a866f024250746f982010d361e8c3d685430b6238da7d9d3d508de04fc7d285ad09fe130c7cd857b042e0e343f490891a4e38ec4a5812120f236f47db85431dee49247a28bd51052103e207866689ef384470b8473027e16b427f866f09ee01ca688c8fd11be4acc24a88ff1f12004400d92ab01960484052476f88ea0074034847b028a23f446f92b3092a00e41f5849927aa3eb42dfc5bf1a223db409080a52692037c85882411f7516fe00e84b9827e08f47cd449fa06a3efc16290790ede199a24cc4750852384409f85ad09fe3bd446d857b1c321b642d18c8288ff01a400c801d07d60f6c6908d1d24e238ac23f8e330b1611e447e88fb11fe051446f89071f12385495983f1006611bc24a849f0932252c0908dbb278a16fc25c8e3f222600e41f5862f039610c401f841701963db405244b989f211bc019858b1a3a348401c86bd1f5a12cc25c855e88ff00649388e2b1a3e348c239813f1f4a16b427f857b0fd211fc47e8903028a237c4a3891b1c2a4acc1f880331f3612fc24a85c91f9e085c09085430f461e3c2a48e3f1e8a1b2c3e586051f651526090813f08e616b427f857b0fd2347c69188db047e390485885a321ca209a23fd23108fe1522871c7b31a5304342914b2191fa237c9598495022e23ec1ed8dbd1a5234949e2866d164207dc70b820908de3e6c0fe911906161e542a14117826e045c84e80728a93152471f4069803a438c6c18069230e35f2034c3db0b2e126c8d88d7f226e00cc6bc845f08ee23f447d88df00d20fbc0018f3b117613cc6b751b18936165c1ed928911fa237c03483ef0006413a89bc59707b611cc09f8073090223ec79d91371add461e6638ccb230e004400d802f006200cc6bc845f236223b447f928908ee35fc2d1812108e613fc6c38141215546c677484091afe12cc7d2518799960f6c4a581211ade01748d88d7f251213e447e88fb10e649fc6c28475047a3fdc7f38ef5258e082409480f9012a461c5cd51b188e604fc2d684ff00e615ec10b87e91f96361423191958cde4616918915ba7461b227e5c4731f95453608a92faa26f1ea411e8d84a25304dc3f3510391fe4a22871c01d07d6015e06e8056a1b7162c5a141d787ca11bc9268ec91f3a005c0dc8f6d0839015e013807501c6015c02a83e508de4f5476481d727ba04f488740e381c6475286cc37f079d432e9448e32a0cf0fac82ac075004e40b406e81d703c6015c7ce8ec8a0431ecc34e5001873639d27d4c7a30a85228e4399192910f19bc23388ba90cb19bc23388f485d7213c1e9415f896e29f2011c4c514f9007600e802300fa35ec6e48e211bba0bac711886508ce3834926821702be034447288e71f4e21b4497803f1bde06fca104865803a38846ee80231af6372400c807d01a2219447288e71f4e21b483d803f1c1a06fc9268217125e419a432cd7b1b9200641f583ef02be383486e907b1c3a219423991d111d241520afcd7b21a2386c00c83ef092a37246828d01249a3b247ed8217025236cc0af8def053204949df8fa882bf))))) (q (q (q (ReplayFast.packedGroup 6 0x4fae10281f68e431c6c39053e783ba075416253cd8f9e16c49e653e5a11a43fa9dfc73f0fc14ef610386b6a70f13fc0909386a77711442a3508f81ba423a9d9c1f50d1649429d1c5c9228949b62f98fe4a28f49b40439147243214347b753a188b245129c8c7db08b21ae2923c681015a491c0fd469f8fb61a7a13fd2ab20864f4a116c2c5045a09fc872c3830dcd08c646f90e4845b08b41185363850a067a9acc473028e01b2790c6871e4108c611882c49fbf0fc42e48fdea4d7047493553159e1e1ddc3a18546a0774a94017903aa60b06fc853440b850a102a980c33d01454b4e37f92d2a57f49b422892bea5f74b6c6f752f7844e3e6a97ac0311df14bbe2e481e1214d4b7641f9140a5a70f0413d4fc580f2089c0f08fc4a5730fbc47d52b7850e07f28c3c113230d4aae3d685cca543193494fc9472537240c91852758cda089c8564fc5a12a0efc7e2526f80f2089c9d4427980f242541df822704f148ee4a681a28a4b3c6c292521f805a106a907c5e70c2d427e1a181fa8c2f185c9cd422383aa088c13c508fa11e427a8fcc66f0d2d47a6276851ea3af4fe491851d5a53e0fc28dbc1e12841469e21d851ea32b1eb45a95187810e42aa89bc20303f5444e22f8476a1cb3ea41f850d38cd6419e8a081a2a0ab23f47c385cca01b1874333500b8eba1d7c42c4fed9bde3f9610793009fbf0a6410781a49fbb4d241624fbf827245327ddc4951f5b49bc23d4fa98b92429a7c8c1b7002d33361f28ccd0dce48d4281900c9e2300cc20b4d6b8f5635aa784c7570eb21b12688c505023a1512672c29927e1321e08d93f68a6f07f4838853698d73bdc80b41d780ea009c071916907ca4f549ee81d69827163c0664bd5a082508a5e3c4dd007d2dfe01380751e0525de01983e500ea038c9ee916692cf049495048f39f36469c0fa48e580fa3fe246dc08519c922ee0e58f10913f41cc7cd48678746059a3c4c3e9002d19d60dc862a8c9b118c3c4445d8cea444a21ec68b03ed102e16e82c480d31934381405f852602b200ec40b00be01a400e83eb1c4237746808d051b66388c09b866f229a37bc4a58e1b20ae24e482a8f3121a235ea205c47500be01a400e83eb1b6604dc7f68d7b0816116c70d90d111ba23a411e8f9b1dea3834009801b1dd245d470e440b826e402c89443ef88d24f1202fc0691c42017400e83db00be388c1f7840b1d92383422e8e1d22d210f46bd8e1b21a213cc5ea445d9a0a340402e83eb07b613e425b886511d64f2c82a8d7a887b3b24706847322d216b49d48d7b042e236a205c3ef00d2388402f8e230cde3414680805d003a0fac1ed813d027e04ec70e84f908d24f1421e88dd11da41546bd80191e3e0fc470f85c920f24d5c706803303460a540eb43ef80d238846ee805f1c4619bc6828d0100ba00741f583db00ea35ec20583ef1c3613cc86888e511ba24f444388bb20ae383422e8def07ca00cc7cd801704725074a1080850c8e41e467643ef8cde102c03a8d7b003201741ed88671c3a13e423493c511ba0fc41f785c9092a0484a0e8def0402487c3d187ad0a8616c471248678cde01d46bd80191a0a340423985ad1f4a13fc2bd88671c1a00cc7cd84c31f9e08d482090b1052a04840c783c90776408c6f781a304022f1a433cfa5096616b4239802111b64f2c10b88eb11e601cc46f886d024200447ee440b80ea35ec00c866f1a0a340402e83db027a04fc09d817702d6387427c8469117624d446e90d107e20fbc78f8e1b0b92125470f854320f231ac0d0405f80d2007423a805f1fda35ec6ee8e2101ce405c7fb823d0d0e07fc1048f9b1dea37bc77b8e0d0102006c4a286eb10ce181470f840b113e1bcc4758e251f0e501a02fc06901ce007409f8e1d09f2017c83b812908ea458c7fb823d004e00cc1048fe71af6383477b830b21fa25dc4b3858d1c49017e00e813b027e11d40348ddd1c42039c1f5807502ee05bc031805f1af63fdc7f3868704123bdc18589450dd61c7c2638fad1c1a10a44338b7f0c92387a5eac88711b92c86239813f00e525962d8870491b7119c7d284ff096615ec9e587e911e2251c844489f88ea19b480b8ff704120bc40ff8def1dee251437591810de6181432681a31c4a4ac4145839b0f5a23ac464833290cf006478f81cb10cd200e14b82c48f1319bc363476f88c649c22dfc295015915262cb87a909ef118c8fc44b9a51247c4774449f8ec61d7c2bc44998402408223fc609159501a600e806908fe118c22f84611bce376c25c8de088ff01a423f8d731bca007424f8de1093201a400e8de508fe35cc24f8de107b613dc6f3866f251223ec9e2894b1b5513de034801d1bca11fc6b9849f1bc2162c23c84751bca127c6f0801907b623f447d88df11d23c7c1f88de30b92252c6d593c50cda08f4a0e90171dee1bac302861926fa376a24fc019093e49c46ef449f827e11cc7d285ad09fe12cc2bd87e9093e379c60992731bb63e6c10b9194893f04fc23985ad09fe15ec7d284b30032339c2078965100637a42d1847711fa23ec46f88e925663c7c1f89273092a378c2e48ddb024200cc25f84c30c323e6c2a0823f0db2127a24cd1b11bbd11fe034801d19c6339c833440f827e236a08bc6090c7501a60348019022e118c207847f1e1238b223fc0690032045c22f801d08c2) (ReplayFast.packedGroup 6 0x3e6c094814d02c2076c44192d3202235ac71246c389e6042c2378f110cde243411382051f3604a42b58571217a30cc3618c42921b24d448686990a4224562e4849507fd0c0e2fb93d5113a34042f28e1b0606042c9458db2913b17dc680803327aa0f943378def113a386c2cd810f0f66245470e91ed1b6613cc2918913127a47e434d85c903fe089c0d093d91f3607548d14915821e19bc83f890d001e3e546d9489da0263404019846f27aa0f94407c4010bda3b7492c868b233e431a007c2a507de003c8c9433791163b62181c5f7083e233c70d803308de10643028f11096619bc35e8e1d0b6a11a448a83031c4a36cc37f880e86071624097889d27e6003c19b89168107021c18180828bef00cc237866f0d1a01dc6ff85f71c3e10c4799841903fe181449881bf033e068414f8f568bef37fc0688019006611bc2fb8e1b21a2166c24d88e312123c6c2598f11083a19143288fed25e3043ca1c45f79bfe0064a2591b7276200cc23781e10bee429c32a92f0a89737fc1ed803308de19bc70e84690b1e4da46d983ef113a237425983f11e2210742e48651214d4c168d1825aa0971724982904aa82f10749e5c20f05324b6c32381a4a76700cc1f29404a6d300cc5cf5029801a2382407c3e5006611bc20f84190c3a3c447de9029101d489627f85ab0a7e1f2ca2751ed828e4bda131c2631d91475688a8f25002e0ae446d8f9aa3a70034827517797062b7c5c0826384c63e6a5c0c46f17023c42879c6050c6a4da420e4b639d923e6c131825f16c605545be4d19a582240c482888b128e058468c864ca177167c2c98e268b8b17143135029818a4bda76cced902c13e7e3a78726922b13b4234866f0fd635ac362891512193b6609492f69d3f3b642c48ede91db17e474f480f806611bc9ea83b511da1dc44078859045e0e3c7cd45f7844e42b410193b304f50a5e14b85f7034d23b683982c5045e01ca3f7c077060e35c418387ef1b9e4b7c47688ff12de37227cbc0871fde046c8bb8f968fdf48cc18387ef1b9e37148828f9e8fdf1fbc1838f9fa21237423f7c3070fde46dc3378dc31b8a372c3d9801903c2429c2e491d48fdf46dc18384670fde089c0ff8cdb19be371400c81e1244a068425985c923a649ca3f7c66f060e371400c92ef21e50c1e3f7830723da48cc03b8d810c12517c6be859f258223f448188fb128e23a485d915d001212cc7cf846707ba19bc43287a90d8a413c275944a8fdf1fbc8144f9fa212360a3f7c7ef060e3e7c03b93cb1aed36568848d94a797119c1ee81e100ee35f42cf91091b0619bc23b88fd11f63e1c46f87a91ade4f2c6ba8fe5276e501e2e49416a7971ecc7d486968fdf1fbc814d1ed060e01dc6c08609221201dc6c08d772052360a3f7c3070fde47b2946c5ef25191fbe0f094210fdd3f5e6bb8fd707d91fbe10181e1044e42b4345844f26c6429c2fb85e708ce01dc66592250e4e12cc04480170036102447687eea3db0c1c7cfc0771af517d633791ec860f4f2c201807728ca0c1a278d0f51f3d0c1e9e585f5060e0f74a33945f246223f447d90111f0e23a49be92df0eb2183471c8d151c52501c3d48db909de4a2c6fa44ef8cde043c3d985230d2e149c27784f10e725152a33d2332795179611382050bc94f2e18385f522124f2c9168e04a797381c11391b7246223ec47493cb096623f47c3866f19e633dc6f5820303c248940d08e010b921ecc34b5225840607848569225033e1a2c344829f0e4e129489f546588ae43d42ff83fca7df4fbc478546388063e7aa2fc40300ee3e7a2fac30728be37fa2f2c125119e12ac80984550caa17942fa865d1dba09ec2a3834d0f8e518604480aaa8bf089c6808d05080601dc8569233088a1a2c1fe90c7094e5162a2ec45707c604943ed88cf0956404c89794458892151a936c45707f9460e0f085f91fc90c1e18384fd221237bc00c84671a0a3404710926d0cde4414113820303ea42b470d8e1f05e2113c3458689021e07840d0819f0b9217dc14a83f10e4e237404490bf002e36cc018802f230549b600c8d051a0238848828227040642b49128e1f0d161a240f081a10b9217dc1f8872711ba129404494449fbf0784936430780323f7c473886d060d4eb682793aca8b745f494dc93d253541562cf87b320aa11daa2cc42f07f5515e3d187e910a147be285814723dd240648091fca44311542008b930b9217b434b8edd24415156431891f0bb9514e217911ca8a31e8c2934d1188b23442a27c7910e4d440e8819356890f13fc243425b80e6096c036544d8d02452aa25cd7f0fd235bc23981470afd512623991aea88f119c25b93570fd623bc48c855ea88b124c47484b32795510e0a39352a8834d5c713543f89e6042c6b551fb88ce47eaa1ec3dd09da47368e69356a20b3c7c88292dea8770b640e854398f66149a03bc1df00ee09e61018278a86f45649c84077804e01dc1139422a86b2404944543387c63ef2a18c0011dd150be4809286a85b45c4881c8ed220550ae38f87dea85312dc6515427817a132aa12c5b9196d410e821917ca3a311cc8e84cd399ae334c16254139b8e167c70754079b9e167c71453fd8b3e16146e653f988c6118471a53f19bea04246e753ef928e1b12688c7db1a211f662b584c68f8f1f1c3ec4ee58b3e3b9276bc5a11dad)) (q (ReplayFast.packedGroup 6 0x42fc00383e1001a0f7c290852302561e1401e8735039a0714962423180ee118c8fe88fd1f0e19bc82a87b303fe1a5c2e4822703ee11141fe416788c619bc255901308aa4ec427f85c91b6211ec47e89051f0e222c34b917d0f4614fc2a38581024a03444988dec82c335e42318dfd003211ec94288fd1c26078411840ef80ee476a007c00503b619bc3f786bd00ee35e4708859326aa23f447d88ff20223e24485800f1bfa03bc707907f1bda1b0c6d891831c264edc9e58ce5092a032c21785b5007e13a431a8c8081df4d5447f8f8911f623f47c384630cde12ac80984550b921a5c3d18c8702ce36c2007c0771af24d5447e88df00323c7c1f892ef1c2500160ed84630cde01dc9ea846f000a003c2a580ef198a33240b085a5258223f448188fb20223e1c4a3825b1afa47b46b787a909e6042c1f083df0a4235ac29190bf217a12743d3812911f23e6c4bd821726461b2212dccc707ca12ac809845509fe17948cd85c924b235d434b85c30f5a48946c3416180ee36046bb85d1006611bc1f284630cde10c47eb84190b4a181496088fd12063e1c4a3885d1e3a193431d863903fe085c0df84df033e005c7cd8091170103be007800500660f940ed825b07d63ef407791ed04c617dc2d292c111fe242c7c4803308de058418180d116c50c0e231866f2582240c4a38f0911fa3e1c8088e291a2a37d427783e127f505862d281611be203447f18d1884c700cc8f685a5258223fc4858f8907ca3ef42378db901a200fc8798d190bee3f8c6d640ef87ca00cc0ed8005001e096c7de846f27aa118c337868d0d7a12ac809845509fe17948cd85c924b211ec2e188fd244a3e1c380869722fa1e8c0ff853f04c6107407792f684c73c94323911504f60ab415c83d084b700cc237807704c647b42d284312582106430288fd11be096c0b08e011e3e38a2131c03308de0f94231868d0d7a01dc9d884311e221064302847b11fa240c46f89470c9a085c7cd856b04b622742d280d11a32320c8bb81090e02024c4b38dea84b736bc78f8db882c3167c273400f800a076c231866f00ee05842d2825b08ee35fc47d800f1afa4da43618d6e801f35fc35e84ab06063e5c6ba8d6f0212003a12dc00503b6058440785b526d2203c35e812d006611bc1318495094e0fdc47993cb1fca107494e825a91e7169496088ff1f1223f480888fb11e6389c9788df291e723cc6da907f1b5904b6019846f07ca04b2131d36900ee203c35e85a5258223fc4858f891206251c019846f14fe0a649e5841d1eda098c0548e271c6236dc06584e716c743cc01f4263a6d2169496088ff12163e2447d8907006611bc23184b31eda098c9f980a91b72032c01f90f31a3129fe019846f07ca1af40938c21083a18143268017042e02147cd814f27c20ae4838862691e7118c337816789f2059c9e2480fa0260f940198fbd08de4f5440746c38216003a131c10700ee30842538f41098e03141318b6302a6302a0b0c077006611bc1f28431025b50147884005806611bc0ed8077000a107c46784190c0a04b48f685a502c235f46b784e78216118c337851527f6346409481571d923e6c131825f14e1058601985a508de10643028f110966118c33792c1120623fc48289471216222c32686c5042e3e6c094856b02c2145406884e702ca320c40d86ff1c5d1456085930882c316949608905111623fc48588fb1b6a03440b08a8109ca29fc28a927e825b076c002841f119e42ec019846f083e10643028f11119e4b0448189470c9a085c7cd80c50b6a131c25383ff0c82320a002c1db08c61fbc03b86c3025a35dc1ed85a508ee23ec0028d7d23da1ea46b7400580ee118c2d2847711fa237c0f088731f0e4ec48db8d6f1aea04247d483f122fa00140ff822711e504b6231812d0b4a4b0447d88ff1f1247b444e8e011b5e13cc9fd8167921a001c470412d88c64ec444e8cf519e236bc2d280d108f223f448188ff120a3e1c4a38f891216222c01f81bf173e04b408491b71bd504b60b081671a3204b409582d10c2606b48884b9f806616949d88daf08de118c337917d0d2e07fc4988deb044e3e6c96981291c160594410881709ce457c362493182120c9c0b3489d88c6006423d88fd11fe237c7c4904b07e11b0e0ed86c300ee35fc6bb83db00660f94231866f17fe23ec1f78f951add1b0e0ed923111f623fc7c4889d0d86380c70084ed121a2384001800724fd2436004800d24fd227691888ff1f1223ec33786c31c0622746d7805d278e001c814489da46203442d28905111623f47c38fef025205840b2889d251637aa44ec32506521732361c8fd11be006497783f083b71fbc706807703b635ea2fbc20f1219076e33786bd1a0217dc44e81db0d8607fc486d2db03ab00cc23793d503aa077498246c381a24b646d993d508de34042f28e1b09e6042c0198299282e083c0d284bf0966166c68093d50b92431c34c89391276242c78d84e70a4635ac3b287a31c4a0f043fd885510a615ac13145e58956404c22a812509fe466c92c85470b861f1a0edc5f703b6227406880330cde1af403b8e1d0b1e0c0c70d8b9f1b66042c097800f11020582181c03308de0f942559013024a30848ea841c83b722742fb80d11a0211bc9ea841f0bca3c4470d859b06064b642618db3021613cc36181ff044e) (q (ReplayFast.packedGroup 6 0x147428d8b2e95471d743b18aea83e70df40f982e1079a1c8603b80e4887b337c686810f19dd07ce0c48171012207cc1be849f17ba4d2420541f3813e06240b893c3053e03740bd818505c20df45d481f3087a102c39092511e72110c6868d131d92160c665876119fe458425b84651a56329c6508aa30d7e50f221ec17102f60614170828505822ebc9288bdf208210f25efc1ef26452ebe160829f050a3ce4226879f0a1a2ebc9b58727033a06ec9cd4bdd9e762f7486a925097bb3cec97e4baf889a11449b581b703ed07ce1be82850ebe3d4477b879b10723fd4205902f03de07cc9a9936a975305ec0b8837d0ec64c142054ba7974e2ea45ee855d17c92ea62aa855317bd2e9e5d48ba70aa22eba115c031045601aa9e1cfef04764f063ca9250a74f024404f936b2636268498e9365899e268a9b0caf5166614645a35353802206ec07f84490a161b9488b5323806201aa77cc1bd1df2188c9e74b3196622cec2688b50a613381c1008deaa60b02449a484cd0e3e123479c92509feb0b74142875f222e46ac7fa48c185c20a1416281b326d5225e4608896a5f3463c89252f58f9e16e28bcc8db22f14bc6340820b257a1ad435b85fd0bd64f943ca902f0e4e143422952138ee63c8c39f86b0a38306ec00b51b38f2e201a34fc1250d3d1a268568203087a111434490c7231a1c9c3a881a49e2f11d478b50ff8b621f3c2a1503d888a484a65cc2e92629245e39891c92382256a451c79f21fd03362c784f9025e1194066903d122e002c4514c2f87ca0f8c21647238ad646ca288c7230e3a1442292c52512752e8e232943c97331c8c38a84b0971f2e8c5c784d1173130b605c856d029d104e2098c2d0c6230ba209c6370c6a32e2063cf6d002e104c06384caa3130f8c8e79188a433473c90c52ef8cf611c48a552db892a5142619c68718654b4e2309364a37f46fc8324ed5805a3b5227bd27f09ed4b2e2dd8b26a087410c9604c4d80423132962c68121fd4a661208ef492d725ac7c0505f8c6e19e2661c1ab048a07421d7c28505be0b121d5c64522290a861d782a1075532fe82f8cbf198631d2942c2ad057e039293bc4950a3d49a6019924d164201f28e1c421005a016a82fc7e920bd40a622c902899b70b4c66d41d983b24bd2111c203044539ee2cf8e7a9a330ba468c4cc5810e470a14bc73d198907960f28296a337141c8cd498182c22602917c02927bd40b603a902ca44f11cc9eb51a184224a62886c0c52219030606091a0a44b1a346494b9b824a4be2298d139173514a62988528a25f0f8c897521d88d24b2a8e3c451238d48363cb8452a3f3129c84c51f5826e01e476451eda45e404a8f1c1f726c207d28c0cef723013b562118ed4a3c3154c6f951d5888615da8ddd07724b6443a8dbc02d23c1221e1ee8886829305241829352a33f23f46705183847a3c0e0a38d1e83c73d0c01383e3270a078c9f145e3805a3c0a006c5e3001945fe04490c6a2c311d48b051778396318a626c45f189945ae1d18dfaa2c3458c343823d0026114c03880f91fcd457e00c913d88be49c2886c56b221944468a080a2a1f7182433784670d8d43ce1a790bf867a07ea607cc0f034142f636c838d101142ee1658cc8a0e3330c65f505f997e417c661c81b1985417e4098c7299872084661505584b20b9486c504b8a0a046c2a046db8db606e42e240838a1e020a81ecee921f64dda814c7cf22c13ff62c284ed24d13fb678d942e91c3169490688e09fcb11c437586e50ffa1c227ebc0790fdd3e5e2398147023a07bc03847e782721f9a799c3e507c6109c4cf4f1da07a30ca788c59f23fa23f48088f87017d2c6e2dd83d316353c26231927a9db3163ca0f4d6b88b247d268fc027274d346642586530ee933d6174874119e321343bb4ceb831231f41e9837f18ce013c13e4679904219e266dc15724793326146921d03a53316166828e9903194c79144fb8eb216f427d47258e4a1c642584c438042117c8f1847a98670f8c22a9234984301bc1c5806c90cf16844334bff8e861dda5cfd22726f92d8e1be87a094ff0a1c498c20303e923e6019846f0831069e10881e10be6069a31cc6391a3d23ce33d84592469227603b801c8beb115c2f8917e838b071431c8243003a33cc68f92a702c201f447985f5042e336c104889d19d6240c7d3892e91e723cc121828516121c0c2fc81a491e7090c15a82a9050a07fc0d2819f0bf207b22fac1c5048618e400e8cf302c20a1c8b592a71a4e118c31c8d1f038a090c00e8cf319b60ad415982a9056e0a14144807d249a33ec1ee85f50b92404c68480e527f641540518cd3023233aa44ec1c5048618e400e8cf307c60a2400b896f006633ea407c4751dea3ff403846c388ae17c43584639850e4af22fbd30f08f513be0ff84ee8a2b0834277c28724ed139e524830f14b511de1cc8a1e860f090c00e4303839643da0edc12503b5098e14291ba838b071466d425ba3e24d5a118c6b30f46148a0edc7db2785073622c913c838b338c0e2816719f5071618382871a4e08cc7f3416780660f947de411d8a16417a007c11d001d05860139432801f14149e0400d8bde4542002c7ef00ee19bc0ed8463000a003c6bc8cfd19f205840b38e0f282647f447e88fb11fe40447c492331c2608c46f692d91b621ea4279810b0a2a) (ReplayFast.packedGroup 6 0x21145f8429f85ee2ba2098c1f319160f2c205813101220edc04f82bd0fc200b414f43b78136027c209840b05c2039477983b715e50a7e14f809f057a0a143c981fd0a6e11442494793870231e4a13848d0f2615ea1b3c54b284e2e9a098cb350136104c20583810796322c11681f303120bac1e98811109a2efc04f8367033a2fcc59e8bc317562fac5ed8be9160204c40cb8bb2967b0d9c5f9873317e22f145d68bf50262065c5db41318f0a0a0c0984b35879607cc0fa4b018e5e1cd45fb4aff85b2330a579cae92282312217bc4db15e504c60d5875705b24d044ac88bf1efe22d417b813126512bbe5e98bd695cb2bbc579863715c92be67b8895085d706241754aeb99422f42209c40b070207cc083934b082525464a88c888827104c116818907a6211c1e581f3013e2baa57bc6830fc12bae083906d0cd607f221ec43f2889104e083840b07020f2c0f9809f08264d2c21e906c9183162c7dc47e1853e0244142936b0f121134227931d19751ba60838aeb26c1154e6eb810d1b55104e0f98c8b0796102c1c08185076e154c8a081072696027c2098579263a1c843f086e911822bdc7ac871f0f2211ac2644af796662a8e26d8b569183230418e8b1109b62c5a460c51b1bf6391c40f80e9162d1f868a08b13168a2d243c9857b0a123d645a3831d17dd1e4e22581fc8e4310fc221857a8827041c9a585e7082607a438b871f0fc21c845898b2f15f62d1c074851d063a391a390c6e90aaa2d6426d8b348dd32bdc334c4db15fd104e9a984131602154457c45e7a0ba37ca2a9c107013e10f681e81fc8827154c2aa8b3c88170f2c11681f3013e0b841e6840b031206140b8817b269607f4551903d18f90f2e11681f3013e0b841bf83cd031206140b8817b06fe102c9a5875d21b23fd495e8aa318fa150c81e93e5108a06740cb86670826404c00e8e04876b0e040a741b786fe06dc205427d806e11b47b0422d845a026c1e59141087a0ed413e443d8cd2329c04d822d013e2ba21dac22d01360ed433484db087a0ed4116809b1de62bb221ec04f15d90ed6170809f045a026c14f83b51f5219a21e5c2e1013e08b404d829f076a19a41e5909a876b276c98e89dd09a2133c4f28cf113bd09f6334827d030a2bca13ec2e101ca013c579422d845a041c0f982e1050a02449a5919d020605c4226843d20e600c400b422d8bce0ed4334822d260a0ecc0c2809101ba30bc3748d1b081623047c8827c8dd30ed40f987208bcf07cc2f38261076a07d22f3c1e1020e19a40f982e1201a1d3c32c85f30bce1c6c3af8bdd0f261f9442886e9269631f616082bd1a1a334c0868cee8f270b840f0900d0e9e179c5ee871b012217cc0838669013e150c3ef83cb18fa1e4c00b4c7d888211342a04bdd857a041c334809f05c206243418c7d26d6211c21e8441089a151a2f3c1e1201a1d3c2f383b5020e19a404f828517ba3b74928827d06fe102c0db936b088240bc2a085470f7e33aa5eec1e1201a17e45ee925183e60ed497e4bdd81220ed4083866903e60b84142827d06fe102c5ee925101ba10a2806c1a1076b041c334809f04ca09b41da8189076606749918543202630c406e9337241210a4806840aa64706740f9822d0cd209b41da83b302e20f2c991826501ba45049e1939b021a34349dd8e28a7370b846dc939b19a54f0e334822d19de37d49ddc40b2737199c0dd861d07c610a2991c10726950ed61da84410cd20b8484dd36b0f27012407243b584d6041c04f83b50f2641b42a3844d076a041c334809f05c2150c7d4c68326d51e4e083809f27ee041c0f982e1050a02447d4843d2136102a1dac10703e61d2c1088091076a4674081850f0fc90ed60839323042206743a5826d04ca08b404f8285260a41b49048541207a11343c98edd0fbe171c0dd83b4a64719a41708683108e4dac3748c7d088e113498e83832645362e3f78d8a97b31fbc6e3466983e619a4136872184c207d2335c445277510e621c8dee8cd30a7c0f992bd0e4206141e591410cd20ecc048822d0cd6095412c8bd91a36102a5ecc1b703421e245ec80168cd707cc498466983c219ac334819d1fea09f29a9cb49166e157457d53238afe16e2982d3f11b713ae63ae875f10a13a7675c8e9d1bed3ae63d787ad1d711c861708720a5fb097c0fa422d8c5e0b8c1165251a0da426e081844921352f661f1860297832f645e0831b177508b60f9822d04be09ac0fa4bed8c4619ec2368c8b0dcd2d2e5f88bed176d08b60f9822d169609b40fa4bd3976218d45e9468380921a0a80ac5470b7532ee24987a10e4d322e3af838308152d2e1168cbb04fa322c0ce8b4a8c5702443c4936b07ca18a2208c411202a18aa116c22d197609847fa8b070c6a2d327fac37f0ec206e4205422d845a09845a84fa987020ecc9a5906c9e7317040dd84110c5108b60f9822d03e91a9635283f508b51a0e0c480e4845b32ec645862f05c20a140ce826d158a4a04209876103764dac20886290c561a0c23a822c9977066c13882731696322e0f98fa904b209940fa495192a2322a653c04f1de52f7e5ef8ad299432ec431b8bd6986303742184bef902637ea5dccbef0c662ee25f2c44f03f92f7e31b8a128827104c6188cba97bb0b8414283e5006a4daa5d7c51d0a362a620ddc1bb26d52ea6018942295d7)))) (q (q (ReplayFast.packedGroup 6 0x4a725dbc1af0d82254a099c3731f0204cc43fc87f118d2ed60d5824903a12ece2c284ed23fd2ec6275851e975b08f49344baba7ca1ada4c0c07513012e9e41a880896b31e1417a4b57a18e4e5a5a5d421010a186a345c68b060250525a4c089024a0a6425280aa8fab11443ea91a8968f1a0422b92bd0bfe4ed259ecc21029d106661a8199183100de01b86230831010623a8040919713644654b3588be12dc2c5856096671be48ab452fa41624ea020c5350a5e14f40204529895214a2598c94721252cbe79888ff19c1150e22b935b2336150a58bc43119352c4e2ff941c96231e243934b01894e029257ed2ad1e3d2bee01f84d90c792bde174877495e70ba44268bfe8087010c03e48b1871643aa42fc73706460a32151c74326e1035616988b11156217c46982a301a92bbe8d98f690d6d2bae05280a90532049a21bc4b7087610dc2c594351232157c35f928915cb47c42034aa38b1a511a52ac5350961276629984b092d713bc67149518c0a1932277c22714fd07d60bc806c80d313bc0fa806903fe0a14795806903fe4d8a0fac1f500d207fc43cc2b5055207b49b144ef80d207fc9b181e710f213bc034487983ea4a9c38141f580d207fc14381f48fc300cc2378cec8f7311cc2d6813f20051ba623780331936192c20e4669a5361732034c0691a0107d69b1825d03e901a6334863900d21ba42e4945a8dd34a9413493da8cd34a9c693406980d23402131c6a9102629da034c263037e4a9c31c868d0e0601a432b866311f21ba434686688dd30a1c6719065088a07f410b824d1f4e240c4b78cfa8d4b24a449085dc8d070a141448f1484c74a9c31c868d0e0618e434682630cd30074679462b913a05846aa46278ae20e3c062880b0e3e13322e0c377016222d22a1c5fb2311124e3d0902e88271c1c2f98704881719ac98f43cb86fe097c1ea43c786fe09841ea43b786e20bca1b3c383106a0f52170c10b1b750a7e4278708845b227403e41f387020dfc03541bb803a3a22021c04300e504c66dc81311c5106ce13091328263042c6e740478532011a048c441089e1ae2024c03100d9011e11682e1008e0ae41e68189030a01240d993a680930b841168047013e0a14024874b01220ae41e680dd02e20f3c4228841105e06140c482c11362005c01a81310af21c8426493870e3e1f9488d8429165504c6a138b30809b136c4d9404980920b84116804705720f340bd8171030a06241e781f3013e150c026884b269604c43748b15063a391c0748afc82630b841168047057201341e7884b05c208b402382b9079a06145a9404d809a04c4170822d008e0ae41e6818503e62c5c170822d008e0ae41e68185031207cc26d8b1282630134170822d008e0ae41e6818900920f3c4088171030a06ec28e8735063a04c44b98879053d0bd61b982f4853f054408880e90cd22bea0ddc2e1045a011c15c83cd030a06245a3804d045a0b8402382b9079a0614551404d85c208b402382b9079a061404f8b3305c208b402382b9079a05ec0c4809f0a860614597804905c208b402382b9079a05ec0b881f3013e146c0268c0718be03a418e934b1c8d0136024851b05c208b402382b9079e20441e6817103e6027c395804d053e18d40dd831d1bae072c06e8d908377027c52a81bb18b90a7e0c2829e85ef15541bd9328853f204428d872b2682256c4998b1102630c743dc404d97f230441b980e9063a1e144b587b880930124116804705c20ae41e6818502f6062404f829f15d90126170822d008e0ae41e783cd02f606144258af0808f013431782e3009a026c0488413045a011c1b38441002e102c20980910136013411680470c5e0e041e58131076e0124575413185c2027c0f984130122026c0268131045a011c1b383cb0e9e06741e386830a861a9417b43c797622f045de8bbb048a375a023c62f078e011c029841193b2005a1b3c04d0136104c116836715d62b94206c04f0b81012602485c108210ede1db8bb917d10ede1db8bb30c622ed21dbc6350c6e2f9a1b3c131013e08b41b3804d0c5e02442058381057a0f2c64581f3076e124c31587e10092189c206842b22361c0a3f0c09f0fc118ae048840b07020f2c645822d0c56005c3c9c44725e518ae02484750c4f01c42e0c18500f9124e7a983e521850ede3a7819d045a0d9c1758131009a18bc04d8413013e0fec5778f57222a4a4c1e980dd076d0d9e026809b08260f2c04f83670e9e0bda1b3c04d2502027c8078131009a18bc20582bd191608b40f9809f05c22bdc4288c3107a504c604f83cb0826026c026874b045a04c417b83670c5e0f1c02380530c5625421b3c09f0796104c04d804d0e9604c417b9281194e2bc217bc62f1916066c5a58f530b82189c5f68f5707ca11b4373862b088a3ce41fd4131845a0134317809b082621141e981310d461c22098c09f0c5e0b8406e81ed15d610c49ad8708809b0b84098874b009a21043bb404d845a04c4249809b0826102c1c082bd0796322c14282f715e63f044228793009a3e6c1b3404d85c2039404f804f008601345f08d1f101e3e6c039906f213a3ee476d4793813e1e4a035c02700d52bce116813109260bdc04d8413013e0f4c0c2879395da136c57444938312211c1e942f78826026c5f18413013607cc1e5813103ea027c14f81851806) (q (ReplayFast.packedGroup 6 0x3dbc8a2453195ae205c56a447787c6382c2e8847722ae113c22083e71a5a34bc72090c30a6211dc72090a30ba2455c37d807d133e198c98345d18a62361c71e92051886389223bc47722ae0f8c705907b0b9217448528e3ca0f70f8c70585311b0e00641f888e710da0f8c70592050a62361c00c90a320f6375223bd2050a62428c1f18e0b1baa361c00c84770b924d9c1f844779bd234bc6969157034a11dc1008dfb0536482a23bd157214637549d58476a4171a2c817520587ca3862298c3e50a62386223bcde922ae428c6fd83d308ed46fe5478dbf89aa29f2600c9c109c22a3a5fac013183a3ca402d4b9b87ce0f944d984e109aa262c63c89a28a6314c46df83e31c16428c6ea8e251802169447e88df00ee22745cd8e2f093646fa5cdc3e31c1634bc6969157089e113422083e907ce2e6c5fa87c7024a4e44a03854697eb37a48518dd522ae113c22083e307ca37ec1e983990212275c5328539084e1adc0488bf508252e6e6f48d2f1a5a428c6ea844f089a11042238b9b1bf60f4c1cc8a6aa33b004c00a931a8a6348146978d2d2146113c2268441088e46749d88fef02360e1c2dc8b9b0a6148168518dd507c6382c717849b0b3646fe8ab90a307c60f9c44e85bb153212c43a4874d0121455e1049156868b11341a25191889a111c98e857ea31313144f85157a14638941f183e51c16375470c915700ee13f46c351579c4a428c6ea8dfb002a37a41e983991336299403e804f137e169453585b90b764ec46df810913ae14d453380a909be450453a4347868e07ea8a8cbd1033d286e50d8311062a28b250dca1f063629da18bca1b143e0c5c5204a1b86220c3c50d5113889e07ea875c4d914d11fc63f8895ea1871ad435b908d1edd428e1f290a321d6430c7128e1900ea00746c38c431c7a17cc88981bf2275444e87583e52146386471280751b0e006487b50eb87c6382a861c07921452f5e227844104262f5a851d0a321730f8c1f28429133d428e799801301ba43c2848c3e507c6109a81cca7d263a27027fdca99153e3f6e1f383e509c213544e18c79152d3dee3a38602809b013498d4f3193ae294418e8a7698fb039c1788ef701d604a47fd4b2f88e640e22fec2af1ef517ae346889c814f11c405344a989fe0f8c25484a319a5103e38b942a845308a463e44098b5a42421a2c01501fe0d1408243ed841a07ea0e6c5f30bfe381470f8d1b1a2e17ac2fe85c9165e38a476e81cd1b0200641f88f3111fe430c91885a30b16169471d8e3d1c62103c6e741cd8be6346c2f585fd1a2e17242ff8b2f1c523b7470f81cd2172373c2d290c2839b009c2f985ff1c0a01dc68d85eb0bfa345c2e48b2f1c523b7422c83db11fa23ec46f88e907e20fb40008495039a38ec2048e1307ca11bc7ed915108a636e48cd866d07de38c2204c5f31c7612542ff85fd08063ba485184271c6213447678d6b0ef2104c64641cd804e116470f81cd1e2e384c213845f1d9e10243bc84d1151d430e88992311c26073471d50b9a2d24a247184b2f9c0a387c24d8b2f07d9426e4208af6a0e73e1c808859d0f56469c86f506f88ce42e282ec78f0e7e20a43ef505385ca09cc7c1503d90261dfc9274aff8c6e2bfa806c34d108a0b7413090d89feb06148124fe184124c2a3f2c7950fc93f063a086029caf395c2cb8e548ba728f44108a3a805300a42e94fb981720e3c2b6814f1ea246742db40bd817a02e42bf4fa981620db445a47d9818a1f627c8d33f12b13de699888c29ecb14e44218f649ec305ec8124f5785ca09941e64f3985ba0d241e64d199eaa1aca36bc7411a311aae997811110ee231a2b9cf390d5636442b983bb10720e0c3af80691e861b5c972413381d204ca7a1d19100e53b6e19d81fc9c8f0b3499e46cf81d21b3a6c8c277107215cc3558f1f0db2203a2b9c5730d560cec76d4cc98e7633222b9c38304ee20e477986ab069e349c4048d910f2e1e6413b883910d615cc7234f398d5620e413b86d91e3f08343824f15859a0a32779c1851e15364600a80a28d9f02c409946ab84ee0e0c41c83cf0d9e1e643cb871f1ef2300c0ba8d91055e062c76d886b0d5611cc2bb845307ca132276dc6d91fcd3a2627089c89c8f114c355c6ab0e091b3e13b883907063de460190bd101205d46c886cf03f936463cd8f511dee42f44048fe100223bd2693c2dd06920f3a678c655084d33b637081b90dcd33ae22b85ff0d69334e8de90529987115c8df4cbd8f1218a2385c5f9283917860cc81f68bb7176c38585e099774954653d12b0039328611493ea98fb1a1c7f393eb1dee4d3262fc7d10532085496b440b8fb6102a62ec215286d31268098b49218d30d628187910a8d102e98f87d5081530c62f98bc2985f1a2c9674c11996632d44108c6e97ef40a437c8bf697f33c8c7358b9297ef4a349024bf58dda48e25f8c60927de4b7a5f7c681041a4c7a5f6c4a31dba4fb220ac7630ec210525f4c49509d1003610686811e3200349c846ad9dba128c45292588d431a843568452801b1404224800c97cf473c9774be3880618248fb8cbc97bb113c1be8bdb86fe07f25ebc7c50d6d2f4e00c939497a30d040fd4bc58f8a08540484bc3842a4eaa5e0c74909611f5e3de87c9205d1f163e287d7205d2efe21d8696977b08d47a14bbb85720aac0f64bb98ade) (ReplayFast.packedGroup 6 0xba41728a15267e285c4098a19269a15cc4c8534d8de20b948b3c2dd033d1bc63789167267f1aa43518bd707c635746af87c5088e11041f4844f20d2069495e87951eb1459e23b8bd703660f8c7438d5d1abe1f1474c839b22ce29ca998ca67250313445345167836640362278793a1b24a4c1e746f188ee113c22086f125021adc8a28bdd036608341e746f19df22f5c1f18d5d1abe06cc80686f10f2622cc97e93070362459c0f64bf58026111c3f3c06f02ea01ca3c9d00d0de22f5c0d983e31d0e11dc3c986d917ea398c99f839b1d321f9c51e824726611f9e80686f10f261b641f18bd703663a1c5fa87e71cc54cfe53b87e797ae11dc22783e3002a07dc0fe820d1dee3d4474c87e70f5e3ada5fac4770746266c96b8a648f272f5c1f1900d0de23be40d98e871aba357c23b8793036207b49868e63074629e453b899b102601445fa8a74a6630834516500d97ae06cc1f18e871aba357c23b8a17201a493c502877507361d045e28e98a01b40340d9847717ba0f3c37893070db2286440a8a0d03162642983c44f041a07da949c37d03f940365eb81b307c63a1c23b8e63074628141e983d5078e4de277cc3e907ca3dc45098ef907ca40345eb83e31aba357c23b93310c862f1277cc3e907ca18a415c82ad0c0a2f5c0d983e31d0e11dc74c83cf1df140363028bd703660f8c7438d5d1abe11dc3e293611d323be61cd934c97af18bc5eb9293260e3be435486a3201a0fa41f28acd1ee20682806d2931df21a8c354806917ae18bc0d9844f08820fa4223933f0c6e40343af878f20d21f147ac81a4a6a71b4c312500d8d461aa4034847726a6206c9a69361201a1e4c383500da01a06929b0c3e907ca1d8431487c51e5f0ab4797535387d20f945688f7114314d361f483e514de3dc4502533f8d4601a423b83e907ca2b043b086250c521b4c3e282ad05722b241e7881b14d93be6983929317ae18bc0d9847707d20f8c1f2933f037e4d3431286290daa1b4c9a9913308563be431b8ac710262b2277cc2b9055a11dc1f1801315b22b6c40b881514ea2aec1ea818b1df14d4e22783e50c5e0fa45eb9293260e4cfc9a686250daa1a9c0fb534d87c60f945668637158233c4543533fa60e4a4c5eb862f036611dc9988acd24722b3c5088813103e0b945688ab31f06062c4d5533187d20f9431283e907ca3dc43698a15142e204c50c53078c5e0fa41f293070c520ab47b3532f942e205c50c53078c5e4a4c98386a90d463d3c0d053078c5e2f5c23b8acf260e2b4440b8f2d14dd4c1e5eb8acf252618bc2278441260e29bc36b86b90ae626aa983c47707ce0f944118ab3183a39ac4e48a9b09a62a9c956c56909894a4e3178bd707d20f945658629055a4a049565213a5262b4a5ebcbd70c5e113c2209213260d4c2e3198a12a60f2f5c956d2ad15a54bce1769280a55b1da423b4bd78c5e11dc0348bd7255a4c1c04881a51e9e1d2c985932325e618c440d8ac926531d7c3c7902ea64729d43188a6ca6172f5c98392ad0c5e02440d2860503660d344598706a60f4ab45eb86050c5e06cc23b86a9042a4bcc3188ac710421c1c4598a6ca5e74ab45eb862f25e64a9c96b89b290bf0b2442f48b3a0aa22cc3c952fd889e111c82982e5078e1baa953d2a715094bce99d92ad97ae18bc1f183e525592f5e31781b317ae1c1a972c04f0151494631a8a8e97af2f5c85945178a2e277a5ebcbd70d4e067c93286a3036611dc36c925105ba436419c92bca4a3493c31a8ad924a22b6a5ebcbd71eaa1a8c23b92e525e626e44da881313654bce317847725ae44ca972c6d921654b5e1f183e500a210aa899ca8f1526204c54a4bd78c5e1bc60d987068ba30f8c1f28d530c12358223fc5d3146106ce23f92d7226611fc97286a30d4e0f942e883e90de218945eb847707c649940d9924f25fa3a6450d92f3260a287c4108a2ca60b0fa41f3930714be29dc18f881b149a4c1456e530787d20f9c1958327102629045288a79260b1d3c7a652f3a5e628aa97ecc2f25de18d4979524fa49e285a979cad9064e29d2977c3e307ca3a543048e9aa26711fc97286a30d4e0f942e883e90de21894899847704ba09849329238a5cb11fc85392d784ba44ca956d2ad084e2a12956c3e307ca18cc2138a06a54f18c4547447f848625ac22085d10de211fc5eb844725e111fe1f283e90c4a0f8c6a98d5f08fe358294ecf55033d4a6e5698acb252718d45095281889e11047b587750e821ac2378c5d10de20f8c1f2842715192f5e2e88477089e0f8c2238bd71abe4a046b086f11a914a061f183e51aa61d7c3ae87610c122b34568881b14de0efc3f75239a4722b3a617ca2b144a18d44ff4bd78426113c2208bd700d21f1435c83e7185d494640b8a74a49f28144108a14a4732b344108a6ea41710ac696ca65151e208454945d188ee1bec2e88d2d17af14545eb4d2d889e110410986b70eba1d7c696920595ae2b4c40d8a729a5b0cfc69645d18df611dc227844d07c6111c2e882b1057a1d743af8d491ac22b5c56987eb1032206c6ad8ab914e63f540bc83d0a2af09ac4d8514595aa2b4c4108a72a147428c55c45d18df6113c22085d12779430e4da90a583022af2851cad5103e2b4a2e8c24312d6174283dcad710362b4a2e8c5d11a5b113c10381fa8ba31bec22083e70f2a))) (q (ReplayFast.packedGroup 6 0x113c83d82dd0f251aa61f183e50851098e1638263037e1aa49b9465b858e01a4227875d0dae1aa43e2865b03f51b5e16383110dae1d7403481b3089e110400a86b9124a40bc3a1874517ba4c440554bdd86220ba40d9844f0f260b1c49283110dae113c22086b90cbe1bb42268447069e0ec465c8ba717ba05d40c5857b1f422a0a5eec2c716c7197c4cf4925858e0c4436b844f08821ae40d9820d05d2113c226931716c60f3a163c44f08820b1c2f986b0858f098c0df9373062206cc2278351058e0ba43c942c783660c441a88f2f04c606fc3578bd70d1a0fa422383e50cce2f7431691df06fe436469382c7149224945614bdd84c606fc357920906220d440d9844f08820fa4223801507061e3c69383cf05520b9c83490f901510c4672c820d1cb22f741888263037e2f5c0d9847707c6287c1228a3114e601a47778d5f0f8a29dc9328a75102639fc53c4eef837e4dca72cc20b04c606fc9b9831104c6082c50f8a73037e2f5c23b844f07c63a6493281a103f629d435182f1260934ee1f483e50daa3bba492c73b0bb62494430828e9a6f03a47224bdd87c606cc6ec4bc594ca175c32c9144945f1964549487d8bae21f2188c3e303660c446ec45d78caa194c6964311836611dc1f1839b07462f741888e591a7617cc1f18d3717890c465ee826304960c4423b85d70a6228bc77c865f260d4cbe9978add103a2af2997c823102e2afa983ca93102e2a522ebcbdd06220e4423b844f0882175c358887da28a196454645d786222f7413186ed10fa45042eb487d88ee0e8c1cd824907220fa41f2847f1de242f499692390efa1e6c2a581ad256e21f49b38821141215a44d98a5d13f22aac0c080b50266279243ecad9136a297c55e818102ee061c4f389fb10fa273a95bc823104a2b625eec47704c60924188839103662f7495b847f1cfe4512979d36715b2209455e52b7983a25347359279802a02a273fc6d90e0d2f7623b826304960c4400a8a2f1df22534735835d983a02a2188cbd7036611dc1f183111abe357474387c507363a62188c263036611dc1f1835d20f60a143a59279256e40bc3c7879517ba092c73f831114ba206c5304bdd945e28ac3548ad2945f206c5ee8a2ea56f350c1cd8d50a4f3113c1ab909ea0f7098c2ebc1bf0bad34ee6a183a31a7527ae2688aa48baf17cc0d1426393d6098c1aec73f0eba113c22083e907c60f9c22380151e1e45047c282a920d212c405442638bae27ac131835d17ae1a3423b844f08820fa41f183e707ca41ec93c92491de20e3435a8667246e07bc0cb92b7104a2ae42b48aa909a2276454e52b7958a2b3452e8a4b0b7a0b24187873b26c149e623b835d0bae41ec93c92b7142a198c54752b7903628643318a94a4f3113c22086b517ba2b4a83dc5d713d611dc351907b13d61abc1ae85ef089e0fa41f38f4d03f5175e2eb835d140a29cc505c66314c927663a489d893d7175c1ae8477141627ac893d1450cc634b277ccadb102e2b62505c5d706ba11dc9278a130cbe281a131c5d706ba098c502844f03ee07f49838a0b0d52284a505c477265e3bdc50986ed24f1196e3ae844f08820fa4223879520d24efa131c35d089e0fa422392b703fa4c1c131875d0cc2196c4f591270f2a4efa131d307089e07f40fb85d706ba11dc50582631dee49e43768a7284c729d453c826314e5282e1ae844f03ee11dc5058bdd15b62b4c40b86a915b12f76410881b15ba1aa456b4a0ba60e113c0fe84471dee49e437686e50ca22a32504c47726ce208440b88d715b5280e23b8a7714ea204c40f8a7911ae29aa4f5c44f0882198432d86b093a7274c73f83a31cb1274e1cd839d1ca526f641089b28baf06cc22785d705ca1e4c1ae85d7137a083422784410d6e195c04849bd8bae0b940d9844f17ba25c61e78753867e0d440fd45d78bae284c35486a303411bc602a84288baf0d740d98477142e284c37685d7142a204c40f8a19141a0e0c404880d11ae1df43cd854b0ad227ac5018a0b016a1bc417384d913791bc61c18f83079e05440c1830d0266274a2ebc35d0366284c50b8bd70d1a113c22086490ca60ba450886b9141e16f439985d7124625c480682e9061a0d3c19d89d314061e143dd851d17fe28221aec6f106ba3be497983910ea54bce23b914525e6284a77cc35d0de22f5c0d983e31d0e35746af84770f8a3a641cd875394260b94539435da67e4d343a9809106ba28067aa926486bb11dc5eb81b307c63a1c3788a0101220fa41f3924f05be3be453a8a41143e204c40f832b14f229ac74c835d1ea23d342b4874d266142962688a669df30f8c1d1839b10424d9c7318e9906ca06044d94a0187c6285c53b82ed05be0e8c1cd8ad91cc63a644da8825214a0d923a9d34d0de20b1c77c8bd703660f8c743868d08ee1a9c50082ed05be48e43a98ad914ee2b1c5268731073616f49b047538de24d343538a0105da11dc3a9936714ea4e5e40f8a6aa6cf20844118aba8ea711dc9a686f10d4e280417682df17ae06cc1f18e870ea64d9a9b5c9cd104226fa3a9c3e907c60f9c1cd87af14ea290475b8813065a0c6453c89d714a214d43a98f4ca6cf2f5c1f1820d1d31280637882c71df22f5c0d983e31d0e1a3423b8a11249e281450b8a0f129a0e6c2de873314024d862eb892510c20a329a6c6f108ee) (q (ReplayFast.packedGroup 6 0x3a546a58d4f143e0d7453a881f14d614d453389d5032e281431b8e99090a29bc3258a64890b16f42ee891f1bde218c22f848523fd275653683e907ca29040d193391ee622bc53789230c6216f42ee435d868e224410781df089a11041ae853f0e8645047be81a286bb098c10781df1376005429a89d5129a0d724eaca0b20cd2246131820f08ee4514448914113ed22464a69326868f083c0ef89bb04c614e429e8a6b14ce29cc131834709b629d47a7923a868f098c1a384db14e90d1e32f8a64841f077c4dd8263012211dc1f483e3041e0d1c29c87470fbe29ac301878f14f22064539865314e90d1e131809108ee2f1453b83e31c0e1eb41f48e990c061d043b48a74841f26ec131809108ee0d1c1ad820f17b62f1438443479376098c227834711220d04a0a489194ee11dc227819f1eaa29d48a2881314f23bf42f04347889e0d1a0efc9bb1122113c13181df13aa29da505c66514c9077e23b809107c63a743d182631e5e45140ef8a0b178a303a0efc47701220f8c3d18263228a381c3d58a75102629e475b86d714de18d492781df0e113cbe1f1847701223a741f48bdb1e563f0423b809107c62f6c74e933b181d3cae3298661181d2f6e1318a7293ef11dc5e28a650cca068a448c9bb07c611dc04888911d3a08244fb4bd19e4e2a3250dc3e707ca4ab24fbc3e308ee024474e844f22a20f8c23b80911d3a113c4fb8f5517a206924fbc47710421e8c131844f228a3cac77c4891889e22444dd89d581221f8c1a3c35b068d22464ea89bb04c611dc8a283a517b627dc1f18dd9074637121d2c47715b2206c56e8263228a113c79541df87c60f940f081df241504ae516847715b2206c56e875f05aa1d54131914500d24adc55e809107d20f8c1f38a170342067c125874f0c0640bc7a6862f0c821df452f923905060da450d81ad03a2223444888bf116a23547c083b7074a11fc09586d911ae27ea795c1f71dfb113c85e879b03f534c612b8eda983b004c223806d00de1b6446b4bdba56e430a4fbc26f136927564ea89f6945f1d0c25849f781220fa41f189f70e8228bc30149f7a28227760d18f27152527564dd8091089e1f8c39f87dd0f2a0d6c0fd49bb93ba27544dd914113c9277600a828b014626ec4f28c1d26e21d044f18661034526ee4ee826313ae024423b8821104a206c4f389df13d2494c3a489db09be26ec2dd89df030e26324eec26313ae11dc0098447069227744f288251036277c4f489e324923bf403949dd84c6275c1a4809108ee0fa41f3875d13ba277c40e89e313d201a43e3905c93bb098c4eb8349270226ec29989db089a11041f383e5262a0abc26484d313b90d2623b844d088200544f3854710422794151911084c70d245ed89f703060054131838303124db45ed89f703060054226817901fe0d241318ef7089e07f45ed89f703060054226817901fe0d241318ef7089e09540fd426397b627dc0c4834904c602441f383e51a621f8c2d68533098a2a744e58eef89a62aa2698cbdb13ee0d24131809108ee0f8c6988183088211342a38af31c9b2b4c56b881315a927de4fb834904c6024423b83e30fc634c674e8ad493ef2f6c090826313620d245ed8263012211dc227844d07c600540ba818521ae028c8b7828505ba3bbc55c89e314b627dc0748e4d1a62391481787ad15aa1e3c8a08ad710322b4a777c37d03ea0f3a1a4cbdb04c60d2422790bf1dde2f6c0098447002a028c0c2817100d93bbe227879286930d241a783511cff11dc00a80a30156062415190a297b7113c73f81f704c62f6c12f89b09cff2f6c13191569973113c3a94bdf889e111c1bf90e497b700541e98bdf26220d2419d8bdb20ea0f525edc44f17b52f7e2278bdf07aa0dfc0fb4bdf87a60b74173844f002a4c040fd426397be005457b8cb9078e0b9c16e82632622028a131cbdf04c62bdc73f83d29db71b643824cb997be098c57b83d31cfe113c76d492584da24925efc26317be32e473fc44f282a0ce4795819e9cb31d240554cb997be113c4928bdf197241548b390d899732f7c5fac44f03ed2f7e048826d0e0a2fd40f7901697bb1b640fe4bd781460b9c7c1465b8ada3d42131c2630cb62bde136844f124b09840fb46d787d20f949a9465b81221c24131c9b107d20f94131865b04d63cbc314809107c61b5c565844f1c0a249482a929320452496985921315861d0457b46d784d61c2232dc0910cb609dc384465b889e35a4131809107c628a49848dd884c7113c8798262858f2b0c34a8ad484c706cc0488015058e098c13b827106220f2c4a68af70e8602aa1e5cbdf15850c461f483e30c060a6c0cf4263858e098c0d9844f0622196c36b83cb03ed1b5e1f483e5055a0b94314929a8cb702443844311929a0ba47b5836306fa0f52180c477089e07dc0fd83cb0db20cfc17487c4858f0244135801506a20d247ae8ad5014611dc60e8ef315a60e0c4098ad684c700540bf81851f16113c00a8793014507d612f90ac81232f5c04881b387c63812048c6d704c6196c1638069062206cc23b83e907ce249419d837d012217bc7a687c503ea0f5415883011edd249636b844f07d91f163e28925157e204c55e49259032207c56e47c595b22b6c40a8aba83eb004c223818b03e91e4e19c81fa8d9f27cc4ef8a570d9e271a36bc3110366) (ReplayFast.packedGroup 6 0x29443aa828304d2451453b8f311c0e1b5c39587a50f56207c91c8a6b137a27b4501838f0c4e15b435e86d914d2202c23f8713035e180c53693230b7a254c7528ebb125212ec438426984c60a6c53a420f84c611dc1078a7514f2204c53b82690bba098c107826914ea11dc53c881314ee260c0958107002a4b8a134c47704c6083c53a8a79102609a453b420f88ee04ac1c489bb07c61784107881b14c22b5c1898069074a12143b48e98890b0fa41f183e70f8e2e243b08d5f159218c456843a584d21772107c4770bc2098c4c1812b071212141d2820f0bad0e960958107002a0e92242c12b020e024400a83a50fc50e26095810704c6024423b80150712260c4e984850bc1274e23b82630712260c09581070122005453a8a79102629dc242c795090a274a4c1c98320c10e26131847707d20f9c7a6838913aa4bcc53a939714ed27560958107012200542428e5887131e6c09581070122005443e8ef707120d0c4e9cb2301550e26095810710fa3bdc227879b0712202465089bb04c6024423b8709228926ee13184770026073c4dd8a7514ee204c40f8a7914d6274c1c4879b0cb63fac40449d38256041c13189bb08ee073c53b8a75103e29ac4098a7910fa02441f191451c0e1eac3d287ad089e26f44f68bdd140526f65288107089a11041f180e905ea391472588c706be151c43b811102a6027c4df49bb8256041c23b81cf25e6178443e8263137a26ec7e38ef6937726f40e7812b020e098c1af89ba937b04ac0838477039e4bcc2f0887d04c64514048829d13760d8469885e1053a2f924ddc12b020e11dc0e792f30bc221f4131914507c6004c22381df11ae1bd436c92c713a5077e1f189bb104229740ef89f893770f8c52f81df13f50a761f483e71dee0a747a6487d889a0054081865b01fd178677c882110362b720e7c1cf05371784134c091090a04ac131847704d2083c3f14269850a1d2c9948015020e1134081844f053629e440c8a6b0a6602941348a6b07c61cec3a78dc5021236ba3a7c18713351cee1f18dea85370a143a5932907c6206c14d8a608bc304ac083826308ee00541f280ab01461d249cc85dd0a6617844128983157219063af878f00d240ba2f0ca6909aa29aa2eec12b0baf041c00a80ab0ba71d2429ec3e307ce12c20efc3131a6d073e095810704c611dc00a8a7503be073c1d2c533015604ac1318a7501220e94242c74b0f2a0d0c3ef43a587c6297414dc3131bd6083e2278268839f0f8c1f38bc101221f8c095844f039e1e54107826986ae07ea107c107002a02aa0e7c0910256041c00a81cf0fb9077e083801513062aec3af878f13ee01a48178749039f1d2c055412b84c611dc227844107d20f8c1f389bb03be083c242812b039e09a429c853d13061d7c3c7829b157627dc03492490f8e40bc5d281e10e750a6e23b82631376077c10784850256073c134853913061e3c3af8825157201a48178ba50cc62a0a134d145224e175c0d141cf825612141078263012211dc22783e907c609a430187130e8e451414d8a4b15b23be4164885f0dae42f445792390ba6224c0e785e1249d073e0d783e307ca09245da81cf24a200e4215429b81220f8c23b848504c609a41f486030e8e45141078821074a3d744da42698256121410781df1376098c048847703460694320829b104a0fa41f28f7107c614e41ad85dd15722acc134863113aa3a62320c12b034a068c242820f03be26ec23b844f08820f8c32085390a7a0d6c4c18abb0f1e27dc85e82690e77274c90b90628c8304ac0d18485034a098c04884770537451413487088257121410781df1376098c048847707c62f148a28e070e76493c14d812b10421eb477c86d724720d546078ac50c663a621aac3e907c63bb2095c477090a098c04889bb03be083c5e2873b25e645141f1812b06aa21f44da429b8e7611dc1078485012226ec0ef8bc525e6098c8a283e30c821d3c14d81a110fa26d41f184771376083c24282630122077c5e2914525e61cec320829b0e9e068443e89bc8e7702441f18477090a26ec0ef820f178a381c0cd8197074a2084562869514551906317809107c611dc24282631376077c1078bc5228a381c1f483e7249e0b4439d819d0c8204ac91c88210f4a06b477c8a2b1e9a092c52e81d1111a22fc77f473ba5e645141f18013181e068404d887d21e21cea43ec18104de274a39dc3e307ca10a4696448581221cec24290670ca70fa41f187410ca6180a242c485041e077c4dd809108ee21f429c905d112121f639d8263012211dc1f483e317a221f40d14bd188ee083c298848503be26ec22783e907c60f9c3a28f4d024244dc4e9473ba6762f42242c48508ee26ec39d826301220fa41f18c0f10fb1d0443e8602890b26ec2428bd097b74a740d24bc588ee14e41ac874b1ec6260a505cab913ef209456949d587363a1a4c1c983157e206c55d4983904a207456d489195ae207455c473b8eba077c1f483e70f8e0aa478745dd95622094562435d950a0d1e1f183e50cbe109a107c9bb041e0d1c1ae889106b20d6c0d2435d9376083c1a38c0f061a098c536809107c6381c1ae8a410e76275453a84859e563ca21aec35906aa29dc34a8a1e868f098c1078a6d1306077c4dd809108ee0f8c1ec83e5068e29dc39988911c0e1eb43d286950d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf4249429b831626d214bc21b08ee1fa472682970536198c899429b88ee086c3f4829a852f086c23b87e9052e0a6e8489132852f285c10d8ad9149a1cc4167804314ee11dc3f48e4d07c60f943178297158e44cc3258acf085216f401c9267111a223c4938921176e257c2ec8a3d0d7a1a341308704852f086c23b87e91c9a1954899426385720ab413b821d83160f5210dc47703be086c10e8247153a450414b8a4d0e7a3cb467a862f04c62a4a14bc477043608741238a9d0e6a077c7968cf50c5e2a34131cf270c9e11dc56a87570efe29245618a1315960a0416585bd04c64c74554848310c622a448f828d0f5a1762131c49524f1087656a88151571086e0ef877b1526086c1ae81df0ef611dc40a821d04af2a0c1238a7a843b11dc40a81df05d21d5c1f383e515063cb431786490cc22a1c50381ad2282290c14082cb043a29f4264931d0e4602bc4e089ef052e0dec783421d859606b423b881515061ccc3bf8483043a218444a84d3051a07444e0830d04860baa10ec5bd0eae24b43878bb705020a0c5198a4314a6098419c90d883bf010c539834714c9010e23b80430fd2205c2f08531068e2a4a021c39108ee010c56e821d228a2b6412b8ac703be18bc31886d72471077e0218add08ee08741c88ad905aa095c5638d2d228a0f8c1f281df0db2098c23f892d112a109c3318bb5249d077e0218add08ee0874979839115b20b5412b8ac71a5a286c556914507c60f948e28a5f09b213442148427139e2a8401c864b0cc6027c91c924f03be2932131d1450d7a1b64369847f247206bc4a9425788ee0e4410e8d2d043a11dc1c8914507c60f94678421d80860874549865921210876021821d15a9091e00a82a317fe05b47c7421d8086087432f8a92843b010c4a689dc841f197c73541df8c6606b41878cc8808711dc41182630086083c10e932f03be42f43898f7d04ad087610782630086091c10e829b068e34ec54a8a1b217a1c4c3be879b26e23df45038a7b150a270453e8a53150e0b440d6873501661d6c241828306d2329214dc21d08ee0fa41f28531153a2b0c50d8ef10e6a2a345548acb1e4e1d6c241930b0b7a4504524828110be22a4457886312461e942ec421d88ee1d049b8821b0a622a744e58a1b1ddd083e131804308ee087414d8247053a083c29883471529083e227844707ca286c32d88d7041e1df417982c90c86086c37242f3888e42441a3864f0d090b2635e8a8d140e29ec5428a7d14a61b4c39a8483050613ec543429d9e4e2a5410787131efa2a3214dc47710460a7212bc29b04ad0a760ef933b053a095e12b8ab10437086c500429d88ee077c14dc65f1505095e2e4923a848f0f8c1f3874302da0d24258421d8026111c039421b8d4e194a0b6c3e307ce14d4517413587d20f945438f73140d010e23b88210722004c22389e5228a17840b6804314ba1e6c85e8072808705b423b839110421e1418a829b26d6010c164809b1495010e23b821d25e60a0c17883910bc20a744fc836d228a010c9968569155602d410d8a2b04ae0bcc46188b9026a0e8c78f8dd68437113c64b4043843a4bcc0be89f906da0e448a283e9088e0f9423f89b3008628ac12383b7118a226c10d81a9035e18b491c421da5e605f44fc836d0bc20e448a284470d7a1b4c36c923908fe06bc4d980431456091c1db88970439010e137804285370c543c28283072211dc41092f30bc20a740b689f906da4514169815701620a6c45c8389826a1b4c36c9239035e11fa09ac1a908ee0fa41f2862d247206bc23f932d0a9604d443f82f2853b11dc8a283e907ca1d643ad923915561b4c31685690572203214dc477104205b44fc831506da230c7a4416d88ee17849798391228a0e3c504856d247e1b6491c847f071e15b423b88210cb6297450486d9188e0f94313923f19522aac0b68fb908ee20840d783150506273416980b30711098e23b8821072200540838329074a451497985e110fa0a6c05189cd22de029414e815914ba0da42eb89f9071e15b491f82628baf0f8c1f380e90d56144c258429b820e11dc1d292f30bc221f4194882107ca09a44fc81550bae0db404f939914960a6c55582c9267a297405a88a91ea221ec2a581348baf05541948107002a02ac54f829d0a3a29741b4848581d21aaa1d2c107002a0e94151914101550e9608380152221098e91c82630eb2041c23b92f30bc221f41c89145065220841f483e70a2612b47a68a5d05060da414d809f139a0b4c0ac86ab01d227e4504910d0db22aac23f80b3035e0e2645c88c31e950a6e1948107002a292c05182c9267a22a445f8b5913f209a61c781731859098e3ac84770bc24bcc1c8914510420f8c1f384b118561d4492090bd14962aac23f828105924cf41b581af115222d405a89f9041f0e3c9ae41cf89a629f2095c89114e502460e780910256041c00a80ab0546028a0efcad510462ae20e7d141012304ac131809108ee0f8c4dd8389041e09a414d81cf228a2b6470381df06aa2b1434a8a2b1eba26ca0efd2f314ba0c4c00a8107089a040c1f183e506be077c74a87230ada2aac25b8df285370a6c13484771042083c4dd826307c60f948a286d724720e943188ac719e234b21d2c9bb036509a610780150256041c2268389020626ec131809108ee0fa41f183e514ea) (ReplayFast.packedGroup 6 0x53c2b584d9155d05ee13b89b8820705cc05780bd020604cc5f240e982a603a46d4417382220f8c1f2842902e6272c088804f136105ce0b9804715ae286c43a417989b2272a0b9c0b515a504e6227826b03ed044654680b5015e02f423b811120a644ca099c44f217a1e6c0fd8d91183904460238a950266004c05780bd02220b9c02d807d133d04ce57b80ae816b02bc05e804705d202d41a38a9502233e0c13b899e816b02bc17480bd008e02d41e8838315ad02d605782e9017a011c22787770e262b5c1c1836719422e9a057c1df08ee010c05e8a75103e29ac2dc804308ee29d440f8a6b015e29041678281008e29e42b4856d14d227b405a8a510f0a0c6408884d9137d02d605a804314ea1d5423b9145008e29e41f483e70f363d348e290bd0d7a1b4c23f923906ee06bc153892b24ba1344536874d14cd0446021804714f211dc53a881f14d615a4534856d022202748524111808627b453a80af14820b3c39b82c913ad02be023804314f211dc1f483e7228229d440f8a6b0266275c09c8f4d02e629a4057856d13da04440a989bf013e4292057c04307ce0fa40238a7902723d345288283017a450453a872b08ee207c53581331e621d7c142902f0efa21f43aa9145012205e44f68a03071e09a435e86d90da6053c4df847f247202bc16d8371035e22f42db821f12e6144c12187bb0d1a00720bcc3e707d2011c0218a7902723d3405e914114ea11dc40f8a6b0266275c2268441025204440a989bf013e151c2db417387ce0fa4023804314f204e47a6914114ea11dc40f8a6b0266275c1f285690c4e07a44f6811102a626fa09cc043017a450453a8477103e29ac099844d08821d4480a41338086011c53c80a114ce29d450d9280817b010c05e8133027229ac539817305de299432f8f6682e729cc4df817309ba299a0b9c20f14c904e60998043017a091c0238a79143629a43a78a6709a626fa099c0bd0266060c123801503120292099c0bd008e11341f3844707ca04cc15d82b307060e041be829d07622afc53089fd0af61d142668a4f155e0c648f04133826602f417483cf027205cc05e833b0266011c22781fd041a1dec76d8a9482e702f4099844f03f605c45ed4139826602f417483cf089e04e40fd833d089e1e4c73f4139826602f417483cf069e349c73f4133808e2bdc56b83b3017a0ba40998b8d174d04ce227908104aa07f40238af715ae0efc05e844d07c6004c223801507ca3bdc7a891c502723c8484080ff04d609940bd8055151a193c21540bd88ee05e40b9817d017a207c0238133233905f613b818b214505ce0bc8477017a207c021801314d605cc50181771d7d05ce02180bd08ee207c5358173137e06ac023804314f23d442b490ea82e711dc05e881f008629ac0238a7902f20544227817302fa21f40888ef7194247120bcc477017a207c023804302f229e4535821b1ea215a453484d90e9e26fa10dc477017a207c021817914d6086c0bb899a8437010c0bc8477017a207c53581ab82a204440c0899a8223010c4f68a510f0a275c79882f501d2230c46388ad10ee044428e8a67035626fc04f8a41059e4cf20d5c3730506011c0218a7908ee451405883890c4105e623b80bd103e0544023844d002600540d5810702661f14851931b070615cc0ba8ef3144627cc07f89c7065e040c52b82830f0a0dcc5ac86cf1186152c310886b247e1b6455981af146904ce23b881f0356041c0a8844d002a05e40c5818901fe26c44c789b9131604cc0818998826702c41c189b105061e1418e837305ea04cc461854b0c4221ac91f86d9135606bc4ca41ab8356060c0c5898c8357004c00a89df02fe4c6a081c1031ded05c61be82dd06720f3a05ec0470086113c53a8adb070602f416e81711a4e1e4c1e74171808629d423b829b0356428a05ec04314ea02f410d829b008639fc53a40bd9496010c53a80bd065a0a8a05ec04314ea292c0d580bd02e2391c4e642a393ca086e0bf89b282e311dc8518abb008629d40238adb07060544173817102f60f3c4fc89e50a36040c52e83730909040e2278102817b11dc0218a75008e2b6c0d590a30706113c45488bf017a2734173817102f60f3c4fc89e516b22974081c79b067642f40fb40bd8196010c53a8015136605fc0514047808611dc3f4821b0f8a3934023881314ea02f408181ab831626ca081c47710260a6c081837d002a0f4c1ea833d20e9040e23b881314961dfc3ab844f089a005452e837505360f4c889834f13ca040c0d58a1505ca0f1c0fe41ab8bfa0c6439b82cb055a28ec0d582a307aa0e044fc82c99ef20bd2151c28105560b9c4e6933d1152170415188b4855b0b2c18c828106fe34ec1e38acd05ce06b44e6933d115222fc45a82f5054702cc4fc8aab0ad6053a05ec21b008611dc023881314ea1fa472687c5089e0b7405e83c7052e07f214dc27713650a5e16e837d06720f4205ec2dd08ee204c227815102f206240c189f9139a279405880bd14ba0df419c8925079d02f63bf83e707ca0c74099854b0aba1314555404788ee086c3f487c5008629dc56c829705362a8402384df139d011e22684470312011c05e85b88537086c0218a7708ee1fa4726829b04ee26d214dc7e908ee086c7268069008629dc14b8751053a1f1416e829b07a90a76227844d057a)) (q (ReplayFast.packedGroup 6 0x1d3452a43a786de1dfc05788110e560fa41f18329074e2354469895d12661dac81e87b70c5e29ec3468f3686ff013403488430e8e1a8c23b9329152a206c5328277031608b214bc1cf151e2a1414b837f06ce2a4a1bfc2d9002600540578811109e20dc9a18a65152a258c82f836f11b2290c1d380a10652104214bc1cf151e09ce53d825789a2137c81c41cf8b020f9c1f2884904ae02bc54993811e1e270415784c9039d01364d88273009a0a5c4cf404d86fe013214bc9b107c60f94213801308524c0c98e8296899b1a8c32a8602836b0fa41f281b489270a143a58726890b0c7c50e434785e6174c156429d8fca07ea02ac1ef14b501364d8804d08ee015441e829c852f26cc4d084d113450136026834713360a5c4d34483941629ca1a3c0550e7e0d1c4d3440d84ca3fec98e84db13d50f5e3a4873f04c90f3e39686310ed50d1e026899b00aa20744d8864113710a5e41289b282fb00746ff404d868e015402689a10e9205f400980150a7a14cc98d8297079e0aac8064297802a004c14b8054879f0d1c02a804d13421d240be8477079e0aa41749329136620644dc434799720152175c2b1057a0f320bec05502fa21144d8417d848601544b582eb0e924ca44dc817d068e269a1c4c73f26510dfe02a836787c60f9c4ec434780aa0f8c1f389d905d701344d0426d8e924ca2130c3e907ce4a6c1e5876104b21d1c437425987d20f941ae8624809b004c00a804d04b24c6c4d880550f1e1d7c1f483e700d21c9c39f8b9a84b301540268f35134626c413984d1136501364dc89b100aa0fa41f1804d0e8e1a8c3018655133d0136026817d134e09cc4d9825907c60f944d4899f0c6e09844ca826d176e10344d5426d84c2265413989b304b226a402a892d112a2bfc26f8993131609b41a882ea84c3013413989b304c20dfc0c484df131509ce1a3899e82fb11dc02a8819136626c45b1817c809b01540098015108e210402642599322096413989b0852f211c420829684e701541398845133e198c38342599322015422783e907ca09647b988450ea622ca12cc991089e111c12c835d06ce1b8212ccbdf04b20b9402a844f105e25c212cc44f07d2111c1f2827304b21b947b883678ca2267a14dcad70d822b2a05ac2c1056a1f5a02ccac50c6a2b0202ac9b5016a0a6c00990b900aa016401c89b1263a120c1c4884910960d9c32f82e307ae1ca42499365141a2ac45228a6b035a18cc24244938536004c85c805500b226c41c4865f10022682242c32321750e261c489b2890726c414d8013217201644d5847f87c60f94206c64b084d0f461f183e50df2109a1c4c389053642e400a80132636015498e84d513450e2614d80132172015498e80b500b226c41f183e5109e33c4213862f0712266c05a89b505b20a6c00990b900aa26c44d189a907a2417c4c6809b132d0f4619488110e561dac4ad8933106e26e481e84d91342262c7af809f132d0f1e50a8631141d0ede1f183e722a50ece7c68046874b113c22086b1033a1ada1c4c29b132106260c48f0a86ef06b4a1d4375803a3762188c34f089e110435b831086e72b54524832314e50d9e3a0801300b2015432c83d686bb113c0098447002a0f946768cbd0dc10cbe057881107d20f945248ad31ebe18bc7b8832e865728a41958a4886930fa41f382851f3d0d163ae875f10a50cf60bc8aa886772b4c197cacb0c622b0a14dc29b136106d60da86510c510c7654784d914f90c0615782bf03d909967fd826509be137455d4265938e09944e642ad8602271415689c286030c0415684d715310c0655284dd152d0bde425883905eb0bcc16dc2f505b62a942708aaa85eb271c4e684d513890bce22683e7088e0f9426282ef899203142bd42e787ce0f9406284cc85bb1cdc3958a4a85b7136426b8aba855b134c26789c685370a6c79942a7a54e2a1a151c6c124bd0a760098015052d0a6e331899e852f2e6c98d4043808602bc53b4047815e011c56e4283858e28a2140cdcb0f66370a088c683022109a61c1829c84cb136c7ed426384ee103212ac2351751091e1c89070843f1194609421b909e098a0f4c81505ed077e1ad8f6483b3082c5a341ab88ae442a0c1c23f03b105f639f909a82f712345dc403788da00da057c7a3015d05ce2368ccc826711ac2f2411180f6423a081c031207503a622291c6800b054400240bd87ba219205ac9b5015f02bc23b80b501d2428c05e8277022102f60818477016a03a485187c5015e02f422783d302660c048e281fa826711dc05a80e90223004c00a89b3103e4c6a081c0af08ee02d407487c50706428c05e801504da4c446938bd681d305cc05780bd01d20b9c1e3811107ca14b400983e3084e192c0de8429009e16e41f38c7900d2011c4dc875f070615b491782c481d305cc05780bd008e0054099817b07a603a414b930081d3011c05e80af020604cc4e8817302f6444c1e9812926220cec1a289e901d22982099c103025204440b980af017a05f41e981332622364419d834513162664074898c826702f4057817302662fd20bed05307c6004c1f281aa820704440b980af017a0f8c00983e5020605f48298183035709dc378418390fa0f4c099833d17c905f608180bd008e27f40a385b8820705cc05a80af017a011c0818adb13a227f41c0817b0bfa) (q (ReplayFast.packedGroup 6 0x109c214803900a204e410e82cb04ca09ac19542cb95a602bc40883e307ca109c3178f5e84cb04ac0528af302ba0f8c1f2804d084e10a401c805102720874057881105ba18bc0c5832d04ca0b3c6254265809a04ac227844113ca146c358822c843b0f8c1f2804d084e10a401c805115aa04e6317804d031609dc427821b0c9619542fe83d3015e011c5678ac719160c3450b81ad05962932052c12b014a0e0c10e813904ca20ec0c48a1b015e2ab456c84d9139d099610e8265027202941c1804d089e00540c28ff5069611dc3c980aa88ef01340c28139089e02941c18ff5217e0d2e00a8f39069e02aa10ec0a50256013422781f5106a02bc55082e90706013410e8ef3069510462088aa113ce146455e4411975e145c4ed434b939e137455e4339809a113c220827704d61ada052c3e307ca0574052842684e3005405482710a750296052804d0672062c09c822c86730294026812b008e05742ae884f0316113c22080150d621adc2f7826b09063ce405440a582ba01342aa80a504c909a615788a0814b04ac00a80a9008e212c3ae804d089e113400a82850e8a40bc3d08339014a05fc1344271802a0d2a134c2e9009a005427a80a90e8a0e942eb8269079a09c413581a0881b0fa41f2833b1ee20f2a1a3c3e707ca10347fd82651576133c63c8aaa84db0fa41f18f7a84c329bc1898a58841f19640ae41df80a209c40f6412b809a0f8c00a83e502ba09b40ef849304c211dc4c1812b0cbe083c215894d25c909860ef826d02ba0134354804f04c21f3c1a3426182ba09b40ef84cd0926104402686a900a21cfc2eb92a5090a1efc13045d787d20f8c32c86028ba70a1c3ca8484899b05741e884cd06a114e6137822c80b3016431b8633159909ce3a38272899b05740ef804d009e20f429c4493899a0d4c026817f0ba6090c1e982eb0bae124c2b487d68baf0c1c2e9c4cd06a601340bf896b02720f4c17587d7003915a6154896b04860f32266c15d002a13342ae85690eba028c16887bf228115a60ef815d0aba14e613682f4899b057402683e307ca14f40ef826d068d0d461f183e508561bfc00e4261809e0d1a0efc15d002a15741b380a5009a15a496e82610302077c4218197050a06741e583510fae429c1164351a412346a0efc56902ba4b7413083670aba09b4026801508ee02940c081df06a2481214ec29d0099098600a826102ba15741b380a4853b198c96b427387d20f8c266426184e620fc42185690e9614e41ac844f053a0a1422784410d6a17cc0cd8261039915a62b4853902ba157400a85d30151170602683e307ca109c21480510ccd12163ae873f205d0d461a88c0284e709cc0264317862e29442428a3e8ad30574299c0150a631574051426d82ba0f8c1f2853104da0adc1548ae70aba4c64392853305b51576026855587c60f9429e453182ba01341f183e50a6214f602784288a6300543af878f05a202a21aac355033d14b642782f689270af415987d689070acc13444118906216423b42cb859633221bfc37f13e615444f8437f8aaa15745524321889a111c1798574843b013410e804285a30fa41f3849282e301342b9883904ee113c0b881fa84e7060499a41cf8e8e4ca20aec1cf150609cc546852d02ba10420f4ca6515060574547882508ee21545418a8f104a11dc034804d07d20f8c1f384db14f61d240f491bf0ec61f5c3e08dd704de09d437f8603034107a619083d682bb29941c48a95103a0dbc0ae8477107a2a4c0f48327064625fc5108a4311b2065c1bf8a0705a20eb21c4c069071114b6546806904e6073c1d3852d071320c41c480428a5b073c28ec41115050e9e5328a83152a0e9c208ca8f18022a0c1f284db14f64e646df43218026005404e809f08220c8452143d798022a0a1d3c81d08ee20f4549815d064e0c8c18a8a211486294c0cb8a07049207bc519415d903a11dc41e8a9303d225fc46c897912661dfc00980151e0229ec1d3924502b60574208809d13810e9e16882d3140e2704330880083d34cac0f4854b0aa227bc1738a7c86ff004c00a815b02ba104404d89c084e7073c026827302720dfc1c1882f1de62a3403483d726510dfe13981cf15062a54546884508ee206499b8a8e8273013412f813884e72a4c057827310722a3209cc139009909ce54980af039e2a0c17991bf10962a320e7ca8d039e281c09a851d151e09cc408884f108620dc5328a93152a1dfc1d38657052f095c151837f146509ce0e78a070a3a2a3c0348477015e2a4c14b8a6510362a54994874904e51476424933a84af02bc408872b07d20f8c1f389791266095c53d874d09623cdc289868d0f690dfe02683e707ca0dfc99543a785aa02bc4088765009a0f9c1f28a85254e0f3c4ac89271efe2edc9958a3306ff152c262806314fa15744f7429790860fa41f28f73009a09d40c583d30b764bf43ed8704839f01340e78a8f052e090c1bf83a71526210c23b851d14ca062c1e985bb0fb6007228ec81b04922a549248a32874f073c5478a8507ce0f940578811109e20dc9a18a65152a256412489271efe28cc9958d3b0a962a1c262815f0c250dfe1bf8a93015e213c5328249049628cc5108d3b150e067431a867914850a5e0e78a8f05b2004c00a829706fe2a4c057884f106e299454a83a7082209cc28dc3e307ce) (ReplayFast.packedGroup 6 0xf4435b4105826a06fc0ff81f5033e073c08281d104d607fc0218091089e1e4c1a241d183fe113c84f41cf83fe07d4569410583fe04d40df819f26c607d408281ad0086024440882d903a222544b1876b0e5e1cac56a81cf153a027c1b382f483a3010c1f1930903a104d60ff813503d207d6011829d0caa0d520f4c023009a284c32e92d6826b04d40ff802300860244227844107c6057c35b8a130cba35746af87d682f3010c04887d107c635346a887d682bf008c02183d1012104d60ff80230086024408283d1016b18bc0218091089e11041f483e307ce111c90986b70e8e1f440cd80b51a920d743eb882f1e9a0c5c6a640b5808602443e880b50c5e008c02685d125de1f5c14382a903be0c5a082c62f03fe008c02683e306aa01442184023951a010c048821d0046212c0824023951a0fa41f2815f1ee6008c31782a7026a1a8c136413582be2a340df80230c5e0fa41f28f73054e2a3c10e8a95026a010c048881115261dfc28e884f052e29920afc15f004618bc5468043012220441f28a07151e494431b8a87150a34ec36b91f714662a5435e86ef06f209b4549877f04ae492a0afca8d008602444258389020b21241d381e8804707d416e81790046010c1f183e707ca1314082815f07ce0f942628a7d151a010c04883e30dfe1bcc4a0847b11f6083c25b8e80820b008c5468043012216945418843109220dc082420f80860f8c54680910df2381c4c2881107b2083c4218849106e213c5498a8f152a2994395855706de0e6493f8b8482f307d402183e302f10b760fa802302a2010c1f1851305ce3abc2c482dc85cf144c0a8859f05bb16d454142cb849229d2135c68b06910416427804301222044082421d951a010c10e809083eb2a34021809103ea087641888370a3907d62a58a8d008602444088321108621244278105952a2a4c5478a650e5607d2011c1050046010c04885af151a013422683e7088e0f94190883107ae31e493e402380860f8c01181799d5e0f9c1f284c502f1057e0af8ea482f3010c1f183e502be3a82011c105151a010c048804d004612cc0bc8849030e0c744e04179804605e4107c58b150505e62598a8d008602441f18ebb0dfe3a1454191bf10960e241d3402387ca0f9c0114171808602441f186ff0dee3b0a0a5c04301220f8c74386f31d15041602183e307ca396c731810502963984173815e8297041402183e3151a024472e86f91c0e1bcc73283d9029616042d584811cbe23ec3d481471b51052e0828043151a02441f2844d07ce111c0a584c90aea2a0c41891be820b010c1f18a8d01221be470386f31cca19bc1f28e5b08ce397437f8e53089a004c2238073042e05c47c3810502f215ec3f4918482f30f8c02183e51cb6119c69c8d35151a0244408844d088e16044248837109e16ac240857f2322397c47d84b314ca1754474840713de2a3c4e082d5247a183c7d488d0820b0f64546804301220f8c3798e651cba1be4703866f130a0f9472d846702e223d4223801300e6085c082817922b612020b8c44700262a341f1804301221bcc7328e5d0df2381c039821707ca396c233844d11fa250c23e858102e105e61f180431cc20f9c1f285570ab646220b8c3e3008639842238013151a02443798e651cba1be4703866f00e6085c1f28e5b08ce0f640b88987090227cc47e890311ea251c2ad908882e30f8c0218e610b163972082c3e30086398422680150a9a13e42a789fd1b52445c0824047808e29ca0aec29b147104e63df902e825705e456940a58ff6132415b902e808704ac220844f0272010c358815d113a1aa2023c2491471010e05280430cbe0572021c3e307ca05742138171068e083c0958047008601340ae86f9053a04e40c085390341083e0b8812b008e010c026815d0df200548da835083eb0b543b58975265505c60ae829d027205c41db81a282e30134095804700861bfc37c817110aa16c41164171809a04ac02380430df21bfc2268441106e1514090822c8273029409c865502b904e60528139041e04ac023804302ba216c569855d14360cf209cc0a50256011c021820f10a502be5098377159502961f183e5084e0572023c0a5008e02bc0ae81390aba0bda052c12b027205740528015043a14c4227812b014a07d43a68139043a011c057817110a20e0c026826b1ad209ac026817f089e42fc02683e51fea09a61348ae705b509ae026817f069e3d5c0d141f58256029409c8047015e05c442883830ebe0134226844107c60f9c1f284b10a8a04940bf809d0ad240bc3fd84c505b505c609c80a502560134227844d08820f8c1f3874305d2120c2588545024a05fc0fa83cc808f04ac1358ad915aa04ac052874309060ba43ae804d00d209dc425902f008e0f541d9879b0ae605fc0b8836284d704ac09c8abd07ce0f941658aad18f209aa165c1390256135455e426b89c2273a132c3e707ca15c4262421d889a1104050c0a10a8a0eda09cc0a502560f9c1f28af302ba157410e83b702722b644e784d9155a286c26285ab008d04e60528af302ba04ac1f183e5009a109c214803900a204e456980a502ba0f9c1f2821d076e02bc2d584c502560f8c0268427085200e402881390aba0cf210ec12b02ba0f8c1f2804d084e10a401c80510272292409580a515e605741f183e5009a)))) (q (q (ReplayFast.packedGroup 6 0x19147a68acd159e291c52c87850632245a04dc0230aba0164021809101360e9437c8054813701640218091089e110400a927900aa1be435888510a36028a02cc02300b211fc02183e300b20134023809d144a09bc6ec80590136010c048884f009a008c13182f68137011c566809b159e1cac0268059013a28941378023053a28440218091102229bc1248a37014207bc36c8a590e060c541b4862f1f224d02050c04714de2b3c5668023053a284416c8043012220441f183e515a221541b7855d139202840ac832907522354678895d26862b02050c0230aba2724026804307c627840c0806313ea055c6e2409b80b2011c04e8a25159a008c14e8a1105b2010c048881104e620ac422884315822b44559934312c6236405089e10346026c74440a194de0dbc02180911022056c92183ad04c209240f78a36813b008c14e81ff03ea068202cc047004601640da8aca80b301640238023014202740d04059813a010c04883e907c60f9412b8355079601640828d5f033e0a0c31282590ff20b42082c047159502d61e1885a813b008c1f183e5084e0134023817100a202740d180a18c8a2b2a04ec26b033a008c1f183e50b8210a43b0804307c60f946fe845f004601340278047013a160423c88fb11d204ac203409d850a113422083470272028202cc04307c610347604047808e02d404e81050046010c0488811089e11041f183e500b2082c5158a2d026a1adc0cd872b0caa27fc21581ad05b24d0401c85ca816b02741428605008602441f1804700b21f5c6af86f90be604d40cb8666813b011c04e81af029618140218091009a113c1f184470f9e1f243e8815f03661f5c9948d491ac2402c05a815c83670f8c13b41af804600541b381ae816b05fc12f82ea813b010c04883e3008e016404e86f91c0902760a580b5008e008c00a81af0882113c358809d0a360134021809107ca216c19c817f069e09a205ac0470046113c22086b7053a067a023c04307c6011c703405980b204143028023016a0a743538c2e816b016405a81992425052e2998022815f113c22087490e9a1ac202ac3e307ca109c011404780460f8c1f2814b19e218140a58ad3020a28a40ce81992426284c0d68a490086024440891c912c2224c4ac8f7f124e0b3c2e48f5f015e074c121803903661e8c34e893f114e073c5398047061e01520e7c605008602444088391105e093c56b829b05461c3430841b39492013456a8373065a278c0bf807c835f157405441718d52008a0a5c1d107c6008c1f28429008605c41f18dd90046013402780430122052c0d9868d020a0f8c1f28081035e19bc0e781e9041e099c36487e910aa087453b866907320992133c043009a0f8c4a48947114e240c497923104cb01d472e421d8f661a341f28023009a013c02183e300ea087453a8a1f137e324c51884df1d5a07bc53385351e61087602183e307323712107c04303661cea0f4c023053a052c02180910d8207a441b821700860244009844710aa0b6c1328072839f010c2968090835f008c026804f039e010c04886f3053a06cc1f18e9b1d66083c4818fa7043a14b40d7421d87c6010c026892f00ea39920e7c17100460a7402681b300b21a34082860500860f8c1f28e991d0e073c758842b0e061af40d78c93073201d4731417180460f8c1f2826700ee10aa0a5c059020a1e8c0a5824303a20874334817084cf041430280430122013437f8a2904ce199a0a5c1b300b218140218091089e0f8c22382970296353474c8e9b0de61b843fe882d265237cc55c87cb1bde161474b414b852e1e8c0d980590d1a041430280230086024440883e5054e074414e882b108a052c0d78081244a11ec1cb839311fa240c7c38fa70d361a74126867312be249c495895912fa0f3c3fa8ada854f010c048844f07c6111c7588d571d661bcc37087f90dca28a441781ef05a2139c53942978f460414334826b80860f8c6ff41d18c0a074212bc02325ae013209cc04301220f8c1f38749027212c20d9c0590366095c13542778e4a0d1a136c043089e0f8c2238d491ac109ae0218091061a04144088ad314520d5c7af8a4884af010c04887d3089a0fa41f183d907ce111c03488430f82357c6ab8fd11ab21bcc6ad8d610b0a13b44c384f6835f01640d782cb142906be0218091102206bc53687f1140906be0d780430122204412482d5141e0f3c1988952843b010c04883e31d621bfc741420f80860f8c1f2923108f6117c75441cf8086024441c804d04ee0e44346844f07c6111c1f28ea50e063ac474386eb08be085c2fb41b3839e0a0c18680590c0a010c04888110366199c0cb832f15b23d7c52641b3808606ca0f4ca19049229e20e7c023053a3eda082c02303fe041409a81cf041e07a4163420f80860f8c70341d18b82008a0e7c10500b207fc09a8605039e083c33381d103fe010c22783e3034a07846a1908d05a107460ff804307c606940e89308841f04140ff802303d30a740d040598c0a008c19d8059053a0f1a0e7c1ff0046010c04883e907c60f9c1f28d5f1aba3b043e08e9904023a1c845842a826b010c048844f08820f8c34686b90d6a18e437786f90fae17446af410583fe008c0218091089e110408281cf020a04d40df81ff0046010c04883e307ce09cc3de921326c617cc6af92ce839f) (ReplayFast.packedGroup 6 0x488205ec1971ba619bc3468cdf007635c40d3845f07ba07140898dcf0e0618244b7922b11fa240c47d8009017a251c47484eb21f61b148ae82170fd212cc2ab8dcd08e6347c2ba81471b521ea46e584550802011c2d58773201e37543b48be2822700ec6b881971ba637040d384250bf2079c4768113027106ce17c823903f1044e22f83dd1b96175449a893d1f0e1ea44818da908fa044c239850b028e250c0d7c2171a3d06b610581e2835707148d1880e834f065c01d8d710bd637120ccce7b1cf1065e6e8803b1ae2337c0e2817f8026009c10590b3126e4f8a0bcc01311e505c60428cd082db228c0fd415f89da1614291415d89da16147f6852282b71be488f40418026100422a847520ca0fec2f680410a522fb20a5c6811755044e9fe8dca807700ec6e3811302964954010922b1ba5052e92a87ef1cf9044e08992330075044e089803b24aa2f6473241139b8e1e0c089803a826b468c7a14113a4aa374a080c101234102ce22f93951f5a25bc6218b9f21ee16f439c88ff035a3e2490a82d726fd00ee6e08dc7007602cc22f896f120623ec47f885d11d23e2493991971b9e072c01f88cb202502ce4b781451b8900ee6e381131b8237444b788fd11f63e1c46f8dcb026a00ec001814b12de23f46e98dcb19b2117c47d88e924e623fc7c489031f4e3e1c5cf875902b6373c0e5860b0c0e00fc05992951b860a0410090570d3a094c12686730b9e0dac1cb88bd096a1c3a0adc96f11fa372c66c845f11f623a493988ff1f123e1c8088b9f0bf250746e182810b2e12d410090570d3a10ec339851f093a134c27d803e82970f7433785d50f5246b46e18da925b2373201dc96f11fa372c66c845f11f623a493988ff1f12240c7d388c91f0e2e7c3ac8021060643dc01d8dcf037e07040e380b30bf2052c7db81a30342370c140828b03fe1a744af892d117a0e4c12783710665052e2ea81399f6e370a09ad0d11b8904ae2cb851e8227371c0958dcb026a044c009867b08ae17c437686b10f4606ac22f81c519be446c10a84950e92370c2cb927b11fa23ec80888e90a4e4d5c2538fe31e26373209ac021026a374c9158dce826b17c40e28cdf2236440c5cf8dcd0c0a11cc25784a722b2171c890914a8257372c6e3812b227a3712095c0191b89044e01c9452820b01dc6c58d8e820311d4376867b034e08cc10881e10dce09ec3c78fdf105e3d62057c07521e1029608a82ff020102860098f94813b044c9a5409b8cfa452c5cc40918b6a2d0a02cc013238101564148f44809b004c82c920d1015011e22a84730951010e22f8c14804700cc926846f042e254420e40158842326a009c0150046010c048844f08820f8c1f383e5008e013442484270cb21ac402a854b098a004c45b8ea6802701540218091002a0134424844f1066111c01183e307ca109c32786e10b020f6400984b71d523a844c48ad70aae13da02ac04301220054026884900460f8c1f284270eda21342ae83e7139601540b684b10b5616c47308a7302b2278a02ac0550086024400a804d1092008c2ae89cb09a62a7202ac043012200540268849089e008c1f183e5084e110402386590d62381c009c043012200540268849089e20cc223802307c60f94213876d0cb2011c3ae844d07ce004c14180550e46132415b902f0f4207bc0394055802a0134021809110922aa2026c04d002a008c021809100aa197c3b6809b00b22aa455c84d7099e272c04f8a9c813700543ae804301220f9c1f284c5014a0bca026c015004601341f183e500a219942164059802a4aa40114047802a008c021809110821cfc02386bb254a00540118043012220fc41482f30eba01341f183e5027214f41564047802a1cfc2e9875d0046010c04885d70f7a05e435782d1062d0056011844f08820f8c1f280590136005402386b10c8a109a023c01500b2010c04883e907ca1bbc37c8624802b026c00a80590046010c048804707a2216a023c0590046010c04883d1008e008c2ae89c9159a005404d80430122214c50d84d9154d026e00a8059008e05e404d8a6f013a0a141438a47061e296204ec047013602745598059008602443e4844d07c6111c3eb93290ec63f445688aa70aa2356a04ec04701362b3402c804301221a341b3863915361f5c3b184d1154d026e02c804301221a343b086390fad005602c80430122005442387cf01361d8404e409b8086024400a882f00b21f3c4238845009a026c12f815d036609b43eb409b8086024400a882f008e2b4402c87d10f9e211c04d809d83661f5a04dc043009a11341f184470ec63f441758d5b02ea0dfa00ac059008602442278441013620e435b86b1014200540cc929a802b026c220844f00b2010c04888390d620e9404e83830ebe0ce401183e9002600541f281b50c4a32f43fc82b5205e02bc0a581050099028604d8441089e0164021809110721ac41d2809d070620ec3af83390046013422683e907c60f946ae80a1036a18943fc902f015e14fc75b8411020b05fc1888f6104e1028602c80430122026c41c83a507060ce4023804d07d20f9c5678a4701420c3419683191fea278452c817f1e9a02bc13840a1808e2b3402180911022016404d8839074a291c8e4895b11560b3c567872b0519027602c868d008e008c021809110220fa41f3862f0bde)) (q (ReplayFast.packedGroup 6 0x6b437987fd0cce1b8c3b891aa835b39042dd886723de0b8208ec4750cf61bb488d86c3229612543d18bb081d703ac07bc01d1c0d03ae8958012819f004c71480cf00ee079c013912b003a38042fc842501d5033e0098e2900760714067925501ed04160688be881ef1a346be8d0d00fa007470085f918c606fc11e8fe722c6203c1c38102819f11d471490351a1a38ac33d86ed04ce380488d805ba29640c4361401fa73a23fc7c488fb11d223f446f859f0042033c00c92b326fa0fc401e84a1003d004e22f803b00b6096c2cf80f70026041408e87ef258223ec1428e311bc235fc2fc8f1103ce3edc6f9411d9c76024c6c241058026167c22f83dd007204143f7866f27f601f408e82811765047603e859f038a38c46898de11b6e17e478880871be616d49db808319ca2c9c5a184a7095e1c9c633866302061e22082c2f51c75004e346845f07ba071416c87ef051a33dc7018dd922064fec7888d771b5e37ac7f093f50026410207bc03b04b6167c02d81c5020a0fac165829b05aa06b43f785f9023a03dc6c1411da286446c03e935102390b567188e33228635fa14dce3f05363612165c1050076096c2cf805b08be00849ce88fb11fe23a4485927326fa181416587ef0c1a3ba416a42d7839a49b216ac03900fa1d6c1f581c51c6238cc6898d0f0bf2446c24a84a7095e16d48ac8b43167e034425a85c70df2176c27487271c6e247c3b3877d10c50b2e7748e34820b071414b81cd020a0b749ba826b99960b520a4d43124e1041602d82970076096c22f83dd00724e7447e88fb11be23a4939875b02921fbc03e82cb09da12ec1358d151c0a10ac0fc92b3133a1ce40824297852e381a135c1c5039a09ac67b82d5a57a42cc10581a5070a068416f9079005e07a2135c03904d50b2e27e8e0284b7016c01d8e291c5a389c12d868d051a38042fc910305ad096e7148e2b05aa38048a191031af90956165801c83f300649c941498292096c9ce414989fa3af208ec5b525d1016e22f83dd007607e412a805b1c7600149fd8de31b723c4496c8df480b700ec12a859f03f211cc22f83dd05d617e417b800527f64b044818947029204746b98dab084a009c0f381470a160ffc02d8d1f27320c0a08ec03b000a17e478880f700fa35bc6ba82ff02390c0e2bf82172835052622f83dd27f600140e2803900fa474400285f90606339c6d5935902920c3e83c8102860750742398f111b5a318c0a39443037e01c40f781a085ef17e417a80f71b0906be09481ae85eb4e7447f8f8901a200fc91981bf08be379c78882f3a84237e2175c68d08be0f7416c828d000a4fec6ec8daf1e220b6e96c8dea85b3167c704939d003a227447e88fb11fe090c6c288df11d23e24067425583f21a3401d8e291c5a0a3470085f904aa0b5e6be80f7884a009c07b42558d1a0a3470085f9000a343423981c5007201f48e88c63037e09540d182952346410403841f98076071416b81f905b20b6c0d6ce391a3606b46c042db80760b6c0498d8285b7167c239845f2286446c24a91fd11fa4044a008d6f0a16513216cc1f900760b5c2cf8473038a00e49ce88fd20220b6416d94531c710b6e3f7939d120a222c47e90110bf20b6c6f2941d1bee0b9e087907c85b7167c239911b092a500416d810f0a4213aca2642db838a446c22b8473094e12bc16d81470a163f5410e42db962636b216ccd2b1c7e446c24a84a7095e50048ac8dbd0a16452a0fcc03b05b207e47038e0526ea35da0fcc1c503f20b6c16ecd1b02fe360216dc2db0fde4dd413542dba6ea361216cc03909fa382470387ef1c0a17cc67b81c500fa4744859820b21ce410216bc473038a38a46868e2b0be60b5470084572286446c6be900911f623a49be82d18c0a129c257915905a10b567148e2b09fa4dd46be42778f662efc13b42d18b8e448407c42cf88ea0742165c243019d05e60bc8d82858f16ac38242b5a6261b12156c50502710a7622c8e35043e0a746de42a98b920a9e34082a3841a4e4214ecc8725ea412a14dce3b2286382214bce3f051b1fbc00e41f9913a07e400e426584ca37a41ce8dd6851713fc23980f8850b13b448684b8850741fc78d8900850316d44d242778f663fc2139c7590eb6101a138c7e3232909b61cc894e83f31fbc6d240cf80420064626937d007a033c1f840e188ae07ec275914317ce07e480781312181017e06c82c501c2017a135c3eb085200ec03e82670b3e2c9c2dd82698df22caa133c4fd1af909961cc916a84c701748f3410588ba23d205ec01718ee236a01dcdc7017a495401d8105017900a62f68edd03a1004e009802884c3004c597400d8026003212cc0130d41095e0098c34843b004c6694211802622c2107c01318b502de00980b683f7004c78b40c78026031a0fcc01322f507d6009944883d3004c9f141e380264f720e9c013235d07460099004839f004c8ba41c180263ef20dac0130f21069e0099234832f004c8de413980263c6207cc01308a5005e00980168127009c04940f783ce03ae1ff80eb00b5024e009842503ce016c2fc809307fd03ae0098092817b004c05e8475007635c401381a701d61154343823d1fd640147f38b0301f103ae009803b1ae202f44b788fd10e6009c343823d1fd63f9c00b8b0302520bc403f80f720da03ac6d44113808e) (q (ReplayFast.packedGroup 6 0x3e1c1ee85490baa0b846db93af1be5071e91888fd1f0e35f46b985490baa35bc9d78d74822700747158e070226360c0a2c42516fd044e2fc845f004225bc47e88fb202223a493984b3022611cc09f8597283a3cec6fb8dbb09e6043497585211c8212542d791d5201d044e47482ca81c70194201803b01c6044c03b81c71b0225bc19581451c09071e7eb8077038d044e38180e3080600740898e05065636048b480751c620c6425b8db91676030489441138e06038c201922d022601d41a5936e822700746638ccb1b0635dc4b7866f022223f46bf8f870b5a044a071c0e307ba01dc7eb81c71c7238a42a4896d1b71071e915922d0036360c90381111afd038e1ee81c701c648b471c8e291bc625bc2a488fd1b723e1c09b85d5229a37d20e3c075004e45a43818403002e03041a5936f1c622cec5a684050971038e22f83dd1b0235f46b98d83246219bc08882df11f902ce23984ff01f204843ea938680cb02cc201803b01c60194881914f12de068622f88fb028a23a416e8e028167038c2f9806500421a3431c845f016634ac716927b097223ec0a28e3511d2382423992b108ae0b4488d40b3880600ec071806501663b2c2f9845f020a380c700927b08e604fc47d88e924e612cc79d941d04164af4340816d1dee15fa067c67f019d02ce07180650d1a02cc1948105a23a17cc10586810342198c67540b38c5e006422f896f22be2e7c05990f71f5a4e5448188fb1a0e342c306860f038e1ce44a388e90bb249cc48f84bd0976218c45a845d0fda086436440e380ca008401c84030076038c71d81051c5247cc70284b9028a38c49e984ff05aa38f2082cd1b039a00e41059109216608e411a915f1c0a4e140d28301075d038e01c840301c647cc9168c431c11038e01c845f080648b4716842f223a49ec9e48e0880cb100c01d8065020a4dd4082807500ee45a4071845908060bd471d410581c6361408281f51afd04166c09101080607342a584b70b1610dc240810512062cc46c341058b621be418193511945038e08280e322d2009c71880dd015d0416071810526ea0b8471d41059c52079c81640e3839a1a3431c826b1b010196201803b0c5e019408282eb22d201dc0138075069638d4071936f0c121c1c59485b11682109c200911b0ef24d445a784d516710bae22f8d851afe18247d2923109662b92082c0650c5e100c01d834900ee009c03a834b01c6041430482eb0e0e390c7b390a085d701d42a5845908060baa082c03b169a1c1c2d8858b168101963468639080600ec032810522d20476689817e820b18bc346863908be332c6c28d7f0c1211cc09f92312456240c47d801b128e23a4590920722ba085c7eb84b30d961b1c3f4866d0af215fc2d784430a0e14241058707264901961a48065285a38b2032c403007618bc03b80750a96161403287070641019694388ff121623ec48388e909da161422f881100ca18243058d25097212dc08e83390012157c704837b020a1e1c88d87f5092a25ec271862109c9019622f806486972e5c8164349a85a36121a3c7650c79016602c8cbc868b1234262433da10e134464e42db85b636ba19dd1691c050ce62c58b351eea1202199c0771b0904464b788fb11d2240c4a3845f0c1219bc915915d0d8a155c486407b80f60442198c687065f08f47f242eb8b1612dc175422980f208a2196c38f253108a680e925b20ee11d409b8228865700e4a31432985c23802190c5b316850446090811108110c7604783c48633117c1ee858b086e4ae423c43178b62436a188d2711c590c0e37c93cc85ef31ac4a242f59c6212dc2c582eb1c7a1c1c3f58b3b12ae2d52175c5b10f9e2cdc9a884c50a0214fa170c43705c10b7e16f8d7e85c3117c2cb847911f60f7462284b885bf3e1c13190571ade3efc6ba42dd9fd23e9216cc42519050b5e343823d08ea152c85442d5824240a2165cee91c65010623a8041050a10ba14dc6d101f10a1620090350bf21ab4807428183962f2a134c681263e052a133c6b90fa21c1a0a9c7cf1d722fda0a4c5bf23b1047694388fb11d2117c0a44105a6be4a1a075c7b3234e415a067c50901f1024e0e68bc300fa00ec214826907a6099458c401f89fa3822009c03b0026033c00f80eb24aa024a070c6f71df5024e0498de30126117c070811d1c71038622f91fd11fe242c47d890711fa404423a80931a36167c0e2867b223603848a584951c6213ac25b8ffd26ee054c27240eb803e00ec067801301d632ec70240eb820a4dd444e8e06803f033c00986bd007603ac6c0801f1c0a0b5c71c826724aa378a133c45f023b3c4494a8df4803f4e7447f8f8911f623a447e88df0b3e007c346825481d700ec067845f23fa004c92a803b0026033c075810508be01f408e8d731e22096e94a8d74823b00ec00980cf0b3e23ec474937d023a167c5a185bb281216d20d6c66d04c504762fc83eb0d7a1bcc2dd8b27167e197c33185bd168a2c1439686a512bd041692a868d08be00746ec8f1102034a546f540eb91fe242c47d88e90076033c2cf80130d7a03ac37a81e10202360c9be801f0c0a381c7d785f9088a199c8078765020903ae482888b11fe3e2447d88e911fa404401d80cf0b3e004c22f81c500fa03ac2fc811d1b06348c6f2927326fa12cc30280d126ae00fc71981bf23a2) (ReplayFast.packedGroup 6 0x544009845f23fa23ec47492b10c5e00e421788ff1f12167c03e81a10b6a4744068803f15be18d4596400b8086100c0a8801308be47f447d88e91206251c31783dd00ca039c02d870304d6002c6f38de522ba43ec2a480db042e3c0c6d5400b8806010c0a880130c5e016c381826b004e007422f91fd11fa3e1c808859f038a07ec00585b5017e2d0c641842700a2096ca1694211be509ae217807d165507ee021845f23fa240c4a388fd1f0e40442cf8151038a0f74013800b017e07ec12d90fb0a92085c68f8147029a005c66b8b4b1b59096e69581e19bf2073e345941d22fe005a005c04308be47f4482888b11f623a447e88732022167c1ee8e3f2456457400580a11b76042ca00826301e2134c33682f104da50546fb405b8806010c0a8805b002504760f0942d0239016e346862f0086054420181cf05aa361485986090cea016a0e7c04308be47f447e90110b3e05440e281e124560004938821922361254a0081ce843333dc0bf40e78fde0cca032c04308060544009845f00ca16d407380430b3e18bc0a88403017a0686217807d164d039e03b825a80cb44ac021845f04b6117c201804302a2004c8fe88fb11d209cc47e90110b3e0f7410c91fd11fa240c7d3854b120a222c7c390110b3e054416e80bf00ca0b6c073810b09e6098ca1f85230ce219cc349868f04d606843fe94010d7a127424b886310e222a44bc828f0fe60b7c14c81271fee06745f542df989e315462b8b0f009e21245bd84df18b10b6e8c182da85bb009c94a8feb136e37da16dd2951b59096e895925504b6360c7888d7285a3009c00b807f230603b494a8db5025241b48d29016843301dc8c1912b252a36ac6f281ad1bad07ee704854905b50786695817e839f009c0bf8017010e335a0e4c7b10b9e1a5a0d0c1c9073e094a05ec027017a03b2032d29519d1016e03e842b1651010e021925500c9010e0e7805b0086100c01d896f11f623a49ab81a0839f073c346805b00ca100c0f0803a839f019402d912b01ed071e20191dc80d316c479e405b8086100c8ee805b03c6331a02dc0650086100c01d916508aa332c020402988ea00a2021c04300b61a34034801d1c0101a6021805b0d1a117c201803b00ca01a401084b908b649ec8af88fb1c0623a495886050d0e073c0e340698d1a078202dc04301ee44ac032404380b6008402185f900ca100c01d84b900d2389c5cf86051e76038e34381c680d3117c93d88fb11d24ac4032840300761814071823d0d0e11d437586e516421d7c4028069005e0c3a071c475216d016e0218065080600ec22f82dd01c6165c93d88fd20223e1c02d80e3028a332c66392951aea03ac0d6849525f235ba02dd0350c720b4423a81450cf61bb488d8ccb00b5010e20181fb007210bc01080650076117c10c8e291a1a34246ef81cb12de010c23a9103120623ec47f86051c4e21744748f89027e49cc01f84b309b218fc2e4906505d60ffa10cc403007210bc88e802107d6019401d845f05be0b846718ce7008625bc23a91030c0a23f447d8de1043223a409f85c924e641941ff84b305d7110c22284a7095e15fc2e3904c85c3100c01c842f223a01945cf860505c2440c1988e3085c3100c01d83eb007210bc88e82df08be25bc47d88e924e623fc7c481cb007e2e7c47e8f872022181403286870b2e440c26980eb065e4a546f942df8042117c1ee8e391a3a34846f281cb12de010c2cb910311fa240c47d88ff0c0e38cc79d901110ba23a47c48dbb24e600fc2798263096a1364269851f0c7e1e0439988f70bbd0b56217911d1b0507ee03284030076038c0fd82d505bb338c673930d1ae50b56201803b00ca038c22f847b11fa45947c39011085e165c94a8d750932245407541fb880600ec032863905a225bc82381fa85a3360c691930c83f719ec22b911d0bfe446c217849503f61e8c35886b90dde085416887af19de4c32168cd2f261907ee22b85970a3e13ac0fd42cb8b0a47a2135d2951bf508667c392951fee375c0ff902083c300746798cf7261a35da071cd0d1a12038a0e3c4751f6503d6287912481c74c346be40afa4de38d2032c0e300ca07842018279007501960718065015e03d400e91971c1103d603280af01c6100c01d8e2d08be38fc93d88fd2022165c00e8e090bf205146c291031c6a3cec6de80f5035b13cc87140e3815e100c01d896f01c606b47168403066601dc88191db034106b607180af12de23f4201803b08be0f744b682271b7a06b485640e3815e019400e8e091bce1c0c4b788ff1f1223ec47484030076038c8b480751c6a12dc59d8113841e132a071ce3b08be100c6c2842f039649cc60c803f1e0a136464640af880600ec0718fc501c60194201803b0226007420181c7043235dc8b4802700ea0cec0579427096e162c59d8965166d086600e81c7246223ec474811308be49cc2598fa526ae380a0e3d1970227044c00e83dd246223f47c381c71c0237642a485d51b5e4ebc6f541c7828a044c91888fb11d2117c1ee8403038e49cc10c8ddf0a9236ac79d80da8433044c91888fb11d2117c1ee81c724e612cc2fc88fd1f0e0864239813f04d6507479d8df11b6a080402e92ab23ae38bc27585af0aed09ae91888fd1f0e0f742a485d51e7650746d6421987ba044c0e3923111f623a4a20923111fa))))) (q (q (q (ReplayFast.packedGroup 6 0x20645aa42c7a7aa227a0d5c4752375032600d80c881071a040d5400f801e020a0a5c20b029509a622c8268853b119c5f8417f83c605fa0edc1db058d0a1e143829c845342bc11442e188b22cca0b6c45102d9077e17281de85bf078c98642dd8a0e466216dc73d1e290236283808c85ab0cfc9e042d188aa12a2163c12508150b068958fe4801b145400642b194fe1a22046c08d0981011604c8045002d01861638061002d07b615882c103d90b1e04492ce856b00ec734429d8f3e12443934297857a1c6c68192bc8333066414b829d1dae39ba140ccb3050232d20ccc1991d3e39d214ec5950b0e39b214bc5a91cf6164473b428f96a22d544098b52851b32dc65a881718dd09e613c8b1c8503204c65b4279863e2c3201ac037006909de5ad8433179909d60439349230d09ce3b193d084b711b412d940a82c7058c6f7425b871e0e2c3734255841606920b1c1631c35091689680fe844732dc659881b18dd00d69d2803520b506667728198835f06bc943421f902216ca10cc033249a44c403e42118066158a107c571083907ee259855e83e32cf403641dd9c3e1da471241bd9f56503a0d7c8fd20220b2a0d5c20b27ca1aca0b1c10d1b6504763d19277248d045e79492e082230e8c2d0816281eb0e8c2d08c6e81df144407c40e181c237ba073c8db002d038613290011ca9036e89280f50886463c24590c707f903262ff8457020a0ff2061c3bf00b3089c112827904464fac0ee844b221d012e762901d24b641dc00880c32155011e3e38727058a0bf41b14043804e028200fc085002d006e88e820b03b24e1402580a0801702640d1400180360004005840301dd006e000800b0806032400f801b0cde016434680010016117c3819231120623ec4a388e90086378c304811122ba1b146f084b30fd213fc23985750b562fe46f4876917c6404a021c01f003648c448188fd1f0e100c021815100b21a34381826b0016000480980270cde11540e284030b9247dc34c81ff0402011c68d8df51fc21a2c00b90c7094602341fd8bd525fe410402881bc808f21744a390fb048a045a00fc0010016100c064804300b2006c346800100160544201870304d6404c01380590086402447d89071a56002c000840102a207142f68edd002e007c71a821f014236f200fcd2b08aa100423980890439006e00080590016010c0a8840300361fbc03b84f11c7d006e02c800b008605440e284030036007c804890311f6217447480c91a4611542018e390e0618248b8915d1c6613fc23980471f26403c31285c90679024e082842e803f448c005401b801601648918e3e8003038402c804307ba000400f8e091c0619bc9aa88fb07de36bc25c801b0141007e34680590086054422f828d003a38d4073859326aa3d1c06d400181c201640218151052e0004701804302a2071488182191aed000602c804301c2007c02c804302a20a5c000862f08064dd4049400192de23ec4748001023a06ac71893571b0106ae4b788fb11d2310c8ae84b71afd0476021805902a2071408e8d1b02fd00064b788fb120e0164005804302a2117c71a84b9053a00047dd417988b24e32070c0e10d1a05e402c800b00860544201801f06ea007480485a5120624147d3888b276236bc0d5842900fa2c9c1638b2a8357079ca108deb125e06bca0741a1895a46a20bcc0590016010c0a880e10d1a06840bc85ab0806109c38081510342007c1ba801d1c161da41d18c8d1e5a31920d0ce3b051a38120bcc0e1001613fc02c804312de240c47d894711d21a340a8845f08e605e47048f4701ce00720bcc6090cde0ad48ae40e180b2002c021815103ea0a5a00fc1510fde007c07340c99132476a02cc04302a2002c02c80e124aa115406440e1801630cc02cd25500b1036e47e88fb11fe237c4748f8904a9016606d80590016010c0a881c508be11ec47d88e9120e329c7028cf71c06060c9ab821f1aee36bc043888881b7495406d80592256002c021845f06ea11ec4818fa7252a11c40a8801d04424ec47028cf71bd64aec0c1892f037e085c0d586871fce0a548c081a281072d249db808303e1036e895800b008603dc703807709fa05e202cd25500b1016e2558edd23d64962020c45500810166005805b08aa0164021815101934a5405e807d22c1019625582571891016e895801d00b2010c0a880f71c0637649aa89031f4e4a546f58281017a35da02cc471001613fc0e8912b0016111422a80f712de240c7d388fd10e618bc895800b00860544201801d1bb24ec46d792951bd624bc1408109042e35dc4078fe5004e04a402c807f234a3f9a015c501259d004e14c8687041250547f08b0325aa0be48d5821100562d2c05b820f0191002e201804302a2004c0e2800b1a1a169402d8e2d0fde50b42408ddf1c4e240c4829177128e222c6be8027002e05fc71590fb042e347c0948147029a36d4a078b4b1be1016e021800b0b4a100c0a880130c5e016c6be842f004245dc6ef823309722e7c713860501c216ec96580651905016e021800b0b4a054424080bd11fa21cc0a882d08017100c0218151002618bc22f859f23fa23f447d88ff20223e1c4748f89001600e491692b1085e016c00f911d01a238fc01f81bf0c6609dc179405ba4aa016a032c275182e18cc31a8c7f1902321202dc0430806) (ReplayFast.packedGroup 6 0x10e406641b3818e06cc2da9351051a160ca148e0c836716d40a280c70366160c70684b71932328ca1384c509962e7438b82af09be1de465941b3804e16d40d982c885fb4f8400b42eb89da160c3d9851e828b06140a2409180fa0242051cf4101450ba633789af235905162fc82e9028a031c6bd8d011a0a38342329357096e23ac47791db2022246470d84ed0b061584094941d1bde1ecc0d6851f1b6612548c790d685d30514063807d1b92476c2da858f16850b663439163047a25a4017880f27d23f9a146c5b5059105160a2828c859339b4763858f28510a3644c828d1cda109406385b50b1e320a146c0c70b0616d416c40c79bc2031c71940fb81f6005a063ce1d051a000416482e91c22031c2378033002e3db420e86051c6e35fc16681cb27f238d423d866f120623fc4a3885d1f1219343628afb042e1fa461292c70fce495a12dc46f00661a1c4a282cd03a2096c82c42e9851a38c2166d295128a08f47f590170ff244c418542c99c3a031c00081d71c210aae3438bfc851f10840168e4f1eda416c90f8417087e419432380dd238506ce7b68016818f08c470e828d018e373471891771afd031e70e81b3002b10840638014851b08c40c281b31c3909ee2da88c11685097e21185e28463007470141b3800238420c2c41f0259031e06388f882eb0c34659822306a60d3419f8175030a2f846298c6118162e741668731059106664088cb502b206644098f2d196505664088cb710d63da40ac419990220a340acc2ab1821052e09490fc81eb0a3c70e828f000203d40a58505231638420a5c0f508b2052c5f780f5823a056440885b705d216a407a92d1065d03d608e88110b6e0ba42d48159065e04740ac88110b6e0ba42d4912b051e38d455b8463038a37847138d131b6e0e8c07a9223021600045a183030bfa23f45f08e1100fa0ed41318353262211bc7ff866d0d7e1acc0d991b71e4a32c20acc28f1c3a0564147912b0332380c71a80872742172423180011c222f4c7278d7e83330a3c08e912b1b9a06646f98e35046204246db423188c637cc1ce85a900ee35fc23c8905111640aa0cccbef02b30ba408e88110b6e066414781591be60e7463782eb16850566895811d102206642db823105d2084c13d811917c21fa440885b703322d0c0ac825f257d05664088c6f051a088c0ac8f8517390ba608e828f1b9908c608e88110b6e066414782310bce049c5f04231a25604741478dcd102206641098e1d1c6a118c7018e271b6e042c27980771afe006423c939511fa17248088230851f0ba408e828f05fa442418f8bef102209943f58595225616e418142fd851e165408e88110b6e0bf4884832e85fb0ba4147811d102216dc895831f0fd616541878cb684f720441818cb707223da49968c111a3209ea147c2e9023a20448958e730fd60bf41478bef07a603841988c74851f04741748811225639cc3f582fd0b1a081c22c828e85fb20442db8199225639cc3f58303196e203488b8f69265a318465a831526f237ba179d1b3100e1e6407c42e98632164408e912b0642116417e93551206246c179824307461644408912b0b722044181832f18de1fa43ed8d11050236f4174812f07aa0e0460542f38f1a1e8c17943298faa03e2190c3190486164408e8811225616dc1908b430fd601f4695817e86330c648958de708c21644000847d03f6376a18cc11d06320cac1998329102244ac3f585b906410cce89582fd85fa374a190c59110220c82147d12b051d0cae08e8811225616e4195432988b244ac19993a303f10c662c8811d102244ac2db832b06320ca46f3432f87a6099463743198b2220441948318865716444088e0906531fac190431986661184188c019062107ee23780330fd611842c881fa85fb1fac2308591007600cc237847d03f723ec0fd921d120e085c3028f9b0aca1072147caef2849047608e894b023a0cbc5f7811d823a0bf434686391a264b44892844908864bc208ec2fd1c3a0bf4895811d1c4e38d46f985e7051e36da176c10d051f13cc975411d85fa20448958e271c6a1a0410681b3101a42cc1068bbd0d0206cc6db84f30b3a344c34686390002488c70888fd0066404408f806103d242c408e942105da0a3a17ec31912960bf218cc2fd08b2052c5f782fd86560ca417e8def07360c643f5881122563e8c2d9830285fb0ca418c88111f461fac17e4331a22e4af2197c45902950cae19491091bb90bf68958681041a06cc40682fc865320448958329101a21ac7b4932d00d604f47cd926308523234647882118c90ca618c85910fd632dc197832906550cbe2c8803308de4b1c10b848103f711bc019859108d21fac48188fb243a251c48386052126107421d81fa865710a4648406b80ea01aa194c07516a901ae406932d027a01aa190c303196e0e447b4926318210c6618c831fa256388a030d0b30d160184a0e4319a2560c7c704832108b234ac346863900020c6470b43219a5638b4969817f1b090c7e5f7912b0b2238244088e2d25a6361403a8320863311bc978430f901a4cb49bc4303996e21ac63742fd8b6632da111c22305fa209440e8cc085fb088c63a881918e109e613c8b0885f33e842d9822285eb2c1c58e824916150bce340820b0d6d0bae12f90b28557203440382ab0e261dd2172cb4316a2)) (q (ReplayFast.packedGroup 6 0x339c0e7409192d600cc9ea81ce80d301a4007806f8002376a034c00f1bb90116007896b1bd2031c6eb801d1bba0114034807d1b82339c6b9806f03fe03445718c67250a409405b82c5052a09e2037c5930002376c2308dd701a211e4482888b1d9249340948b09209205940f78313162901a60008dd9002a376a022c0451bb225ac673806880c71d8420d40459bae01146ee84611b820a0c6ef40459bba25ac2308dd70002339c6ef8ddb1bb213b43d9858508fa057447e81070aa6404428f84952192035c13a918f1989003e022801d1c0e034c00e8091008a031c037806300fa000404f80f11b8a35dc6fe846f00663b240688ae30172003c0f8409fa61200046e28deb1bfa4d541cc80e72499018e00e8091008a03bc70587d30b620f0c42b8eb9016a4a8c3a1823702464a5488b835f013e063c0ca84a500c614da077c01d008a382c0778045003a01bc06380910b620bdc7048daf09f201742c58ab709ed03be4a5809081a701bc00e80450002034c07781c501e203da081c1c501ef0a6401382091fc2005c96a8cd481e34f546a940d380de031c230801d0122011407780d30b1611f4482888b1bd636bca0f8dc481a7071400085051bfa4f5408d8fef010e33140a180d31fb903be022801d00de000404880c700ea075c18b8eaa801f021c3c4800e81cf085c98740d588ca4732048c045012203da01ec1cb0cde2434001803c812301bc048804501aa00046fe40d580de031c04880012362383a048c01d012201bc06380451c024a1c47d858501aa02f4704866f0b6a2adc55a93ac81ab33dc4bb80751c1226b41744091803a01bc0638461008a116c7058e01250e23ec048807d1b8a26b478882e91bd60b647044091a50e23fc7c488fd1f0e23ec2768d7704b6382433785d5121a000c6f583c304124ebc6d787a9144e29c4125803c80df05f4022c09100de0114051c0011c29024604891b9014602a603e846f00663b2461080e68147024485a804500de024431c80c72512240c42e93d508de00cc00b8f6d083a18140348ee71b4e072c8f64091802a0614037804501460244063846108fa23f44398e2b006637dc6c18e390396028400b8dbb00fe0434078815d06360c547ec40a380664f540378639039d0246022858b018d000e0018007275901be02280c700de0244051803b0002071406a80bd1c2e19bc9a792b5040202a206ac03b000207142308e0f1e2202a66f6802719fe073a051c01500dd0246063804500de0a3c0008e190002162c94488fb19fe01d416f89ad1686385c2d882e91c1d01be022809100fa09ec8ed807d04f642d48098455080201ba048c045012200040638d871c3206149448e3d11fe072c7c4803f0196028c80984ab024250440568dfb033a066c1008c0c81474a2447d89070b16000470c84611c5e16cc2768ab5156e475c1088e428123024402280c70002061405191db1c1d028e94488fd202217e4051928911f6000467d8cff015226b41748e1705ae06ac11e865107920bd2054c0a9251223f47c3800119f633fc0c0817701aa385c2ea80dfa83a37b206ac475030640d416b9295059a251417b8651002200bc0d187ff10060912054c4ed251223f42c5800119fe2ad455b904f09ee19b470b847505ae25a416686510205028e1ff8a8b1512322424a93ad0d1e0b2a048c045018e024421780011af2384c0e5858b16563064641818706023c145c184cb191a136463d4091814602a409693d508de00cc0b392c901224b1c0508017046a07a411c8f6d01be052420e83f30b8a03bc93040a9808a031c0548d7d1c523434684858b03962ad455b8c2917760c0413a8db509f2475c0488e2c8153118406a847b11fe3e2447e8f87202216142768ab5156e475c47a93d508de00cc0b38113015202446c241138cda1a443498caf196a0fd41fb81b501f246342488016815300cc0548091002e38ec6fc8f6d039603ac65184d3007d03562c58c82815308246204045808a3882048c46d00660b32022c045012234047128d0500d1028e0b393d500d101160638091008a028c7128def1c361ecc276846f0066160c16680a11c46058c80385d481474f540198167039d014e7b680a3015501160638145008a387c0298def040202a40e58e1b0f6610bc6478c19083240cc7828af88153031c0a280451b3210bc25b811318f5014e70f842f00a6072c60c8301099606cc63d40539b3212dc14c8c7b26a23db4a1380a8808b024414780c7028a0244135811300a6404c7068145018e0244135811300a6035425b8b3b008a4a0a06ac0dd1c1a00e40a884b7051a2e5464a82e309ba314465185b3109a20fc06a8c6d064632b2029c3f70c02014c16482db04024bea16dcc3d1872134c5b8804f16110b2606e819d05923c8c3bc83c904120c0a06acb95192a314463680d505b50c0e6f78e0d096e2e5464a8c5118da13741918ca3107e32b2029c0531e7e0b261468e0c816b16c43e980b4851b12dc5ca8cab09be3252135d01f012106ce25b8e0c8123051406381b3051a09ac255809084d701f4048840108aa2e4c037c5ed27aa11bc019806f02ce005c76e8f6d01f21b6c20e409184d60242146c1b3237206cc21080c70b6a320c135c58f0b0639b20d9c14504d606cc25581b3018e383425b8dc9004e11541fd81131676013c05094111b66) (q (ReplayFast.packedGroup 6 0x2b442b40099c0238240ac8dc50fde00146fe8e0708b205040b48e030b2612040fd8e0b0f9e1bf4004416988b211bc27f87e101f21b6c2e28f9b1b8a3f34218928501a22e020a0ce0902b237140028e070fde05046fe415980f2089c78693a91bfa440c70141418df64e3c103868101ea0b84705411d800606048ed92331c1e38b4714910925be23c44a38fd70fde0084715811d0cde43ec14e82172752389c2a691fb00ba25b46da4023a53e008a08ac1d5080213fc22a93d508de00cc11392f704060b440cf81971f2624c40a3830b06820d0c05440ff8066089c97b90af05fa24c207ecfd105a1004627f845508d60b4410e84bf00220b7202ac5ad09fe115423582d1032e08749c4853f097e048c3ef8577245205040b4805512a902d6235841f082a107c22a846b05a20fea031c76300c502b688b93470fa20d82054c547087a09cc76e40a588aa12ac825409b8b1638ca04bc58b1f69014e9b481d88007000c029806e80b307ec7f9405380a6000c6ec405380060164472805280b3014c0198fcb00a6016464d823d012311bc019924d1f36446409d816f03290166029823d00a644ac237803327aa25ac10c924d1f3644643f3813b02de065413e92911f3a016414980ad07e6129c25790cf239606d405a408b9bce07ec6f0405380a602442fa841f11f2181403e808b2499024602985f5083e23e43028033030a2c84045c21719c2240c4a38de70c9a379202cd19f1bae40446f08dab1bca16140d6405380a64da4045805900664f544b5807d01221c0c0e785130aa6049c57840919d9211bc01993d50a2625ac2a1809b0ace005c0cc80970aa62bb2045c05301510166289805880a7066c045805301221a343818dd70f66165c67080a511f616bc6f38dab156e1ea2029c68d0e06144c4b5809f102216743d580a5102211bc01993d5023e03f499685b302b232d499982f907620eec16a834d18c2014c3c5841d02ea06e488740fd902211bc0198f9b0fce4b1c09e8cb5101a4ccc17c40a58a26154c3f18cb525922fca045c19b1e761a343818513013e20442ce87ab033a1f8c08a846f006644c409b82ff014a03f4287808b0fba03fc38a9260833b20442d98cb483374da40ec8de48333115c340820d289a48648e78266832b3db458084c6831f07ec04f40ff88de00cc20e8f6d098e143407f40598b3e395a00fc2170611000e00f8003031e000492a8d9f00b200ec00294651b3901664b59095077e01e46678058831f060400f418b9b0600146b84187928e240c960415da4aa3612086cd831afe35bc3d9810d02b90046008841c80131a049de4003803e000c0c0800882ef3dd40bb40ef8f3a03ba0c1d287120623ec4a38907004612cc0bb409b88ae033c2a1809b219d0606113803327aa005c04482b082cb1c7487040af894e466a024c2070d0217fc8598ceb04ba429a004c009000a00ec84a896b0012001401d92330cde144c0578049044e081495f81651c623ed408e404980420efc03c8473027e4ea40248217045e41bc304818082cb0f742c293ad023a01746dc40af8012001401d83bf061a48cc33784630d7a384c67c8cfd085e165c78488fd1f0e07240578263251636c2057c68d07c20f7c5458a8114c61c04421881115220a843d390c4801302bc004910902c9060668d818c82cb38e42cb811c815f0024a298e14801302bc004414580ba2e8a057d0f51fae1fbc11393a9220638ca004d0f51c29000e057925502ca374c2cf80031c6a03447cc890502fa0cda001cdd308c249d400188e1001205120bec107021641146de4165a4aa000470b40af82ca42bc05791031c2d05de2308585271505964b5831d0451051693d88e123a623f20a1c1e50e4d047696f91f12581045e37a8619041e1b8a089c005215e362200fc01f24aa382484a8dc5000a4424703401f92d60004a10822501e24f9c017801e81df1e7c07c40b990221bcc022406b8402388200dc06b0172006a073c0011c1d006e8b2807500d6006c38140dd88d6065a06bc0c1002d01d60eb807500d603740139303084e45ca069c7b30a5e415a063d0191bd902e6013807501ba4c0a05bc70922561c1a035c06b003601ac05b9169023901ae0638981016e02e403580c71022035c03a811716a200043b48ed281733884035c06b016e031c05c881111322fe44c0807500022d443b48e1280d702dc06380b9102222645fc916900d634140ee8e1d05be33043f58e2280d71d7c16f806a8173031c03a90ef016e204406380d700ea045c06980b900022d443b48e8c81a7031c05b88110172035c06987a3022e02dc40880d70b4645a42d9819905021d7c16f40d3816e01d406980b90b4602dc40880c701ae045c104868b004e45a48b185b300d6066411187dd069a18040d240d7884a035a069c0b710221f8c5a980b710221f8c05c80c701a6108464740d3800220443f185a3196a062c639839b1bd902e605b80b90f56386a05cc0b900ea02dc063881116a6082434587dd0c561c4406940b980ea02e206bc1e70bf2434a05cc0b9016d034e38b871516ad031e0be8001113a02dc0eb88111aa601d48b482df1d4601ac9cf8ea8817320441388dee816f45a404f801b00ad011600780450375027e00780451bc901a60929178808b0114007896b00d2007404f8dd8816b1e7c1af409f8066) (ReplayFast.packedGroup 6 0x318c6e88055001e432a02ac45508de00d4001824324d20b4427f80dd0b5a1ee402a82390a7e1f2c4044061806611bc008800d006a000c1218e2b002e0184719928709da23f40078873047a3fac10c8129012a36ea030c00d1c5600cc01a8003002238e40e58d23009618e412192690b2e085c11e84811c7e318c47e890308c637448088fa70742094479d81cf1b7637dc27983271a51003e71982430e06003c71f4053806a000c12184550175012e025800d80a6003201fd2bd01f60762006d12b002211bc019800d00da04a40418035007e380c700811b09662c5a006c46f006a33dc8958011001a00d40018011007e380c70281cb2256382467b86391c0248c447e890320223e9c030912b006a382423180031bd642cc10b83a104a20c9c192815e807f00d40018e05039644ac70484630486152c9c787e124d23804302821724620e8447e890311fe40447d3894710ba3e2412886cb0d8e18ec31e803f06de10ec33b881b0fee25e4499934509be04aa041c46f01d210c4056400d801a0452008c0110e160044618804b806a381a007c1fb001d004601a8011225624747034011806a012c00890b51c0d004602593d508de0042025c04b010600d40c28e06810718e42fa803519ee00cc2f980d4809718e4025846b006a000c1218e07083e17e41ff841524d200cc11c8c9b002e130c83c800a809700d40018243009601f42fa814b0be6082c340812720da4f940418af50df237ac70087af1c15012e79d80350be6041404186f91c1237ac7008daf05da382a01ac08b060e000402580351af1007e3d6839b0d36093c413866d003d012e04583070095022e055808b0225046e0bb9286801b00343f040ada7aa11bc47c800d841a0a9c0068bbd2229026e859809b01a9022e0458001003244ac70b846324622f4c47f85c91f12000467f868d0c72082c89a80d48117047408d80ad011644ac71a81231ba60aa40fc4123a2564fe43ed801902462f4c7d685c9092a19ac151411d83ea022a08dc08b022b11bc074d2bd216604e41c29138815b11bc9ea804b08c62f4c2e4808b04861a041058011229102ae01993d50d1a18e485980d522560fac04dc5f31e4a1f82045c08b22563374716408b88c62f4c2e4803327aa1a3431c80d480b3082c95e90b3227609545de8385075d00d608d809b0116012c01a80ad015635fc6b8912b1b0a332c10980591b0e1bf40ed40ad806a046c04d808b0096000c05585b51ae235f424d8d7f225636141098059035e3ff46c387a3020e0f0437e80ac806b046c04d808b0096000c4b58143271e047423583eb27aa00cc973940d04663bd408a843119364b0c01a83b9024a0a4c074414b828e3b220a1c04b0236000c04591091afa165c1f5845b023a11ac045800307d600cc1198ef5022a10c43f08c9b0ade12fc3ec80f90d9a320a08dc11b0096044a08dd0af0115044e0008d7881ff14fc3e5821c8137026c045804b221202ae6c18d71000a057204dd095011735cc025c04b0006007402580011bb6012c07f809b0006022c03e80ab1d9200cc237912b07d637a407a87070dd2031415681f081573b24019846f27aa03fc04d800307d625ac3e78113015607c2089c4590a0a046c1948c86815711bc89582bf018a3bac3408c9b08620eac0ad408b809644ac6f3804b225603fc055809b00060064089808b1bd1044e2d887cf1f7608ea07fc1f5013503568598255052a07a2055c46308c23a4204dc09b2256012c00180191bbe1dbc6f3409b80960074001404ba212044c001896b0156012c0008159015603fa025c0ff00760f6c025894b1c6638546dd80d5013613e40a5901c81ab252c7198e151b7638fc02e84f9086e0352025c0ff007604847e2804b08c2162c8818142809701e47188e111a2644140258e3482872bf470940ab815600040a181599c2a000400292551c2d050e4b581d502264ec40a140e98ad615c425f80e90f8e1b9c13783648157044c4b593b1015600ec0ea8143844e080ca1091e325ed02ae27f80791f4a04fc94b85ad244e048408b91d1240e03040c88ae7036e02aa08bc0792751045623a82330066045c7cd4113a4aa000c0898115221200643b78e3e822b4424715411392d6044c0008e1719fe0014061803a8227000c00c81131c5a0c4421a93f9252e374c0be8910822700641ed84630cde001491888fb24e2372c94b91f51c4e0fbc6da4029880211b422a868703a2140c08940098d1608240a192fe800700240018dd88023082c95e8139001a05b418291388007002400180110802045423a845512d600046a282850052425a08ac455123a02ea032c45500c902ee0198687047a458c1678feb00fa02ec05b817280230024037896b0012000c0b490b5022a00440ac4169a16a4f542ff911b2402082c8a441599d261c0c7478141831e48c208ac009000642d43468703022a027c6f3808b811648c208ac0090006004685a93d508de10044b584ff24d2496436d8010800700240018dde8227140476e90c72199012609193888013002402481130002364a089c009009249546ca81131b2d012600180090092476c08a40c380f2030c84a41158002366a024c96b0012000c024811501fd04760c58d848093495408e80491b4104766d18005215e3632004d2550011010667f80408013000c08e8008815b)))) (q (q (ReplayFast.packedGroup 6 0x1c70b40098002001c0648007000601dc00484630017000c00d803b1bb637b47888e1480130004003800302c233fc07b4007800e00540014007800e000c210802d08d6105c25f800f038a018c0084007801e000c0e28007084200b4235841709863f240118063001200d43818017190615ac7cd8f250c36002c1ff4035a36e000a011c0770005004622b80cf1985003e4c08002801b0fe43a6821c8013053411c8f9a800f165c2d28dca800700d400180071aed000e00180070225000e00380090c5e003c008800300a635f2001c0090c5e003c008846f000e003401a800304861a3411e9295043204346ba4011800e35fc01a800304860034346870302823612007c0350006090c934823d0012001c01a8003048649a410b93d5006600346c2846324624a8447e8f87002235d4100800f22f9004666381ce801f18cc1d04009800e002420f8d808013001c004891d1b01002609688f90c0a001c01a8003048600346c08d85198e49a405a82171afa19342cb8186800f00d400080071bfa001c00480351c0a000c0e58cf319ee090c237800f0022008c701846108f623f443982210742085c9268f9b043201f40b581291b5e04f409d84f901c6025431190aa8047001c00480350006090c93487e10daa1b7c3dc807d0ab100460038009006a000c121800d0d1a1c0c70480110282380a008c007001200d4001800d04860042007c46f000e002401a8e050006072c00682431c02003c70480231c061184943858511fa404411083a1042e08646d781ad0201008e00380351c02022c007c007001200d47028003001a090c346800f0462004693487e1042e1814950400f89da00d4001800d08c211ec47f8f89007a23ea003c00f001210bc0008007119e383a003c00f002200d4001800122ee00ec67d8cff001200342cb8ce111fa23ec47f90111f12036c6d88007035a02ac70b401180120004709400f8022115400480350006090c05d8041002211542378033004600d400181cb00120034121868d0e06027c40882f317f2012c007821700aa09447d3890327f211ea02ac03308de059c200881108aa4f5412381b5039e1f7a025c81100fa16e417240418022002401a800308de00cc121926909fe496436d841d097e11549ea84010053059c10e4011802200a404b848112063e9c42e80410442008c01a8003039611bc019800904860934129821707223e6c10c92c70d0e4a540fe80e305563bdc8b68605016e0d1c42a4041806a000c008824311c900a6020801188de00cc01a80030046072c004800d04861a343818029025a025c04f801110222eec79485b3101a012c5a1807d03be06c4007402982ce4f540198023006a000c0e5800d048649a410b80291c5a118c1d08201039e37c2014c0350006090c934821719c2003401a8003004600a4100816727aa00cc0f0802311fe3e2447d88fd0066005c0b393d5000e073c0438dac808300d40414029806a000c0e580b8804700240148455006a000c12180bb0012345c01493d5004600d4001800d04861a343818e3b00aa05047184029801238a49ea846f006600d4001800d048633842cb88fd202200a471d823d252a08646fa81ad1b7100a601a8003001a338447e8f870012345c2ea81cf1be9008e02081c5006a000c121807d00664f540498029002e00343468009006a000c12187031d9238ec2d280231686123c3ec40938012373a020c1c5006a000c121807d00120034346803327aa493411e870304f6052c0988af1039e049a003c463001a19bc01a800309e6098c4868007206d002600080ad001224740498cfb0081024e00080ad00122474707800d014600d40018001015a002448e82210d1a090c049801f1c3102b60048001018a385c2fc80ad2026383a062c009030a028e0518009083e23e430280350006090c934821702ce24740199383092a4a3c85a846b082a003473392a111fa38b48088f870b2e03ac0f040b9872a3382051c0090002028c707845519f633fc23985f905a2403a051c0a30002385c056c00d0cde00242fc8035000600040068ce111fa3e1c82b80de8147028c27f8471207e0022051c0011c1e088405140aba52a37b2051c0010126500c70c4093806a003467088fd1f0e000467c8cfd0c5e437c87490730ce219cc39c849728a9007e379809e801300d40008dfd001200d470486190006090c006868d044211bc049823101724a242c58e0b11fa240c7c38fa71236007c0804093806a0024045ce090107000c1218bac801300cc2378035000600343468243001201f49268ec90046085c09480c51b8a020c0f8823126aa060c4818e011f4e24bc6f58f6d24d5020e004803500060034121807d1b8a008c76480c50252118c0a5856b0b4a03446d78b43164e2b840de865501ca0a446f54009801a00d400180090d1a090c1188061008a4ecc3744009806a33cc006866f08c600cc2378003000203c41219269042e4a84918860511fa240c20e8f87128e130c25f86c90fd21ee470085d51bd6483c11a800880c3118c0fd9084801b00340518061223a00340494061806a00040068dfc807f1b6c07c400d801a360c237803300c200fca264061806a35da025c09f102216cc17c92371821004604f821f1851003e96387e70445003601a80030022003471c81cb1a46012c31c806100a6) (q (ReplayFast.packedGroup 6 0x1af45c28b908203040408684d309a22dac1258b72821b043426c8c3b0496307a086cb6704962db2080c101021a137c60d824b186d0436613824b187d04065b4824b16dd03ee03b801b0b721f4c013806d024a10f207bc00b0746021a05fc201021e042c466901b122624ec05f40f181e2036c00e40f1a4aa0002002d255000901662f9805881b744ac00040d38d1a090c0a885130fc60f4c1328b1f021902ce38f8509015e0bbc2ba40af8a121e5c07c409d8d020834990406b8e06027a02ec12108b211cc09f84ff0f723ddc7ea90291e8a0acc22c80b280030194000805d2212001604980b5000a02e202ec079048625ac84a83bf00ba04dc04e82fb0456000c0c6405da21201dc11390af022e02d405c80950cde034a000c06500ba01ac000800301e101ae0358101000101ae089800b013600040498b130b3602ec00180950026034424d801921a2238c47389091e3621b4259940126fe41ac0458023000e1ba407b4001801601ac06280930b36043c05a80b900021754337893b1f86406c78d8063021606b41789443011501ae005806b0137000c0bf406b812601ac0628399021e166c05d80950006004c03e82e701a202bc58d8883110a40447c4906b000e17c408c921126b501ae062809505ce3ec4868405d80ba026c00e811f003601ac00940d38116008c0a2806280d70a64345941d284208242fc86010bda21e40f68727219e518202ec09b00ca02e408980c5016a02ec001800b0cde017404591251e7613ac8c78063092a034a02ec00b018a175449d8f1b126a000c00d80950176017427981ad110e160c2cc802301b6018c04381cb027e01ac00340db80ca031400585d512763c6c49c8f89003602549b4808b01b613cc0d68bc701f5044e00e801281370194001801b0176044c0018095017602e400990d111ba23a404d805900464b7c0e6409b82ce4f54019809a823317c437c935b25b61b0a08ac0af2026233c8a785e9085e3b74237944c822717fc02c40d58242404c467914f085e11bc897405981aa00bc02c41118402094a086cfd31bf5042e1cc87b30669042630d819e803f204400f4105821650fc487811082031c2c080401180222ba2081cb6516be13445b04101964a0824a10941d0d1621e418081ed0bda431c2be90cf01122baa07ed39103421a7a07bc11901ed03ee2ea87b30a4903de106914681e3078c07b40e78b62039a075c20b2589030e27780c281cf1be40a940e5851205c2070c4730269037e27f80fc81bb3da440387990a7d034e2c180d2815f17ec257935a80d702bc2d780dd0e421fec84c806a81bb107c1fd906501ba47e2035c41f0c2e433c1ff4001800201aa06dc00102c5036600080e0819700040ee40c9800210e2063c0011a6503160008dee8177000468040b98002388a05ac0011c4102b60008d64815700046b140a3800234f204bc0011a7d02560008d7a812700046e4408b800236ca043c0011c49020e0008d6c810300046b3407b8002350203ac0011d0501be0008d4680cb000470d406380023872030c0011dbd015e0008e6e80ab0004750405380023aba025c0011d69011e0008d54808b0004759404180023b8a01ec0011ce900ee0008e48806f00047284035800239c2016c0011dc1008e0008e0c802b00047664013800237fa005c0011bb9001e0008e1e80073414000c0010006001c004d3d519fd001e0bf8003113a001c7038003113a002c0048007000633cc7018461002637142c993550002240c47d8dfd128e241c0168ed1084638243378c9b11f212cc302861d27e61b1c6d7821703d60b1a009c00700ae000a005c003113a000c00582430036002405e8007048600046fe80091c061c0c70480610089002e003800300ee3762004c023003a008c004800b0b2e00540098481000e23f48088f87017e37ac00080f10006006c08140158006006c0038dc48027001c6ec4011979e013c5ae400b800e3802004c011003a00240e2800b000e000c67b80130006002c0088009000e37140008dfd1da23f3424088fd12063e9c727807f10e637642388deb125e085c7f38087055636bc05b810918f9004692a800b80160044001802d08d609cc00481028017008c00540118046002400380030016004412f8ed5045a032c7e68dc51bd637642408905111609b472780871b5d004601180070e06004400e8e088023007433784630012001c7e68dc51bd6376470283990402402482188fd120609fc7ec85c91f0e251c70581bf0c66068c2e686c50b560b8ca2b400b800e000400e8dfc8013000c0038075001200b4235827300f50026001800700ea000467f807a800f001c0018009003602f400580030012006c0e280072256000401393ff1c2a108401b905b00c60052005c0030012006c00380bd0006002400d81c5001600b4210800720b6130c031803727fe004200ac4c300233b3c162400f824a0192005c00f000e0044073929500120004003912b0102002a008c0070006002400d803b0002088467f85a5038a120447e8f87017a11540d38f1d0cda41445c9400f80de002692a80078012000470b8001001e448c003400f80123854003840100460024001801b038a003c6ed9013095617b4a2d81ff018e04945a48299004a33fc06c92d5008d003e9a780068013000c8dc80078002001c70780010012) (ReplayFast.packedGroup 6 0x12240608ae7056e00bc5884029807a04fc2d7803122d2010c24f8473000213fc2008455006a12fc0144043827e16bc24f8031000235ac00980c3003900f62d7813f243600de0188000806b480ca2c40319f963fdc11e813f202e00c422187cd006e3cec017803323ca11cc071820905563bdc05b864b0afe2b9c9c1403188e607448b4845104c200dc7e580310066479400180bb006a0ff47a9823d058100d628384512132403c83290cf006a171a01bd12b23ca044a01ac61f0c2a10ba015c68101d204e4345802b05450046404814d0021006e03b801a804f11cc0674011871a01c2006c095001a03140a892950021005e0458105010d0046013801100ee00042558013000622743ed84a5095a04940e08215053231740ed801706ca213c209401788b2129425681c122b20a2c0ed80fd0fb604942a284491dba4a343c480b7013202141b1836506fa4f841de8f5a801b0254008800d013622742558012801b0c340a8802701420034009889d052e05fa006c027002e02240428011013202840e084af000211d405e808f01da08f480b8c770c360594143800d034500960878064802b00940254011802a44ac44e80110025009605b80f4802b0044009800100ee006c049889d00ee006c021805700fe07d40018063011600d41528881004a031476c8014804b1a04106802501c900d609784f90d02464c07980c905e20fb200ac01100ee01bc03a817f113900460088065002a446c03b801b252a08f40628fe705e2024c00580b50b3602fa00ac0010023058403b801b08aa2e4c1fd842500220abc15d82c3002a02dc5fc83d50802446c2f68edd006e11d492c88a5011a00d201bc2af00ee006c15d83d5016e00dc40685b900a100de1618473011a087201ac09f0b720134111401588aa43b41fd84251726004415f8f5305860aec1578161004e005423a9163047a0b3c343804f01c20d1437586e5106e20c44aa4015902211541fd842500ee00542d5806b0bfe2e4a00ac81100220b0c22a83fb084a2e4c0b08077002a01ac23984ff011a03fa00ac4550079004622a83fb084a43b45c9816100ee009c00882bd00be132c01a8015102200dc035803d8f9e4aba01bc45521da0fec2128b9305723d4c15e8161004e11d4120832d0dd611442e1853f0f96016a00ac45521da0fec2128b9300220ae47a9802700ee02dc00a8241065a1b8a00ac45507f610945fc8077016e00d487680270022017c265801b01ba255402781f318420294111909d007a005401b8061020e033201ac0270022017c03b801b006a16e202fc473029a455201ac455006a43b41fd84251726004415c8f5302c201dc40885ab00be0e2c1c7806700d611d49764067857a517202fc4550b5600d40088811057a0fec212816100ee009c94c945d00d500d6008845507f6109403b8027006a017c2d580672532446c035406780be16ac01a845507f610945c9807707160e1c2ff8fe700d5017e043803588aa0fec2128b9300ee006c013881107a6036405b8bf90b7231a4638805f00e5004622a83fb084a2e4c03b801b004e004401a881107a6036405b8bf918d231c403680670b7201ce966804f09be2df2033c077003620441e980d900ce31c2036c077003620441e980d918e231a402f806789b631ba02fc077003620441e985b90ada11cc27f8cbf036a1d1c12c87de806b01dc00d8027010e00d402f80a1029d017e22a90ed1726058423984ff0b5602cc92c853f1fa2170c3e587270112015e0138016806b11548768027006a11541fd842500ee446c076806a802311541fd842500ee006c008805700be02dc033814702f2027a033c01100ae115403b801b00be2e4c8768161029e11cc27f80f90b86019c39193b9010644fc3e3406780ee006c008814f09fe115402b805f0106058429f854106b20d6c084405f8fa64dec243814e80af11541fd842521da20445fc8077102202dc00d80cb0126169c07b8cb318e2327c39181891956134c5d0401188aa43b40138011006b347c06b847309fe03e490d857f0b561b740578808802311541fd842521da009c2658011006a2554027806d024a4272028c22300d500d64b38bf88023115487684cb01f6115403b801b0b721f4c40883fb084a43b45c98161004e00d4008805100f6015c0338107087a017c039406780ee006c03d806680a311541fd842500ee006c2dc80350022013c4088051223601ac04f8475101e0a7c42486d104ee14ac92c406780ee006c2dc881102c20494a2e8bc9109e027a028c45500ee006c2dc87d326f620441fd8425172605840138107087a01cc02880c700bf44bc035823f00bd014603b801b0b721f4c083843d08aa43b41fd8035002220445c981610006008c031912f096e04bc02f809f04362fea01ac0770015004622a83fb00ee006c2dc87d310220c3421290ed17260044424809d013d0046028851300ee006c0088067006a302426f8c04806b0b4c1b6815719b602c40518097056a00d446a88b90352070c3058f531845019e028804f02022e3c0818b69170e1cd41b6824916ee0434a0c401180a2013c080851300ee006c08b80570232040c5b38155049200445ba8b8b0a56019c353829b0e05046626c8157180d015e15a84b700ad045e08084d309a22e3c0818b6b0e6a0db41248b791742043635387030db2))) (q (ReplayFast.packedGroup 5 0x8a005c003004600cc0028093001a00e402191630001001e06d80058016000c011800f02a2003401c8043000a116401e80030012059c08a4005801e05440068039008611bc0198c211d92000c004801d0026001c00b80c50732001405a401782ce04cc034401588de000c004802a801f003c001800901560ad400d894b024210bc4678055003a00ac105844904d240a401f400f802a059c8dc80030012024c06a846f09561154090825702ce404c0198401001e3cf42f685b1210602a200ac0150036024a00ac431008a116401b8043002204b2002c0d10051000e0058005002e036c05a800100ca000c049800d0072010c94a8015003e034a00bc0050002000c0498007000a019489580b5044200340e59295202e031417880250732042c8138110802b001406d80b500ca000c049800d0072010c11e868703ee01240538f970252005a002c0050006024c0e3800c800b000c009801d012603c4006801903ea43740314003802a0014000912b003602540088065000602ec03180b526ae160c4759011252a031417581ad092a4be404540158062001600d80950806476c01a8495008a00ec0028019002a0044201912b1282006c04a8021004e12dc04080ad00b10056895801b012a004401f80f5009a010445d802c800b006c20191db0022011401d80150009011600e8012807704844a5902918be140c07540358036100c8ed81210026007487f801d225600ec27580348077007422c81211296151c3e187db01d500d600d80950022018c01a80b8802b0044029894b007613e402381210036025489580e7008a2a8c0254005800a005200fc005003d01360028de880930014407401d800a0072021c00500f900fe00280b680170014005402f894e12bc01790ce807b10c401bc46f193623e49268ec902f600fa002c0372212001201bc003018500d65518086806303c4009402f81de14da014c1cb20d621a408840278032441a008c02f005200c48b48473002200dc27f85ad1f4a496422a879710120aec7e7803309922b9c1fd900f0a7e012421785f1081d00460188001005e3e940098027002200d2013c02f005200c401992971f9e00744048459004d0046014803108e601e48e890d5002100d60fa801c805f00c43dc8000805300bc021802912d60c1c0234029808600a401e8035273200bc09f85af093e11cc0c980790225010e0218029007a00bc244803100ba12c2021c03108e6010c0e98000808704fc2d7849f08e600a401e803527321c640c98079005e044a01ac47300624a5c000802f03a6044a017c03d005204fc2d7849f08e600dc80184010ff600bc0b380de805f) (q (ReplayFast.packedGroup 1 0x42d400040058016004400280010006008c019846f000e007400980bb0012003411e8f9b2232024409e816f19364a4413e814907e600ba006c0031ff2) (ReplayFast.packedGroup 0 0x8003004500060008013003a00140b38014800b00c4000c005123a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37809 : (runProg 6 (evenMask 217) (s37809,get4 s37809 0) p37809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h36 h38 h44 h56 h70 h71 h74 h82 h85 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s37809 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3247,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1110,Z4264,Z1110,Z1110⟩,⟨(R Z1763 u66 66),(R (R Z5273 u36 36) u56 56),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u82 Z2587 82),(R (R Z6995 u6 6) u70 70),(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R u1 Z417 1),Z3469,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4563 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5769 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7643,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z668 u69 69),Z3692,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1482 85),(R Z4783 u8 8),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2307 101),(R (R (R Z6070 u6 6) u70 70) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z2906 u104 104)⟩,⟨⟨Z818,Z3891,Z818,Z818⟩,⟨(R u91 Z1585 91),(R Z5014 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2435,(R (R Z6727 u6 6) u70 70),Z2435,Z2435⟩,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3277,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1174 u7 7) u21 21),(R Z4332 u36 36),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨Z1848,Z5390,Z1848,Z1848⟩,⟨Z2633,(R (R (R Z7013 u6 6) u70 70) u104 104),Z2633,Z2633⟩⟩,⟨⟨(R u74 Z504 74),Z3547,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1363 27),Z4616,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2134,Z5818,Z2134,Z2134⟩,⟨Z2784,(R Z7733 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u74 Z710 74),Z3776,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1512,(R Z4858 u8 8),Z1512,Z1512⟩,⟨(R Z2351 u38 38),(R (R Z6091 u6 6) u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R Z4016 u8 8),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1625,(R Z5051 u56 56),Z1625,Z1625⟩,⟨Z2451,Z6871,Z2451,Z2451⟩,Z3155⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3303,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u71 Z1194 71),Z4428,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z1890 101),(R Z5490 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2674,(R (R Z7035 u6 6) u70 70),Z2674,Z2674⟩⟩,⟨⟨(R u91 Z554 91),Z3591,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1391 91),Z4676,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2209,(R Z5870 u56 56),Z2209,Z2209⟩,⟨Z2824,Z7763,Z2824,Z2824⟩⟩,⟨⟨Z760,Z3818,Z760,Z760⟩,⟨Z1532,(R Z4884 u8 8),Z1532,Z1532⟩,⟨Z2377,(R Z6320 u104 104),Z2377,Z2377⟩,(R u121 Z2974 121)⟩,⟨⟨Z995,(R Z4084 u36 36),Z995,Z995⟩,⟨Z1647,(R Z5128 u36 36),Z1647,Z1647⟩,⟨(R u121 Z2516 121),(R (R Z6934 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3188⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3339,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1236,Z4512,Z1236,Z1236⟩,⟨(R u37 Z1960 37),(R Z5689 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2691,Z7448,Z2691,Z2691⟩⟩,⟨⟨(R u74 Z605 74),Z3635,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1423 91),(R Z4744 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2242 44),(R (R Z6053 u6 6) u70 70),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2853,(R Z7814 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z799 u8 8),Z3862,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1550,Z4929,Z1550,Z1550⟩,⟨Z2404,Z6564,Z2404,Z2404⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u82 Z1028 82),Z4172,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5174 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2567 u18 18),(R (R Z6977 u6 6) u70 70),(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3259,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z4280,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R Z1787 u36 36),Z5289,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2600,(R (R Z6999 u6 6) u70 70),Z2600,Z2600⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3473,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4573 u36 36) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2093 121),(R (R Z5775 u36 36) u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7649,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z674,Z3726,Z674,Z674⟩,⟨(R u85 Z1493 85),(R (R Z4809 u8 8) u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2316 101),(R (R Z6078 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z2911 u104 104)⟩,⟨⟨Z822,(R Z3958 u56 56),Z822,Z822⟩,⟨(R u91 Z1592 91),Z5022,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2439,Z6783,Z2439,Z2439⟩,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3291,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1178 85),(R Z4356 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5399 u56 56),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2644,(R (R Z7023 u6 6) u70 70),Z2644,Z2644⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3563,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1378 91),(R Z4636 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2160,Z5829,Z2160,Z2160⟩,⟨Z2794,Z7739,Z2794,Z2794⟩⟩,⟨⟨Z724,Z3786,Z724,Z724⟩,⟨Z1516,(R (R Z4863 u8 8) u36 36),Z1516,Z1516⟩,⟨Z2356,(R (R Z6095 u6 6) u70 70),Z2356,Z2356⟩,Z2946⟩,⟨⟨Z936,(R Z4028 u8 8),Z936,Z936⟩,⟨Z1629,Z5066,Z1629,Z1629⟩,⟨Z2455,(R (R Z6917 u6 6) u70 70),Z2455,Z2455⟩,Z3167⟩⟩,⟨⟨⟨Z176,Z3307,Z176,Z176⟩,⟨Z1206,(R Z4456 u56 56),Z1206,Z1206⟩,⟨(R u101 Z1895 101),(R Z5542 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2678,(R Z7354 u104 104),Z2678,Z2678⟩⟩,⟨⟨Z560,Z3599,Z560,Z560⟩,⟨(R u27 Z1395 27),Z4692,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2220 u108 108),(R (R Z5955 u6 6) u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2830 u56 56),(R Z7771 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z766,Z3825,Z766,Z766⟩,⟨Z1537,(R Z4888 u8 8),Z1537,Z1537⟩,⟨Z2381,Z6480,Z2381,Z2381⟩,(R u121 Z2978 121)⟩,⟨⟨Z1007,Z4104,Z1007,Z1007⟩,⟨Z1651,Z5140,Z1651,Z1651⟩,⟨Z2541,(R (R (R Z6938 u6 6) u70 70) u104 104),Z2541,Z2541⟩,Z3195⟩⟩,⟨⟨⟨(R u71 Z344 71),Z3353,(R u71 Z344 71),(R u71 Z344 71)⟩,⟨Z1240,Z4524,Z1240,Z1240⟩,⟨(R u37 Z1972 37),(R Z5721 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2698,(R Z7453 u104 104),Z2698,Z2698⟩⟩,⟨⟨Z621,Z3642,Z621,Z621⟩,⟨(R u91 Z1427 91),(R Z4759 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6057 u6 6) u70 70),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z2857⟩,⟨⟨Z804,Z3870,Z804,Z804⟩,⟨(R u27 Z1554 27),Z4944,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2414,(R Z6616 u104 104),Z2414,Z2414⟩,(R u44 Z3069 44)⟩,⟨⟨Z1033,Z4188,Z1033,Z1033⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5180,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2573,(R (R Z6981 u6 6) u70 70),Z2573,Z2573⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3264,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1134 82),Z4296,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1801,Z5354,Z1801,Z1801⟩,⟨Z2616,(R (R Z7004 u6 6) u70 70),Z2616,Z2616⟩⟩,⟨⟨(R u74 Z488 74),Z3510,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u82 Z1344 82),(R Z4583 u36 36),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u121 Z2109 121),(R (R Z5785 u36 36) u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2760,Z7680,Z2760,Z2760⟩⟩,⟨⟨(R Z694 u10 10),Z3746,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1502,(R Z4840 u8 8),Z1502,Z1502⟩,⟨Z2325,(R (R Z6082 u6 6) u70 70),Z2325,Z2325⟩,(R u121 Z2930 121)⟩,⟨⟨Z827,(R Z3988 u8 8),Z827,Z827⟩,⟨Z1606,Z5028,Z1606,Z1606⟩,⟨Z2443,Z6833,Z2443,Z2443⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3295,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1183,Z4380,Z1183,Z1183⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5412 u56 56),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2649,(R (R Z7027 u6 6) u70 70),Z2649,Z2649⟩⟩,⟨⟨(R u27 Z518 27),Z3569,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),Z4652,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2164 u108 108),(R Z5843 u56 56),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2800,(R Z7744 u104 104),Z2800,Z2800⟩⟩,⟨⟨Z737,Z3799,Z737,Z737⟩,⟨Z1521,(R (R Z4872 u8 8) u56 56),Z1521,Z1521⟩,⟨Z2366,Z6256,Z2366,Z2366⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z967 91),(R (R Z4036 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1635,(R Z5078 u36 36),Z1635,Z1635⟩,⟨Z2477,(R (R Z6923 u6 6) u70 70),Z2477,Z2477⟩,Z3175⟩⟩,⟨⟨⟨Z186,Z3311,Z186,Z186⟩,⟨(R (R Z1226 u8 8) u56 56),Z4472,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1901 101),(R Z5628 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2683,(R Z7376 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R u44 Z583 44),Z3614,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1399 27),Z4708,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2226 44),(R (R Z6037 u6 6) u70 70),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2836,Z7789,Z2836,Z2836⟩⟩,⟨⟨Z777,Z3837,Z777,Z777⟩,⟨Z1541,(R (R Z4898 u8 8) u56 56),Z1541,Z1541⟩,⟨Z2388,Z6496,Z2388,Z2388⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z1011 u18 18),Z4120,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1655,(R Z5151 u36 36),Z1655,Z1655⟩,⟨Z2553,(R (R Z6943 u6 6) u70 70),Z2553,Z2553⟩,Z3199⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),Z3441,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1244,(R Z4539 u56 56),Z1244,Z1244⟩,⟨(R u101 Z1998 101),(R Z5747 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u37 Z2706 37),(R Z7464 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z643,Z3649,Z643,Z643⟩,⟨Z1447,(R (R Z4764 u8 8) u56 56),Z1447,Z1447⟩,⟨(R u37 Z2284 37),(R (R Z6061 u6 6) u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z2889⟩,⟨⟨Z809,Z3877,Z809,Z809⟩,⟨(R u27 Z1564 27),(R Z4962 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2427,(R (R Z6716 u6 6) u70 70),Z2427,Z2427⟩,Z3096⟩,⟨⟨(R u85 Z1072 85),Z4224,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5187 u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2579,(R (R Z6986 u6 6) u70 70),Z2579,Z2579⟩,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3270,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1157,Z4312,Z1157,Z1157⟩,⟨Z1814,(R (R Z5378 u36 36) u56 56),Z1814,Z1814⟩,⟨Z2626,(R (R Z7008 u6 6) u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u74 Z495 74),Z3539,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z4596,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u44 Z2119 44),(R Z5798 u56 56),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7693,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z703 74),Z3754,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1507,(R (R Z4849 u8 8) u36 36),Z1507,Z1507⟩,⟨Z2342,(R (R Z6087 u6 6) u70 70),Z2342,Z2342⟩,(R u121 Z2934 121)⟩,⟨⟨(R u82 Z922 82),(R Z4004 u8 8),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1620,Z5034,Z1620,Z1620⟩,⟨(R u44 Z2447 44),(R Z6848 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z141,Z3299,Z141,Z141⟩,⟨(R u85 (R u71 Z1188 71) 85),(R Z4408 u56 56),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u37 Z1881 37),(R Z5477 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7031 u6 6) u70 70),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3575,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R Z4660 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2179 44),(R Z5853 u56 56),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2804,Z7756,Z2804,Z2804⟩⟩,⟨⟨Z754,Z3813,Z754,Z754⟩,⟨Z1527,(R Z4878 u8 8),Z1527,Z1527⟩,⟨Z2371,Z6311,Z2371,Z2371⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z980 91),(R Z4048 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1643,Z5085,Z1643,Z1643⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6928 u6 6) u70 70),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3181⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3315,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1232,Z4496,Z1232,Z1232⟩,⟨(R u101 Z1939 101),Z5651,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2687,Z7434,Z2687,Z2687⟩⟩,⟨⟨(R u74 Z593 74),Z3619,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1403 27),Z4724,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2233 44),(R (R Z6041 u6 6) u70 70),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2841,(R Z7807 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z789,Z3858,Z789,Z789⟩,⟨Z1545,(R Z4902 u8 8),Z1545,Z1545⟩,⟨Z2395,Z6548,Z2395,Z2395⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u82 Z1019 82),(R Z4152 u36 36),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1659,(R Z5155 u36 36),Z1659,Z1659⟩,⟨(R Z2563 u18 18),(R (R Z6972 u6 6) u70 70),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3203⟩⟩,⟨⟨⟨(R u71 Z387 71),Z3458,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1248,Z4552,Z1248,Z1248⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5762 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2722 u21 21),Z7478,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z660,Z3665,Z660,Z660⟩,⟨(R u85 Z1475 85),(R Z4776 u8 8),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2291 37),(R (R Z6065 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z2896⟩,⟨⟨Z813,Z3882,Z813,Z813⟩,⟨(R u27 Z1571 27),Z4976,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2431,(R (R Z6722 u6 6) u70 70),Z2431,Z2431⟩,(R Z3102 u108 108)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z4244,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1755,Z5199,Z1755,Z1755⟩,⟨(R u82 Z2583 82),(R (R Z6990 u6 6) u70 70),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3251,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z4268,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1765,(R Z5274 u36 36),Z1765,Z1765⟩,⟨Z2588,(R (R Z6996 u6 6) u70 70),Z2588,Z2588⟩⟩,⟨⟨(R u1 Z421 1),Z3470,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4564 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2067 57),(R (R Z5770 u36 36) u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2738 101),(R Z7644 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z669 u69 69),Z3694,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1483,(R (R Z4789 u8 8) u36 36),Z1483,Z1483⟩,⟨(R u101 Z2310 101),(R (R (R Z6071 u6 6) u70 70) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z2908 u104 104)⟩,⟨⟨Z819,Z3930,Z819,Z819⟩,⟨(R u91 Z1586 91),(R (R Z5017 u36 36) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 Z2436 44),(R (R Z6728 u6 6) u70 70),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3280,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1175 85),Z4344,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1854,Z5392,Z1854,Z1854⟩,⟨Z2639,(R (R (R Z7014 u6 6) u70 70) u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3548,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1365 27),Z4621,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2148,(R Z5819 u56 56),Z2148,Z2148⟩,⟨Z2790,Z7736,Z2790,Z2790⟩⟩,⟨⟨Z713,Z3780,Z713,Z713⟩,⟨Z1513,(R (R Z4859 u8 8) u36 36),Z1513,Z1513⟩,⟨(R Z2353 u38 38),(R (R Z6092 u6 6) u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z4020 u8 8),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1626,Z5054,Z1626,Z1626⟩,⟨(R u44 Z2452 44),Z6872,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3158⟩⟩,⟨⟨⟨Z172,Z3304,Z172,Z172⟩,⟨Z1201,(R Z4432 u36 36),Z1201,Z1201⟩,⟨(R u101 Z1891 101),Z5493,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2675,(R (R Z7036 u6 6) u70 70),Z2675,Z2675⟩⟩,⟨⟨(R u91 Z555 91),Z3593,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1392 91),(R Z4680 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2214,(R Z5871 u56 56),Z2214,Z2214⟩,⟨Z2826,Z7764,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z761 71),Z3820,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1533,(R (R Z4885 u8 8) u56 56),Z1533,Z1533⟩,⟨Z2378,Z6456,Z2378,Z2378⟩,(R u121 Z2975 121)⟩,⟨⟨Z996,Z4088,Z996,Z996⟩,⟨Z1648,Z5132,Z1648,Z1648⟩,⟨(R u121 Z2519 121),(R (R Z6935 u6 6) u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3192⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3341,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1237,(R Z4515 u36 36),Z1237,Z1237⟩,⟨(R u37 Z1961 37),(R Z5711 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2692,Z7449,Z2692,Z2692⟩⟩,⟨⟨Z608,Z3637,Z608,Z608⟩,⟨(R u91 Z1424 91),(R (R Z4747 u8 8) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6054 u6 6) u70 70),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z2854,(R Z7817 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R Z801 u8 8),Z3864,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1551,(R Z4933 u56 56),Z1551,Z1551⟩,⟨Z2406,(R Z6570 u104 104),Z2406,Z2406⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u82 Z1029 82),(R Z4176 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5175,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2568,(R (R Z6978 u6 6) u70 70),Z2568,Z2568⟩,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3260,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z4284,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R Z1788 u36 36),(R Z5294 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2604,(R (R Z7000 u6 6) u70 70),Z2604,Z2604⟩⟩,⟨⟨(R u65 Z443 65),Z3475,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,(R (R Z4575 u36 36) u56 56),Z1307,Z1307⟩,⟨(R u121 Z2096 121),(R (R Z5779 u36 36) u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7650,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z675,Z3727,Z675,Z675⟩,⟨Z1496,(R (R Z4822 u8 8) u56 56),Z1496,Z1496⟩,⟨(R u101 Z2317 101),(R (R Z6079 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z2916 57)⟩,⟨⟨Z823,(R Z3976 u8 8),Z823,Z823⟩,⟨(R u91 Z1596 91),(R Z5025 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u44 Z2440 44),Z6784,(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3292,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u71 Z1180 71),Z4360,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z1867 u104 104),Z5400,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2645,(R (R Z7024 u6 6) u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3564,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1379 91),Z4640,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u74 Z2161 74),(R Z5832 u56 56),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2795,Z7740,Z2795,Z2795⟩⟩,⟨⟨Z725,Z3789,Z725,Z725⟩,⟨Z1518,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1518,Z1518⟩,⟨Z2359,(R (R Z6096 u6 6) u70 70),Z2359,Z2359⟩,(R u57 Z2947 57)⟩,⟨⟨(R u27 Z941 27),(R Z4032 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1630,Z5067,Z1630,Z1630⟩,⟨Z2464,(R (R Z6920 u6 6) u70 70),Z2464,Z2464⟩,Z3172⟩⟩,⟨⟨⟨Z177,Z3308,Z177,Z177⟩,⟨Z1212,Z4460,Z1212,Z1212⟩,⟨(R u101 Z1896 101),(R Z5543 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2679,Z7356,Z2679,Z2679⟩⟩,⟨⟨Z565,Z3602,Z565,Z565⟩,⟨(R u27 Z1396 27),(R Z4696 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2221 u108 108),(R (R Z5956 u6 6) u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2831 u56 56),(R Z7774 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u71 Z768 71),Z3830,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1538,(R (R Z4890 u8 8) u56 56),Z1538,Z1538⟩,⟨Z2382,Z6493,Z2382,Z2382⟩,(R u121 Z2979 121)⟩,⟨⟨Z1008,(R Z4108 u56 56),Z1008,Z1008⟩,⟨Z1652,(R Z5144 u56 56),Z1652,Z1652⟩,⟨Z2544,(R (R Z6940 u6 6) u70 70),Z2544,Z2544⟩,Z3196⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z3355,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1241,Z4528,Z1241,Z1241⟩,⟨(R u101 Z1995 101),Z5725,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2699,Z7459,Z2699,Z2699⟩⟩,⟨⟨Z639,Z3644,Z639,Z639⟩,⟨(R u91 Z1428 91),(R Z4760 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2276,(R (R Z6058 u6 6) u70 70),Z2276,Z2276⟩,Z2858⟩,⟨⟨Z805,Z3873,Z805,Z805⟩,⟨(R u27 Z1558 27),Z4949,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2415,(R Z6626 u104 104),Z2415,Z2415⟩,Z3074⟩,⟨⟨Z1035,Z4192,Z1035,Z1035⟩,⟨Z1712,Z5182,Z1712,Z1712⟩,⟨(R u82 Z2574 82),(R (R Z6982 u6 6) u70 70),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3265,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1136,(R Z4300 u56 56),Z1136,Z1136⟩,⟨Z1811,(R Z5363 u36 36),Z1811,Z1811⟩,⟨Z2618,(R (R Z7005 u6 6) u70 70),Z2618,Z2618⟩⟩,⟨⟨(R u74 Z489 74),Z3512,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u74 Z1345 74),(R Z4584 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2112,Z5789,Z2112,Z2112⟩,⟨Z2762,Z7685,Z2762,Z2762⟩⟩,⟨⟨(R u74 Z698 74),Z3747,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1503,(R Z4842 u8 8),Z1503,Z1503⟩,⟨Z2329,(R (R Z6084 u6 6) u70 70),Z2329,Z2329⟩,(R u121 Z2931 121)⟩,⟨⟨Z828,(R Z3992 u8 8),Z828,Z828⟩,⟨Z1608,Z5029,Z1608,Z1608⟩,⟨Z2444,Z6839,Z2444,Z2444⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3296,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1184 71),(R Z4384 u36 36),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z1878 37),Z5424,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2651,(R (R Z7028 u6 6) u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u27 Z522 27),Z3570,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),Z4656,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2170,(R Z5847 u56 56),Z2170,Z2170⟩,⟨Z2801,(R Z7746 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z747,Z3805,Z747,Z747⟩,⟨Z1522,(R Z4874 u8 8),Z1522,Z1522⟩,⟨Z2367,(R Z6264 u104 104),Z2367,Z2367⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z970 91),(R Z4040 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1640,Z5082,Z1640,Z1640⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z6924 u6 6) u70 70) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3178⟩⟩,⟨⟨⟨Z187,Z3312,Z187,Z187⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4476 u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5634 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2684,Z7424,Z2684,Z2684⟩⟩,⟨⟨(R u44 Z584 44),Z3615,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u27 Z1400 27),(R Z4712 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2227 44),(R (R Z6038 u6 6) u70 70),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2837,Z7791,Z2837,Z2837⟩⟩,⟨⟨Z778,Z3839,Z778,Z778⟩,⟨Z1542,(R (R Z4899 u8 8) u56 56),Z1542,Z1542⟩,⟨Z2389,Z6536,Z2389,Z2389⟩,Z2998⟩,⟨⟨(R Z1013 u18 18),Z4128,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1656,(R Z5152 u36 36),Z1656,Z1656⟩,⟨Z2555,(R (R Z6944 u6 6) u70 70),Z2555,Z2555⟩,Z3200⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z3443,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1245,(R Z4540 u56 56),Z1245,Z1245⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z5748 u56 56),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u37 Z2708 37),(R Z7466 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z644,Z3651,Z644,Z644⟩,⟨(R Z1469 u21 21),(R Z4765 u8 8),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2285 37),(R (R Z6062 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z2890⟩,⟨⟨Z810,Z3879,Z810,Z810⟩,⟨(R u27 Z1565 27),Z4963,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2428,(R (R Z6719 u6 6) u70 70),Z2428,Z2428⟩,(R Z3099 u108 108)⟩,⟨⟨(R u85 Z1077 85),Z4228,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1749,(R Z5188 u56 56),Z1749,Z1749⟩,⟨(R u82 Z2580 82),(R (R Z6987 u6 6) u70 70),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3232⟩⟩⟩,⟨⟨⟨⟨Z88,Z3271,Z88,Z88⟩,⟨(R (R Z1169 u7 7) u21 21),Z4320,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨Z1815,Z5382,Z1815,Z1815⟩,⟨Z2627,(R (R (R Z7010 u6 6) u70 70) u104 104),Z2627,Z2627⟩⟩,⟨⟨(R u74 Z497 74),Z3540,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u82 Z1351 82),Z4604,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u44 Z2128 44),Z5799,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7695,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z704 74),Z3756,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1509,(R Z4852 u8 8),Z1509,Z1509⟩,⟨Z2345,(R (R Z6088 u6 6) u70 70),Z2345,Z2345⟩,(R u121 Z2935 121)⟩,⟨⟨(R u82 Z924 82),(R Z4008 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1621,Z5035,Z1621,Z1621⟩,⟨(R u44 Z2448 44),Z6850,(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3300,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1189 85),Z4412,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1885 37),Z5478,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7032 u6 6) u70 70),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3577,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),Z4664,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2181,(R Z5857 u56 56),Z2181,Z2181⟩,⟨Z2805,Z7759,Z2805,Z2805⟩⟩,⟨⟨(R u71 Z755 71),Z3814,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1528,(R (R Z4879 u8 8) u56 56),Z1528,Z1528⟩,⟨Z2373,Z6312,Z2373,Z2373⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z982 91),Z4052,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1644,(R Z5092 u36 36),Z1644,Z1644⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6929 u6 6) u70 70),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3183⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3316,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1233,(R Z4500 u56 56),Z1233,Z1233⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R Z5668 u36 36) u56 56),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2688,Z7444,Z2688,Z2688⟩⟩,⟨⟨Z596,Z3620,Z596,Z596⟩,⟨(R u27 Z1404 27),Z4728,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2235 44),(R (R Z6042 u6 6) u70 70),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2845,(R Z7808 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z793,Z3859,Z793,Z793⟩,⟨Z1546,Z4910,Z1546,Z1546⟩,⟨Z2398,Z6552,Z2398,Z2398⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z1022,Z4156,Z1022,Z1022⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5159,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2564 u18 18),(R (R Z6973 u6 6) u70 70),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3204⟩⟩,⟨⟨⟨Z396,Z3460,Z396,Z396⟩,⟨Z1249,(R Z4556 u36 36),Z1249,Z1249⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z5764 u36 36) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u101 Z2729 101),Z7482,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z663,Z3689,Z663,Z663⟩,⟨Z1476,(R Z4777 u8 8),Z1476,Z1476⟩,⟨(R u37 Z2294 37),(R (R Z6066 u6 6) u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z2898⟩,⟨⟨Z815,Z3883,Z815,Z815⟩,⟨(R u27 Z1572 27),Z4990,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2432,(R (R (R Z6723 u6 6) u70 70) u104 104),Z2432,Z2432⟩,(R Z3103 u108 108)⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4248,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R Z1760 u66 66),Z5260,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2584,(R (R Z6991 u6 6) u70 70),Z2584,Z2584⟩,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3257,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1123 85),Z4272,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1785,Z5277,Z1785,Z1785⟩,⟨Z2594,(R (R Z6997 u6 6) u70 70),Z2594,Z2594⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3471,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4568 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2070 57),(R Z5771 u36 36),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u101 Z2740 101),Z7647,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z670 u69 69),Z3696,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1487 85),(R Z4792 u8 8),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2311 101),(R (R (R Z6072 u6 6) u70 70) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z2909 u104 104)⟩,⟨⟨Z820,(R Z3934 u36 36),Z820,Z820⟩,⟨(R u91 Z1590 91),(R Z5018 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2437,(R (R Z6729 u6 6) u70 70),Z2437,Z2437⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3283,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1176 85),Z4352,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1860,(R Z5393 u56 56),Z1860,Z1860⟩,⟨Z2641,(R (R (R Z7015 u6 6) u70 70) u104 104),Z2641,Z2641⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3550,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1372 27),Z4624,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u74 Z2150 74),Z5820,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2791,Z7737,Z2791,Z2791⟩⟩,⟨⟨(R u74 Z716 74),Z3783,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1514,(R (R Z4860 u8 8) u36 36),Z1514,Z1514⟩,⟨(R Z2354 u38 38),(R (R Z6093 u6 6) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R Z4021 u8 8),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1627,Z5055,Z1627,Z1627⟩,⟨(R u44 Z2453 44),Z6881,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3160⟩⟩,⟨⟨⟨Z174,Z3305,Z174,Z174⟩,⟨Z1202,Z4444,Z1202,Z1202⟩,⟨(R u101 Z1892 101),(R Z5495 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2676,Z7343,Z2676,Z2676⟩⟩,⟨⟨(R u91 Z557 91),Z3594,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),Z4684,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2217 u108 108),(R (R Z5953 u6 6) u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2827 u56 56),Z7768,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u71 Z764 71),Z3823,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1534,(R Z4886 u8 8),Z1534,Z1534⟩,⟨Z2379,Z6460,Z2379,Z2379⟩,(R u121 Z2976 121)⟩,⟨⟨Z999,Z4092,Z999,Z999⟩,⟨Z1649,(R Z5134 u56 56),Z1649,Z1649⟩,⟨(R u121 Z2525 121),(R (R Z6936 u6 6) u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3193⟩⟩,⟨⟨⟨(R u71 Z335 71),Z3351,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1238,(R Z4516 u36 36),Z1238,Z1238⟩,⟨(R u37 Z1969 37),(R (R Z5713 u36 36) u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2693,Z7451,Z2693,Z2693⟩⟩,⟨⟨(R Z616 u108 108),Z3639,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1425 91),(R Z4752 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6055 u6 6) u70 70),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2855,Z7836,Z2855,Z2855⟩⟩,⟨⟨(R Z802 u8 8),Z3866,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1552,Z4934,Z1552,Z1552⟩,⟨Z2407,(R Z6610 u104 104),Z2407,Z2407⟩,Z3052⟩,⟨⟨(R u82 Z1030 82),Z4180,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5177,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2570,(R (R Z6979 u6 6) u70 70),Z2570,Z2570⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3262,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1130 85),Z4288,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1798,(R Z5323 u56 56),Z1798,Z1798⟩,⟨Z2606,(R (R (R Z7001 u6 6) u70 70) u104 104),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z447 65),Z3508,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1330 u10 10),(R (R Z4576 u36 36) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u121 Z2102 121),(R (R Z5783 u36 36) u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2753,Z7656,Z2753,Z2753⟩⟩,⟨⟨Z681,Z3742,Z681,Z681⟩,⟨Z1500,(R (R Z4834 u8 8) u56 56),Z1500,Z1500⟩,⟨(R u101 Z2320 101),(R (R Z6080 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z2923 57)⟩,⟨⟨Z824,(R Z3980 u8 8),Z824,Z824⟩,⟨(R u91 Z1597 91),Z5026,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u44 Z2441 44),Z6787,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3129⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3293,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,Z4364,Z1181,Z1181⟩,⟨(R Z1868 u108 108),(R Z5404 u56 56),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2646,(R (R Z7025 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3566,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1380 91),Z4644,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u74 Z2162 74),(R Z5833 u56 56),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2796,(R Z7742 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z727,Z3792,Z727,Z727⟩,⟨Z1519,(R (R Z4865 u8 8) u36 36),Z1519,Z1519⟩,⟨Z2361,(R (R Z6098 u6 6) u70 70),Z2361,Z2361⟩,(R u57 Z2948 57)⟩,⟨⟨(R u27 Z945 27),(R (R Z4033 u8 8) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1631,(R Z5069 u56 56),Z1631,Z1631⟩,⟨Z2465,(R (R Z6921 u6 6) u70 70),Z2465,Z2465⟩,Z3173⟩⟩,⟨⟨⟨Z184,Z3309,Z184,Z184⟩,⟨(R (R Z1224 u8 8) u56 56),Z4464,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1898 101),(R Z5548 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2680,Z7359,Z2680,Z2680⟩⟩,⟨⟨(R u44 Z572 44),Z3603,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u27 Z1397 27),Z4700,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2222,Z5981,Z2222,Z2222⟩,⟨Z2833,(R Z7775 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z770 71),Z3833,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1539,(R (R Z4894 u8 8) u56 56),Z1539,Z1539⟩,⟨Z2385,Z6494,Z2385,Z2385⟩,(R u121 Z2980 121)⟩,⟨⟨Z1009,Z4112,Z1009,Z1009⟩,⟨Z1653,Z5145,Z1653,Z1653⟩,⟨Z2547,(R (R Z6941 u6 6) u70 70),Z2547,Z2547⟩,Z3197⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),Z3359,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1242,Z4532,Z1242,Z1242⟩,⟨(R u101 Z1996 101),(R Z5728 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2700,(R Z7462 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z640,Z3645,Z640,Z640⟩,⟨(R u91 Z1429 91),(R Z4761 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2278 37),(R (R Z6059 u6 6) u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z2886⟩,⟨⟨Z807,Z3874,Z807,Z807⟩,⟨(R u27 Z1559 27),Z4957,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2418,(R Z6628 u104 104),Z2418,Z2418⟩,Z3089⟩,⟨⟨Z1040,Z4212,Z1040,Z1040⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5183 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u82 Z2577 82),(R (R Z6983 u6 6) u70 70),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3267,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1139 82),Z4304,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1812,(R Z5374 u36 36),Z1812,Z1812⟩,⟨Z2621,(R (R Z7006 u6 6) u70 70),Z2621,Z2621⟩⟩,⟨⟨(R u74 Z491 74),Z3515,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4588 u36 36),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2117,(R Z5792 u56 56),Z2117,Z2117⟩,⟨Z2771,Z7688,Z2771,Z2771⟩⟩,⟨⟨Z700,Z3750,Z700,Z700⟩,⟨Z1504,(R (R Z4845 u8 8) u56 56),Z1504,Z1504⟩,⟨Z2336,(R (R Z6085 u6 6) u70 70),Z2336,Z2336⟩,(R u121 Z2932 121)⟩,⟨⟨Z829,(R Z3996 u8 8),Z829,Z829⟩,⟨Z1614,(R Z5032 u56 56),Z1614,Z1614⟩,⟨Z2445,Z6845,Z2445,Z2445⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3297,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z4396,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u37 Z1879 37),(R (R Z5469 u36 36) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2656,(R (R Z7029 u6 6) u70 70),Z2656,Z2656⟩⟩,⟨⟨(R u27 Z531 27),Z3572,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),(R Z4657 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2172 44),(R Z5848 u56 56),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2802,(R Z7747 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R Z749 u7 7),Z3810,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1524,(R Z4875 u8 8),Z1524,Z1524⟩,⟨Z2368,Z6309,Z2368,Z2368⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z971 91),(R Z4044 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1641,Z5083,Z1641,Z1641⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6926 u6 6) u70 70),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3179⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3313,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1229,Z4480,Z1229,Z1229⟩,⟨(R u101 Z1936 101),Z5637,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2685,(R Z7426 u104 104),Z2685,Z2685⟩⟩,⟨⟨(R Z586 u10 10),Z3616,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u27 Z1401 27),(R Z4716 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2229 44),(R (R Z6039 u6 6) u70 70),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2839,Z7794,Z2839,Z2839⟩⟩,⟨⟨Z780,Z3841,Z780,Z780⟩,⟨Z1543,(R (R Z4900 u8 8) u56 56),Z1543,Z1543⟩,⟨Z2392,(R Z6538 u104 104),Z2392,Z2392⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u82 Z1016 82),Z4140,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1657,(R (R Z5153 u36 36) u56 56),Z1657,Z1657⟩,⟨Z2558,(R (R Z6945 u6 6) u70 70),Z2558,Z2558⟩,Z3201⟩⟩,⟨⟨⟨(R u71 Z384 71),Z3447,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1246,Z4544,Z1246,Z1246⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z5749 u56 56),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R u37 Z2712 37),(R Z7467 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z647,Z3661,Z647,Z647⟩,⟨Z1470,(R Z4766 u8 8),Z1470,Z1470⟩,⟨(R u37 Z2287 37),(R (R Z6063 u6 6) u70 70),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z2892⟩,⟨⟨Z811,Z3880,Z811,Z811⟩,⟨(R u27 Z1566 27),Z4970,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2429,(R (R Z6720 u6 6) u70 70),Z2429,Z2429⟩,Z3100⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4236,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1750,(R Z5189 u56 56),Z1750,Z1750⟩,⟨Z2581,(R (R Z6988 u6 6) u70 70),Z2581,Z2581⟩,Z3233⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3274,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1170 u21 21),Z4324,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1817,Z5383,Z1817,Z1817⟩,⟨Z2630,(R (R (R Z7011 u6 6) u70 70) u104 104),Z2630,Z2630⟩⟩,⟨⟨(R u74 Z498 74),Z3545,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u74 Z1352 74),(R Z4608 u56 56),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2129 44),(R Z5807 u56 56),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7696,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z707,Z3763,Z707,Z707⟩,⟨Z1510,(R (R Z4855 u8 8) u56 56),Z1510,Z1510⟩,⟨Z2348,(R (R Z6089 u6 6) u70 70),Z2348,Z2348⟩,(R u121 Z2939 121)⟩,⟨⟨(R u82 Z927 82),(R (R Z4009 u8 8) u36 36),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1622,(R Z5038 u56 56),Z1622,Z1622⟩,⟨Z2449,Z6853,Z2449,Z2449⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3301,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z4416,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5484 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7033 u6 6) u70 70),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3579,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),Z4668,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2188,(R Z5863 u56 56),Z2188,Z2188⟩,⟨Z2806,Z7761,Z2806,Z2806⟩⟩,⟨⟨(R u71 Z758 71),Z3816,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1529,(R Z4882 u8 8),Z1529,Z1529⟩,⟨Z2374,(R Z6317 u104 104),Z2374,Z2374⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z985 u81 81),Z4060,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1645,(R Z5105 u36 36),Z1645,Z1645⟩,⟨(R u57 Z2490 57),(R (R Z6930 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3186⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3326,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1234,Z4504,Z1234,Z1234⟩,⟨Z1958,Z5675,Z1958,Z1958⟩,⟨Z2689,(R Z7445 u104 104),Z2689,Z2689⟩⟩,⟨⟨(R u74 Z602 74),Z3632,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1421 91),Z4732,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2236 44),(R (R Z6043 u6 6) u70 70),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2847,(R Z7810 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z796,Z3860,Z796,Z796⟩,⟨Z1548,Z4912,Z1548,Z1548⟩,⟨Z2401,Z6554,Z2401,Z2401⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u82 Z1026 82),Z4160,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5165,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2565 u18 18),(R (R (R Z6974 u6 6) u70 70) u104 104),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3205⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),Z3463,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1250,(R Z4560 u36 36),Z1250,Z1250⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5765 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u101 Z2732 101),Z7484,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z665 u69 69),Z3690,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1477,(R (R Z4780 u8 8) u56 56),Z1477,Z1477⟩,⟨(R u37 Z2296 37),(R (R Z6067 u6 6) u70 70),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z2900⟩,⟨⟨Z816,Z3884,Z816,Z816⟩,⟨(R u91 Z1580 91),(R Z5008 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2433,(R (R Z6725 u6 6) u70 70),Z2433,Z2433⟩,Z3105⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4252,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R Z1761 u66 66),(R Z5269 u36 36),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u82 Z2585 82),(R (R Z6992 u6 6) u70 70),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3258,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1125 85),(R Z4276 u36 36),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1786 u36 36),Z5282,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2597,(R (R Z6998 u6 6) u70 70),Z2597,Z2597⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3472,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4572 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2086,(R Z5772 u36 36),Z2086,Z2086⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7648,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z671,Z3701,Z671,Z671⟩,⟨(R u85 Z1488 85),(R (R Z4795 u8 8) u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z2313 101),(R (R Z6077 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z2910 u104 104)⟩,⟨⟨Z821,Z3946,Z821,Z821⟩,⟨(R u91 Z1591 91),Z5021,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2438,(R (R Z6730 u6 6) u70 70),Z2438,Z2438⟩,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3288 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z4355 u56 56),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5394,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2642,(R (R Z7022 u6 6) u70 70),Z2642,Z2642⟩⟩,⟨⟨(R u74 Z508 74),Z3551,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1377 27),Z4632,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u74 Z2152 74),Z5822,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2792,Z7738,Z2792,Z2792⟩⟩,⟨⟨(R Z721 u70 70),Z3784,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1515,(R (R Z4861 u8 8) u36 36),Z1515,Z1515⟩,⟨(R Z2355 u38 38),(R (R Z6094 u6 6) u70 70),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z4024 u8 8),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1628,Z5065,Z1628,Z1628⟩,⟨(R u44 Z2454 44),Z6882,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3166⟩⟩,⟨⟨⟨Z175,Z3306,Z175,Z175⟩,⟨Z1203,Z4452,Z1203,Z1203⟩,⟨(R u101 Z1894 101),Z5529,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2677,Z7347,Z2677,Z2677⟩⟩,⟨⟨(R u91 Z558 91),Z3595,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1394,Z4688,Z1394,Z1394⟩,⟨(R Z2219 u108 108),(R (R Z5954 u6 6) u70 70),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2829 u56 56),(R Z7770 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u71 Z765 71),Z3824,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1536,(R Z4887 u8 8),Z1536,Z1536⟩,⟨Z2380,(R Z6464 u104 104),Z2380,Z2380⟩,(R u121 Z2977 121)⟩,⟨⟨Z1006,Z4096,Z1006,Z1006⟩,⟨Z1650,(R Z5138 u36 36),Z1650,Z1650⟩,⟨(R Z2537 u81 81),(R (R Z6937 u6 6) u70 70),(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3194⟩⟩,⟨⟨⟨(R u71 Z336 71),Z3352,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1239,Z4520,Z1239,Z1239⟩,⟨(R u37 Z1970 37),(R Z5714 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2695,Z7452,Z2695,Z2695⟩⟩,⟨⟨Z618,Z3641,Z618,Z618⟩,⟨(R u91 Z1426 91),(R Z4757 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6056 u6 6) u70 70),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z2856,Z7850,Z2856,Z2856⟩⟩,⟨⟨(R Z803 u8 8),Z3868,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1553,Z4943,Z1553,Z1553⟩,⟨Z2412,(R Z6612 u104 104),Z2412,Z2412⟩,(R u44 Z3064 44)⟩,⟨⟨(R u82 Z1031 82),Z4184,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5178,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u82 Z2571 82),(R (R Z6980 u6 6) u70 70),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3263,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1132 82),Z4292,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1799,Z5333,Z1799,Z1799⟩,⟨Z2613,(R (R Z7003 u6 6) u70 70),Z2613,Z2613⟩⟩,⟨⟨(R u74 Z486 74),Z3509,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4580 u36 36),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u121 Z2106 121),(R (R Z5784 u36 36) u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2758,Z7679,Z2758,Z2758⟩⟩,⟨⟨Z687,Z3743,Z687,Z687⟩,⟨Z1501,(R Z4837 u8 8),Z1501,Z1501⟩,⟨(R u101 Z2322 101),(R (R Z6081 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z826,(R Z3984 u8 8),Z826,Z826⟩,⟨(R u91 Z1598 91),Z5027,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u44 Z2442 44),Z6791,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3294,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1182 71),Z4368,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5408 u56 56),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2647,(R (R Z7026 u6 6) u70 70),Z2647,Z2647⟩⟩,⟨⟨Z512,Z3568,Z512,Z512⟩,⟨(R u91 Z1381 91),Z4648,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u74 Z2163 74),(R Z5839 u56 56),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2797,(R Z7743 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z728,Z3794,Z728,Z728⟩,⟨Z1520,(R Z4869 u8 8),Z1520,Z1520⟩,⟨Z2362,(R (R Z6100 u6 6) u70 70),Z2362,Z2362⟩,(R u57 Z2949 57)⟩,⟨⟨(R u27 Z954 27),(R (R Z4035 u8 8) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1632,Z5072,Z1632,Z1632⟩,⟨Z2471,(R (R Z6922 u6 6) u70 70),Z2471,Z2471⟩,Z3174⟩⟩,⟨⟨⟨Z185,Z3310,Z185,Z185⟩,⟨(R (R Z1225 u8 8) u56 56),Z4468,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1899 101),(R Z5616 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2681,Z7368,Z2681,Z2681⟩⟩,⟨⟨Z582,Z3613,Z582,Z582⟩,⟨(R u27 Z1398 27),Z4704,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2224 44),Z5996,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2834,Z7786,Z2834,Z2834⟩⟩,⟨⟨Z773,Z3835,Z773,Z773⟩,⟨Z1540,(R Z4895 u8 8),Z1540,Z1540⟩,⟨Z2386,Z6495,Z2386,Z2386⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z1010 u18 18),Z4116,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1654,(R Z5148 u36 36),Z1654,Z1654⟩,⟨Z2552,(R (R Z6942 u6 6) u70 70),Z2552,Z2552⟩,Z3198⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),Z3437,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1243,Z4536,Z1243,Z1243⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z5734 u56 56),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u37 Z2703 37),(R Z7463 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z642,Z3647,Z642,Z642⟩,⟨(R u91 Z1430 91),(R Z4762 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2281 37),(R (R Z6060 u6 6) u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z2887⟩,⟨⟨Z808,Z3875,Z808,Z808⟩,⟨(R u27 Z1560 27),Z4958,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2421,(R (R Z6715 u6 6) u70 70),Z2421,Z2421⟩,Z3093⟩,⟨⟨(R u85 Z1070 85),(R Z4216 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5184,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2578,(R (R (R Z6984 u6 6) u70 70) u104 104),Z2578,Z2578⟩,Z3226⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3268,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1148,Z4308,Z1148,Z1148⟩,⟨Z1813,(R Z5375 u36 36),Z1813,Z1813⟩,⟨Z2623,(R (R Z7007 u6 6) u70 70),Z2623,Z2623⟩⟩,⟨⟨(R u74 Z492 74),Z3538,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u82 Z1348 82),Z4592,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u44 Z2118 44),Z5793,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7691,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z701,Z3752,Z701,Z701⟩,⟨Z1505,(R Z4846 u8 8),Z1505,Z1505⟩,⟨Z2341,(R (R Z6086 u6 6) u70 70),Z2341,Z2341⟩,(R u121 Z2933 121)⟩,⟨⟨(R u82 Z920 82),(R Z4000 u8 8),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1617,Z5033,Z1617,Z1617⟩,⟨(R u44 Z2446 44),Z6846,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3298,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1187 85),Z4404,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1880 37),Z5473,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2662,(R (R Z7030 u6 6) u70 70),Z2662,Z2662⟩⟩,⟨⟨(R u91 Z541 91),Z3574,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),(R Z4659 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2175 44),(R Z5849 u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2803,Z7755,Z2803,Z2803⟩⟩,⟨⟨(R u71 Z752 71),Z3811,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1526,(R Z4876 u8 8),Z1526,Z1526⟩,⟨Z2370,Z6310,Z2370,Z2370⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z979 91),(R Z4045 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1642,(R Z5084 u56 56),Z1642,Z1642⟩,⟨(R Z2485 u104 104),(R (R Z6927 u6 6) u70 70),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3180⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3314,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1231,Z4488,Z1231,Z1231⟩,⟨(R u101 Z1937 101),(R Z5649 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2686,Z7428,Z2686,Z2686⟩⟩,⟨⟨(R u74 Z592 74),Z3617,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1402 27),(R Z4720 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2230 44),(R (R Z6040 u6 6) u70 70),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2840,(R Z7803 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z783,Z3854,Z783,Z783⟩,⟨Z1544,(R Z4901 u8 8),Z1544,Z1544⟩,⟨Z2394,(R Z6540 u104 104),Z2394,Z2394⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u82 Z1018 82),Z4148,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1658,(R Z5154 u36 36),Z1658,Z1658⟩,⟨Z2562,(R (R Z6971 u6 6) u70 70),Z2562,Z2562⟩,Z3202⟩⟩,⟨⟨⟨(R u71 Z385 71),Z3456,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1247,Z4548,Z1247,Z1247⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5761 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u37 Z2714 37),Z7474,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z656,Z3663,Z656,Z656⟩,⟨(R Z1473 u21 21),(R Z4775 u8 8),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u37 Z2290 37),(R (R Z6064 u6 6) u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z2894⟩,⟨⟨Z812,Z3881,Z812,Z812⟩,⟨(R u27 Z1570 27),Z4971,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2430,(R (R Z6721 u6 6) u70 70),Z2430,Z2430⟩,(R Z3101 u108 108)⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4240 u56 56),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1752,Z5190,Z1752,Z1752⟩,⟨(R u82 Z2582 82),(R (R Z6989 u6 6) u70 70),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3276,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1173 u7 7),Z4328,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1847,Z5387,Z1847,Z1847⟩,⟨Z2632,(R (R (R Z7012 u6 6) u70 70) u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u74 Z501 74),Z3546,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z4612,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u44 Z2131 44),(R Z5811 u56 56),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2781,Z7703,Z2781,Z2781⟩⟩,⟨⟨(R u74 Z709 74),Z3775,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1511,(R Z4857 u8 8),Z1511,Z1511⟩,⟨(R Z2350 u38 38),(R (R Z6090 u6 6) u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R Z4012 u8 8) u36 36),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1623,Z5039,Z1623,Z1623⟩,⟨Z2450,Z6854,Z2450,Z2450⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3302,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u71 Z1193 71),Z4424,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z1889 101),Z5485,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7034 u6 6) u70 70),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3589,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),Z4672,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2207,(R Z5869 u56 56),Z2207,Z2207⟩,⟨Z2817,Z7762,Z2817,Z2817⟩⟩,⟨⟨(R u71 Z759 71),Z3817,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1530,(R Z4883 u8 8),Z1530,Z1530⟩,⟨Z2376,(R Z6319 u104 104),Z2376,Z2376⟩,(R u121 Z2973 121)⟩,⟨⟨Z989,Z4080,Z989,Z989⟩,⟨Z1646,(R Z5111 u56 56),Z1646,Z1646⟩,⟨(R u57 Z2493 57),(R (R Z6931 u6 6) u70 70),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3187⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3337,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z4508,Z1235,Z1235⟩,⟨(R u37 Z1959 37),Z5677,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2690,Z7447,Z2690,Z2690⟩⟩,⟨⟨(R u74 Z603 74),Z3633,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1422 91),(R (R Z4741 u8 8) u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2239 44),(R (R Z6044 u6 6) u70 70),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2850,(R Z7811 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R Z798 u8 8),Z3861,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1549,Z4928,Z1549,Z1549⟩,⟨Z2403,Z6556,Z2403,Z2403⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u82 Z1027 82),Z4164,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5171,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2566 u18 18),(R (R Z6976 u6 6) u70 70),(R Z2566 u18 18),(R Z2566 u18 18)⟩,Z3206⟩⟩,⟨⟨⟨Z406,Z3465,Z406,Z406⟩,⟨Z1252,(R Z4561 u36 36),Z1252,Z1252⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5768 u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u101 Z2734 101),Z7633,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z666 u69 69),Z3691,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1481 85),(R Z4781 u8 8),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2304 101),(R (R Z6068 u6 6) u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z2903⟩,⟨⟨Z817,Z3886,Z817,Z817⟩,⟨(R u91 Z1584 91),(R Z5013 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2434,(R (R Z6726 u6 6) u70 70),Z2434,Z2434⟩,(R u57 Z3106 57)⟩,⟨⟨Z1095,Z4256,Z1095,Z1095⟩,⟨(R Z1762 u66 66),(R Z5270 u36 36),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u82 Z2586 82),(R (R (R Z6993 u6 6) u70 70) u104 104),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37809 ok37809)
