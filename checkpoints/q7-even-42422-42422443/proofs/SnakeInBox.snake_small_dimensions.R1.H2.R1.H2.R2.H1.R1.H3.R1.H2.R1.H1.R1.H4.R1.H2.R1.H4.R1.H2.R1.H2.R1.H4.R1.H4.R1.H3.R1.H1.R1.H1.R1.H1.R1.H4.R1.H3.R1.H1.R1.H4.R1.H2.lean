import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s42078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889525345) (lf 1071946878649925646) (lf 57349)) (node (lf 123705863954577) (lf 1144019867797536832) (lf 123705863954577) (lf 123705863954577)) (node (lf 95507501207548606221221916) (lf 9372062967922403770396) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345474209) (lf 1153057305031344160) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1206988891270258692) (lf 3211553) (lf 1153030366191157268) (lf 1206988891270258692)) (node (lf 101716705222821) (lf 864783497096069160) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691323553) (lf 7822284272944942678060) (lf 106115691323553) (lf 106115691323553)) (node (lf 13429734148749317144620) (lf 990868892963012620) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671546515) (lf 3211631) (lf 8781496943784004911136) (lf 10671546515)) (node (lf 130853696299174) (lf 1035953268285292644) (lf 130853696299174) (lf 130853696299174)) (node (lf 14295916691) (lf 9372026958916594040896) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 999902480496836668) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506572230805) (lf 783712106397941788) (lf 1071965575582695484) (lf 121506572230805)) (node (lf 9002839869819446395028) (lf 9150593950447406153752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718556701) (lf 792710508217499660) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732019293) (lf 6936768482219049484300) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1204359) (lf 141304358969537) (lf 129755660517390) (lf 1204359)) (node (lf 8265006124671490523280) (lf 1135043454868357240) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557073053) (lf 9150368773764572102686) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 1112518862144634928) (lf 16443613413) (lf 16443613413))) (node (node (lf 97317584773261) (lf 3178801) (lf 6493992588950267789338) (lf 97317584773261)) (node (lf 1342130966965354530) (lf 1135001673762045996) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 9445602264933327044768) (lf 9372026947921477763116) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1135039063399415980) (lf 140746616209422) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 720660063086346376) (lf 3383707) (lf 891809494248849444) (lf 720660063086346376)) (node (lf 11216124826914795126824) (lf 6346382606463792283672) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122609976631495) (lf 9298240000213807661152) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 1071986462813962348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8117414157133615939732) (lf 864777999202385950) (lf 1062971571138560094) (lf 8117414157133615939732)) (node (lf 2023575) (lf 9371657643955939688476) (lf 2023575) (lf 2023575)) (node (lf 1008927827197329564) (lf 135799618306062) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719037) (lf 1071965572361469964) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1155205) (lf 9482770506746634698944) (lf 891797398547021844) (lf 1155205)) (node (lf 125905692565667) (lf 1035911486843437080) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362592287) (lf 7822257249148155150376) (lf 4362592287) (lf 4362592287)) (node (lf 8121098343) (lf 1153057306910392380) (lf 8121098343) (lf 8121098343))) (node (node (lf 14161240211) (lf 3326269) (lf 9445579727140221845530) (lf 14161240211)) (node (lf 59927477755949) (lf 1135006071808557108) (lf 59927477755949) (lf 59927477755949)) (node (lf 745539) (lf 9150620984139798331438) (lf 745539) (lf 745539)) (node (lf 132507192058031) (lf 108861987029018) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043492070650799079562) (lf 85771571781660) (lf 1153030367264899108) (lf 8043492070650799079562)) (node (lf 106114751766673) (lf 8855148807692109463576) (lf 106114751766673) (lf 106114751766673)) (node (lf 712729) (lf 12013600782) (lf 712729) (lf 712729)) (node (lf 16443547861) (lf 6493920523659648335884) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326811) (lf 1116985075893731368) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622825) (lf 6862972507520915324956) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195679) (lf 140749501890574) (lf 123710025195679) (lf 123710025195679)) (node (lf 115457138711704186634747998) (lf 846758097832804366) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 84122371432581) (lf 3326223) (lf 6936768486617095995412) (lf 84122371432581)) (node (lf 11342766243) (lf 1134992877669023772) (lf 11342766243) (lf 11342766243)) (node (lf 17114325151) (lf 6862972516317008347180) (lf 17114325151) (lf 17114325151)) (node (lf 1925227) (lf 1153057309057876060) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 3277149) (lf 6493992592248802672672) (lf 117108525703317)) (node (lf 846773498580074636) (lf 1144019868133081152) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1827023) (lf 9298023806540972556346) (lf 1827023) (lf 1827023)) (node (lf 7584210993) (lf 846766899026427940) (lf 7584210993) (lf 7584210993))) (node (node (lf 33537319477269) (lf 139647641542782) (lf 1062958375522631728) (lf 33537319477269)) (node (lf 1482931) (lf 8264925054926368129048) (lf 1482931) (lf 1482931)) (node (lf 6241869851) (lf 122057804283998) (lf 6241869851) (lf 6241869851)) (node (lf 136905708437688) (lf 9445426597056309575692) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 35736342732825) (lf 1135002772938129454) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026805) (lf 9150449837458353291292) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051105) (lf 990890334647713818) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881518900173848766) (lf 1153006175592333326) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 155655) (lf 70926621089857) (lf 999895880608120846) (lf 155655)) (node (lf 123705863938201) (lf 1008923973604081750) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557187765) (lf 7822176178857304195102) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772459235) (lf 135802974928932) (lf 15772459235) (lf 15772459235))) (node (node (lf 774698310208405636) (lf 3178789) (lf 9445723839029763080212) (lf 774698310208405636)) (node (lf 6789194545579406164104) (lf 1080956279210246184) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115557171361) (lf 9150449846254446313516) (lf 106115557171361) (lf 106115557171361)) (node (lf 132507057873125) (lf 1152998479548645388) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14429642887) (lf 3342703) (lf 1062958374448889888) (lf 14429642887)) (node (lf 1450033) (lf 1144039659342381156) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 120959567724636) (lf 2007251) (lf 2007251))) (node (node (lf 88521223348365) (lf 954848892238331932) (lf 8781641074365243818044) (lf 88521223348365)) (node (lf 1564857) (lf 9150666008041444212760) (lf 1564857) (lf 1564857)) (node (lf 12839492372788973043740) (lf 108863664783372) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727329235005) (lf 8707655913298387664908) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1335443) (lf 141304224751857) (lf 1062970465587003406) (lf 1335443)) (node (lf 15235063971) (lf 1144052853146370172) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971885) (lf 8855301933377975222302) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099008066820260004) (lf 1153019922709741616) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10805715081) (lf 3326257) (lf 6936768489915630878746) (lf 10805715081)) (node (lf 3288702989) (lf 1008901983707070510) (lf 3288702989) (lf 3288702989)) (node (lf 1736836) (lf 7084360467899201519662) (lf 1736836) (lf 1736836)) (node (lf 62129856929895) (lf 792714907404861460) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 828750302635262088) (lf 3539327) (lf 8781442902787499622436) (lf 828750302635262088)) (node (lf 106114751783085) (lf 7822122132363240767512) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951382) (lf 9372081019704308629600) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 693631310173945868) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454287) (lf 1026907585788018718) (lf 1153051260267528300) (lf 18144022454287)) (node (lf 4362543145) (lf 7822176177757792567324) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 135801497583630) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 8781641047976964751372) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1105927) (lf 3318163) (lf 8781343814799604269076) (lf 1105927)) (node (lf 125906229469349) (lf 1143997877900525592) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341883) (lf 8412724196293774934056) (lf 8523341883) (lf 8523341883)) (node (lf 8121016361) (lf 135804585820254) (lf 8121016361) (lf 8121016361))) (node (node (lf 46732801155093) (lf 3440961) (lf 1071965573300994074) (lf 46732801155093)) (node (lf 59926403915789) (lf 1026922979286351930) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794255) (lf 8264979113515059462196) (lf 1794255) (lf 1794255)) (node (lf 140203773452463) (lf 1071941382837223450) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 95667176431662) (lf 8707863092075386617892) (lf 1286173)) (node (lf 132504104607913) (lf 8855193843688383250456) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510256153) (lf 98416626565146) (lf 6510256153) (lf 6510256153)) (node (lf 1040503) (lf 8191020978444014092300) (lf 1040503) (lf 1040503))) (node (node (lf 855771900802187414) (lf 1008900883859898412) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8254873627) (lf 8855220867485170778140) (lf 8254873627) (lf 8254873627)) (node (lf 140202833862815) (lf 990890334245060628) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457101795695841518534718) (lf 1062930883167813646) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 684626317392527492) (lf 3326229) (lf 8707655917696434176020) (lf 684626317392527492)) (node (lf 11745419427) (lf 864777999537930270) (lf 11745419427) (lf 11745419427)) (node (lf 35738221944865) (lf 8855220876281263800364) (lf 35738221944865) (lf 35738221944865)) (node (lf 876643) (lf 1071986461069115443) (lf 876643) (lf 876643))) (node (node (lf 117110136348821) (lf 3211615) (lf 8781388857392947822624) (lf 117110136348821)) (node (lf 1062952877763625100) (lf 1135023663994601556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845519) (lf 9298167921729048674362) (lf 16040845519) (lf 16040845519)) (node (lf 70926084186161) (lf 1062939681140604964) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 51131384602653) (lf 783709907374686232) (lf 8707854091473201627184) (lf 51131384602653)) (node (lf 1482805) (lf 9150449835259330035736) (lf 1482805) (lf 1482805)) (node (lf 16846135515) (lf 130853897306222) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 891800696545083404) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756950164884652056) (lf 864793392365174842) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064504365) (lf 9150548916650155622428) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838173) (lf 806241101060374560) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841393) (lf 108862388830222) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 548883) (lf 116061638510494949099438144) (lf 108864268107790) (lf 548883)) (node (lf 106113677861009) (lf 1080987063388209219) (lf 106113677861009) (lf 106113677861009)) (node (lf 103916399665325) (lf 7895981169550786134046) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772442787) (lf 846775148047990832) (lf 15772442787) (lf 15772442787))) (node (node (lf 1215997190170861574) (lf 3309861) (lf 9445804903823055896596) (lf 1215997190170861574)) (node (lf 828759099802173576) (lf 810742500590780460) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 106115288670369) (lf 9150539918246993887276) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307900350637) (lf 90169080578062) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 8707854082677108604960) (lf 10330428900450345598996)) (node (lf 35737416622121) (lf 1117024658647875696) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916693) (lf 9150666041026793046100) (lf 14295916693) (lf 14295916693)) (node (lf 2023635) (lf 140750777024640) (lf 2023635) (lf 2023635))) (node (node (lf 121506840682637) (lf 1116978478823964700) (lf 9445732868219250393148) (lf 121506840682637)) (node (lf 1564851) (lf 6198817663272125448220) (lf 1564851) (lf 1564851)) (node (lf 123709890977949) (lf 999897532962947084) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792886373586534460) (lf 8117414146134136815628) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483134469) (lf 141304224686273) (lf 1071978764487606286) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 774702708455473176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808194401697964) (lf 9150666011339979096094) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1108016365720846534) (lf 135802975125564) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1204243) (lf 3522869) (lf 8707655920994969059354) (lf 1204243)) (node (lf 7315234853) (lf 1116988374764159022) (lf 7315234853) (lf 7315234853)) (node (lf 127008023044231) (lf 8265006131814288850990) (lf 127008023044231) (lf 127008023044231)) (node (lf 110621361578709332567834670) (lf 999880490264281108) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 50031738740763) (lf 9664815171) (lf 8191201135623248773156) (lf 50031738740763)) (node (lf 97318524493969) (lf 9150287705672744402968) (lf 97318524493969) (lf 97318524493969)) (node (lf 6510272597) (lf 9150666050922397696102) (lf 6510272597) (lf 6510272597)) (node (lf 7852564533) (lf 108861046505484) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165839) (lf 1144001176099864606) (lf 9445732885811436437596) (lf 52229017165839)) (node (lf 12953526453) (lf 8855193845887406506012) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 16577511438) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131228) (lf 9445732841830971326476) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 891800697081954324) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 783712106733486108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 9371954888128416448552) (lf 12953575599) (lf 12953575599)) (node (lf 7584129065) (lf 135805659562094) (lf 7584129065) (lf 7584129065))) (node (node (lf 83418980840616371454885892) (lf 3195211) (lf 8781641055673546145818) (lf 83418980840616371454885892)) (node (lf 130304007577765) (lf 1135009370343440442) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794187) (lf 8855301945472603127860) (lf 1794187) (lf 1794187)) (node (lf 9372026984762365821102) (lf 846764700003172384) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51129505521691) (lf 116557897359444) (lf 891816092124020784) (lf 51129505521691)) (node (lf 8855301943827497320616) (lf 8264916047727113371672) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 991329) (lf 98417297653796) (lf 991329) (lf 991329)) (node (lf 2089207) (lf 5903651734897633214476) (lf 2089207) (lf 2089207))) (node (node (lf 999903581552459926) (lf 1144008872681259052) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 138001394393243) (lf 7084387479601361141788) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265145767599913156766) (lf 1071955127537877012) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358887647) (lf 738675003700232206) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 756688309946753156) (lf 3244315) (lf 8191201126827155750932) (lf 756688309946753156)) (node (lf 15503515783) (lf 1080950781652107294) (lf 15503515783) (lf 15503515783)) (node (lf 70922862469153) (lf 6862999537914772619308) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846266603) (lf 76974940864524) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 8191147090228696973344) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 1080981567977685078) (lf 7449485359) (lf 7449485359)) (node (lf 16175079569) (lf 9150548936441364922432) (lf 16175079569) (lf 16175079569)) (node (lf 132507192107185) (lf 108863463424048) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51131384569869) (lf 1008889888743620632) (lf 8781650074967428808752) (lf 51131384569869)) (node (lf 93091568025198314593337364) (lf 8855392002071987912728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070875) (lf 135799081385996) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 8781370831999322030092) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357631641) (lf 1116994971498381370) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570860077) (lf 9298167905236374257692) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321437) (lf 108863664947232) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808609) (lf 1071944679626637326) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1138821) (lf 141304359002337) (lf 1071960072789655566) (lf 1138821)) (node (lf 7084274890716363292816) (lf 1117024658312331376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100906021021) (lf 7895990176750040891422) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 990888681219186736) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961593105864873598982) (lf 3244331) (lf 891800697484607514) (lf 9961593105864873598982)) (node (lf 7181131823) (lf 1008900884195442732) (lf 7181131823) (lf 7181131823)) (node (lf 7121298999747529801888) (lf 9150593961442522431532) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104396091565) (lf 120955406614542) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520954912905) (lf 3391869) (lf 8781650066171335786528) (lf 88520954912905)) (node (lf 62125695672361) (lf 1144050654458658936) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443416725) (lf 9150666042126304673878) (lf 16443416725) (lf 16443416725)) (node (lf 2056371) (lf 1153042460013756508) (lf 2056371) (lf 2056371))) (node (node (lf 121508719730837) (lf 774706006654812190) (lf 999920076843630684) (lf 121508719730837)) (node (lf 1564823) (lf 7895918118056491204636) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 1071955127001006092) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180221) (lf 9445579719443640451084) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074084997) (lf 141303956119745) (lf 1153052355081388046) (lf 11074084997)) (node (lf 88255274414894044227608580) (lf 864774701003046936) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808193998979228) (lf 9150359772062875484200) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870067985174806694) (lf 1062952878165819452) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 3522875) (lf 8117414153830718210074) (lf 10134659219)) (node (lf 33538393350181) (lf 1026919680751468596) (lf 33538393350181) (lf 33538393350181)) (node (lf 126458200121478) (lf 8855446057362144362542) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507192090855) (lf 720660611901685786) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10404369013426366930962) (lf 102263910064186) (lf 990900780679266340) (lf 10404369013426366930962)) (node (lf 132503030849681) (lf 6641539518842936737816) (lf 132503030849681) (lf 132503030849681)) (node (lf 794711) (lf 9372081028500401651824) (lf 794711) (lf 794711)) (node (lf 16712114357) (lf 1071933684510212108) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572614550765582) (lf 954855489308098600) (lf 8781713150650979549278) (lf 86441664369572614550765582)) (node (lf 12953526441) (lf 6862963500321660567580) (lf 12953526441) (lf 12953526441)) (node (lf 105784551419033653416149022) (lf 129754385448974) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9335178535360133824700) (lf 693635708220506126) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 891803995751907463) (lf 3162383) (lf 8781370836397368541204) (lf 891803995751907463)) (node (lf 8412526040113556504708) (lf 1008892088102420508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325087) (lf 8855473075661373751336) (lf 12819325087) (lf 12819325087)) (node (lf 991345) (lf 1062970470351863900) (lf 991345) (lf 991345))) (node (node (lf 117108257235091) (lf 3227993) (lf 9445732849527552720922) (lf 117108257235091)) (node (lf 103915460010125) (lf 1035933477075992640) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 9298239976024551850036) (lf 7449862223) (lf 7449862223)) (node (lf 7584211053) (lf 1062937482117349408) (lf 7584211053) (lf 7584211053))) (node (node (lf 33537051025421) (lf 131951060148336) (lf 8781496952580097933360) (lf 33537051025421)) (node (lf 8855301943827363070096) (lf 9297933715856727310360) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12691900407449786155032) (lf 13289021576) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1056889) (lf 8117261023746805940236) (lf 1056889) (lf 1056889))) (node (node (lf 53328528793629) (lf 954858787842981934) (lf 53328528793629) (lf 53328528793629)) (node (lf 9224227824150620029082) (lf 9297996768450533867548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371950412022486253726) (lf 806241100657721370) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140203773386943) (lf 990876586591076366) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1206988891270258692) (lf 3522845) (lf 990900779605524500) (lf 1206988891270258692)) (node (lf 3825606697) (lf 774711504548495400) (lf 3825606697) (lf 3825606697)) (node (lf 96718788228421268019740704) (lf 7084387488397454164012) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941613) (lf 738667313829806092) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 3260781) (lf 891816091050278944) (lf 10268893331)) (node (lf 7449468943) (lf 1080987065535823968) (lf 7449468943) (lf 7449468943)) (node (lf 131956429406352) (lf 9298167925027583557696) (lf 131956429406352) (lf 131956429406352)) (node (lf 141303419347121) (lf 1071953477465129008) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 103914654638235) (lf 1143997877564981272) (lf 9445804919216218685488) (lf 103914654638235)) (node (lf 134702859460757) (lf 9150548914451132366872) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810525) (lf 1112477078286237708) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 891802895568371724) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357598865) (lf 1008911878976176192) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723839311917) (lf 9150666010240467468316) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101321377) (lf 1062947929088426016) (lf 15101321377) (lf 15101321377)) (node (lf 70927023611969) (lf 108862657298446) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 155653) (lf 70926889525313) (lf 846773490995822606) (lf 155653)) (node (lf 123708011454623) (lf 1008922874092453972) (lf 123708011454623) (lf 123708011454623)) (node (lf 95509714830349899919622172) (lf 9372080982320913285148) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 17248821409) (lf 806241101328810020) (lf 17248821409) (lf 17248821409))) (node (node (lf 95118293082253) (lf 3244321) (lf 8191345242015231868948) (lf 95118293082253)) (node (lf 97318121808009) (lf 954855489643642920) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197744817) (lf 7896071249239915102252) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429788193594314407980) (lf 999876092217769996) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14429642899) (lf 3260783) (lf 9445579730438756728864) (lf 14429642899)) (node (lf 130854635831471) (lf 1080989264559079524) (lf 130854635831471) (lf 130854635831471)) (node (lf 14698602707) (lf 9298276011418640646208) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 1062952875280138300) (lf 2023669) (lf 2023669))) (node (node (lf 103914386186381) (lf 810733704162213916) (lf 1153030368875511868) (lf 103914386186381)) (node (lf 9002857884217955877012) (lf 9371954879332323426328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12839492374438441861204) (lf 1112485874379390988) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492573) (lf 891809492638236684) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1335431) (lf 141304358904033) (lf 130855172161550) (lf 1335431)) (node (lf 303139) (lf 1135043453861691459) (lf 303139) (lf 303139)) (node (lf 139101174472877) (lf 9371729702649489375262) (lf 139101174472877) (lf 139101174472877)) (node (lf 134706081079461) (lf 1071955129416925232) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10805715085) (lf 3211569) (lf 891802896507895834) (lf 10805715085)) (node (lf 1417261) (lf 837765197866680366) (lf 1417261) (lf 1417261)) (node (lf 9445602263833815416992) (lf 9298276000423524368428) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1135037413930598572) (lf 693635715602530324) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 828750302635278484) (lf 3408255) (lf 8117360116132747804708) (lf 828750302635278484)) (node (lf 11216124835161333678124) (lf 6420169582758764707864) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 118211661586583) (lf 9372026976508780085344) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 1153051256106778732) (lf 2007157) (lf 2007157))) (node (node (lf 8117414157133615939724) (lf 954849991749959710) (lf 1071978770393317470) (lf 8117414157133615939724)) (node (lf 9076653869361316282518) (lf 6346436651858344083484) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232520860) (lf 98417028366350) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653533) (lf 1153030365654286348) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074183301) (lf 9482770504547611443392) (lf 8117261028144852451348) (lf 11074183301)) (node (lf 125906229436579) (lf 1080947483117223960) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523358271) (lf 8265006128515753967656) (lf 8523358271) (lf 8523358271)) (node (lf 925799) (lf 120959568076892) (lf 925799) (lf 925799))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 990900780008177690) (lf 7748434236364146507923)) (node (lf 59926672416781) (lf 864793392700719162) (lf 59926672416781) (lf 59926672416781)) (node (lf 876611) (lf 9150666020136072118318) (lf 876611) (lf 876611)) (node (lf 140203907735759) (lf 990876589544407066) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8043618172539944263818) (lf 86871083409438) (lf 8707854084876131860516) (lf 8043618172539944263818)) (node (lf 132504104607917) (lf 9150296712871999160344) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120885273) (lf 16577003534) (lf 8120885273) (lf 8120885273)) (node (lf 16443547829) (lf 6936642381429482881036) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365609119) (lf 783720902490964012) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622809) (lf 7084333436405832597532) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 806234503185203220) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711704186634747966) (lf 108861583425550) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 92919001325701) (lf 3195157) (lf 891809493175107604) (lf 92919001325701)) (node (lf 11745435815) (lf 756691608480841758) (lf 11745435815) (lf 11745435815)) (node (lf 9371810785588751483038) (lf 7084333445201925619756) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449976939) (lf 1062971569863491678) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 3293533) (lf 891802896910549024) (lf 99516071190661)) (node (lf 1062952877965025444) (lf 1008922874427998292) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1958095) (lf 8412670162993851039802) (lf 1958095) (lf 1958095)) (node (lf 70926084202545) (lf 108862658117668) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 51129505521685) (lf 702645114081869848) (lf 1071965574777389104) (lf 51129505521685)) (node (lf 1532083) (lf 9150368770466037219352) (lf 1532083) (lf 1532083)) (node (lf 6376087579) (lf 129754385678444) (lf 6376087579) (lf 6376087579)) (node (lf 140754200477880) (lf 6051252709085342334988) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 53330676293661) (lf 1144009972192886830) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026797) (lf 9298023790048298139676) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838175) (lf 1112510064575086618) (lf 8657838175) (lf 8657838175)) (node (lf 9408965512754617893054) (lf 738678302235164686) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 286727) (lf 70926620958785) (lf 1062946276330831886) (lf 286727)) (node (lf 106113677893777) (lf 1080981567642140758) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557187757) (lf 8264898036627138740254) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789603) (lf 1062947929356861476) (lf 15369789603) (lf 15369789603))) (node (node (lf 774704907479523466) (lf 3195173) (lf 8781650059574266019860) (lf 774704907479523466)) (node (lf 828759099802173604) (lf 1116985076229275688) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 106115557105825) (lf 9298023798844391161900) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104396091627) (lf 81372987424782) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7895918115861830975622) (lf 3391859) (lf 1071965573703647264) (lf 7895918115861830975622)) (node (lf 26941189365801) (lf 1080990364070707302) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241820693) (lf 8412679184486756958292) (lf 6241820693) (lf 6241820693)) (node (lf 2007219) (lf 122059079352414) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638229) (lf 963856091493089308) (lf 9445723861019995635772) (lf 103914654638229)) (node (lf 1515687) (lf 9298239960631389061144) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441811996) (lf 135802974732300) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68726792364093) (lf 8781442889593360089100) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 729663413244969092) (lf 141304224751841) (lf 1071977664975962126) (lf 729663413244969092)) (node (lf 1017911383462019235) (lf 702645114417414168) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100905971869) (lf 9150539910550412492830) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892455) (lf 1153018270221000752) (lf 1892455) (lf 1892455))) (node (node (lf 11879456905) (lf 3375413) (lf 891809493577760794) (lf 11879456905)) (node (lf 7315267629) (lf 1026916382216585262) (lf 7315267629) (lf 7315267629)) (node (lf 1867908) (lf 9297969756748374245422) (lf 1867908) (lf 1867908)) (node (lf 69826572574823) (lf 846758102933405716) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269787) (lf 3178881) (lf 9445525689442251440164) (lf 1269787)) (node (lf 97318524526737) (lf 7895909108658213191704) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108003719927611542) (lf 8855473108646722584676) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566565) (lf 720652908340822028) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165851) (lf 1080950781316562974) (lf 1153052359779156078) (lf 52229017165851)) (node (lf 4362543129) (lf 8264898035527627112476) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 103366105989134) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527037) (lf 9445723834631716569100) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 9445426601454356086804) (lf 1543626759)) (node (lf 125905424130181) (lf 711654512695427100) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341871) (lf 8855446054063609479208) (lf 8523341871) (lf 8523341871)) (node (lf 843817) (lf 129755660517427) (lf 843817) (lf 843817))) (node (node (lf 83417800140907063963435012) (lf 3522881) (lf 1153030366593810458) (lf 83417800140907063963435012)) (node (lf 59927477723149) (lf 1035930178541109306) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925327) (lf 8855274923874838855732) (lf 1925327) (lf 1925327)) (node (lf 9372026984762366017742) (lf 1153006176130039834) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 18143888236565) (lf 98965711314996) (lf 8781650068370359042084) (lf 18143888236565)) (node (lf 132503030800529) (lf 6420241640352802766872) (lf 132503030800529) (lf 132503030800529)) (node (lf 991317) (lf 135800021909530) (lf 991317) (lf 991317)) (node (lf 974951) (lf 8707529812508821061644) (lf 974951) (lf 974951))) (node (node (lf 999887088878043286) (lf 1080958477897957420) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 94905178124558541550665754) (lf 6862999529118679597084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 999897533499818004) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358985967) (lf 1071938082556772366) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 756683911430455428) (lf 3424537) (lf 8781442893991406600212) (lf 756683911430455428)) (node (lf 15503515811) (lf 954849992085504030) (lf 15503515811) (lf 15503515811)) (node (lf 70922862567473) (lf 9150368781461153497132) (lf 70922862567473) (lf 70922862567473)) (node (lf 1007723) (lf 1071986465699643500) (lf 1007723) (lf 1007723))) (node (node (lf 6641530511650192507012) (lf 3277151) (lf 6936768493214165762080) (lf 6641530511650192507012)) (node (lf 8707709976289488437388) (lf 1144030863249358932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16175079631) (lf 9298239979323086733370) (lf 16175079631) (lf 16175079631)) (node (lf 8657969201) (lf 1071946880395362340) (lf 8657969201) (lf 8657969201))) (node (node (lf 33537050976269) (lf 837753102903230488) (lf 8781641067768174051376) (lf 33537050976269)) (node (lf 33538661720085) (lf 7896161310237346398232) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853147) (lf 135805659054190) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 8117288045344570212364) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516225564) (lf 954865384912748602) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 33539064504349) (lf 9371909845535072895004) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321697) (lf 1112485875721568288) (lf 6510321697) (lf 6510321697)) (node (lf 70927023841377) (lf 990879885126008846) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548899) (lf 116061638501487749844697152) (lf 990895278289027086) (lf 548899)) (node (lf 123705863905425) (lf 1117015862219309152) (lf 123705863905425) (lf 123705863905425)) (node (lf 139100906021045) (lf 8264916051025648255006) (lf 139100906021045) (lf 139100906021045)) (node (lf 1053968771944571042) (lf 1112492473865175088) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 1216014782356905990) (lf 3326245) (lf 6051252716781923729434) (lf 1216014782356905990)) (node (lf 828759099802157192) (lf 864785696119324716) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 141300197695665) (lf 8265105209906579554348) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104127639725) (lf 96766150443022) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88520954929301) (lf 3187075) (lf 8781641058972081029152) (lf 88520954929301)) (node (lf 62125695688745) (lf 1135039057157390448) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443482325) (lf 9372062998708729348180) (lf 16443482325) (lf 16443482325)) (node (lf 2023603) (lf 999920072682881116) (lf 2023603) (lf 2023603))) (node (node (lf 121508719763613) (lf 1134992877333479452) (lf 8781713131959281877052) (lf 121508719763613)) (node (lf 1466535) (lf 6420178592157042720796) (lf 1466535) (lf 1466535)) (node (lf 121510733455517) (lf 1112511163147206668) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224768237) (lf 8191201122429109239820) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2483200005) (lf 141304224555201) (lf 1153043558988234766) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 783709907710230552) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808194401697948) (lf 7084324435803647606824) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1108016365720846502) (lf 1112510066856788028) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1543675923) (lf 3359031) (lf 8781442897289941483546) (lf 1543675923)) (node (lf 4094009357) (lf 1135002773273673774) (lf 4094009357) (lf 4094009357)) (node (lf 126458200178887) (lf 8855301942174068244526) (lf 126458200178887) (lf 126458200178887)) (node (lf 110620845065368920025317422) (lf 1062930885047582740) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10404224882845128286226) (lf 83572212391960) (lf 8707709969688055742500) (lf 10404224882845128286226)) (node (lf 132503030849705) (lf 9371648634557661675544) (lf 132503030849705) (lf 132503030849705)) (node (lf 712789) (lf 9372026979807314968678) (lf 712789) (lf 712789)) (node (lf 16980582645) (lf 990868890009583628) (lf 16980582645) (lf 16980582645))) (node (node (lf 17044242358287) (lf 774711504212951080) (lf 8781713149551467921500) (lf 17044242358287)) (node (lf 12416622761) (lf 9150341751067296202780) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451359) (lf 120958292295694) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513900345131196) (lf 8781713105571002810380) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355786375) (lf 3260685) (lf 8117288049742616723476) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 864776900026302492) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 8486529186987256873000) (lf 12953575583) (lf 12953575583)) (node (lf 991333) (lf 140750777376896) (lf 991333) (lf 991333))) (node (node (lf 83418980840616371656237060) (lf 3260747) (lf 9445723842328297963546) (lf 83418980840616371656237060)) (node (lf 103915728511117) (lf 1144016569598197818) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925259) (lf 9298023803242437673012) (lf 1925259) (lf 1925259)) (node (lf 9372026984762097385646) (lf 108862389682208) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 15944730714125) (lf 117657408987222) (lf 8117414165925346115632) (lf 15944730714125)) (node (lf 8855234388183685070992) (lf 8412490000317058220056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 794649) (lf 98418102960176) (lf 794649) (lf 794649)) (node (lf 2023655) (lf 6493947545257412608012) (lf 2023655) (lf 2023655))) (node (node (lf 1318945) (lf 810743599766863918) (lf 1318945) (lf 1318945)) (node (lf 138001528610971) (lf 7822257242551085383708) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371954918371161194654) (lf 1112519959777230868) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358756543) (lf 792718200033984526) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1155211) (lf 3277083) (lf 8707709960891962720276) (lf 1155211)) (node (lf 8486285992611741450374) (lf 1116979578671136798) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241712) (lf 7084360466799689891884) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040943843) (lf 666609719791747084) (lf 16040943843) (lf 16040943843))) (node (node (lf 1237015) (lf 3178861) (lf 8707655924293503942688) (lf 1237015)) (node (lf 61026184060943) (lf 1117010364996714582) (lf 61026184060943) (lf 61026184060943)) (node (lf 16107962574) (lf 9371909865326282195008) (lf 16107962574) (lf 16107962574)) (node (lf 17248952559) (lf 990888684172312624) (lf 17248952559) (lf 17248952559))) (node (node (lf 85837127663781805736280084) (lf 1080947482781679640) (lf 9445732861622180626480) (lf 85837127663781805736280084)) (node (lf 103916265447589) (lf 9150539907251877609496) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569883) (lf 806229005090111500) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 9445453618654073847820) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357631633) (lf 1135009370007896122) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570860061) (lf 9371954881531346681884) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490653) (lf 990890335050367008) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808577) (lf 1153009474127265806) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 1153024867290284046) (lf 1204357)) (node (lf 8265006124671624773784) (lf 1117024657037197379) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557138605) (lf 8264925058224903012382) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676963) (lf 990888683031461936) (lf 15906676963) (lf 15906676963))) (node (node (lf 88520417976457) (lf 3260715) (lf 8117288053041151606810) (lf 88520417976457)) (node (lf 1342104577880981538) (lf 1026915282704957484) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 9445602264933595545776) (lf 9298167914032467279916) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104127590573) (lf 122054918258702) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101715631349909) (lf 3416479) (lf 8781713116566119088160) (lf 101715631349909)) (node (lf 62126769446957) (lf 1144052853481914492) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269653364884) (lf 9372081014206750490710) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1859795) (lf 1062971566977810526) (lf 1859795) (lf 1859795))) (node (node (lf 121508719730829) (lf 783713205909569566) (lf 1062970471626932316) (lf 121508719730829)) (node (lf 2023615) (lf 8264852999531353325596) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 1112519959240359948) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067049149) (lf 990900779068653580) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1122437) (lf 141303419248833) (lf 5903651739295679725588) (lf 1122437)) (node (lf 99517145063587) (lf 954846693550620696) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 8264925063722461151272) (lf 1564735) (lf 1564735)) (node (lf 7584145509) (lf 1112518862949941308) (lf 7584145509) (lf 7584145509))) (node (node (lf 10403094675) (lf 3178813) (lf 8191201130125690634266) (lf 10403094675)) (node (lf 26941055082509) (lf 1035926880006225972) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575865442438) (lf 9150593962542034059310) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 140203907735787) (lf 738675010411200538) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10404369013426501148690) (lf 105562444947520) (lf 999907979934023716) (lf 10404369013426501148690)) (node (lf 106114751766697) (lf 7084261376612771282968) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967255) (lf 9372081032898448162936) (lf 8120967255) (lf 8120967255)) (node (lf 16980549861) (lf 1152998479010840588) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572064459407374) (lf 1008898684836642856) (lf 9445795937305731367006) (lf 86441664369572064459407374)) (node (lf 12953526425) (lf 7084324429206577840156) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 135805524606990) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872510601273245884) (lf 720657306387382286) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 84122371432583) (lf 3211535) (lf 9445453623052120358932) (lf 84122371432583)) (node (lf 8412526040113757855876) (lf 1035913685866692636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325179) (lf 9150620980841263448104) (lf 17114325179) (lf 17114325179)) (node (lf 8121098281) (lf 1071977669606621276) (lf 8121098281) (lf 8121098281))) (node (node (lf 117108525670547) (lf 3178845) (lf 8781713113267584204826) (lf 117108525670547)) (node (lf 130304812884133) (lf 1080969473349779520) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 9372026952319524274228) (lf 6375989263) (lf 6375989263)) (node (lf 70926084202605) (lf 1071944681372106784) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 51129237069837) (lf 136349106659448) (lf 9445579739234849751088) (lf 51129237069837)) (node (lf 434227) (lf 9371720692151699734552) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 16577511560) (lf 1794139) (lf 1794139)) (node (lf 140754200477940) (lf 8191048000041778364428) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 35736342749209) (lf 1008901983371526190) (lf 35736342749209) (lf 35736342749209)) (node (lf 1126003273486450842) (lf 9371783744745506291740) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 1112485875318915098) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 999883785980035086) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 147336437276676) (lf 3440927) (lf 999907978860281876) (lf 147336437276676)) (node (lf 97318121824421) (lf 783718703803252776) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228420168508112928) (lf 8264979109117012951084) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 68727060930661) (lf 792710509358350348) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671562903) (lf 3309933) (lf 8117414157129253093408) (lf 10671562903)) (node (lf 131403519221927) (lf 1117015862554853472) (lf 131403519221927) (lf 131403519221927)) (node (lf 16107962512) (lf 9371954901322555981888) (lf 16107962512) (lf 16107962512)) (node (lf 16175177905) (lf 1153018270757945392) (lf 16175177905) (lf 16175177905))) (node (node (lf 121506840682651) (lf 711654512359882780) (lf 990900782289879100) (lf 121506840682651)) (node (lf 6936804533563976614036) (lf 8412724187497681911832) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725987057749) (lf 806234502648332300) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 8117306059743079727116) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677910169) (lf 1080969473014235200) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311901) (lf 9298239962830412316700) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490593) (lf 1112518861070893088) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889590897) (lf 990882084149297166) (lf 70926889590897) (lf 70926889590897)))))) (node (node (node (node (node (lf 286725) (lf 70926889394241) (lf 108863462703118) (lf 286725)) (node (lf 88521223381137) (lf 1117009265149542484) (lf 88521223381137) (lf 88521223381137)) (node (lf 95509714816837451367415836) (lf 6420223629252828135454) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1153045214564941984) (lf 1112485875990003748) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 6346382602072256233604) (lf 3277089) (lf 8707854076080038838292) (lf 6346382602072256233604)) (node (lf 101716168319113) (lf 1026913083681701928) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744801) (lf 8265006130714777223212) (lf 141300197744801) (lf 141300197744801)) (node (lf 13429788191944845590572) (lf 1062926487001071628) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671546503) (lf 3285391) (lf 990900780410830880) (lf 10671546503)) (node (lf 1071961176731410598) (lf 1117018061578109028) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 9372062987713613070400) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 1071960074534895676) (lf 2056437) (lf 2056437))) (node (node (lf 121506572230797) (lf 837755301926486044) (lf 8191345264005464424508) (lf 121506572230797)) (node (lf 93696104730989123072213014) (lf 8855464059666025971736) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839366271999406669852) (lf 846775145632071692) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492541) (lf 8117360102938608271372) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1204363) (lf 141304358904001) (lf 140750776958990) (lf 1204363)) (node (lf 319523) (lf 1144050654123114616) (lf 319523) (lf 319523)) (node (lf 139101174472861) (lf 8264979101420431556638) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676901) (lf 1112519961656279088) (lf 15906676901) (lf 15906676901))) (node (node (lf 11879456909) (lf 3260721) (lf 8781388854094412939290) (lf 11879456909)) (node (lf 3288703013) (lf 864786795630952494) (lf 3288703013) (lf 3288703013)) (node (lf 15369674885) (lf 9372062976718496792620) (lf 15369674885) (lf 15369674885)) (node (lf 1135039063399366828) (lf 720657313366802452) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 828746454143238280) (lf 3441023) (lf 8191147092427720228900) (lf 828746454143238280)) (node (lf 11216124835161333661736) (lf 6641530511643681980440) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 122609976533143) (lf 9298276029010826690656) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 1153052355618406510) (lf 8389599349) (lf 8389599349))) (node (node (lf 8117414157133615890572) (lf 963857191004717086) (lf 1153043563686133854) (lf 8117414157133615890572)) (node (lf 4362543157) (lf 6420223628153316507676) (lf 4362543157) (lf 4362543157)) (node (lf 1135028616763703452) (lf 135800423710734) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653501) (lf 8191345237617185357836) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1220741) (lf 9482761497348356702400) (lf 8191048004439824875540) (lf 1220741)) (node (lf 99517413531813) (lf 1116976280136253464) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341807) (lf 8265096200508301541416) (lf 4228341807) (lf 4228341807)) (node (lf 7584145449) (lf 135804451602524) (lf 7584145449) (lf 7584145449))) (node (node (lf 1220629) (lf 3375425) (lf 999907979262935066) (lf 1220629)) (node (lf 33538124849165) (lf 954865385248292922) (lf 33538124849165) (lf 33538124849165)) (node (lf 876635) (lf 9298276001523035996206) (lf 876635) (lf 876635)) (node (lf 140203907735727) (lf 999883788799164442) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043618171440365453450) (lf 92368641548328) (lf 8781641061171104284708) (lf 8043618171440365453450)) (node (lf 132503030833297) (lf 6346436649659320827928) (lf 132503030833297) (lf 132503030833297)) (node (lf 794709) (lf 98416223911956) (lf 794709) (lf 794709)) (node (lf 16443416757) (lf 891794099475218444) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218076311) (lf 837764098019508268) (lf 122606218076311) (lf 122606218076311)) (node (lf 1531963) (lf 7822203199355556839452) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 1112485874916261908) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634616894) (lf 990873288056143886) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92919001391241) (lf 3227925) (lf 8117360107336654782484) (lf 92919001391241)) (node (lf 11342766215) (lf 774706006990356510) (lf 11342766215) (lf 11342766215)) (node (lf 1581121) (lf 8264925065921484406828) (lf 1581121) (lf 1581121)) (node (lf 893035) (lf 1153043562411065438) (lf 893035) (lf 893035))) (node (node (lf 117108257235077) (lf 3342685) (lf 8117306070738196004896) (lf 117108257235077)) (node (lf 1062946280693858444) (lf 1035944472192270420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 8486457139288823463994) (lf 14966972615) (lf 14966972615)) (node (lf 8657969261) (lf 990882087102545956) (lf 8657969261) (lf 8657969261))) (node (node (lf 33537319477261) (lf 711652313336627224) (lf 1153030368070205488) (lf 33537319477261)) (node (lf 1466531) (lf 8855247886883911794712) (lf 1466531) (lf 1466531)) (node (lf 14967087323) (lf 129751499858028) (lf 14967087323) (lf 14967087323)) (node (lf 8523849851) (lf 6493974566855176880140) (lf 8523849851) (lf 8523849851))) (node (node (lf 53330676293657) (lf 1008905281906409524) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026781) (lf 8412670146501176623132) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338081) (lf 1112511164086730778) (lf 6510338081) (lf 6510338081)) (node (lf 2105473) (lf 792721498568917006) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 548871) (lf 70926084087873) (lf 1071953475719790606) (lf 548871)) (node (lf 123705863938193) (lf 1117010364661170262) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557187741) (lf 8855193846986918133790) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772475619) (lf 1071955128611618852) (lf 15772475619) (lf 15772475619))) (node (node (lf 774704907278172292) (lf 3227941) (lf 8781713109969049321492) (lf 774704907278172292)) (node (lf 792726454291169416) (lf 1134999474738790440) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 141300197728433) (lf 9371810775139363586092) (lf 141300197728433) (lf 141300197728433)) (node (lf 132507057873069) (lf 84671522357262) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253401) (lf 3539315) (lf 1153030366996463648) (lf 1253401)) (node (lf 35737416622125) (lf 1117019161089736806) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804051) (lf 9150548947436481200212) (lf 14832804051) (lf 14832804051)) (node (lf 2056439) (lf 129755660746860) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 1008892087766876188) (lf 8707863105269526151228) (lf 121506840682645)) (node (lf 1515671) (lf 9372026936926361485336) (lf 1515671) (lf 1515671)) (node (lf 123709890978005) (lf 990890333708189708) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658419772) (lf 9445525676248111906828) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1089541) (lf 141304224751809) (lf 1153042459476590606) (lf 1089541)) (node (lf 1351717) (lf 711652313672171544) (lf 1351717) (lf 1351717)) (node (lf 139100905906333) (lf 8412724190796216795166) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407143526599) (lf 1153057306105086000) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879587985) (lf 3391797) (lf 8117360110635189665818) (lf 11879587985)) (node (lf 4094009381) (lf 1035923581471342638) (lf 4094009381) (lf 4094009381)) (node (lf 15302557828) (lf 7084387489496965791790) (lf 15302557828) (lf 15302557828)) (node (lf 69826572574767) (lf 108861584375828) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 32437673631771) (lf 3211649) (lf 891816091318714404) (lf 32437673631771)) (node (lf 132503030849709) (lf 8264843990133075312664) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553853078) (lf 9150621013826612281444) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566549) (lf 738667307118739468) (lf 8389566549) (lf 8389566549))) (node (node (lf 18144022421519) (lf 1116979578335592478) (lf 8707863122861712195676) (lf 18144022421519)) (node (lf 8120705081) (lf 8412471988117571960860) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 135802302988302) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664395965) (lf 8707863078881247084556) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 6493974571253223391252) (lf 2617368583)) (node (lf 125906229502117) (lf 756690508969213980) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 9150593959243499175976) (lf 8523341855) (lf 8523341855)) (node (lf 8121098341) (lf 129755661099116) (lf 8121098341) (lf 8121098341))) (node (node (lf 83418980732527781374738436) (lf 3547567) (lf 8191345245313766752282) (lf 83418980732527781374738436)) (node (lf 103915728511141) (lf 1080966174814896186) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695883) (lf 9297996781644673400884) (lf 1695883) (lf 1695883)) (node (lf 9372026984762366017710) (lf 738678308946083872) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 18143888236557) (lf 102264246198330) (lf 9445795905419894161444) (lf 18143888236557)) (node (lf 132504104607889) (lf 7084324427007554584600) (lf 132504104607889) (lf 132504104607889)) (node (lf 696345) (lf 98417029218336) (lf 696345) (lf 696345)) (node (lf 974935) (lf 8781316788803793485836) (lf 974935) (lf 974935))) (node (node (lf 999903581619609754) (lf 1116987274916986924) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 105016045559963) (lf 7084360458003596869660) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699579551) (lf 1062947928283119636) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985951) (lf 1153002877057400846) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 756688309476966532) (lf 3162395) (lf 9445525680646158417940) (lf 756688309476966532)) (node (lf 11745419399) (lf 963857191340261406) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567457) (lf 9297942734051098345516) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040960235) (lf 1153051258992459884) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 891809493980413984) (lf 7822122132367603810436)) (node (lf 1433647) (lf 1008923973939626070) (lf 1433647) (lf 1433647)) (node (lf 15101190289) (lf 9298276008120105762874) (lf 15101190289) (lf 15101190289)) (node (lf 141303419363565) (lf 1153011673688178724) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 51129237020685) (lf 864774700667502616) (lf 9445723854422925869104) (lf 51129237020685)) (node (lf 93089501971846011145191444) (lf 8265096191712208519192) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14967070931) (lf 140749501956224) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 8191075021639542636556) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516225560) (lf 1008908580441292858) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570860085) (lf 8855446047466539712540) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313249) (lf 846775146974248992) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841345) (lf 999887084514967566) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304359002361) (lf 999902477677985806) (lf 9518817198302440767492)) (node (lf 123708011454617) (lf 1135030260728823904) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399599773) (lf 9371720695450234617886) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 108863665078320) (lf 1876069) (lf 1876069))) (node (node (lf 1216014783430647814) (lf 3162411) (lf 6493974574551758274586) (lf 1216014783430647814)) (node (lf 3959808045) (lf 954857688666898476) (lf 3959808045) (lf 3959808045)) (node (lf 141300197695649) (lf 9371909854331165917228) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104396091621) (lf 103363220307982) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 84122774184073) (lf 3219847) (lf 9445723845626832846880) (lf 84122774184073)) (node (lf 62126769446959) (lf 1144046256412147824) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832803989) (lf 8486511197877514797142) (lf 14832803989) (lf 14832803989)) (node (lf 2056419) (lf 1062970467466182748) (lf 2056419) (lf 2056419))) (node (node (lf 103914386137229) (lf 1144000076588236828) (lf 9445795918614033694780) (lf 103914386137229)) (node (lf 1466519) (lf 6641539521041959993372) (lf 1466519) (lf 1466519)) (node (lf 139103053766813) (lf 1062947927746248716) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224768221) (lf 8707709956493916209164) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 9463472261) (lf 141303956250849) (lf 1071986461069115406) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 810731505474502680) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401632412) (lf 8264916056523206393896) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1108012517094375590) (lf 999902483382517820) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812111379) (lf 3424567) (lf 9445525683944693301274) (lf 1812111379)) (node (lf 7315365933) (lf 837768496401563700) (lf 7315365933) (lf 7315365933)) (node (lf 117661570228358) (lf 9150449847353957941294) (lf 117661570228358) (lf 117661570228358)) (node (lf 110621361578709332567638062) (lf 1071938084302340116) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10404368998033204142098) (lf 85771235647516) (lf 8781496945983028166692) (lf 10404368998033204142098)) (node (lf 106114751783057) (lf 6198817661073102192664) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120885333) (lf 9298276037806919712880) (lf 8120885333) (lf 8120885333)) (node (lf 16712114405) (lf 999876089398542348) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636696870927) (lf 783718703467708456) (lf 9445795936206219739228) (lf 34636696870927)) (node (lf 12416622745) (lf 9297915703657241051164) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418591) (lf 135804450734094) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345000124) (lf 9445795892225754628108) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355901063) (lf 3293453) (lf 8191075026037589147668) (lf 13355901063)) (node (lf 8412490009117514285188) (lf 954848892573876252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114341567) (lf 8855464068462118993960) (lf 17114341567) (lf 17114341567)) (node (lf 8120999977) (lf 140754065866880) (lf 8120999977) (lf 8120999977))) (node (node (lf 86321931657363) (lf 3293515) (lf 8707863086577828479002) (lf 86321931657363)) (node (lf 130304812916909) (lf 1008911879311720512) (lf 130304812916909) (lf 130304812916909)) (node (lf 128657491869834) (lf 9298167918430513791028) (lf 128657491869834) (lf 128657491869834)) (node (lf 9372022478413690945710) (lf 990879888079290400) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537051025429) (lf 123154967126112) (lf 8191201142220318539824) (lf 33537051025429)) (node (lf 8855301943827497320592) (lf 8855211858086892765208) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120967193) (lf 135801498304560) (lf 8120967193) (lf 8120967193)) (node (lf 2023639) (lf 6936669403027247153164) (lf 2023639) (lf 2023639))) (node (node (lf 18144022470681) (lf 837765197531136046) (lf 18144022470681) (lf 18144022470681)) (node (lf 855787295844221082) (lf 8264979100320919928860) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161129118) (lf 1153019920830693396) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578824415) (lf 846761396367736846) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1269899) (lf 3293467) (lf 8781496937186935144468) (lf 1269899)) (node (lf 1384489) (lf 1134993977180651550) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241696) (lf 8264952087519248678956) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846282987) (lf 693631317556019212) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 3195245) (lf 8781442900588476366880) (lf 2080579607)) (node (lf 3154436111) (lf 1144031962760986710) (lf 3154436111) (lf 3154436111)) (node (lf 15034073232) (lf 8855446067257749012544) (lf 15034073232) (lf 15034073232)) (node (lf 16175194289) (lf 999895883427070000) (lf 16175194289) (lf 16175194289))) (node (node (lf 88521223397525) (lf 1116976279800709144) (lf 8781713125362212110384) (lf 88521223397525)) (node (lf 103916265447573) (lf 8265105198911463276568) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846119067) (lf 1112473779751305228) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 6493992581253686394892) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677910173) (lf 954868683447631936) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221977645) (lf 9150611967044938924060) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025212065) (lf 1112510064977739808) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023743073) (lf 792723697592205326) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1335429) (lf 141304358969585) (lf 120959567364110) (lf 1335429)) (node (lf 8265006124671624773776) (lf 1135039056821846128) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557138589) (lf 8486285987109820284958) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497681061) (lf 1112510066051481648) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 97316510998665) (lf 3309867) (lf 8707583863400931000346) (lf 97316510998665)) (node (lf 1342130966160048162) (lf 1080958478233501740) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 9445602264933595545760) (lf 9371954890327439704108) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1135039063399416036) (lf 129751499767822) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 101715094446217) (lf 3539325) (lf 9445795903220870905888) (lf 101715094446217)) (node (lf 62126769446953) (lf 5829873772398985314328) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 9150621011627589025888) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 1071978766232567902) (lf 1859763) (lf 1859763))) (node (node (lf 6936696433977169445004) (lf 810734803673841694) (lf 1071977670881689692) (lf 6936696433977169445004)) (node (lf 1368215) (lf 8855148809891132719132) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 1153019920293822476) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 999907978323410956) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 9482770506747171700928) (lf 6493947549655459119124) (lf 10000375941)) (node (lf 125905424130211) (lf 963853892805378072) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592315) (lf 8412499016312405999656) (lf 4362592315) (lf 4362592315)) (node (lf 843877) (lf 1071960077420576828) (lf 843877) (lf 843877))) (node (node (lf 14161191059) (lf 3277117) (lf 8707709964190497603610) (lf 14161191059)) (node (lf 59926672416805) (lf 1080962876280012852) (lf 59926672416805) (lf 59926672416805)) (node (lf 745551) (lf 8486529190285791756334) (lf 745551) (lf 745551)) (node (lf 132507192090799) (lf 792718205939744794) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102815008792731) (lf 83572548526104) (lf 1062958374717325348) (lf 102815008792731)) (node (lf 97318390276241) (lf 7822131139562495524888) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510272537) (lf 98415687041036) (lf 6510272537) (lf 6510272537)) (node (lf 16980549845) (lf 5682263784414951669772) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615255) (lf 1080956278874701864) (lf 9445804944504986124382) (lf 88521357615255)) (node (lf 16711688377) (lf 9150359765465805717532) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 130853897093134) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089087) (lf 738671705165299726) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92918464454791) (lf 3260687) (lf 891802896105242644) (lf 92918464454791)) (node (lf 1368103) (lf 1080949682140479516) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 9150666016837537234984) (lf 12819226783) (lf 12819226783)) (node (lf 925737) (lf 1112519964609069148) (lf 925737) (lf 925737))) (node (node (lf 86321931657349) (lf 3195229) (lf 9445795899922336022554) (lf 86321931657349)) (node (lf 130303739076749) (lf 1116998270368809024) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731087) (lf 8265006138411358617658) (lf 7449731087) (lf 7449731087)) (node (lf 62129856946225) (lf 1153009474664923168) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51131384569883) (lf 138548129915004) (lf 990900781484572720) (lf 51131384569883)) (node (lf 483379) (lf 7084333434206809341976) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 120958292656220) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284664) (lf 8707556834106585333772) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53328528793625) (lf 1080959577409585198) (lf 53328528793625) (lf 53328528793625)) (node (lf 1126004372998078618) (lf 8265006121918684200988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338141) (lf 846775146571595802) (lf 6510338141) (lf 6510338141)) (node (lf 9445881521099734106302) (lf 1062934181702746126) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 147337511018500) (lf 3490079) (lf 1062958373643583508) (lf 147337511018500)) (node (lf 92919941079177) (lf 810740301567524904) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691421873) (lf 8855274919476792344620) (lf 106115691421873) (lf 106115691421873)) (node (lf 68727060930605) (lf 846753704886894604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268893319) (lf 3342701) (lf 8191201133424225517600) (lf 10268893319)) (node (lf 104465417232550) (lf 1135030261064368224) (lf 104465417232550) (lf 104465417232550)) (node (lf 14430150867) (lf 9150666030031676768320) (lf 14430150867) (lf 14430150867)) (node (lf 17248952497) (lf 108864268730428) (lf 17248952497) (lf 17248952497))) (node (node (lf 86322065875085) (lf 756690508633669660) (lf 999907981544636476) (lf 86322065875085)) (node (lf 9002857885867424759972) (lf 8486511163792654336024) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555767837) (lf 792710503654096908) (lf 53332555767837) (lf 53332555767837)) (node (lf 9372081034554964132026) (lf 8707601870102859120652) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863954585) (lf 1116998270033264704) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810925) (lf 9372026939125384740892) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821469) (lf 1071955128343183392) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590881) (lf 999889283538255886) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 548869) (lf 70926621089889) (lf 990888681219162126) (lf 548869)) (node (lf 106113677893785) (lf 1135023663659057236) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899516968988) (lf 7084306415907579953182) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504023779) (lf 846775147242684452) (lf 15504023779) (lf 15504023779))) (node (node (lf 702640716170477700) (lf 3326241) (lf 8781641052375011262484) (lf 702640716170477700)) (node (lf 101716705222793) (lf 1035920282936459304) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115557171377) (lf 8486367059599694495788) (lf 106115557171377) (lf 106115557171377)) (node (lf 13429788193594314358828) (lf 1071933686255829004) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14429708439) (lf 3309935) (lf 999907979665588256) (lf 14429708439)) (node (lf 130854635823270) (lf 1135032460087623780) (lf 130854635823270) (lf 130854635823270)) (node (lf 981902380739747986) (lf 9372081002112122585152) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007267) (lf 1153024867827712060) (lf 2007267) (lf 2007267))) (node (node (lf 121508719730843) (lf 864776899690758172) (lf 8707854098070271393852) (lf 121508719730843)) (node (lf 1515699) (lf 9371972893730832941080) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861148) (lf 1112492471449255948) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889361469) (lf 8191147079233580695564) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1335435) (lf 141304358772929) (lf 999920069864292366) (lf 1335435)) (node (lf 11208532131) (lf 1144050653250650179) (lf 11208532131) (lf 11208532131)) (node (lf 103915996946589) (lf 8265006123018195828766) (lf 103915996946589) (lf 103915996946589)) (node (lf 16443547813) (lf 1153018270220443696) (lf 16443547813) (lf 16443547813))) (node (node (lf 97317584773257) (lf 3309873) (lf 9445471640749164757018) (lf 97317584773257)) (node (lf 4094042157) (lf 963865987433283630) (lf 4094042157) (lf 4094042157)) (node (lf 1867988) (lf 9372080991117006307372) (lf 1867988) (lf 1867988)) (node (lf 1957999) (lf 738671711876317204) (lf 1957999) (lf 1957999))) (node (node (lf 828750302635278472) (lf 3506559) (lf 8707655926492527198244) (lf 828750302635278472)) (node (lf 97318524526761) (lf 7084252369413516525592) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553951430) (lf 9372063005305799114848) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131093) (lf 666609712007069708) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302559) (lf 1008893187278503966) (lf 1071986466974711916) (lf 1302559)) (node (lf 3825639449) (lf 7084306414808068325404) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232471708) (lf 98418102239246) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224522429) (lf 8707854071681992327180) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1351813) (lf 3162371) (lf 8707556838504631844884) (lf 1351813)) (node (lf 125905692598437) (lf 1134990678645768216) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341791) (lf 9298113868637915480104) (lf 4228341791) (lf 4228341791)) (node (lf 991335) (lf 122059079704670) (lf 991335) (lf 991335))) (node (node (lf 29139004497941) (lf 3408193) (lf 1062958374046236698) (lf 29139004497941)) (node (lf 59927477723173) (lf 1008908580776837178) (lf 59927477723173) (lf 59927477723173)) (node (lf 1486246157188972610) (lf 7084387492795500675124) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203773485287) (lf 1062934183582466074) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 8043618172539877081226) (lf 94567664803884) (lf 9445723847825856102436) (lf 8043618172539877081226)) (node (lf 106114751733905) (lf 8264898033328603856920) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120967253) (lf 135799619256340) (lf 8120967253) (lf 8120967253)) (node (lf 991351) (lf 8117234002149041668108) (lf 991351) (lf 991351))) (node (node (lf 122608365592731) (lf 864785695783780396) (lf 122608365592731) (lf 122608365592731)) (node (lf 4094124059) (lf 8264925057125391384604) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862863) (lf 846775146168942612) (lf 140202833862863) (lf 140202833862863)) (node (lf 115457138711701987074490430) (lf 999880487445102606) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 6198790635083801870468) (lf 3277077) (lf 8191147083631627206676) (lf 6198790635083801870468)) (node (lf 15503532199) (lf 783713206245113886) (lf 15503532199) (lf 15503532199)) (node (lf 35738356162593) (lf 8486285994806401679404) (lf 35738356162593) (lf 35738356162593)) (node (lf 909419) (lf 1153057309192093790) (lf 909419) (lf 909419))) (node (node (lf 117110136316053) (lf 3162463) (lf 8707601881097975398432) (lf 117110136316053)) (node (lf 1062952877965025420) (lf 1080980468466057300) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040714439) (lf 9150539925943575281722) (lf 16040714439) (lf 16040714439)) (node (lf 7584194609) (lf 999889286357303332) (lf 7584194609) (lf 7584194609))) (node (node (lf 51129505521677) (lf 774702708119928856) (lf 8191345257408394657840) (lf 51129505521677)) (node (lf 1466515) (lf 8265006119719660945432) (lf 1466515) (lf 1466515)) (node (lf 14832853203) (lf 135805524836460) (lf 14832853203) (lf 14832853203)) (node (lf 8389615675) (lf 6936696424625011425292) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625612834976808796184) (lf 1135006071473012788) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311931) (lf 8265105201110486532124) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 1062947928685772826) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841401) (lf 846764694902669326) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 286739) (lf 116061638510497148659695712) (lf 1153018270220419086) (lf 286739)) (node (lf 123708011454621) (lf 1135024763170685014) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472891) (lf 6420241643651337650206) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 1153019921904435236) (lf 15504007331) (lf 15504007331))) (node (node (lf 43433863667727) (lf 3260709) (lf 9445795896623801139220) (lf 43433863667727)) (node (lf 828755251310133384) (lf 783720902826508332) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 141300197728417) (lf 8265096202707324796972) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104127639781) (lf 87970057289742) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 2214797333) (lf 3252619) (lf 8191345248612301635616) (lf 2214797333)) (node (lf 62125695688749) (lf 1144040758854008934) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510330785941) (lf 9150593983432754987092) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023651) (lf 130855172374638) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638221) (lf 1080949681804935196) (lf 8781650081564498575420) (lf 103914654638221)) (node (lf 2023609) (lf 9372062965723380514840) (lf 2023609) (lf 2023609)) (node (lf 139103322218715) (lf 1112510063635562508) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 891816089708101644) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409392645) (lf 141304224686305) (lf 1062971565098647566) (lf 1409392645)) (node (lf 55528894341157) (lf 756688309945958424) (lf 55528894341157) (lf 55528894341157)) (node (lf 7084401006900703232156) (lf 9150593953745941037086) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143297191) (lf 108864269082684) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 792721505079361672) (lf 3424565) (lf 8191147086930162090010) (lf 792721505079361672)) (node (lf 3020201997) (lf 1080959577745129518) (lf 3020201997) (lf 3020201997)) (node (lf 15302557828) (lf 9297996778346138517550) (lf 15302557828) (lf 15302557828)) (node (lf 110621361578709332567834702) (lf 990873291009523732) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 50029859676187) (lf 3309953) (lf 8117414159328276348964) (lf 50029859676187)) (node (lf 106114751783081) (lf 8855139800492854706200) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798001593970114710) (lf 9150666049822886068324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 792710503452491788) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636831121423) (lf 1134993976845107230) (lf 8781650099156684619868) (lf 34636831121423)) (node (lf 8120639513) (lf 8486258964412544385052) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701903) (lf 13289021454) (lf 69825498701903) (lf 69825498701903)) (node (lf 139104127525053) (lf 8781650055176219508748) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10134560903) (lf 3195149) (lf 6936696429023057936404) (lf 10134560903)) (node (lf 125906229436549) (lf 774704907478728732) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575611) (lf 9298167911833444024360) (lf 12953575611) (lf 12953575611)) (node (lf 925797) (lf 130855172726894) (lf 925797) (lf 925797))) (node (node (lf 83418980840616371656237074) (lf 3162443) (lf 8707854079378573721626) (lf 83418980840616371656237074)) (node (lf 97318390243469) (lf 1116994971833925690) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925339) (lf 8265006135112823734324) (lf 1925339) (lf 1925339)) (node (lf 8855513644349823500462) (lf 792721504474628128) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 33537319477275) (lf 105562781081664) (lf 9445804912619148918820) (lf 33537319477275)) (node (lf 7084346957107568115856) (lf 7822194189957278826520) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120868889) (lf 135800424562720) (lf 8120868889) (lf 8120868889)) (node (lf 2040055) (lf 9445399575458545303564) (lf 2040055) (lf 2040055))) (node (node (lf 999903581619609750) (lf 1135001673426501676) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 138001528627387) (lf 9297969746852769595420) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918371161194702) (lf 1112518860265586708) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985919) (lf 720660604922314766) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 756688309946753158) (lf 3195163) (lf 8117414150532183326740) (lf 756688309946753158)) (node (lf 15503581351) (lf 1008893187614048286) (lf 15503581351) (lf 15503581351)) (node (lf 35737953509409) (lf 9371729710346070769708) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906726115) (lf 1153057310265835630) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822230218758660702340) (lf 3342687) (lf 8117360113933724549152) (lf 7822230218758660702340)) (node (lf 3288719375) (lf 1035945571703898198) (lf 3288719375) (lf 3288719375)) (node (lf 16174932113) (lf 8265105220901695832128) (lf 16174932113) (lf 16174932113)) (node (lf 16175194349) (lf 846773496096194608) (lf 16175194349) (lf 16175194349))) (node (node (lf 51131384569877) (lf 963853892469833752) (lf 8707863098672456384560) (lf 51131384569877)) (node (lf 93091568025198314593337380) (lf 8412670144302153367576) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 98415686041612) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 8707583855704349605900) (lf 16980599003) (lf 16980599003))) (node (node (lf 10625756967207516209176) (lf 1080966174479351866) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33539064438813) (lf 9150593952646429409308) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838113) (lf 1112492472791433248) (lf 8657838113) (lf 8657838113)) (node (lf 70927023808625) (lf 1062937480237678606) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1106053) (lf 141304359002353) (lf 1062952873400696846) (lf 1106053)) (node (lf 123708011454609) (lf 1144037459983581280) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100906021037) (lf 7084333437505344225310) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315693667) (lf 135802975027248) (lf 7315693667) (lf 7315693667))) (node (node (lf 1216014783430770703) (lf 3195179) (lf 6936696432321592819738) (lf 1216014783430770703)) (node (lf 7181131821) (lf 963864887921655852) (lf 7181131821) (lf 7181131821)) (node (lf 141300197630113) (lf 8855446056262632734764) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507057823917) (lf 13288669198) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 88520954929289) (lf 3375485) (lf 8707863089876363362336) (lf 88520954929289)) (node (lf 35737416605737) (lf 1135043455203901560) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206549) (lf 9150593984532266614870) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056403) (lf 1071977666720940124) (lf 2056403) (lf 2056403))) (node (node (lf 121506572181645) (lf 756691608145297438) (lf 9445804925813288452156) (lf 121506572181645)) (node (lf 1564839) (lf 6862900449926877265948) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 1112518859728715788) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768189) (lf 8781496932788888633356) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 10000343173) (lf 141303956250817) (lf 1153051255569743886) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 837753103238774808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298010295745849426076) (lf 8855211866882985787432) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1108016365720617126) (lf 1112511166368432188) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5570207763) (lf 3359035) (lf 891816090647625754) (lf 5570207763)) (node (lf 7315234829) (lf 864790094165835828) (lf 7315234829) (lf 7315234829)) (node (lf 126457663250566) (lf 9298023799943902789678) (lf 126457663250566) (lf 126457663250566)) (node (lf 110621361578709332299202606) (lf 1153002877595156500) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10404369013426501156891) (lf 94567328669740) (lf 9445579732637779984420) (lf 10404369013426501156891)) (node (lf 132504104607919) (lf 6346391613663047041048) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167513) (lf 9372063014101892137072) (lf 5839167513) (lf 5839167513)) (node (lf 16712114389) (lf 1062926485121253388) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882915343) (lf 864783496760524840) (lf 9445804943405474496604) (lf 52228882915343)) (node (lf 16711622837) (lf 6420241642551826022428) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186958) (lf 122057803939854) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513899808129212) (lf 9445804899425009385484) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13356032135) (lf 3326221) (lf 8707583860102396117012) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 963856091828633628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325103) (lf 9150611973642008690728) (lf 12819325103) (lf 12819325103)) (node (lf 827433) (lf 1112511168515915868) (lf 827433) (lf 827433))) (node (node (lf 99516071190675) (lf 3342667) (lf 8781650062872800903194) (lf 99516071190675)) (node (lf 130304007577741) (lf 1026926277821235264) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 9150666023434607001652) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 999887087334047776) (lf 1974385) (lf 1974385))) (node (node (lf 51129237069845) (lf 125353990381668) (lf 8707709976285125509168) (lf 51129237069845)) (node (lf 8855301943827497287824) (lf 9150359763266782461976) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 991257) (lf 103366106611772) (lf 991257) (lf 991257)) (node (lf 2039929) (lf 891797398010150924) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749213) (lf 864786795295408174) (lf 35736342749213) (lf 35736342749213)) (node (lf 1126004373065261234) (lf 9150422815860589019164) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918370892693662) (lf 806232304564568090) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140204578693311) (lf 108861986127886) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1155085) (lf 3326235) (lf 9445579723841686962196) (lf 1155085)) (node (lf 3288670245) (lf 1144001176435408926) (lf 3288670245) (lf 3288670245)) (node (lf 96718788228421268288176160) (lf 9297969755648862617644) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1126030764565946594) (lf 720652915320291340) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5838675991) (lf 3244397) (lf 9445525687243228184608) (lf 5838675991)) (node (lf 4228243471) (lf 1026943870007279712) (lf 4228243471) (lf 4228243471)) (node (lf 16107815056) (lf 9150593972437638709312) (lf 16107815056) (lf 16107815056)) (node (lf 17248952557) (lf 1062946278210371632) (lf 17248952557) (lf 17248952557))) (node (node (lf 88521223397517) (lf 1134990678310223896) (lf 9445795912016963928112) (lf 88521223397517)) (node (lf 103915996881045) (lf 8855401009271242670104) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029675162) (lf 806232303625043980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816699) (lf 6936714439023520940044) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863954589) (lf 963875882702389312) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311925) (lf 9150620974244193681436) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821471) (lf 1112511164489383968) (lf 17248821471) (lf 17248821471)) (node (lf 70927023743041) (lf 846766893925957646) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1138823) (lf 141304358969569) (lf 122059079008270) (lf 1138823)) (node (lf 8265006124671624741008) (lf 1144046256076603504) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139101174472885) (lf 8855220868584682405918) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789605) (lf 1062947930162167856) (lf 15369789605) (lf 15369789605))) (node (node (lf 9731940489) (lf 3326251) (lf 8781370839695903424538) (lf 9731940489)) (node (lf 1342130966965370924) (lf 1116987275252531244) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 9445602264933595480224) (lf 9150666019036560490540) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1080994218402152620) (lf 130851011411982) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 101715631349897) (lf 3359103) (lf 6936768495413189017636) (lf 101715631349897)) (node (lf 11215908654132681343016) (lf 6198808653873847435288) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376054867) (lf 9150666047623862812768) (lf 6376054867) (lf 6376054867)) (node (lf 1728691) (lf 1153043559525384286) (lf 1728691) (lf 1728691))) (node (node (lf 8117288054694580748428) (lf 837756401438113822) (lf 1153042464174506076) (lf 8117288054694580748428)) (node (lf 2023591) (lf 9150296715071022415900) (lf 2023591) (lf 2023591)) (node (lf 1135030266232520916) (lf 98416222961678) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719069) (lf 1062958373106712588) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074117765) (lf 9482770506747171569856) (lf 6936669407425293664276) (lf 11074117765)) (node (lf 99517413499043) (lf 1008889889079164952) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592303) (lf 9150368779262130241576) (lf 4362592303) (lf 4362592303)) (node (lf 6913040425) (lf 1153024870713393212) (lf 6913040425) (lf 6913040425))) (node (node (lf 10403111059) (lf 3309885) (lf 8781496940485470027802) (lf 10403111059)) (node (lf 33538393350157) (lf 1116991673299042356) (lf 33538393350157) (lf 33538393350157)) (node (lf 876623) (lf 9150611976940543574062) (lf 876623) (lf 876623)) (node (lf 140203907735783) (lf 846761401468289050) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6862900449933387776138) (lf 83572547936280) (lf 1071965573972082724) (lf 6862900449933387776138)) (node (lf 132503030833321) (lf 8264852997332330070040) (lf 132503030833321) (lf 132503030833321)) (node (lf 991319) (lf 135799082385420) (lf 991319) (lf 991319)) (node (lf 16980549813) (lf 5903624713299868942348) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282395) (lf 1080956277062393896) (lf 9445804952201567518828) (lf 105014166282395)) (node (lf 12416524441) (lf 6641611578635998052380) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862875) (lf 135805658841102) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023726687) (lf 792714901499052046) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 92919001325703) (lf 3293455) (lf 8781388850795878055956) (lf 92919001325703)) (node (lf 3154452519) (lf 1116978479159509020) (lf 3154452519) (lf 3154452519)) (node (lf 17114325167) (lf 9372026945722454507560) (lf 17114325167) (lf 17114325167)) (node (lf 991273) (lf 1153042462899437660) (lf 991273) (lf 991273))) (node (node (lf 99516339658901) (lf 3244381) (lf 9445804907121590779930) (lf 99516339658901)) (node (lf 130304812884109) (lf 1135012668878323776) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695943) (lf 8855301948771138011194) (lf 1695943) (lf 1695943)) (node (lf 8657969263) (lf 792723703497883684) (lf 8657969263) (lf 8657969263))) (node (node (lf 18143888187405) (lf 138548129792067) (lf 999907980739330096) (lf 18143888187405)) (node (lf 417811) (lf 7895990173451506008088) (lf 417811) (lf 417811)) (node (lf 8255152219) (lf 135804451094620) (lf 8255152219) (lf 8255152219)) (node (lf 1153058410315284664) (lf 8781343810401557757964) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293663) (lf 1116988374428614702) (lf 53330676293663) (lf 53330676293663)) (node (lf 1548349) (lf 8855301932278463594524) (lf 1548349) (lf 1548349)) (node (lf 70925010329693) (lf 1112492472388780058) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099733975230) (lf 1071941381091704846) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 147337511141389) (lf 3178785) (lf 1071965572898340884) (lf 147337511141389)) (node (lf 97318121824393) (lf 837761899331797032) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691421857) (lf 9297996777246626889772) (lf 106115691421857) (lf 106115691421857)) (node (lf 13429788193594314408036) (lf 108861047504908) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14429659287) (lf 3162479) (lf 8707709967489032486944) (lf 14429659287)) (node (lf 1071961176731410598) (lf 1144037460319125600) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698586323) (lf 9298239982621621616704) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011731837104) (lf 990895281242079292) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 103914386186389) (lf 774704907143184412) (lf 1062958376327938108) (lf 103914386186389)) (node (lf 9002857885867424759956) (lf 8855446045267516456984) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057693) (lf 806241099718197260) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 8781388846397831544844) (lf 2072701) (lf 2072701))) (node (node (lf 106113677910161) (lf 1135012668542779456) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570745373) (lf 9298275991627431346204) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101304993) (lf 1153019921635999776) (lf 15101304993) (lf 15101304993)) (node (lf 70926889590849) (lf 1062939679260966926) (lf 70926889590849) (lf 70926889590849)))))))
set_option maxRecDepth 524288 in
private def p42078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc22c887307aa072448283df03a607fc42e8987012e10fc23b4297a60e24d40398f8d09a2168c8b68075216a1584807930b098e0f1414c829723be025a2d7c075216a13442d1916d0ac201cc7c69307131a24d40d3900f22e607442d7845908ba4c2c4c2930926270a642635311931a265426884cd0b9e262c2d59172a60f01d485a80731f1a13440a49306a61f49dc00f84cd096a4592986c07300fe3e32985c8cf11a2234c4898915120a213442d8873012e024c000800900f20a54099429780ea42d40398f8d09a2168c8b6815b0ac201fc4c28297098d4c2603a90b500e63e342688981260f168c982c15b22d94c0e00f84cd096e4592980c8cb119a24722e6c1d300ea009c00c801f099a4bfc0e585cd08c20724912895503ca24f297fc94303be255297ec94303b624f297dc911115d22de49088b6a5f301cc0e980af09e2019450981e512e94bde0ef8964a5eb076c0f289a6a5e728540f28976a5e3098c17e838905154bbe22e82fca5cf4b9c4e8503b928240ec4a152ed80ea01cc7b68f51036e3caa975c15b1d714ba64a7895b0fe62582973c9c70fe62732972c2670c694b8e4c887ef13294b867a6814d20910cbe131832f05f94b7e3a7875ca5bb1d3c8fa52db8e761a543d852d988a6128296bc263060d4b563a791f6a56b1c5c3da52af88be1b3a951c73b25454a9e03992a6a45f48bc95792b4a5a705bc7ac52bd931a1ff44c948b188b64af2425c84b11610dc61ad8370a5a31d443b587daa077075c4a74f4980ea01cc81d92d11e92053482252d180ea06c40d58fb8a59f16640cf52838b36083c94152cd818e2672965c361083e0ec439f837ea50701d40399282a59301d40398025003203b4077842b034541564d08809135540ee03a8fbb20aa06dc81d52c7a58e1ffc3fd89faa58f287440489fea58b074c0ed92bf135d4b0e4ae87ff129d0cd619a92c189420e2c17e52bf80ea17240e552bd80ea4aee1b1877707b94ae6039834305ce01cc013801906861a5c12b82e0a56f1a643db52b59402202c50b52b3a566285c3f38a14a5671ff43f88a28a5631cec3da41dd83ba26821c1c36107054abe3f887f313f14ab63628300a51f01d41b1928ea5571dac3d952a986c20ec41bf52a78d320b9a952c14d207d4a8e34a87b2a5434a8450a87ff13f14a863fe880b13fd4a7e07d84610391073607d84530391072e0e5839903994a760ab8f50a53707a494cc84f252f2454440527788c249da94ad03f02b641ba949c73f0f694a4622a84a0a51f113c1ea527780ea041c93b528d8e9e1ce4945c3b70eb94a263038634918f231c456c91b11594a1e3bb87dea50b059c81d5283884a068a940c76b0e4149fe3a18380a4fb01d4039802500321074077819ea4f749ec40187e9140149ee4ff87f7145149e60ad814d20a549de2e681d0a4eb0d841be438186c20e02939ce9305f23be2938c2ef05e24002935c07324d649be15782b11f1149b65108a250fda27f2935c0731eeb449c15b8f74a4d320145105267856e199434143038ed61f72180c301072e0c0a932cb570a8e2d3a433c90510cd498e2b58140a4c306fc0de81450f770d8c1eb870d07450dee1b0837a8f6f1eec38287b6a4bf0d8c3b883daa4bb1d5407f84fd0a51496e3a78735244d496639d87b924af1c54314525586c60f52928c74f24a1270639e87b8937326ec4e08547137122ce21f8479070a22cc46252218e9e4882251c75304d6183c31941298e0a1c5c28d412182520e34090449f89460e2424f5253a3ce233a928c3c10e6e1d82927ccfb1a462024693524d87120e5c147524b99fa34d43f68d36a493063428a85a0a48f06440208086a48b209c22a87dea4870efc1485241807e485291fc189247548f6070923b80e600f40434493877607ec09344838926120c1d1408980e60b7401f8088a47300f40cb8086a46f0ef43b15235808212aa918c74f246148ce0398041011148c61e08762a45f289450987f913f918de31b83990fc148b63aa86bb09aa140c2e587750a520e643ef522b859e0222914c3bf01fe049a31bc7510a521c5c3ed429384ce18da146c28d07160a4a913c3c10ec1489607d80f90ba22dce268802a96db2db45b98b790a622e02911c3c30ec548861e1876096db2dac5ba853516d92dae29d854716d5487e13786070c65487639a875aa43700c415d807d24330c8490bc84f122a228a90ac0730111484e4898894a423214c470c90511c12126424889ca41f009c271866d09a9483608c80eaa4171bec27c520991da2242903c56d0e4148162718306a4071bbc336869e912f245444b520185e602528ffc09523af475c44b51fd8c521bbc31951fb8ae213528e9c03123a601f28fcc66705e20a728fbc3c123eb1ccc3af51f3877e0a2a8f8c3bb094147be36e8680a3db199434048ab870a22ac459c921116547ae141806aa3d322548f3c9131099479637791e389c613da8f0c4bf0539477e4268859922621628eec1170745476e489886ca3b321bc8ebc91510b5475647d88ed10a9474e11a91d190a22236487888c81bb132c27a40d581aa037401551cf8ea6099c1d151cd88b61ddc1ec424b847a092c01551cb80a612da8e4c3bb040e048a8e3c3bb0422049a8e2c26f0c71342e133863296df151c2aa853b16de342c8e1c0ff0a5147061d283e108e5) (q (ReplayFast.packedGroup 6 0x6400f87370ebe0f0403641b38ac606dc09a413187321282097c9db052a272207bc20f093d01e63af922e809b082c24f401589a201d403984cd1f1a42d480780f7002a0a5c3e0804d036e45cc2ea88b102624c640978149040a082c0c9818d1266456c83682b3078e02d403c8855109a23b4489889d10da0a7c2628138825f00543e0813126320a5c26684d100ea42d4807804d036e45cc2ea88b100e63e342d181b3025a0564097893922b61ebc8bb82b70cca01f442a885711da230c44e88d7053e023c26341b39c5a00542688297099a01d485a900f009a06dc8b985d10262168427e8e290baa168c3b5873d0e421dfc3e09319116201cc7c684d3004e261403d83c710aa456c47687af11f645dc15b86650d0a0a6430a83010d92184a098c01500ea42d40398f8d22da056c49d4111816a04d2026d303002b03dc03a90b500e63e3400c8025002a45b40268149029a054c87b906d042606d2026c075216a403c00a916d009a03dc71681110be2072c4bd859913461534299854b12ca26944d691c307861c243af4111840208344bd404d835206dc87b85f522e5005607b900f1c5601d485a80731f1a389c0ad813103a608041098217041a258c4c3897b126a03d41d5844108f2232448888b510d60e14088804d044a02d4017801500f6479c423413180ea42d42b080731f1a056c80790f7035204c448a885b0366000400493208367403c00f84cd0126024426d82ed22ca45cc98485c3096904c62b0815b109e21bc03d8003026903de8078e2b1c4e01d4039813112860a5c0d9894905ee0bd417c825d128207dc95f81cb12c216a42e287c712a6247c49289211222231445a8931033e4c1449e80f7070a0ebc1d3895b251a252a982c07501f6037c0e4894b08b2114c4a691c1129d24c60988943052e01d412e894103ee072c2e289530b3210ae299895084bb04c44a1829700ea42d40398f8d003200940a4814d02a6056c87b906d22da07f40dac51501d906ce0988943052e01d485a80731f1a117417e839d039207440fb85f5260a2502098c075216a403c0db9173035243dc0d981b51c5601cc7c68e27026217d48b6815b12820824107893d129e0eac23c88c9118a244449088b5123e0e1412e82f512920c0417e86a708be1f1c4b04131926201d485a900f036e45cc0d490f7034e01cc7c684d1099a10ac98885d5116225341e3915b031641b4017807b10ae230c46b813112924ab427c4131811e04c249dc4cd09ea4c943e08297201e01d485a80731f1a13442669303036e45cc2ea88b11276081414c52538f5e168a49dc297099a134403a90b5201e4c0c0db91730baa22c40d987c11c5601cc7c68e2726360a6410589330aa625a2499d00f00ea42d40d981d31c5601cc7c68e2705ea023c98983c722b6062c836802f126601ec9298130926724ec9858932a62725ac98589e8826304c49894299926a26044c2808f05320a5409884c724a601fa992c297201e01d485a84d1099a4c0c0db91730baa4ab4279531b83a626344b889db04160bd44fc930b875622ca981c297134e006425484ab0e8238b42a88553135a25941e1875e8f830a5c8078075216a01cc7c684cd21ee06a40a684f30f824c2c4cd82f922f11f0618086c126050f2624f8421081a26644cf829513360cd62288334852f01d414b931b0792253c213c45309420e340e443c9852e10ac807931b21ee250403a81cb0b5238ac85a84d1099a17344b085cf0886041c0e4845908ba25344a483c9078e0be414a87c122b6251c48f84271242252c991c8c523814c6e14b931103e24c6a990c07b263f04d498ed1db10994c6e14b89550aa624f298bc55512794c5608385aea62310ac4a045af89fa14aa215c075216a01cc7c684d1029a054c0ad931521ed0a5e03a90b500e63e347168019004a0a5c215814902b205340a9815b22b643dc836916d0f5e1eb40fc80eb22ee10a41ba82b70ebe27244e6855512cd10ae0d3900f1c56389c21581d303fe07cc0fc8963130e0eac988891510b64c6c26e9179262e16bc4c0927705ea262c07b88b2a637024c04b804d009622ca98cc0731f1a1344017924920d94c4603a90b500e63e34268884f10de01ec001802f026a41b42b09310a62f07e400c801f08ba0bf4131806d1df54c568369311a49245b2215c297034e01d4215917926164c3e22e82fd261b0e740e4530b8b5e4c1c35f9302a60f1334279442b80e602bc87b900f1f1a009c00c86a709ba0be4180809713b6260442d8915109e4c3415182af056644ac8ad84250856275c12881e500ca25a214bd00f1c5601d485a84d100e61334983930f052e07cc87b81cb015e16a42e78107039210ec22c845308ba16bc8bc82f913c627544f089db13ae1d943e283c703ca247c4b4892100ca23144da83a908e516be0398f8d09a6006426686d10dae1bbc8bb82b70cca16ba984d00f00e63e342698019099a12fc26e91790da21b5c3779177056e16be03f885511da23ec340843f8c2a12aa14bd307261e403c71584d1132a168c4c689930eca45b498881070b5e16a414b84dd0f82247c49085eb118a43dc0ff81f9130e258c22183ab08f10a5e983930f132a4c4408385af0b5201d485a84d10b4645b42b080731f1a264c3b28935034e403c7158e292616131c33387c1123e24844628297130a) (ReplayFast.packedGroup 6 0xbde0ef8299025e074c95f927705ee20544b789f713f215544fe496f92e24c9c4b749f783ca282217bd2f313fd077e0ef81d3099a0bdc95f84f285ef0a6417b829903ba04bc4fb8a0b141f4b144bb4a0b853207744fb81d323ce01cc057801503be1d44505905523ee26b2505c01503a601d403981db03ae11e44b989630be220240cf8975036b06d496449f7853207744b689a108f2170c2e6c54113ed0a660e98299257e04bc2e688190bee27d623c89ae8b9b074c14c92bf03be1d4409780150b9a26bc96384791442170c1e1875f141e1cdc2998a068b9b00540e98299257e077c3a881cd0b9a41544d645cd8b9a0a640ef81d708f2170c2f889f5141a202450549f583a601d4039853f1322067c0708533140917360e98299257e1d44097807500e627fc4d0881908f2170c0e689f70be227f429a875d13ea261c070819e85334c1c0efc12f03a601d414c8817104627fc50a81df25e64a7c4d74299825e074c0398019003e005414c85cd03ba4c2493b80af00da47d497992d525f2202c9944a098a8228228fac5ef13f117360e992bf09e20bde97e894e8533074c14c84f1257e1d44097894312ba11e42e181cd09e2256c278853f12a50a6600a85ef0ea204bc0e98073142a27e42e680af00ca26ec97b81cd878647d2097c1d300e600643bf82f7025e4c4498381cd13f249f42e680af00ca26ec9928015053212a2992c81d25ef197c509527da6220bdc0e689f903a604bc983877f09a201d400f84cd142e4c943f681cb0f8e03ec0e480150b9e0e6c1cb86f325ee20fa0e6c1d305ee04bc983807524fa20940e69325a6220bdc26884cd134e175423c527d825e0eec0e984a108aa49f2988d32f025e0bdc3bf81d309a201d400f84cd264a072c3e380fb03920e6c1cb87d308a64c442e75325a64a0bdc26884cd2656175427986f30602266c2f2917105f24022995d32505ee1334279881d0aa226b2992c2f709a213340ef84790baa4cb42a889fd0ec72074279412f85ee13343b1932524ee0774995812f265f17bc00a412f8ec60bdc992927703ba22c40e9897113da269c23c81d5131a4cbc3e8849f135204ba997c8b113da0c04996849f025f1084097532d899a4cae41284f2a64b0bdc9929329941215044b85325a64a14e44b753278a7625d2992c76303ca17bc2aa853d002a283441089f68ec70bdc0e984d100ea13343b185cf039611e44d289a70a7a25923b1c76324fa0bdc0e984d1099a4c6c2ea8479134e259427988370aaa26b298dc07508a6041c0e4476385ee1dfc0e984d100ea007c26681dd03961f1c2e78755020e07241cb8763262320fc42086f325ef1d8438487070a5618cc25b47638eaa00543b1922ea5eb26343f5899483bb07744fc92f512e107760ee92f712d907760f281dca61317344a7527d85ee074c26884cd002a0f042ea8479134e1fac4d8522588aa209425049358b461d72435c0270032007c26680ff24490bde93e886b08f224d400a82f70efe074c03a80730be21d744c3819f129e13c44fd927b0b8627dc2a0853312da03844fa527d90d611e449a801503a6127c98484a107361154988931b0be249f42789327246e4c92993c7e70ff6287a992ca250fd2286293ec96112821f9c93e895b0e6e1d7a990c94108420a544a3531ba63611e2988c86b08f24c4498dc5f10eb94c664ad87e712c14c46984893503a6128422a839902460e6c9885313a14218943515311802a4c444ca87e7246e2642988c019261703842545309926a074c4d4849f10d64b0423c53038a86254a960c3b90776074c2f8875d23ce25244a08421081a251c14a894ca3cf01cc00c801f00da02ba435c935002a21ac17b81d31342250c27889ab0fd21fec4d889ad08aa0ef425049a988a24b0249ac86b05ee24d449dc9a1127317dc23c493590d620ec41c85f708f226ac32c89ac8ebb01d4039875d1ea624ce0b390ac87970d7409683ca92630d741e5486b83a601d40e585f703a61f1c95f82f7002a0f0450087e713fa211e3a787628f8f01d4213c38d071207221e0c075084d0bde0e982f7002a200c3f683c1257e287c0e992bf09e225821e0c2f7002a200c1e089ab09e2250a17bc3c105ee074c03a80730fca17dc0e584430f8226c43e383a908e60f7c1fd81a312f50ea603a85f7039601cc26683a9075a0eac4cb89ad12ca20d427b8065015d1f1e3b2874900ea074c2fb81cb08861f942328073118a248448f87c30d4e0c044cd86ad135620d427889ad25fa40ec0cf854b01c2268a3e0c4430fca01cc4588823103e267c4d589ad0ece0f9c1d6872508e6232c466891d0f1a196c32686790cfa265c4d48999048e0b92221c43d0886267c45889b08ebb05340a88f848d932314490891e878311e42fb83c08857231c23943c183ae076c17b84650efe074c269807500e6009c00c801510061fb43ff83c1015e13c44c789731432287c0d1819f00ca1d3c1e188b101be1d7c21887350d3a095c17243c188f2069c23281d300ea01cc97e903b12c2067c2e180e10856254a17bc5f105ee11e42fe83c088f301d423c90af0352402223cc075035606c47e943c1802a200c3f687ff135626c44d6875109e2488c97e42f783a601d42f881ca85331194950807312aa284c05782978e9e1cdc3af83c30369097695089fc844b1d3c1e0875c836b))) (q (ReplayFast.packedGroup 6 0x7360da81df12ba17e414a820f0bfe085410183a9002a07344ac84890fd21fec4b0895b0ea24914382875e875301d41d49007215a459c0db89428753006400f8069002a1e0c1d483c90dde49cc4a443c980ea42c40ad89408753005422882fd073e48dc3ac895a852b25740ef8015036a134c03a8073003200947a98f2f0752083c2fc85ff042a080c7c38f85036e1e1c3c1897b1f023e240ab8f4101d6102420d899f13321a8414a86ef07830c044cd43a980e601d47a9895d03be00540da84cd09f20ea41e08f8503264a3c7c083c712990f060398f2f0f063e2437783011f160be42f489da875301cc79784d10b463e143c18f890dde0c047c582f913b615fc4c04299a1523d4c0b890ac848b09144c283f112fd09161f983ff1389077e0da848f251e134c039895d129a073414c81f512860ea41f683f11296251c17082e7049a1a7441b895b048a077a1d4c943091e07342688075099a42a48018245036e256c8aa88210ba90a664aa895d09a2168c4a0857f07e6454a122c48f039a2554947894d025a2504103931683bf257403a807321520fb41f8894b128e0b84122824d03b3251432a8956839b4a3c4a68075041e080c4a0894307e604b485441b589a613340e681df03b20a6441d81b506021144197c2fd04de1b2a0dac12f1fca134c26686d103690a660ef812f00ea425400a83c1093e26a414c84a1089e250c4a4894d025a4c8214cc1cd03be07641de931912b907664588455257e07644a141df839a077c22a882709420eec1dc91e683bf0734278812f1fca01d484a84d3099a077c0db90f10bee00544d486d121ea0be44f189e10fd227720efc073039a04bc03a90951eca077c2f885f721de0f041e4815b12f5077e0e684f100ea072c4d589af13621fa400a8839135a155c2a5853f12ca268c92e89a4839b04bc7f28075212a073439381cb21e206dc4d789a713621fac00a93070de60c0487a82f9133507360e684cd09e601cc0578019003e0a620e6c12f1fca01d484a81cd036e43c439388b108aa07660978075212a01cc7b28027003225341e3812d21d62504210841d128e0a54157894921c20cbc12841cd825e3f9403a894303960f041d487270fa206d64a482f921e904be09781cd12ba07640da81d3084a11e424f41d983b207340da81d30eba077c23cc479039a06d4266883109f11d7623c812f09a224d44c94479839a04bc4ae81d9039a06d40e9883303bf0f044a141d9839a06d409781d30032009423c882903be07640ea875d12ba255449e85f30b2e0eec24f84a1083e0e640788122905311e40e681b5025e20a40e9872712ba109440d849e905307340da812f250625720efc941039b06d40e981cd03be4a0c2788833002a127c4d4882908f217c4960875d09424b744c7845525c520a60e681b503a6077c419849f081e108c4d483c11336266414a899e83bf07340da81d300ea077c0e58479134e4c1c418932e83bf13340ef84f28e4f134426685d52636173a0efc073015e134400c801f099a20c41e082990ba907360e6872703be074c0da84d3099a13c42fb849f13524b0494886d08e4f077c0e981b5025e0c044f081cd0bee17c424f875d1326108420689cf052a27ca14cd22507760ee403641df825e074c03a81cb13e907360978a15036a17bc00a9307106e154451041b5825e074c2688075099a077c14c81cb0f8e06d42e78755039a27fc50a8a290ff2005441f87610e6e151450345cd90b610ee48a88f4839b077c0e982990f8e06d40e6807509a2072c26685cf020e072422c843b0b52173439388290aa227f2414c29909a201d40e981cb03be13340da85cf020e1f1c0f181e5105224e62a889749053048c2a8899101c21514502472793f227b45098a170ed21d1c2ab854b0f8a25c4501891f0246039c490932313c917360ef81d305321f1c0da81cd002a20a498341cd8fca4b7491741b583a60a643e380750396077c09781b5039a13c42fb80150b9a4b743938a1f0fe62862393c7f71275173693d8a1c839b04bc4ae81cd053201d40e981cb0b8a1f1c0ef85cd002a20ac4ad9303127917363f292dd25d107360ef89610532074c03a80fb039211644a687690e9204bc4ae843b0736072c2d487c70246073400a87c50be6247c3ae89211282231498241cd8fca073497441b583a60a643e380750396077c09789ff140217344b680fb03920e6c4a785f70be200540da81228b9b074c14c8075039617142e643a980ea4c3a14cc1df025e074c268807500e6133414c801507521c9c4ff89a1140211e42ec85f10eaa1d744c3819f129e06d603980af09e227ec3f789fd039a06d2393c015025e1344266872703b611e42ec8755127228a44bc896109e2073450f893b9012289249cc7550fe61fdc49c84f112e628740e68a1892731d5497e895b039a2572393c9b1135e1fcc3fb89ad13561d3c0e684f125f90ea614c801503be134426685d508f2269c4d087f913610a660ef812f03a6134403984cd053207742ea8479134226bc98392ff105202bc03289ad0cbe265a14cc93b025e0ea414c81db135e20ac2ab89ac87531f9409781d300ea01cc2fb85fd08f21d741d489af088625ec415819f034626b406280e101be0f7c4d1899d08e61c9c17bc8c706e10a6649c896483bf04bc14c81df05ee077440c8a0f13fd) (q (ReplayFast.packedGroup 6 0x56c80381b722cd080e0398f2f036e3e1a100c1130fca01e40ff81df036a0f7c0a480c7025e01cc21a843306ee0b9433c87910f1a15e40ad857f0ece0fec79789ed133e06dc2fd8f86822701e40ef80c7002a044c14c812d03b222c44f489f30ffe27c20ecd26d0fd627fc3f38a00822707fc0da8149003200943a7875f06f21cdc078407983fe077c0da8149018e04bc039820307f61224448837902260e6c03c81d9116600520ecc079036a07fc063814900e604bc0ef820307f61224448811308c20e6c1bc83aa80f306d40ff80c7029201cc09781df04060fec244889106ee044c22c843505ca11841cb839b06f21a5c03c828b0ec2031c41f820103b2256a03cc0c7036a052408981ff00e604bc0ef820307f61224448846107360de40d380788fd71fcc3ff8a28822706d40ff80c7029201cc09781df04060fec244889106f2069c089801525be1faa459c75f113b4b1c4fe8a21100628621ffc5110e41044e0da81ff018e0524039812f03be080c1fd848911220ddc089843505ca01d40e886f707420de43b0860310890eae06387611079044e244807503a20e7417e8073025e077c10183fb03fe044c07981b5018e0524448837709a61334458841107561b44350926b13a2272c4e186ad24f622747c543ab818e05240da81ff00e604bc0ef820307f612244488075116207441d08379034e0eac03cc01525be0ffc03c43ab818e05240da81ff00e604bc0ef820307f61224448807508220744089839d05fa03cc1bb87e5113a36046be8f2f07561bdc935489d825e056c8038e1b1c32448c15783ab938e259c4e183ab05ea22ca448c0750032009421980eb08b2044c0e8448980e604bc0ef820307f607fc0da8149018e01d40e184890e161c141bc83dd08651226039812f03be080c1fd81ff036a05240638019004a12240fc820101d60ddc3ae825d002a211441f88b1086a1bdc17248298446474a244c4890ebb1d3c3b0448980e604bc0ef820307f6069c06384890eba00543f5c3ff04b91d760398f2f018e17ec422883f255a1f443ae8f8a891301cc09781df07f6031c0ad9007091200542fd8845107e4ab43e8916b0ebb0be44a44489818e122412ec25d254249a45094489818e0ffa1fdcf6502b643ba101c14909a2168c2f884d1029216940ff85170b46069c0638075039618041008015040607441cd846107f5080e00a80c707421d7c1ff41ff83be0524063812f09a201cc0ff8f651b063cbc7a081571f0a168c2d285f50c023e1c00a81b704060ffa23cc38d07120742101c0750e6e1d7c1c68389076e07441e1820287ff0a6410092c312b50a664d089af0ffe26b20ffc1df029204bc268815b02a641940fe904c83bf052409784d100ea01cc84a8f5303be42bc0ff903d02da42b414ac5f50b4507fe0a481ff00ea04bc84a8019004a0a520ffc075029201cc7a981b5053200641b4837721420abc11181ff01ce01f442a88ed112208dc30a84ae83ff01d40ff8ebc87f71d7c97441ff80ea06d41bb90a1044601cc7a982af06d2052414c8019003e01f442a88ed112208c413a806c83bf05240da807500e63d4c0ff90ad02da40f414c81de8793235c263429980e601d47a9812f212a0064012803121423af41bb920c83bf077c03a80731ea605247e984db03fe42b40b6903d0aba06d4063807d10aa215c47688c3113a235c14c90b10cca131c009893705420b941e2837708650a660ef8019095601cc03a8f5300fa21544768891025e425400c80250c2a18948508223046e0da414ad20d1d7907fe03a812f212a13440fec5ff0b45077e03980751ea6134c15182b7055e4c4c85841b58292134403a8073036a42a47a981ff02d6169428a903c836b04bc03981b51eca056487541b589a2052403982990b4a168c14a80c7003200942fa8601002a06d40ef90031c26455483081b70a2e4b0c4a1895b03fa1d7c1db80ea83bf031c03a807302b235fc7978f87078e06dc0ef83fb135e07344f941df80ea26844f481cd88b20f520dac0730532052426885a30bea0a540638201036a05647978f87036e26841fd89ae836b13442d182130402180400a85f50b4a031c00c80252006384c8aa9061036e03ac28b89a1135e1ffc94589ac818f134403981b5039a085c10585a3018e077c0ff8299853205740ad8f8085333e140ac915283ff01d4039829883bf031c94781b5039a07fc108820b042e26344b1898503be00541e488210aaa26421e4c97b131a134403a84cd0baa26542d89155078e42ba0efc9930fca077c97a83bd0193115424d40c7836a073410b84d10416168c1088019004a123c2448015018e26344c992bd12c6264496f87370e7203b44c489830af6032483240c7818e06d42478015039a085c268820b0b4607fc10883c90bd201d40398019004a3e14856815320ca03ac1bb841b22460abc4e2812d13310f2603a8073003200944d389ed025a3d4c856816d207a03ac1bb841b21420abc4e440c7836a123c00a847f0912073410b84d10416168c0ff821100ea0064266802506c622c41ee84090baa4acc386870501d60f241ff8a15132625dc4f385df018e419a1ffc01525ea15fc3af8a12879301d403990071f0a42b48b39065036e054c4bd43a9878e05644c2429582a605547c04203a59a25920e6c4cd039a13d20efd2bd1321) (ReplayFast.packedGroup 6 0x279a461c4e912ad22e646688b890f3233443c438592220e12460c8c31181227e461889e9127230c4494877918621da434c8c310d12186461886091a32454468488b922a222a47fc91b121523b648d891891cf23b449748bf91da22fa46cc90f11b122d648988b491ab244c47f48d39226239a380c90d0e01131e46984c691a3234426348cf91aa131a45ac8cf098d0e1645a8384a4c701d40e552458ea64b92101c50504050c0e3a88302a4731d4c94452378ea24912913c07524c5488e3a79222a43b1d3c90e521f8e9e48da8e2c74f244d470e3a9921e85271d4c149414380ea050a09fc075027d051603a8144828f01d40a347db8ea21f6a1eec36307b90f6e1b183da8fc71d443f147dd8ea21f720a0c0750281022e039808a811b01cc046408580e602123adc74f0eb51f863a887e081870d9c061437f86c20dfa31ac7530c69342e3a991c48c731d4c31c46318ea618c2482c7531a1518ce3a9863284570d94115408780e6021a47dc7552385149e3aa85268a5f1d5429745298eaa14a2296c7550a591c4e38988fa920701cc91c48eb92062414475531f82a602d498f8080a65300e48f55327808e144c992c627095d4c8e27384d4a60f15a4983532182324c6e01b8068a63313242d0490791da241a98bc665056e11ea98ac7bf0d6912462489313809e4c4a038c09b00e14c4e02883a2a48f01cc050924680e301cc0c88035010d01be037801700e14c4639d87b2a61f17f427c425b8f16161a129c25b003a094a984c4ff0aed4c1e2b38720a60b1f043425303909221d24f8c84113e2210a437c91510dd4a5e0f788dda52e237297fc61509114be685f814b20e94bde97a8f671eaa05447c852f5a5ea05340b390b8a5eb43ec0ad9096909f245442752f3848e0a32971c5f109e947361b191cca5ab15942d052cda59a3e940ae8f5aa59b05640b890cca5931dd40ff52738c0649ca963c78b0d054b1690b8324a587485c19152c18bf213ea955c4532556073a1ecc36308b20f6295fd2bf02ca053c0b48f58a57f4afc0b8815d1ea14afe7b581592135044e2fb8112a57b2b8456a87f115b94ace2f68586a55b0d8c1ec52ab871a1262950c7850f16445294fc4f5252313dc945c5f70dfd4a1e2348322a50717a42c3527d88d6100a454c8c3115149ee27e87209217242c3804937926e2f8a93bc03d02fa02ec07848f18046095243ec8f110f949ce37984faa4db45f426d9010a4d703ec2e952698de613da431c91510c549261cc8498a0ab41542cf52258a26143450e449381f6124a8fbc51520cd47d602384aaa3cf214c44281eea3a71bcc2795067808a12ba82ac5131e8314345104e1b813e13d270cc7552629360608780cc8a57173c3aa81070a55219648788649afb02d409c43d786c60f5a514c1e710db21b4489887e852b159414a48879186221a512c5170a1e288650e84d48b5f1d542d74a1d8cea19cc3904a1798f2020c5e84a1588d207aa507c18d0a2a169a505c2e7177528261778090940f0aac3414a058aca255c95585d4940701d426a4a01831a16824ffc073248d1f663ec85d493f300e408f828500e127de2ff84f493eb0c2418082ef151d27c639987b893cf1dc41eb49e585de0c8a4f1c6bd09a927462ef8586936312f408849af8bf213d24d4c8f9080622f648288bc934f0b0415f8f9e90af230c42b49a38bea1594924499d86d20434075499588e207aa4c6c77909a922164828884930b228c1914895912a244c4504983922a23724bcc7550a5525be1e38ad092b315942ea49578aca1f442f985d4929b1cf43d9494b82d2161a49dc0750176498a49bcc8b01062b7a49ac4bf112124863aa87510bb1247e3aa87510b9d23ee1c9871d0c6523d6142806c91af064c11048cb829a175c05a931e90e7241443948c5807601b23d0c7970f421c82459c2fd0da922be13b921a914f0b0c448c76300f91fae30a850909591f7e166834e8f83110c4714495890a12541d1479186ce0d940154763a3aa1a0a0f2c10d03ca01b413a83248ec323b4453475f897a16123abc0450a2a12a22ebc02f02be01ea2e9c06b00d20efc0914489807612aa23dc02f010211de8ea8680888723b447d43d5808e12b21e0c3bf024d0eae2eb84c90ba50df626584cf0ba10de636186bb09a9080e081852884031d4422d928683ff1d443ef41df86c610441bf837d07aa010c11f81d9817600aa0e6c36101be0ed41bf41b580ea0d8c0e641138de613e203cc0c7025e13440398019004a05240da81df03fe01e41ba843301d622c408d811d07860fec3e380af03b2168c00a8379128501e60da83df018e04bc03c81130fca080410189a1135e110c4d68477118a248448f83ab106a1f044d589b10e921d943e186a70d5a0f021d5c0c700f2080c09789af03fe077c0a484d100e6168c4d383fb0afe086c08c8ef284070804089807903be052426884cd025a0de42d183ab0baa080a1d5c4cd11621d8c4f84201822601e40ef80c70eae11ec10089a1025a0de41d589e888f7044c03c81df018e26bc096837913e60eae458883e8403044c3f281b507be04bc1d6847b1196233448e88c9122222bc3ab807903fe03140ef80c70e4a0dc410088b1107e0de44ce89b106ee10443b289990f1a19e49354379825e01cc1bc8fe507f606dc2f990f086f317ec30082038406)))) (q (q (ReplayFast.packedGroup 6 0x1d8c04054e989160d52a73c17b244d53962b881c10ba1538e989806aa6e315849b854e189be13d2a6fc50b26c5537646088e4823b04741ba80eaa9b7000404954d98cca0a82a6bc02f02da01eaa6ac06900d603ec50254d3806a021aa68c7e10fb60e2438292dea99f1b04a66c26f0c65532e2b8814284d300ac3c88269074553263b6876f09a9112e22587c2a98f005c0118258a98b0bc414f54c3a4b6494425654c19086210439991c4a90700c430c9482a97f17fc27c54bd8ed224c2a5dc7650f8552e61bc87dca96f19b435054b58ed607faa59c017096d27462ae89d0a9631594a57c4e909a952b601882c900f952ae23087e2a9531dfc2cf490f807e243a1bec4cb06fa173c23087dca88f511c99553e5a7ca0502a53c7d1108552960bd94a38ad61682a50c4cf0b41527e01e819701190ffe28c83fea93b05f4995549b82ce01ea9b9c4e926e55266263949791c2160aa4ac17503824caa9dfc6a50d3e1db49df542fa6c61574a1754938ce219bc28994918a1a1c82a47c49706b152362218680a91706a40494893912623f2414c2af105152263d1859ea90f088c11a548588761a02a41c6812903475403e547f805e01f2a3ec321012e51ee42c88a0a8f3182c303802b097212dc272820291eb047447a547785de2164909920100165152a3ac4e524b951ce27284b6a8e30ed4091546f804201b2a36c571039d51ae33686d0a8d312a425a850d0a5151863a19460a66f4cdc467498d931a0f5aa33c56f0ada50c2a32c443119d518e2b784d4a8c3093493a545f8c0e09ac120822aa8bb48f4254545b8b72147425a545989ce2882a2bc2f3012d515633282ab0539514e17794518cca0a72900c4dd2401513e0c28086a89b1e0c2f6858aa897168c2d0873d0eda1c82a07c0b5281d116e3bb845b0fb951262b581cf288f11640a2544591da1e32a21c09d28830b5c90a543f89fa146aa1ec1290ced50ee17c936ca873015ca1bc633096550d60d885e127f150ce2ba85732863186c3108720a85f2384263542da7064fbc43088e4a85706a426e80970d6650a6483885ea74f21bc9d3526ba4d601a2307c26b0c1e08aaa13c55b0b0947be33191eea84b215c2eb54238e7618a2a10c4d91169507e1da837e90d321a4472541d805202c412b83690195143e28793c0a83714dc0f453838bc24e0a61ac311186950660c0941781760512a0ac4d5028a1de41eb54138aca167aa08c0bd0a42141a121c2430055503e0d5940d8ac604d2a05c667053950269e084d4a80f15840d4813510da07a29b7c56103524dbc09a5405823a4c4aa01c02304ad500650e9360a7ff199415b82a123d201fa6c0c50b1b014ff68eb8096a7f706c42f293f9a7de07a49fbc88510b94fd602b83a2a7df136c9f753f3824228aa9f8c0b501994fbe0d88092a3bf024c8ef807aa7db02c40a353eb8f52145c2d253e98cda4d8603a9360a7cf139426a53e58b4a05149f1c45911994f8631291f6a7bf0ed409353dd8bbe160a9edc0350136021a9ecc2dd007e02329ebc66d26454f56433885290e3219443853d3857601f29e8c1b712294f3e1dc828aa79b136c0db8096a79701d405d80eb047600aa9e4c0eb0e8a03b29e3c2bb278b09dc41453c3876649d29e0c671277f19bc39053bd81d603b49ddc74524e94ee635084d50efe156c2c453b78e860e0a9dac6f90f461a829d9c2af268f199c1119346a7634c1c390867109a94ebe1cc8302a75b194c5d953ab8ae61c82088c15302214ea61cb828aa74f23a42dc53a5a43202029d1c03b26ed4e863ce8720a73f1e8c34e49e790aa2134424885913cd4e760058094a737189424453998062088c04091e923f10286050939785ae48ca9cac84d01014e4e0238625095d4e464228843271f1dac3f1538d88b61ddc3f1538b8c0e18ca9c4d1e905394e160239384a70f13f429453858c4a12aa9c1c55d0b09477608f91dca6c715749b1538190ae01ea9bfc6210d461cf4257537d8e7a1ed29bdc00b01214de601f82cf01094dde0298068a6eb001414e53738fa2173a9b8c0b502ae04d2080c101020a00aa9b7c87310ba024a9b6c09923ae0a729b5c88b04694da63c186e90d0d4d9e0108068a6cb088c14e53638bba16129b0c4e923f54d7e254935d8e8218a29adc05300554d6636b8680a6af1e0c3748682a6ab12a4034925d09694d4e15582ef26a2216c04a5351912e199417788d100260a728ffc2ef23fe49e29a7c61524694d3614e889f07914d2e0208086a6931f8c41e534785f20a729a2c561026d24a645c8928a68705b40178080a68313142c3533f8c3e189c390533d8e6a181c314533b822e281299cca0500dd4cb608c932ca66f241c359533580764cce029806aa663476c2b08135002222d2997c5611af94cb6141806ea65702ec0a044918902124298fc56312294b9627384b4a5130bbc04b52798cca0bbc14f52618baa48b63bb845b07ad48ae0db81b323fb002404951c18cc60bcc35a4b6b8c5612da502c27f050e0e8a4f3c09500160a724abc2ef012924be03a9260923713a450246c38d8648b248cc60723f92456017931e822713a408947d989d21f62489c2a524dd24460a992788c6f1d4431b490f80e648aa486c55516d51f163a487c48f931d243e447c38e921f0a1b6c35b06d90dbe1ad836e921710f48e048cd86c6) (q (ReplayFast.packedGroup 6 0x1fdc3b4844aabaf117c3f047c58eca1f12aead01b036e4642ae9c4570da157460a8956caabf484c8ed829f053613140078138a7fb13749fe9346a3a3474411b531d8ac2557c98e807eab9f1e9c2d155cd87661d0c1248380ab931da42d887c4ab871ce4ae44135ab8604d20eec1d324c60772ae5c9e912d6076c4cf43b7876e0dfaae4c3b70eb9571e1db873924e9571637a94beab8712f404955c18e8a03a49544999a4c62662adfc7a305cd56f637c87a50d4156ee37a86d0ab7313442ff85a0ab6f1ebc35052538326494a4aac2b7010120864aa802a81930ef441080c8a42f0c8c90b8080aaf3027cabc54fb89be53eaadac737244156ce3e981c30ba923ae1cc85288d6f1adc47585b6ab63488c918806eaaf755ec2dc55af90c223baab8c561078e55c498194c4ab5b108424f55ab82ce01fa1b9c03906e60a1412855a98336563aad3c1850119569615f817100fd568e11191f8a7a700c49e955a18f5a1c82acfc56509c217c42ea559d82fa48ea4d7c4e1135d566e4ab947b0641563e01f958eab332874a58559785de0c82acac0a3010d564e051923eab2300fc16c9214ab1f0b64046557588d655d2a62c667298956361df828886f70ed41bd48f5821e07a20d6c03911e9012e02581ad012523c600b88f0ab17008c25184b6ab1317bc57d55878cbe2a1aac2c7bf1a4d560e3598909913e2422ac0c4df239555fe26f89f6aafb181c318557b91de218404951e9855e4ecc8f49342aaf300d490a5577a43201faabac7870805235e24588d6898306fc10c4011898200442619571078e55ce43a8849054155c61e3815d027155be0c294d2aadb06a40f5888110fe21bc42c8097012212f40048134837b02fc0de8140aad70ecc1bd5569831e0212ab3c169142955961bb8250aac7062c2478438aac309f41138250aabf056c09a46238506029c1ac461d8c461874390555d8f16198c3b1555b876a039c0925559855201f2467c66d29624b2426a44c78cca0ad41e384c7119e21cc4248139001e5362045c2df0115555e052890eaaa715840a88134aaa305a42f0855d04b5550e55786431559516e2ae88d310b217849f781b10092516a6e8cdd12a86135c4fb80a91d69550e26b8eb5007612ac83f8053096e181c3198905073a0e2c09188c4aa7b0b0c03e537f83524dea82cc4712a85374683f8dd12116136c7e54dd1a10e37449bf9059095150de03484b520bf03fc2e95059a11a417c2ed85f90bee41648488783286e01047a65437805a12f40b3858727034e04472505fa11a0104a1b804720bd50e605684faa86f3d3416484d7097e50e29bfcdd1211a421c26b84bf0a1250dc25a85210a361d042559235005a011c7a6905f05924dfca1cc4f30dae520a9bfc5db0bf24dfc82c543789ae005c02b84ab0e82146c38d8521286d4dfe25e816729f9374e2fb86f709e5374684384d71ba2374c9c2905f26fe13dc27985db0bf24164a1c84bd246a12ac2538f4d005a14240b382af29fb53f404054398c36519c31094390a424f0428d84d5003212a2a1cd4392a794dfe9c2905f0df641ac15286f72122135c6e88dd30eb2554c9bf86892aa14dfeaab84d5003227349bf875aaaaf15b4a3384a70d46555639e851aaaa71a5caa8c4891d69553e2de84f4aa9b1e9435254898aca17cca44554ba9fa01fa9fac05527e9528e0c294a2aa9348ac426452f89be1384297554782b248aaaa2c041095d323e64c854f191d550e2f781ee964b0dac592554187761272a9fc3990712049aa9ec4ed096954ee52f8a550a6a295aa9cc4e109e954de52f854714b1500e1a0849e80cf500c0335535807612baa99c2c5010154c629f8aecaa5f165c39e87b0aa5b1724a39c4610fc11d1e0cd808c875f25e4a39852881eb1d1c1d780f50709039607280d9005554ae99f83d4aa470adc8395519815a49ca63bd5232a3131ce15b82b51f0131c66388c8b18ee0f8463f4c7198e231e41f68c7298e30f9c1fb8c7083a303ec0e8551d81ce547207cc0fd01f200aaa94ca850cb62c0aa93c1932a4b1e9c2d355238586449a915d1db10b2136c915552184ee0dac11c551f820600aaa8ec7450701546e16582c9223d449ea8d9157058a449aa8dc2bf057644caa8ccf771f2a0ae47be4b7995322a5c29d8a9e8f3f1e7c3a085a691db1d94a5d878f11da248a425c84b2a322dd42a88b78aa33155c2a98d16909714e429f854117011c064258700aa2f0e1c3ae551584ee3ba27bbc2c3057a0b047bb467b96b22d5433d8b528ddb133c376869caa27212c48e5511916e245aa87c6430cb2197462d550d8ea61d44365550b80aa12da8ecc04301d5343602c87909a1302d44864b6d816a0554486d3cd23b206ca29ecb6d121a342429e85371a1d342668685491a2d24362a7890d0a86342262acc552a1619743278c56aa17315462e86571a5d315632c865f0ca63152a84d31300d9541e0549272a3a7138c8e955058a1653faa81c2c30dba1a0aa80d1fd026953fe0b694d729fb48442c254fb80a612d2a7cc2b700f94dee15582ef0646228c450889710b24deca2a54f78646228c450884f10b201f40008090a8570bcca1554f5829a0b0c03f54db82ce07a4440887f109e2164a6d807aa9e7041407d8068a9e301a403594ef84c647caa21c035288553b63df85baa9d7066c169808a8ec7) (ReplayFast.packedGroup 6 0x17b423681ea92232444942815f02da426a942c911250a410a121c24f04854a960b2815f25492c0e03b92bf25e92c065808b030c822c12b41c1a52cbe068ab40c56102b6161ab3fc377031659f62458438a0a7133c350504fa0a605c40b6904ea0a743ec0b59052acf744040b89112acf305640b58ea2acef0abc1599134aceb15842ae8ec4ace70b543d786a489771d4c25d567185aa56daa05c223281559be0b39382acdb158c0d58136886f0d841b18436acd70d9c1b18144acd31424aa5566791a616dab32c0bb02fe010c1bb80f0a75715d49d55663899e1a8ab30c0ad09ed597e05d8146acbb1d0c93a565b886204f421c56598f5e064c14a531589b24c52b2bc7bf194157de07d81228983029c2604f07814e3c1aaaec2cb2ab954860199520a8f31c3ca3c536f82a24dba9e5c0432795501e0a89406a3ff0aac8ff535185564d4284bd2d1212d4ff617c93fcaae30a9cab8531d82b64c7223ac7ff08e94f462b193d0a9070b24a41539985524e628e0c6dd238124663a98918ab671cacafb551b8bf656ca008c01300215356161951a823b00dc08e5279855649e2308c61129a95956055960aaac300e4ab0565389be386a6e9c4e11ba5549e3009526a97b1124a5e532f82ae4cbaae0c41d2b81594602084a8aa3b0ed4a8e564f81fe16ba101c7550405593626586a09637199c1504ae196322b843ff8b1aac97029cb24c48b06b1591e02991eaac8b137cb18564381f6073a905c0ad24155906270920aac7f13842fc920aac7b15ac0bd85a2ac6302acb1c560988e20c8ab02c7af2035580e054957eabbf1b7435955d591e61a12ab2c55d0b71539e02993c2a9b7069c0a354d58ef219da8f5c03923d54f0e0549320898300dc990811902ea3c1c24884c0a55f4abc365533b8072577a99cc1bf090208728cbc6071209465643388530bad46462b2918b8bea16828c1c0432ac9456e04e890ea26f0104046493b830224ea881c5fd09e543062b49430a0ef1b9c340501b8ad6061c2d24f9982f20f340df813e9e0f3c1c034933b00d53c1e028804f23ba4ce2720c1c10ae205e40a04e3f85be48523e1ce3f1c823c1c01d87c32036122425487410a1258c47cc9183015202ac881915b2c0644dc8c587570a1a41dc017815f021e0204426885110b221940668009016a48048cb90c0a26f58c47cc8f07230602ac8ad96030152440c24486152c0a21542219209232a44dc0189608a3073c1c8c880532305465ea009196a3234644b188f990f86138478384f50be2462c2ed89af220613dc01d901b091212a43a0806900d60434a6d81a9218201d42b884d50d121824314823d04960394060851aa3231f0c2708f0709ea17c48c593c32c623e642ed803b203612a428484bd09ba552c8cb96032c16456a3e1cf07007612a428496311f3246443e1918b27865354881938311ca215c03d8001285a406aa6ad4d520ee1f0c8c593c32322537cb188f990f86462c472885729ad535678380a9007604649bb9182a7873c1c244803b09521d04b188f990292059c0b6815b220641dc86080a9023202ec03780eb04924f0a3e1d1911e0e00ec25496311f321d5c83b94d5099215ac2c684f5218202a4aea81530f855356783875720ee122401d96311f32390471f94e7004258fc0a4815f02a6440c86080a913ee17fcb1e84fb09c6168c0a18695037e535437f563fa3223c1c24496432c82575480d90c10362440c0bd963d0285539e8c8963f2c86406cb2081b12baa440ca7390c0ac834644b208f06ac873c1c0d396418f8602a44fb84df23051f0eb188f991e0e1d5c83b802f007612a428491030bca043c80d87c303d2218e004888110c60332b1ec0a90bfe58f2b1fcf070eae41dc24496311f3205240af81532206430405485ff028a58f627d85a30ee24a8a8f5c0ab23d558ee2f884f8ac731bec27b563787864b7ab1ac06b04ea08d2b19c2e3246558c678380352c62440c04d95952306137c70d8209274558c60e98f07006a027cb179183286e12a407093a2a86f027c01a805309be50dab17c09f29a558b64468898ac57035c015458f8b1e1352b14c55d0b0d503e0a5940eac4f0b7435153f182964fc2b12c4df09ed588e39b875a944314342c68a20ac4318548fa561f8c2a129aa4ac571292958760529396ac37056caa5545b89b6516ab0cc03b095155ee0d884db0bc21574abd5617807a02328f0c2ef23c2255ab0ac4e109f1584e05189feac2317c4279560f89fa149aa10c55d2841583633186d90d01582e37a91e2ac1309dca435607815227da8cac615270a465437391ecac0b56acb01cf0705860aec24491950c4a44da9fcc2bb010124a6111943a8f8706c49fc46d392521f0a366c6d309961b32b00c0bb027d57fe30180a309f157f607f8122a12f1f84100845508691e3e84b81b721f91cc63b3878e86e31cc41b855fb80ea01cc97bd2bf25ed4b3e03a8073259d507e3a280e7283d57e626884cd0e4e07ec2ea55f787fa08bc1b755c988925722afac4d3099a0cbc18055f388ae0bf2af8c01909554c062fb84f288eb0eb439283e70ece11d4980878cabdf1cfc93a55ed905a0ef496e55eb8f8e03ec09355e981be048aaf3c0df0339579607d81c8abc70ac47b755e18326573aaefc28304a95776399875aabb701d40398fe11e76054c7e655d98d5a))) (q (ReplayFast.packedGroup 6 0x2302beac509094d5f4e28693b0afa30f140a3531f83564c7a9f6c3c5034e4fb2be6c2ad2f992a46548837b14615f3e05d96c0846f08dc1f697b4af9b0f1cbda57438ac205443a457378f065cda460d74311821a1abe5c16f2f931e2c2c557c78c1219dabe2c73f07054e9e44986808223158c9d38110af8705b49a197b1af62214abe0d34b006e01a40709650aa6700c4a9957bf91e61a02bdec6090cee1c1431455858eb25612520c54314815eee99888daaf731854a9a55838cce560ca0546518ca208c29dac4cb2769523624488550c2a5232bcdc6192f355ede07f852caf6b088c58d55738ac605541e382230cce0ab4ab98d7caf670dac11b51d182d60dac8e88080ad8f0b4cb6354878562521aba4c2b52e9104ce9818132af632384a6f4d759aea35cc1d157af80725d62bd6c2ad1f1d219e433888eaf570dec03757a982a642e2bd3c14d21a14ad607d93bca52b1c2495a5043a52a05640b89042af4b05340af9046af470abc70557a182be059c0b2906eaf3f051c0a0817907ad5e763d796f8af370b2433197998db211eabcbc15f262d5e563d396f8ab431e6cad05793830e5a9abc8c68f0b3d5e3e1dd8122af1b062c1bb842eaeef5ddc7f5816520254bae9758167029a3b0ab3cd6791d7e054c7555711826604dc00784c5054142f6b8890bd02ca4272bc5d46d02895e261c58124af0f0a0413d83a2aaa706fc1e6970ea3fb06a48fe9552af0b5e140b2817122215e1687f8167230d5e0e1ce838b02455e06134826d07455df61c5977caeff056c915577d87120c1a497c92f028104e609c800f05415dee2ff9438aef30b5435287ab277d462e2b2818d23155dde0b381711fcd5dd61e2965eaee7062c2458220aee31e1c4e856418be25902bb7cdaf1b621c82aa6c2d52a995db626785a4a5ab17c496a576b81765da60ba80eaaecf136c8be563f815a58fab24c0ad2c915d960d495528827104c0785763855e439a975d2eb1da953b626e8563036e53b2a02c03700d65014037576188aa1b42bafc145028211640e7575d82fe4caabadc5f709f55d661b0836504a15d5e2fe96f8aeab1bf4987575382ce057c757575182ca059c77f574f83525d2296ed2dd25be1cdc2d253e392764afc9f1969eae9b176c27d56ff86c25bfaba5c4e12c215d261e394d9001e04caba3c48d06a15d160869696ae871e142368406a57b1ef495e87f30ff22beaa60c59d0f714e469c894c1238a1c143f15741892e1bf41aa573f832607f23efc48b0fbd595e36d9656ae7b136c45a56db8f065b6aa40d4810d0d5cee47085888973014c25c5739814e4ca2ae2c0ad2b895cde33186db0cfd5cd63a886ccab8b138cae2573380520074078573186c20d8c217572f82d605c4844572d899213dab95c6db0cc65ca63c2816b0ec55b6e36d96daae4f05ac040571789165c5ab92c74f0ea2210ab91c22101f60872b90c6fd2e4159fe166967eae4302b4b8d571f85f2279e4f3807cae3b4eac0a3571b8c0613ea9cec07d10aa21344248859273a5142b8cc1a704395c5e1668358aabb05c4aae555f878e0564aaf9394ad4b17f48e952b382ce1d223a5c14d03565a923a4c78325651abe3a4874b0d5d5be62b581870b455a5e1bb9696ad3f0604b4f54138be2504aa0dd6f90a5114c6298941aae2b05340f456298bc258a2b89c3c72abd25662fa8958ae2305640a690feaa4b0664a92570f82f65a4a10dc48f02f2086ab86c16d0f061d8ab85c8fd10ae54f2b84c6d70d0d5c1e23881eeae0b08a401556098dd25822b81c56b028d486690c953c86470f9c19157018326169ab7fc3b1074555a601f9568adfb17d42b287d8a66f198c99b56fb8f821a1ab7cc4fd01d955a616c9568adef1d543a883aaadeb0b043c58686ade70bc4333822326995bc63c5815d0b0d5bbe40d8302aac30b9cab056eda83e0dfc39f85a6ad7b1e2cb58566d89fa23ec075486d829e59b443696bca52f1784aa88169252d28a60d58a29281d5bae41d849ead3b043cb4e48a5910a2292b74cadb162a5b9e22a87e0a9bb537420356df8dd217b4b6f56e589aa5b8e3bc83daadc3053cb36c3c72cd95b7e23887831025184e1148612940f199450356d588d25b524d4c46b13515b761e28402adb7198c34156d98faa1df2b6bc1970b495b5617882a70645505e0be9416a8ab484ca2a56d38fa217cc42156d1912e5142b67c0bf00555b361b0836504ad5b2e0019552ad93066c17156c7832a0212b62c037022a02e407656c3850a09f41d156c182fe0512186c317061a30eab5fc0fb07454a1e16092868217045405c810aad7b06acb5b56bb8cca0ac49b244c78ac20574263568d8cce5a32b5cc02904a15ade0a78a14ad6b0b0496351ed855647b2b54c5612d515ace4498684ad6307bc46e858aad5f0bc435a49a985821ba43c289a90d05230646088fcad375a6c34356ad86ee10c2b55c00f01a15aa60a88584ad4f03ec05f9226ad4b11c42f381eaad4702fc0a356a1830a5a7e2b585a4ad3b05840f754c5854e053c1e394c5260659b22dcc1ab0ac616e2b4dc3252d3310ec4515697817605fc8ec5695830a5a4e2b58142acbf15c4b2f569186ee048ab47d44b09a95a3617886b2ad17114c24c568982fa5802b43c47106495a160b485e12aa2237450a541991aa228297ac16503d54afe2b59418a50b) (q (ReplayFast.packedGroup 6 0x238c22196db2c16463a941c2e91541257e03091852b3a142c838408f80c2461405698b51f26564caab9071226240549a580a1029205dc8c690bb0ac25c843e187b70f064a0c332856111c6236c42491db2d764dc4047895f116962ee38d87070a3562d6c5998b4b1734874b119066b16b62d48388045015a01848c284a92c725c84b11918d0f861edc3c198b78eb22c5ac5ad8b3005e01848c2816d0a1645f47808061230a02b4b2396392e4244c48c687c305921e0c2f497db0101018603090fd1e02580c8be54578152138c4fb4e3589ba515a030c75700c11e7e02284a880c338d485d9015035241c4087814b0f3e07a42ed80613167137c8be479fa0e2074c440884f1e0245f42eb94371f250186838810f1c6a42ec80a81a903a6072c0a58061033a386c780406183a62e6c5258b1d0bde048403087c3091212a43cf85390aa249749108be8b1634d2c27a98af8b325942c56c75914895c7e15b971e9c6b38d48be58a98bfa13eaab7c09f2add51a634a94229c6f14a41cc83d69c6b38d471b8f0100ea15ac26f84d50076014cc549469096a1de405f98ab820e051a02ac055017e12d40839226b15312ac25487410c125242c53c4b32a164e1a688cb710aae3442c52c38905f94d9e00d936699e7625cc4d8d050a7e33cac51c11903160862c50c1712a65627e018807c8d8b1b1422f87dca9ab006c010806aa24f535489341d188ba074200ec023003a01aac4ec16d2f35087e228845d043d626e69c924b313334e4c4c5897b136492c69c9896b1371fbc3fb87e91a0562664018d3a9a7320243f98d38b12f1fbc3f38cfe9a731ffc69c58958fce1fc467c5893872a1c7c29448f58bca23d2a1ac16328695ec6a6b816d2f6162462ae9504b11f15ac0c085a0b11b59bc0b3942d11ca0004c45c85729350f462ba83d0b113122402994793099104e209901ab10f05dc9ed5885aa8a44dc34d85a4b10718b49ae588180761224254874130ff1824314587d90aa61ee22191eca73b0b0c177939cb0f31bbc27958778ce2132c029961926e613f425a5875ad06532a9f3c57100ea4f9ac39c859240161c6a4984d4b0df1394c36c053096e465c035586bab564754b6d45078e4214442835869802e015c9c584aab0cf1a5c27b5865832a48ea1e4c1390791618e33186dd2d694b8e27092e2b0c31bd4b1257d58c2a5f52c2fc191010d61760399651244b4894a58585b8f6e127c56f52b3858656ac42a8853088623849ab84c52565616605189aeb0af17dc8e95855814a582ac29c2ab05de4d5cb4c9608b0a311c49bd584f8bb6474ac26c48926ba5862c25d4310d39612637784f8b08f02a44d75845893e2a4ab72c3db0ef65b92c21cbb501062a32c20c1832b1d60fe03f885510a6110c470983da6821a12bdcc78b059601fc42a8853088623842c397c9098a1424bdc86848827066405d8413257d5bce15296f2a87f1cdca1f583b877a1cd441c92deb07308541dd95fcb06f1d6c4238707071618ca6efc15b1bbd60d60ac816b1f712fb65fe8bf90fe22fb2c19d833306a33dc3fb8d26b06b1fd44068d04b067202440387ef19f50966021837704b13d567c88f4302ae3d52c18c7e715bd5e261ce9788ada35b4442d5373a862122270cc56526e6386446145c78b8e16fc26a418983124f6ac17c15b00f560b60ac82bf01015c1e2f697068207141408180c2b0571cdc96f489f95122a0418a8a7a90ef0aa4ad5413990ee227c09c58298a120f52bb4c03706c20d9c08c9768b0470e4c1c38291304547e600291f8a41b00dc906581b8ae20d8c1b3981ab04f1ebcb80582584ee354ac11c36506c200fc16e82508117063c04557e582f65f92c10c66d296160761c983872fe660741688290afeb0d8c1b082d52fe91906320865b150d607e183834eb03b0d941b0862504ad606e0e08146912b47e417888950641606615482af1c0535ce6b781a91ae5605e1548d94b01f0bc4c0758158aca1352c09c06300be00aaa3dc39105f90c7ea3d831eb0230d8c1b08bd11799603e1778dbcb01b35ecc05c04705b65fcac04cb930106299ac03c2ef146560161778aa4b0070d8c1b08ab7956e2b0c1f68ade99970fdc1f38ccab003010416e97f2afff13142c457f9911a08c2bd1c0732ff15c0e03980410f21398e16497a29bcf0d8c1b3970297c70d8c1b38de717c6398abfec2232f6700ccbd957fb85a60682bfcc03526b55fde1699136886f066421b566b8a1258626b9c1a706c60d9c6b78d730362051c2b88d90a8db0e441ca836306ce04fca36966aafeb1e9421854af8cda52babf9c36506c2189412c57af85065eba6ebc14902da054c6f997e51bad10de3d784369c0f0abc1598e06a9bf058ca6f57f1808a00aa9adc36506ce4d6abf7c1852fc95fb61b28367006e4d6a17bc3e105ee242a5f1c571028d2f465f183ed17a15fae0c397e4afd3049c07557e785be0232bf2c56b2cd55f8e43f81e8ad8323cc46d86810fd616121e8c0bb07a25b02be4c1692f915f863bf8890ad5b0b34b5657df8c1a18cabeec1e92aca234c43f57dba422162a23bc47700fd502e176940aafb302f407857d789921692b63c03d2d8d5bb61da96eca84b1e0c2f6858b284a2392460c6f9118152a69938047095e185430f867f260e52a2860c567218123063d186a4858f05841b582c70f0a) (ReplayFast.packedGroup 6 0x459426f847322da0e148368e29002a38b426d8efb006e014ca7384b521ee14742f081b12aca23a4477886f10c247f485a80bb0056562c90785750ae64dca715c045286212aa0c4c385031241b2239c3850eae41b21c2cefb08e645b41c2960322c904460db811088e73bec2bc803b018a122425487410a3613f4a7d9164870b3bec01d84731c5200547168385091212a43a092e31c56138c51084f49c5711cc01d84890952568c8b243859c563e3487b803b070a12a2715cefb018a50dc8b24883a8b6236a239d0f7110611cc77d4e2785624d1a239c03b013e12a47c68385a01e45b4a6b885311c222144288865109a2164017850902c638ac7138d81021e17ac00480b301a654142c581e903de12f40d783f7074a025423988c905ea0e12441d0f72ac25f4c7c6802f02be3bec01d97412e96403c432917311065fce0d888f4afa7027c77d57418952403c0878509019a00249fd974b22e55bf627084f2aac313bcab08e29002a38b437f8efb22ca00ec244961900a651e43a097d2aac338a400a8e2d1df6459401d84892c32014ca3c87412ac158ee05a81550199585e08793f0aa23140427f8144a71f0b7cb0b526f849653c2925d51112613dd61d995ee999b117c9c7481d903a1b12663c3fd07e2331a64ac5ff09e5324e26484cb0ef928362ab8541141930569378f74982330446498c130b6a3272608cc95182216ac60a4c958b5a16c464a43e387c60fe41fa8ccc9a73512c9258d391a01449e1c5839d024d3dde54e809f01563ddc8938f80ab47014c01d93a300d649748cb84b8a763186c9d85561a60e1434a2c554d80766222a78c03b00a601b2a67c16702be41ba8bec2b322f91d2601d8748a8971ef4c4b54478fe66252a0ec04730395056271984888eb02b4ba0443d887a11d28e0c4dd2381504605192c0a5cf0a94ad151938176511a6ebc15f1bad461e02397f2a2ff1234bfa51578ada5042899c4e12c751be637c954ca1ff070cb7e410b809e042a839c07528291ade26c86b6a02f006ca0e4f95899e512a781c77309a938ee0bb9594953b3c0cc5e8a9d054655e48be8f94953b122401d8a9d1f2a01cc04f957922fe62241239332953b2a748bf4e398bd6552a54ec077317a455c71d8e39202e41cc8c984e3153a43fc01d84a909121d040299581096a181c31784fd0e42287417382ef226615bcc2b87d509aa1f0c24f921d25cd44ce030852903620e6408382fd181d41ce01d84a9091262f4353917f00a65604303919727166134462941f2ac12a7680b98bd22ae41cc8c982f3153941cec2380610152138c4fb84f5230e176cc48907329ce45fa54ed017308e018426d80a9317a455c03b848900761b84899861f153a091c999917e953b2a3c54e94cf2b0245fa899d15722660bac13b8a8f2b360124a7858bda2fe137cc5e98611e0600ecc368488b17b02ac781585b80e600ec1679888a8cb1d0428d536f89c213da8f0c5f700c1463633184d92bbd46160ad84dd03524cc4426949b0002000c9b74bbd8eb22ef26d6cff71b5a36ac99f517d856e0aa48ab5131800200148f050fd8cc651948f74f93ab2658bcabc84890e8200ec0358069048e0824838851b1e031c6c314489185ba1a7a030c8911f26018404f8f0095070af411a48958dc22252030c0610f8622447c980411e0245f43a4c48909be5894379986c80c301848c287e50e922a0c8c687b70f0662f2541c749150622447c99071b0b613ea541c8911f2655e4780474991223e4c91988911f2601843f287492b2618123a4d0710e9222447c98061230a43f43c1918d011244c413b86eb0fca1d6428598bf2462588c54158bf9622616e34b9234a1fb1d2437587e511223e4cc2d8089226209dc87e98bf0eb248cc34c8b1124622a2287ec74911223e4c044913104ee1bac3f2830921fa127c2388adf15022b6c34c95790519616e3f28749061201843db985b317f1f944488f9300c24614ac990710a161d645749623162d616e87e847130b562f62f48afcb16f027c27b58b5a55e0bf2c27c6cb255e4b22bffc017314e12a28c7c60323a522464488f00a02b11c43e148918e92613cbff918f0dc262d48c682c32a06198c479889110b200049009014b16b1d24bff918f0dc2405417988af273644c2bffd7ff21fa02a4c5a97ff21fa541c3e180a9309e01dc3a4830900c246343db82c315420bac4fc8847316d5ffec5e97ff231962f6030918502ce613c3a485eb00764e6c25491310a125f6c9e957ff8e920b0cc278061230a059cad5885510a6110c47097feaa07198ca8157ff891200ec30a84a90d0a1424bff58b38ab6552ac27c03b0952142424486150e9262cc87e984f231a4e6c9e39130b09f01848c281670e920b0c3c186e72b561f0c42a84430d0247bc262918f309e552ac59c061230a02a4c5a918d0f061f0c30198b309e962d680a874927364794898918f2d0f1b8417988aea2ab1bacb434749a2aa023c0558f00811f01848c2808f21fa1d248c6961d1f26059c8f29385231e44c480a803126e301ec941c85510924eca85dc4df2c4a13d44afc6fd0c091d263a491311e02591c8be47498e921bf4b12917c8e9301848c287c30f0619e43db822d05624a0c0309185011e43f44af90bb02a215849b8874892bf01848c28783011e43f42f6895f2b3a41c40b1858b26e3))))) (q (q (q (ReplayFast.packedGroup 6 0x52407a808f06ba555c3558137219e1e1c32290dc826f00f4052944112065674043814901ea023cac996c7242a0a8c1ae95570d56112c09b436d8cce50ea09bc2a3014a01cc25f8137035240a43c380a5205e0db481b44bf878e156c2b0919b04be5b8c27b86fd0dea0cb41a191b5236611b481482f9195904de25f8223078e0294039813710ea2124bda829b05420bb4330851f233646b48d9825f0dea1b442df84f88a3f02943c384f70dfa1bd48df44bfaaae02948a191490f0e0db48a6444b811e00f4052944112065674043814901ea564cb63921505460d74aab86ab0b52112c85d913c88971794b70886f11d221d4424856303560f1c11197b505360a8417684bf0cc219a433585b90b761d3428f87bd089656ec8d9444b8f0e1e24225892311fe39a4c308e4a8d570a8c26f86ab044644f2355c4e10d921ca435581a9205d1ca686a81b11fb91b2626f90c709c2138c1e386ab235a45248dc902f268a4c0c9a346ab878e137c27196e110ea212458d91a686bb555c05286ab21ce42741ae91110f0e447437e975b222e1b249a2887510925ed488d986122111b260db8fee8d57555c052878b2542439484d86fd2eb6199411183c7221e0a842b1889b10e604dc0db8fea811f03d401e80a512065b1ca209593153a023c87d87830f861bf427b84df21f1193691e9650811f00f405294412d8e2a7407a959d1206023c85c87830f861bf4b1290b68c8b1bf427b408fa69e00f405294412d8e2a7407a92151206023cb12985b0dfa1f0c3c18efe811f45ec0529441153a021c0a4921505461e0c3e186fd2eb6023c0d586650c8a49b499846458cca23cc34086d92302595477e463b8e0a495a222c60b045510ee66a83e119f10eb638d87150aed0dc64c1843b30790db637e975a86bb2a741e3909c864f20e430242f785f2308c60e86ab183d097e26f84d481eb0294ace803d242a240cb6394412aae0c24ac980c500e6403c3db925f0fca1bf407a82f706da1ee43b5825f16222c54a64882b09c22be456681cb14e216c4ae3806107c22af212fc3090f6e1f941b687b90546097c193835c86db1cec3998371159e2c141d2836c86bb1c543b5835d075a137ca6443ad8f6e1f9492c9245088a18ec5658aad075a2c3a222cac915562c241d6c90b0d9257621aecf752992138c26f829324b22aec31d8ab884bf11943db86fd06120d5c1ae83710f72097c55f94c92bde0e2c1c4920486e31ccc39f8abe86db242c1f088c706e10d761d282ed0f6e1f941ae890b07c2232454e92fb06e20db411194510cca484caea435d84be2b3a17bc0f508ca029448196c7007a51043db86fd0fca567492f955706120314039835d06ae0eb422282f70cb629fa222c0c524be0eb4222865b14f91116af7838b0712481427b43ad8f6e1f9456682f7157a1cfcaf787b907160e2490294c885ef0eb417b435d81ea0eb405289032d8e00f4a2087b70dfa1f94ace925f2aae0c240628f7506ba2b3417b8abc86bb555c05296c71eea03d41d68903007a51043db87e52b3a497c18480c50c9a49645648ab905ef1ca417b40f5814a240cb63803d28821edc37e92152aae03d419d8adb06ba2b74326925915ad0d763db825f905613ea07ac0a512065b1c01e94410f6e1bf4aab80f50f6e2a04544882d1516193492c8a8481eb029448196c7007a51043db86fd01ea2b6c1ab825f0cb62b72194c203005612c4084852c84bf2b6c3db8815105613e44f884e309be1c54685864515b103d605289032d8e00f4a2087b70dfa1f94ace925f242a564c40d8329106620b4b0a84f909c6072c07a8b1114e62c645588afb0d5a16c481890d70352446207ac0a501ea196c55740f5814a03d432d8acc81eb097c05296152b3a564c0e5835d088a196c57c8a71162a572449280f50a8e290c91e8ae6a0db238444d500f807a0294836900f162d41b601e80a5010e052490a906d3086496c91a506da0da1bf432b921d160d41b632e8b12a01f155ca2e8a469df706549c74e2da4aa0f5c05d857520e538a61cb83890511224e171921490c304e447e4385a90e224c8f64189a8ce502200acefb08e621848b9818921ee00542ed84e11c3506260c48472802b0e14836847310c245cc71480151c5a027cb17957902920a8c80790b522ca45da85ac38520da11ccace90b510c245cc971916d0ac261943e1878b0b0e238c46d884923b65d3aa4ec13911c926362b8949d282e071cc20898caac3144428c93bea6e7519c34884d48d171a2c26a520f815e4b8a895c0a925c511ce430917308e643dcc238efa9f1b138402284a90956144428c8a1d28c64cfa239c4731f1a21848b9838520da38a400a8e2d225645dc77d9165808a138424484a90e82519c2889408a2573bec33c916d02ce0e14836804510c245cc00a916522560b242f584e10952620428498b309a945e636886cb04de18d28b2d16d02ce0e14836804510c245cc71480151c5a17ac27084890952403c3a0861f0a221c84bdc856f0f8613541e886610cea42d48c2917890c316a4239920f0c0a43dc8b284df22da0e148368045095213cc28486d710c24d8c46d945b201d21861c2906d008a4594255861510c245dc26f847322da05240b38f8d226e403c151945b0cca5efa907d165070a41b4a738efaa3fb239442b982e91df464c8394861a01e) (q (ReplayFast.packedGroup 6 0x1d542414aeda47e2bb2584c24308a20bf2582c2b32abd2bde228826d2dfd120e57b8ae709060f1c6f24b01876a035c5f347e98fd21fec3f38bfc95ef2f4c5eb854717a90956113825495db2bb457b8ddf1c652bde0b881591bc52bb61cf839b1b1e35d40ae8d8695cb42f46114993983a264c821816d2f51264e60e8f548cfb01d40398c1d20de42e40a98f90848b263c4bf84d3048a1a8433e89929593137454dc6632e3d2a260938a05940a50124e7caff15da16d453749b9897212d427384a291e357b441c85a68fd32fec5ff87ef1805193e5f6864f10021fa45f9464f97fe201c5f84243ab86090a320d5fb131e19744be4243876a2c04121834d0c820dfc3a18c548c83038c5f544ad9a16543c323865f18b1120e1d58ae700c1091612289cf13e60fbc4c94243960a2c041218640866f191c32f8bae848712b4a0f83370906181c32783b50e860dfc06b8b051602090c32f89b88c9f1d4c13896ff0c6a1204029953e8c83191cac3433789060ed419b8b05283e190441d82152a820e5c09380532472152c3238ae48c8308541da84ad2652049a241c1cd095a0cdc1a18b051602193ca0f836111e2190407180df04aa4de4113865b1612120c10a883b2a824ca4a9f448395ee2b243f884830a8e2f92241c34309061f0c1f78a9a8907125c24188310b4e2c3a32dc75108aa5bfa320c3b5024a0ed41bf8703066e0d0c256933b044e5bfc2408122866f0cdc2568b0106a6193c126952916090cde5828b01066e34ac320865b0c922c2a320c641151134ae228875304de5bfa685d50f1a62192c62e4c5b8f7607225fbcbb30c962fda582c4ad0c9e2c1462bc24f17d7507c2544b01895a0a0c9ef84ad04920d1c1a4864f076a0d8424091cf1601193e1da836117d60d2462b8481239e193a62bcbeb095a0a0c9ef4c5381be4722611cf5d029e3dba5f5c61518aa0d345f54c1d983a308c79e815d1e8d308e0aa92d2983b05ac8214beb8cae194c5454be786fe1c2406144ad876a0dec071965d283e12b25edc7e70f852e865d0863d0cae194c62d4ba19742191c3258c569743314c32f8d2c95b3193c56c8d2b0cb234b256cc6470c8634ba327c63d0c9e194c6984ad797aa2f5c3f88bda8f775e2c09f426b84d61eea0e6c3b5089e073456b92748f7709c455541cd889e0ed41b081cd15b20f5c38687bb2626124a5ccc5810afe2b8a3ddd28f076a113c1eb870506fe1eec555467d8cfa2a720e6cad703992c6e165878b307d2c3e5878d791b1e05a46c34b0f961e38cc0b28df4961f059c0b88dee95f31efc6944ad995b2113c57c932b24a92be62648e2c95cf2b9c57c8be70b6a2fca57cc5b10b5a2faa573cb9b173216ac5d04ad9876a113c1bf8ad78e0a0f5a565cabf14b215ec52a4abf94c22ba42be8afc95772aec15f82cb22dd2aee7c382c11f591eee11387ba9573090cb2e4aab81c658aa25fc265097d11263b384492976248c155944488ef11dc77745d3807e565223bc5d321d6611c8a88053155611dc01d806a95572aac01c847722a2014c26f935495572aac133958122a12aae55585d321d611dc145811f007601a2555c05322a129f60a58749835248acbf145d38ba62aacb0c8eee8ba729f47c090030e92454c3ab906102be043c8a881d308ee28ac090803b00a649ac2e98a4b2d4e06a48544aab8e92454c8a884770b32538253ec4770e92454c8a8812f1c2638449a580412ca248d4289850d0b2651647778929b0de568a492d1db10fe23d23a4ceef0e920184270915100a612d4ac0812f124a11dc27a84f70bee16f426a86b90dfd249627084771c26384427a8eef00a612d42de987709a91d2677785a90af2074c23b915109be13d43a4860490c719d426a474db116239223bceef08ee02a487544779dde1d348a988631f02059c49284892736185454e892922b2198c36c917d08ed24a63a6915320063bbc01d84a90a126234030892527362a740b3812f1c2638447c6985720c250943e14925a23e04bc0e990031dde00ec3a691531c26384403b81670062526c244885510a61854254844311c21424c46806109c224948b28dd328ce06943e19623295e13543ac91590d121b7c5fc492589c23bbc3a69153153a3ddca2687c330ae17dc8ac84f30cc64d62485c5e90f065a0247fc78313a1232625984b50c0e09c4390938b0aea19d499148c7a9265e44aa248758aca01cc0cb91f70a2a62142d096d70be65324988474d8e9a3e04431c09f1ddd1d36777803b0152122425490eb20061d5c28485130a1a04bc830802f02be043c3a680610f1306c49fd886311e91d363ab90610c2a384c70884e12e96062436b931715391cce063825c8d935f84a0946ab8cce24a2335c0a3011119a62b5825e8c8b1d6c90e87330d3916fe0d88e348a3f295c29d8a58897f0984015444b8c1600aa1aec7730fb508e6c2b801484670ef496e41378472001411940f59dca09dc779408fab2600f405294412d8e240c90a959d010e0a8c0a480f5011e0d7409b87850f16112c32280a5242a0a8caab84bf26de1bf419f919f26663c6225fc4bf233216fc28f4645aaae02948a391390b7f1bf4b12451fa362451c25fc3c72dc2088c98194d88897023c07a81370f161e1405289032b3a434c37e84f709be430a09bd593007a0294a2096c71206567490a82a3010e) (ReplayFast.packedGroup 6 0x1ff4530423b95a21ff456341cd94de1ff453a417394be2b3c0968a7281bf3e141528f7a81af17a42ee8fb0819305b4a6b93d501a501e6aac82a92589018e12183b500c60e5c24c8215042201e4064837b04fa0492064d41f04c2099407180d72b8600ac410895b0a8e254203cc3b50486018c1cb8499040e07ec108821509360734a0f836101be01e439f95ef2596206c11380e301ae58040648477047e09a411d805702e509a6857815d02b2459c4818f86847f11dcb00923b231629dc55c823e81930e5c24c81fb040e5804113849b106220b440d8211042a0e7c064817327ea08ec13483ab12f2462c38b93930f7109a613596012f6e01841f7923b140256fc5bc423b8b525edc2d54173904200ac03995f912c22e644a185b1140103261cb839f04da57d4134407981be0ed41218063072e126410381fb0422085424d81cd283e169c0b987392b8e032441b837f2c0208ec03c83cb15da09c21e5c227072e09b4afa8aaa84e309ac1f990b9025a299c531831314e109ae53f8acd06262a8a03cc3b50486018c1cb8499044e081c10a941f0b4e08441cf81cd08ee01e41f98aab15ee09c43668aed15a62b3455186ad22d508ee1da824300c60e5c24c81cd03f6081c10a941f0b4e037c1088ad104762afc135423b876a090c0318397093205cc39c837f2b8e089c24d8837042208ec546426b847e04b453a423b81ae038c1da824300c60e5c24c8211073e2574589802b06262bdc5594173847605cc1da824300c60e5c24c8211039a2b3c1da824300c60e5c24c8211042a07342a38ac682e708ec1da824300c60e5c24c821501be126c3f281fb042209ac2c0872d07e61d9c2418917123a22dc43c817306fe1d0c1e584470a8e302c32a8c2c888f090c1da8063072e12640fd821114e50f2e22383ca82e7074c0628173025a16b4537426b876a090c03183970932084410a8afd0476090c1da8063072e12641088aea847f42b4b00813f158a006c043423b876a090c031839709320844a0f8ae9076a090c03183970932081c10a941f0b4e084457180df076a090c031839709361f9424c820703f60734a0f857f047630ac6738447025a0fcc3b38931217222e4b00891d06fe1c8c241423b81be15fc1da824300c60e5c24d87e5093207ec10a839f039a507c1b0872504761954324826b07e611dc13b912f1dfe4c4c01c811906fe19f43848743047e2dba135d41f076a27ac6718ce50e8609ac1bf448387e61cc211dcc091882111c09683f30ece492c39840dfab86090c03183b5072e12641088207042a507c2418a5880c7570c2428b010486037c1da828b2486018c02f8249047657c401540df890a037c327876f0a3e0ed462b965c91e3038c254448389062952327c2072bcd037e62980df0c9e085410889032dd9193e06f8243283e127c32788f115c9193e418864f0b4d2b961da80df28e2527ca308903024e019462a40df8ede090ca0f80df093e0854108820714aa4a34a9b44838a8e297a06fc48506c2120c1cd849501be2c2a19bc33717ed147e28f86572759147e5fa865f1759037e06f81a0890b120c22981cd076a1214267851f02852aee54e82a71f11264e5838653162d12161da84850a3f081caf444858486121428f864f842a5baa28fc1cd0906114c09f96012996080c1da837f0e721dbc09182110a3e297a242c1cd0906114c09f83b52c020dfc3a187390182006c96594cb0ede196c121869d0246085410884850c9e021c3e182e711f62b9c55d8a4e8edf120c22981cd076a05243b78215132658040914993876a507c121865b16121dbc10a849f107620cc58c814925ee5db4beb86d115ca4e7ca3086a08edf052424184531612196c12181cd283e1dbc24f89932c022c6497b85a729424c643d188310da22b961738ae517a60ad45ea8bd7175e3d4c0b2909497af3d7c0b2909e97ab0ad40a781591eca2ebc7b84bd388ee0aac5d790bf220205347cb4baf8dba0bc46344b9989a21682572cae515392c660a48b0ba83e0ed4aa29461226d2bfe114872093271dbca38423f82925bb41bd94cb1602264c046823f00551dbe0a4848308a6196c0e6941f076a08443b7837f25965bb43848aed15fe04fca65801b010e23ec2d580611f4a05ac8414aff82925bb41bd899315eb00fc0434aed82922e6455f4ac588ee41940b58f84957305647c24a7788ee05c40ae8f52939f31142c08c4e8edf073432d84830736114c10884850ede4a3408c81492c02507c53b95f907562ae44e78ac515da4a4c38b94c909ca25e2576cae915d7151c58b4ac595d60fcc5628547159d2bae2bf87c321721ff40968ace95734a345638afb15fe2ae42ea856f25262bf41f98bda9573035ca0f83b509ca016455c906694ef0524b008a772476280253bc5ab11f61c2438b87b514ee2b1c5718a6f15fa04b42c083f3217129de4e785b11632151c57549cf94d616b62a38a728b57273c2d68a770b5629b2500d2cd00c11dbea0f876f140116b62d685b115e91dbe1da8149283e169caf783610ede159ca954483876a090c24c96ff0e060dfc08c81cd03f6081cb0082150e9e1d54108849b0cb6507c2418b0b15da240c2d387a31b0e0b9c8be8b7896171c0c1bf8d4b2dee05640ae8b0b15da1d5448185a70f46365c6c182e705823042585cd931206395a241d6f70e9e))) (q (ReplayFast.packedGroup 6 0x603c1c98391060a1c2c1c383231c99062636b80790e221d9c11f95810afa603c1c98391060a062426e85ad00e600d431e864b0c9918f604f8aac8b5b1b5c31e86630b5918f647988fd30e6215c000807d1b11062633c839307220c1431e841f0c2a06243248d9883130e441c380352c5e55e404f82d91c7a12a403780e1031212646fe846907d518f633c871d0e1618a470682770c3230f22bec767047e56046d7423f8ece0e4c1c88079060a1c2c1c3823f0afa36e437b92df0e4618f22bec23f0ece0e4c1c88079060a1c2c1c38d691ac60bcc191c6f725be18f211fc71100f21b5c11f8d411ad215f469e86630d0223cc47e885910ae4804000807c847f01e438886d70cfa08fc01f86150e465d64b8182d9009235046b48d5709ba51dc8ff88f311420c8c343467d8cf219f23b3c0790e251cfe05195908e634bfc8f7472d85ca2a3a1f5c7190e160d8c1b08ca9195a0fb41f58cb729822f0a391d80f1c460be46d3463d8e4618f43238c6b0d2e32fa391cc6719821a5c3298cbc8e2301e4389838707260a44ac0828b07220c143888e15048e01e41b3980f1386092c02e8a8e8e230e1c1c98489052111ce17984dd2b35107e01c96cc831311ccb2840e386c20d9c906407980f219e40c4841e80f3062420f807901c6193e020867d121e0b3c1a597588b9b47b42e6895681c7062403c86d70e3a1c2c37980e301461c443278387072212841c982910e321c2c1b28361045a00fc11f825101060b643d98d6d072a0d9c1b183910f760d84391872d0f0a604467083eb19a51cb638c871f1b5a37b49bf8ddc8e4711ac2388dec8e230e1c1c884a10e160e4c148871906ca0e541b1836106ce00546f4867d007e094404182d90f763bbc3d98dd9029e11b4c0840e3870e0e4c148871d0e16038c38895910c52380cc12861915091c4600a87190e160e441c3836306c2126c3d98e110f0a05ccc0140e3870e1c2c96f839305221c641c887112b22126c3d980e28e231c7438582710c521ab65458653150919f638e870b0c9f18a491a40e39ada038c6ab464dab3601243c844738e161c7c038851a831301e427186ef013e55e438e870b0e3e1224b28847f0c52091c037864d0a3501e636b870b070e1bd437786f325be062403c84731c3e35fc70a86652906380c01c812d1bd202a437986ef0dea1c6438595812c064d6c35f87b1018e4ba22d6d2ff0d0104b6097935b1c2901e60c486f30dde1bd427186d70c9e04b433e82750e2201e4177832111462284427889710b216b203ccdc11b464acc2388db300f200bc3ab8d9e8cfb1b5c37a86ef0de6062409684e30c9e0d941b0867d0072095c30a84a90d5a1c466ce8d6f1aee35ccc2846ada3da192447e8dc11b46215c959947f1b6614546cf467d8dde062432ac70b0e3a196a096c4e30e3a1c2c09682750caa196e3148488825b02a4271864f025a19f4b0386ad1b82397c6ea816d0cb51ab638c870b09c6581c3d880a90d5a2154a3f989f1b86372432a87830912091c55046ad88861d8419086ad05de36ca356d2ff26d119f605489f71b3a0e1c38592df0e320e4c3d88d8d0f062a34550828b048e264a096c7190e160e441c3836106ce00dc08c80eb029206340c587b1093604b432d8d9d01c6361232dc2ef2aed193e6ca8db91cda0bbc4578e0b0c9e37e432a82750642228c427947f1c9a539c6e64655815200e4385871f095227dc03781190a35193e177847129ee069c0d481b117c5062637a86d70312107c1c38393052215f469e8d410c9347b42d8c8f311fa216490988570b5b44c4a9e45ab85de47b42d3d699064115f630a86191aa2011cb66447fac5e62bc70d441f8dde358a138c2771aa108fe01f96cc83131bd46a9417395820f84568412d9b8236ac071c46b3005037e0c7934a810b18840c44063825a471c09683b5024e08fc031841b083a0ed406f9569010a038c93f40df80c6122c138812d02e6570c20d841d083e0ed4aad812506ee037a138c12d02e6018c20e841f2ab6169a127c05100d504b6031823f02e615f4108848f02320ed493f824f2b9a11fc0fd841d0812107c1b0806b29aa0144989813f0cb604b211dc23b176619745fc423b8cbe19645d840df8476037c138457d80c60ed4b48857c8b031a24c3f457d876a08fc93f951d11e115ee1a493a90941151e2b897ce8a3f5db4adb4485808e12a210aca89024505ce10a83b50246038c10a81730951037e06f82a9055e448a1f7c08d015d090e48883ef1eb23d1c0a58f6a847f129caad80630836129ca8e80e70e8a08fc1da83610486048c23f91dd09071c4428d42438072090a223c2ef2ba10fce332985287df0fbc94e8f3e87df058c0a88f3c87970aac60a40c9805e03221d5c2b72ec50dee1d5837b0afe15ec5d443ab988e313c2be8bb486f7273c5d5427195322a7c2a38a9484db134c015426babc63d8a132c7e711d908fe11f821502e654d4132426985523052132c23f042a4f7a130ce29094108fe031841d083e169caad8063083a107c2d3951d083600e411f824384fa095211fc063083a107c20483610cb608fc10881fb08fe4774247970f025b5bdc096423f80c6107420f85a702e70ed40738122825b1d3c3aa85ab1bca399c096817284772bb456541cd839a056c0ab8f4e839b3eac0a99088825b073411d812d14b2) (q (ReplayFast.packedGroup 6 0x22ae2cc85930b3a415243cc66d0de259c241cd2332ff64d2a3f4c7e9213120b62898a208fd3137c3f48f51011e029427a965124664d2c169859903412086244860730991fa6410909d0fd21bd484f8663105a424c36b9482906f1b64a4147e98fd25892416d0992c8e3ae2410c82109be4262410d6390fd302ac75c47918952005c25a476f8eb227323b3c2a923f255623afc045095e455c0424739a726189428c851104b24f0411486a30f321c821adc35b088222ac38843bd877a20e4c1543b7876e010cae3472388ba5afa388c72f07ee0dba33ec7372c6d196e01d84bf11890ede39c83b682130424a8f465589fa0eba327d3b52ea919361ae92d10d4118f69ec86252726524c2ce96268a5f48ccb64934a81db03b407783770345089635387e50dbe1efc9688d330c8e192c69b822518bd107e26f84f287d702d4a03432d85f200c415789e681c704b403c829f065a00ec1f580ab2caa589427b87570952135c270850901c6390c6d78e47311a37c2071c71907221f8c03c80ab09f6176c1ca871f12f21c2c1c380e32e4204640a4818b041e4b7c3da806f0506381c20f8e430aba161446d88e510ae02040038031116a199c706441f80f233cc73243eb80760a7c03c871f072a02acb2a848909ee12a426584cd0a5e13843c880490e320e443f18079015613ec38e870b070e1c7c1ca875d0a3617fc2fe85990b2e048c03782830c5259c424e83eb083e33cc6e043eb80f20faa20fcdd700f2297c3f48dff1cca043c9fd43eb99e637521b2c2c92a950d263e889f0866b0dac51a432d865a04b2199c14d0352292a196c29f065a01dc03c871d0e160e4c1c8838706ca1c7c1ca836306c20d9c09383330c6a1c4c26f962509e6176c1a4801f003201d426884d3096a12a40e498930a125d2c2fb85c30a361b44075832b066a0cc40a49683086209443bf841f1aba4e042c5434980f21c741c983330c6a137c27987130e160e1c3ae8349096a1e44c4985bd008e4f5c147862918a90d2603c871d07260ccc31a84df09e61c4c1ca832d070e049c14f80770e161c7c1b08367002e12a42558509069218a49eb866d0ab6163428d80eb02920fac9f481a305aa107c6ae93812771107e0188d5087d7176c302917f1c0e552c6ae43498e3a0e4c1998635002e12a4258807909be13ccb1287130e160e1c3ae832d053e507431e834905460b341a0841f2e965a942cb8719072207fc1f5441f8bb60e541c381270e161d7403b87190e3e0d8c1b083670a3627040758149034601fc42988e10c9a17dc20f464d829214241c8839506c6073cb4194271ab918f638e8393066618d400b84a90962012403c84df09e61c4cb12832d0e320e441a3863d0c9e07fc2fe864c8c9f01e4279870b070e1d7432696a50b2e0faa326c509072a0e1c093870b0e3e0d841b3851b01d605246ae8d411a9a50b46b0463da83a0e541c381270e161d7414f807700f21c6438f836306c20d9cba585f70a361ec407596ad0346107eb2f85c907d701e46798d6c86671c2c1c3875d00f21c7438c83931ab2137cb1284ad096612dc2798331051e624c00f85bd283a170c26a86cd0ced0cb603c871d0e160e4c1c3839506ce1d7405696250c6a016427b84ad15b21334125828e86472c345208aee853f0a7c19180ab1a79024e440887f130621643af809286470a7c03c96251b110a7e385871f00820294047808709520a7c2cc851a85ff052c0d48b1c853f01e427d412d9aa60c8c6a980790076138c27b80a9025a37a2138d44b3136341a0c4c70b2a2d01e60c48079054609c414f918730310a7e138818900f20a7c15b8e1e853f09c403b80790586605a138c29f04e20cb40c4807905460e4c1c382ab1afe0bfc701432d831201e41518393070e382c6ca82ff869255e41484271853e01e419682a705fe09c46c2432d831201e41518d7f1c0655e4c1142ff853e6034138c3870e161bdc96f83910dde062403c82a307260bfcabc829130463834707827105e21d6461f429f853e062403c82a5055a384214fc29f06660cb4051808a8667062403c82a51afd0cb61c3829f0dee0e440c4807905460d8c1b084a108621a5414f86ef0e2606241c38393045a0a2c38586f725be2e8214fc18900f20ccc1528e1e831301e437d832d03120a7c1588d94853f01e437d8189045a398a0c4c6fb00f20a8c0c48e0b2f5e358a0c4c32d00f20a8c14f97af065a062403c434986ca0d84023825086670ac403c432d8df6193a14fc2b71af5062615b8d3c80f3062438e870b06661bec03c97af0cb501e6199807903121c4cac086fb1c9a0a7c31e833300f21c4cac082f91b5d0a7e31e866303120cfc1a1832d066601e438995810e321bf437d86d70e160d8432a8039059a107c3d9861509521a0447992131ca638bc3c2829f07d60f8465543338c7a062403c87190e160e441c3836306c21bec37e87dd25be19f4023864d1a8235b4199832d06860b346ab87b30f0a0be465b8cab07c232ba199c63d03125d64199834905f2318c63787f318d5193632681888cfb0e4c0c48387051e1bec385871d0c521bf496f80790e262e82326c6fb1ac518f603c87130c7a5604727463d80f235a22d6c5e12ac90e1630c83848afb1f042c541898312354c03c818906471c4cac08e14847f52144804189831201e43b3823f2b02) (ReplayFast.packedGroup 6 0x2c0603a804f2d9d2bfe15b937529f12bdeb288aedb1764d7224dc3b90676126a24cc3b906761262560c5650b452afe78194b8951b009400c80ea9437168c0944957842247c2489c6ef01460b9a1d8c3b10836126a3f4c4272d1509be365826f0da11a7e312869e8f57058c0b48f428f2f00c4162807c8e471bdc34f45b18dde18a214ec2c305de4e74332800500020a748eb89568aff06c4a3e437b872e073a134c2a32af209661e5826912263df20e8cac1157d046e3ac958881730dec0a481531d461fa43ab8ec302e23afc05c81d11d8e046c12c8ecb0c0601dca1c82e486f71fa405c81531d4605243ab8ec302e23afc0e88ec7056e046c12c8ecb0c063a342478377059a3af4373866505de16c4341877f0afe10cc4208cb908ae4aea12ccec71d861f943c185e931721d643728d1f0cca499c50d85f911e659d4762973d1d19046e15b80450eae3b0c12c8ebb0062046c76584ab0c2a0dec75e80ad2c164b0476490972cae3b121bdd70b26d1046e12c82b71a9635241bd848f0c0602b4bb9964908ea087408d826384c61c8a1bdcebb1d7a0a343738277186d096615b80450eae3b0c6a58d4906ee0dec3d58ecb091e1e5c12c8a8d2f191eae3f287590dca62e464f437baac63b2cc5c87830eb2328a0e8c0b902a63a8c3ab8ec302e23afc6a58d4903a218943d582db0d4907460a98ea3017205243f487571d8605c475f8ebb15da074475e828d04ee0dec76598b90eb22bda1bdc7a5091e2104422837b2b861cdc3ae843307124aea0e8c0ad2c7e122cbb982d506aa074410e4aed9d76054c75180b90fd21d5c76181711d7e180c5768eca95ef0c243758277051a3172576c0451a96352425484ab0a32144474693c128621e6435082d51d7a24a6375827715d102e60a98ea3008a02e437d86f71d7a3b2cc5c8759270a3aec14682bb04ee30e434b84aa8173054c751804502921fa43ab8ec302e23afc4948ebb095202e475e8ec70eae3b0c284851915da2bdc76484e30de63b2cc5c87830bd21d645098d2515fb53243d84af7a3ea18544f88e8c81731d5c37e80b895db3b1c15b80450eae3b0c30185f91d9602e476284ab1d7a18542ef49299d8e1b5c0a98ea30eae3b0c57687831d961bcc4948ec895db054c75180311d8e0adc02284ab1d8e1b5c30a948095431beca1c47e982a62bb4975451f8f5e56dc3f4851e8e730b6c39c47ab8f321eac9c986250a222bfc55040b99a96352424582cd2cfe5e3405c87710a321ec2546ca8d267e1444bec4a8d86ee094c54683dc84b30ddcab1848f2f1a1dc46a58d49017214443d0933f04520962576c7571d452bae68f8d210ffe33d249ac6012b9d229e57e8afb0ffe2b5223cd6190a1a144c244805300761324268856915ca4d6ca3c8720852b4874b1184ae82a705b414a8153018a3b0c6f18de1091200ec254812931761d0439084fd29f6430a14acaed02be054c31780c502922bacb3c8e8d005e031445382951d8a136c23c939d1d7922d642c8663116a003490044798bfe02b424588d7043a5c8c23c8124914f17fc3bf87a70f363b2c49a8ec90cc61b6c4538ebd015a122c46b821d2e460494abf838908f21f742b284e125aa593c2e74935ab8a3af416186e9126a4e72575c15f02a618bc57596031fad2bae0a4815302be18bc5768af70d4e02a42ff816b0912185427d89f713e213240fe8aeb15a611da575c14902a6057c317912b15ee02a42ff89f7099207f4b0186a72e4256c496890c515d6432a57bc15f02a618bc054816b02922bdcb0195c521912bde2ff84fb13ee132427181fd15a642fa576c15f02a618bc0b5814915da580c863960315ee1ebc85b4af78bfe02a40fe8aef899213d2576c15f02a618bc2ff80c5029259e476387af2cb207f4b808ec5099215a427986f70dde3b2cb1187db1d922bae2f1958495d30bbc90d4ae7a60e5a3a572c7550ea612ca571d0c12cc52b4e3d787a70dfd2b462b3856930952b3e6938d290ffe33ea566c6f1296d2b2e3168612958f4c1c7a04ac5871a0e240e7468f8d1e1352560cac119161f9c6444ac18fe61fb46514abf994e32343ff8ca4957309dc44f4413808a14542094ab3a8ce52ba556c1952b1d2aae26f986c95471994158868095430b6c12c4a998aba1e0c9ee4911854a244254ac1832fed2536a64894c951b0e5c1c4829095130abc9fe4a8588a6073a53fc55d09b2526253bc66d0dde1912531c5652bc1298616b808c94ab0614052934a948302949714a218ae20502500c4e1260120de331883693e30b0c8f788f311fa216442b9201000254f24f5d68708ed273e0c0856b1276464c0e749298cc6520a23ec03b12510eae27084d484d7108424e40bd875609aa05cc377008a5ccc0788259230602f405c933f2f0e11f41e7842e9327060c89b496189c215b426a495d8a4218124a8d4f3039d1fa626793eb0a1d18be3f490950c5e0a9484982ab270a4272324c6f3261d18be3f490950c5e3d444a8909d0dce3ae42448fcf0c2a19224a8c62f1ea21fa484a8eb909124e6c30a93c5212524c628693b0922f02bc27b462fa132245c75c405780ae18bc25b491d8dde1b4248bc09f00a65f04a1b491185e2560a487c73d11e313fc28d45df8aba4da43c185df11db525c47c473190aa110c39848b981f2048a45bc665056a4b1a457c48d1079)))) (q (q (ReplayFast.packedGroup 6 0x47ca7a0c3c7054e0574aba97131175307e0b8953324224d8a328c223055a0dac019865097d31d645f44c1586d62ed460a8c1f10a13cfe0a998351f813cf625f828a9ddf00c475fc56102b653f25fec7f317f93ae624f8a688f530e0c3a287a90b490d9e1b38361072a0e1cbf4486d8bca21b2736c88511e939a616f95b697e306c45f84e67805e5c9a3ecc1c30fb135d64318d749ccb11c42f681ea9cc717a4b404e578a1238e60b38e389c870e4c91c8e429ca70a2c64b4e4d8faa1f2c302464180ea068c32041d980ea0762725c819296918d631a8e43b16a1b3a716c2dd1c5938f604f91e48af70ee42bd4e3380ea50cc26a490faa8a243c34e4291870e0e4c14897589c5f0e5c91c92ae9c5b189490142db8cda0b6c34f4e2980ea02ec18480e3008e0b341bb8e0d2e0a187ca634c4582b602e21aac2a91889098e10e822104c60d52711c51527c538561418e149c3f0ddc0c591d89a5734ac3b3c84f112e1d9a70cc78524f9385605387de9c27059c0af90849c1705947054e1182ce057c8434e0fa442325a706c3d107fe5992705c15f20e9145e0b381652311143e28b850e88df145420993e284f309e423783248c274c9c02384af0c265242703c7871539380e2b096f09beb14349c94df18ce2518a6f7c6672d5d37b61e296929bd302d40aa80d09bcb0b54a744de386d605ac0674ddf8f2620f26eec3c529b137660b897708b4317cc2d04dd78ac22dba1a4c863069137563a195448fa313a43e8486389d2218a3c6c78b0f850c2e1858cb08abf157c3c64dc987420e6c0e489209b8721bc44b9710944b13a42b2891f00e652c40cb8a25294136b6234969c9b5735ec00a846d08ed369e33282b51b39367e00797b29b3b1e2c02096510956142430a93052f91252e3c5894a9b2704840878b2e9b1f1424be44d8782fa361605d88ee9b03006ca374d7f86d6142c08780ce9af711a480a4d7589d2543490384d49ae705a4a6e9628880f0ae41b58787080d35b60b481511d7d1bc637882d50f3252da6acc3cd028d355ea6485769aa7056c3174a5d834a29726a8c2ad268d34c6ab597aa9a53185469446518ca25ff2694c665055a34a209dc2ef02752fee0c280c127c916865fd85a089871984340413b878e158c0db93cd10b621bc44b8d31027508d6c5d84ae8027004c26193a7046934ce33382f1054e55c42b08011001e4d32698c00f053534b622e930d060933c630c827719e1131e00884c69a572404b464d29ad665ff2690c8df1a1721940674d078ea65cd267dc2d30e8d33ce15697fc9037115440d94b48fa31f443fa46a58c4a1a9212dc17104b533c6343813707ee0c92031c11500c533be05d97f099cf4634a0c832087031d141d9838099cb099c91c4c1f90ca5aaa60bd35f091130363a292a8980f19bc26a4c05980a301c60b83131851301660f8c05062a303260fc311063a307a671c0750aea5162663c74124f53306a7d9581091258648cb925d29e1077e2b088ca81f7065ca4f80730ad602ec01e94170282464c0e78ac501f604149e481df01d532fe0fc95f6997b32f467b853919e132f62a8853f19dd32e63f687f3162d034e2cc85970871033e0698003019d32dec3b93e6995f2b1495a81ce995b4f8c3d7969e9957116cc108200994f0b9c5a8445f88be5e02652c39700ae1f8a651c4ad2386315264ed2c91e0607fa64bcc55247212b2648c02f02a60202576c2771dd524ce2448aed2c310fee1fd814d12650fee1fd862e84e701441394c8d89be12d4c3484b28f1b0fdc3c64c8b8f9620f2637cc6f22d21b848d94c6f8dce1b648b54c5f871a492262ec14f20911e3639787112a261e3262dc1832fcd12661dc8499048e4ea262cc4272bed315e032958c98a710b495b4c47acee0ab47bf4c45856611da620c6950dfd30fe22980fb18b530f63a78751107930e64bc81070ba930560198c1486fb133c1be4c118596304209ac14d026924d60c989348f57059c3d54c3785aa56f2531c5f314c518f6c00863c9373014c4dc4c0987f2331a3fbc7f718112fde0178bf6985b138cc3c405789ce015a615c4552ddd308e2f097dc983b028c7c94c15858a4742608c02f2e51302e017970c98131b5cc4c4c03a0e248ca5ffc1631b012fee2f98e1897ef0b2cb954a29829628a25fac16925091306bb484c097e70ae4a904bf1836e18ba5f6c21709412fae228976097cf028cc2f45c98b920802181c46106051c461d2871097cb21bc44b974884c30ee41304be38e8a0e0a459c75307360e7c3a888b297b7063caca4135801e002c8ed88590269218e2b7886297af014c027897882630e340984bd5807615b4244946509512f465e883e107ee2f625e9d6c329c52ed60b5953297670e541c38124923b19b4271891c975f4fdc50a4135835204d2583c52927ce25e22a4c549160e05940b481611e8d201e27187f584de48e436547ef975e1fd464e87ef19311fd63fa880719492ebe64f8ca10fe2325a5d6cab309552ea634898809743570c92880ee961710b45854b9989b615749a94b6faca248d428486152df6162258cc6dd058611cc17980012431098e1df8262961716749be4b0981c247222aac4650dae0c7444f4549a09e2c1c79f816f1ed50ed693285490aaa3242142c285007201bc00e83b504a12c1e58394cf0f563e42583d04f1ecd) (q (ReplayFast.packedGroup 6 0x430605a9570a17b0aec13b959b0642002c9b588a28c6300ecb0c848900a6188428d84fd1e02133425a4235aafa08d431850bb80624fe266fc2f309ba199c154876713ce216c66f50958302425285bc2c92f8508860c58220a16b132449a46b3920e1aca854c2c328fd427e74781ab1d1942762f29096a137464cb219696a1331b9c192509789b6158c0a78fcf2d6d25468c98950a12b4cac8c996c5039d33c63738cf09a1b0e541c98d0c8b9b1734479800b28a9337e0009200916b12cca858cde8b6716cc45a509380a6036c070926ea10b3acc0878ed8a0bf155c6354bb185522ec2678c2c119e1120e38184828b6747042d98e34a09f18647484a8384ee18645414b7f96fe155c68f50419cee0484739810f14853d0e0178eac9e03014c28084fd137200aa70fc2a92b2d38663b589c081e3080cb3680f09beb00ecb2898bb182d2f7e3848f00837f06fc1e68bde964b58642449233266a2c9423e4ddf8a7e2e22672c1b12d092c961238f42849f48e4672824e897f05845924289897e0a2269cc55d1c71348e1728a309a33217c04b4d07958a57da60ac16b18293416ad79564953f2a5c29f8a9e9a03136c14e4af1948615045784b7796ee155c68c4381aa3a0e040364acb943a2b2a67fc43f13e133e60d496b699df181c9ae4ceb80a64974081926e99d300ec02993a30eae417c9724ce18582018266fc203283533760948c9a8d671b7433182f309ba27c458c863f0d653366017961699ab5834479921325cd27063dc89c12649334e23482c1116e23f445489e499a3110c5034ccf8232387a352c2d10d49332e18480e305a24c9c66548018f7e2002665c6251bea4efa400c5e31001332689f918106d641fa663c48908fa5862623c6210d393026b11921d094d20063f28d232dce4b44a68880095b7311cb3b8f9682af055c56d8f4c82af054c7d481571ebd261617882a90ece26125fed6e126065f324c1c35d0fb61dd426a443785aa10da484c2f10d69202e4c1892c8d6b199c35a92e69013199c17c93b30d6b242435a47978f2e48446ec47f1ab5e53b21dac3b510110ff6c1983fd0fe2202c3fc8d368fe30ff4c198d010fe233f25efc17902852b6e843815b2091227e5fc8bfd17bd155644f8adb0aaa302256dcadb06222aba589c59f041e1692501d0851406495255ecabd16252faeb119392957b2b6c1fb8abc979b2f345f5815320f12baeb718aea99731324c274cab858238625fdc56717f50fee03b83fa987f07ec61f4c4787be311a5eac14d0e91126619d84988a3f15945ea4437886e147a28bc5172cf5094e90e82528fe71d443f94739b0161ce264dc755198d307660e9618991f5e848274c75916232aa489c07519dd232603a88c881db010c07642258b5208922d5c2ab0b55147e0cc851e879719e41e544498dea244a1adc3a506b50fc61f88448918f133c4634aff8cca2bfa32dc0510cb520864109580931b01d44c6436d89ba0db260ec0711839310e1cf8c4298e30834104806e98870e6c17e8d0698130c4c5524beb979a056c0a9904082e32fac0b8815d1ead0c3638387150f690c2e186830b18852fae7c790b702b645ea5e8d25502e52f367cd8f4502ae3d5a58bc20b042e168a230cbeb08c12b3e3368799079e2b3a088c4db022120266478b508ff72f343fd880310122c5a3fdcadd0ff62b7a129d28d2462094a0e6c1cd1ec2054c8254b1196222c543f38b1293130e243ae454f932226242a789628977139c02984bb007201b4972823d02125b0a5e7c01b2d7124be49795f702812f365898b110ffe2b6a1f4c3e90f852f2e62f978e87c30f8466f8cd107da33fa5e4c10300552ec6898807c974f2e9c5ef8bb106222f225d3cbcb062a0c4c5d34bcb974a0c745e14aeba45a574c92a480195d62004692880919f1200640188010ff633da1f3cbd117962f3c1f38bcc949b0c445264ae195c232e4c188adc87eb1fb41fa4acf8ade5b6255ac17315692ade43183fe8fdb2b3ca238d250fda33da25dc75509750fd61fa87c2956b1f0c95e8ae08fef377c9d0883c88771fdc21d8ce88fef1fdc1fb83ed19b91fde66483e7199d118613782fd0da10f866658cd907c233aa0b9cab702e60f9c1fb8ab488bb118422e86d08fe71cf49404543a75605021fed833249e347c3f98cf487f326444c5854312c50fa6b978f4f02de3eaa1f1c3e318e2302466983e919c109c6a2582711a721fdc3fd8d0487eb31d41fc8cd507ea33e21fcc3fd07f2333a63acc7519360fdc64243e388ca0f8c638413b854e04ea842c77b07ad420e3ac8014989f48b4ae983d6921f313c62148f1921e18844789650a0e738cc91a5071807a05f404650658aee13fcb28506188c252d2571c2a330322b8a627cc4f0fda3142731c7871cc5410e3c38bf508da069cbe88402a02b0aecbe1500f805e4172801c5611c7116b642988e1110a213446981670362136c2d6966e9f9f220443f886f10b254027d8c00923bd3eb601b81d89f2300dc7c84f93a4b620f27c8c60f03b13e3671984889f0f06c450a4f818bd6043c1f5457f84ee15fa7bfc5312ac93df67be8f79056644b22d6c5310b59042e01b94f302153df615797ac9eef48ac8cc4f75855e448415f912c8d9b48e43664f6780ae4974a788f5585160e342944ae98dd62ba27a8c2a52b2d3d0e9d1933500ae) (ReplayFast.packedGroup 6 0x1a9caab94431a625864244859d0b3218ec27d83db0dfa0d0cad88ab58fb62ad22c0c4df00e648d40208c8d09521d043aa958b0a1a042429485f125a65d2c34485810c1201e437f95a9267e3e543e68795030a567c21387e90eba20fa44ac0a512b1222e3538e771ed203feac087572c3212248cb860701fe53c225cd6130eae222c25c8e711cf639fc96285ff09be13cc3538c8d1cf60bcc69e8d3f1d0a1bfc6308e8316d639e4993804723ea12a430f8c9b260e1e5449a963d11292dae37082f304ee0af42398b6b19cd31867428e7b0aca298ca8d8e7d05560c041738a0318c244d41e38e748fe3178c3f852c5a70a49f61528e788973580c798888b0bfe02a427d8aef25c6580c7ce96190912143493e86f7097149f67c182f31b163d1403c86a70dfe24d47c792c516da4cfc7ab87952c79222e445927ca5bf02b4abf527d815a27dc26f8e7e9117580c05685ff25c65c8425cd5b11f461d647ce85e315f5040e029803500e6122493e861f048e092c48281030971002e23983210016222c45152dd9a4e284c4c152d389ca6052966d62500f24b22965d8471981210603984df006a014cc438840a59348d4646804109523376c5d8cdc92b3137cc5843d988b60f644ac43038606173a963d62f2c32166460152c59e6213747cf86d913714af68ae93971f354ade8ae924daaae37d27d6d24d272130d6238898486170c2c61a4c0dab163eb25e2c1a72ee92efe5df8c0d17894ad6c048c0e84c7125ca47972504c5450e23b91430029479e2b591e6950723fc3e1488b91162a0a954c50b2f95479e0c285a2890f0b34141838b0712121cc0f48eb88d2479cad244bb89ce472c316805325ca00ec03992352ca2326c780886324ba23ac25d529d9b4e11da17ac073247d025617a80949aff06a4b8a40038352000a611c1b11845204e473881290cf19444338d7e9a43142c1b5810f1a41305689f918120fe3df460a527d8eae586424494f10c3e03fa1f0d63d07c10e0e9db83830a2654d293dcf451b5a3e3a807cf79054a3e0a7bec031201d26e67be8f791e8a3e3c798865500660dac17c8cf30446560c44c863f2ff1195693e8f3081ff00ec4dc927b2bfa03fc1c586330ca949ee02984b9096a4e2c266927a9373562ca3a89b899e733cc6a85293856e21dc8b04cf3ac5a33ca93ecf8f1aa23de24f3d5ab24fa279a946c2a51ff54a161c08430854b09dc1525281855e34e293ec005271149ee1c588b8a4eb484cb60526f80a6139425a8521239601cc91a96510e82465c28d88c501c20394a2f9136a4db0114985526b9d361acc75845b390b216ca2e6c2ef0b9a47b2932c6092469497e30c8ee0986b30d46324b5182422d42642c1290a3619dc27f84d495471a34547489595463a0a152c223054a225261acc351909495e8ab856f1595040ea4f95a702052dae0248b6a8173053405c46b78c561ada551ce731cfa39d45518d089b87064c16a87af2cfa235ca8e982688bf484c22f4d858ad606046c24133878e06a46e1885b2916002c00481330541483684f8ed71d8a06a474d4d6d9ada3bfc76a814f1d8535b69068d6d1da1493e0ac80b8954759e473a81551ce5087e1838399024a087a22fc8f315450ad63a8845e84f7199415a425584f60952571cae330e216928c8c1932321492e1648ee2a493524ca524e678596399a8fcc66723f14916b688094a47f218c918d157159537561c185131ba948b60a993168e5306a43944cbb8eb232ea90dd77d0eb9486610198ab0a5144d60e0970e941f0b2416591348c0318043d18a0e92971454c4742b582a2158415a894aa42f48ccc3282e2959754ac99f851915960ffa906c16902ba18ba903c2030a5215cc0a051ff9cfa39d48b98e848023056c2b08010a3f30be498a43c9909e21bcb65949a8023199c15983c700220f228f8c8b71d09131e0308f1b098e3b128eccd5100c1475ebbe9780a13f2fc484f432d8cce0cb2006c66305f20ac4111934d001a4db28e7cae5180f18848e74a0387ae1de4501475f9be21d7c60383fea3a3144429448ef8ae223ba52ec54914b9455e28891568f1b1e0c3c64af795ee48d28e7d3c11c654736284879e9a17342c44c51ada35a43228e3c2b72a9546d600d84aaa2ef0acc7148a9c929745dc4a551ad898e46028c5d3930c4a5582434d6a910d24fc2690c1631a425f228c3c5110a3250026c3c5711b0d45fe46d94dea2ef0f1ca4e5173856a131a84dd09b2eb92f0e6318bc301062a928b6c4e52396014c7c84baf82d217845d751598ae261d28a9c2770c325a6a5d7c1b1175e16fa8a8c2b72f85453699f91f48137026c06f51498f9e20fa32ac05309721954b0c4bf38c322fca359c6b32151451e41f938d07c5450e3c2878722d144c6b3388daa25f1a3426a46b58f7e1ad2065c36b02d6032a896c78b11da5ad2895c2c30d6601f24d3c9a7153a0b0c7c74abb855645f455d49098f7e24223f8c7f127991ace3598854870b09dc1c242bf857e00bc0b592169bbf1e643504067a4464a34918921d00cd2dde5bb85411bbd447e30c9368a1ef05b43c193431816214c262973aa1d71edc1e887b09f631d7450c4bc9856e000e0ad931d00063ec2420c4b52b162f221f0c841108a4734ae183e0a1cf465c24450e5878a49e2398c2c30e6201fa110c119044143562b0855d2189))) (q (ReplayFast.packedGroup 6 0x46ea53dc30901c615e425c8b11014e29ec2b58ac1037e17fc6e18b398076305c3878f0694f7029c53d848b032617fc6e188d72e46580c053803b09125c844fb8c17049e2f7c90e84cd0c16030cc09833702a64172588c6a701fe438a560c17b156929ee53d8ab58bfe029c2448aef09f65c840fe92a30e2a51a253dd6030bfe029c35384892c324b8c27d97212b6214342ce85270df6212c31d82070fb61fe48a049db814a53aa4cdc4b9026603524acc1090a5123d60e981a902962c746968b228e93043c75344bf821e12fa19ac3df03a606a40a792b50fd22f0a099c133066a1a9caab81d30206160474b43358d4e555c0e981030b0256a401f809f2c5e55e4971961909122dacb07824700d601bc02795b5161232f4353833508d2404231ec0fb09c23612081c10303a61a9c3a483090b021b8417995a91ab63bf431e88f51e191d2608181d30d4e555c2c095571de10e0e2f2874882071a9c0e9838305e6040c8ad803f013e55e4b0c8489049e091c1808b0d14f523d6943947711410e0ead4915b08ee1d5c0e9803f00e6027cb1795792ade5864244824d0b3a091c120806b00de013c45c8b0907122f421a1c10f1d150cd60e980ff200904ce09981d30d4e0cd42c08ee3054a3bc219ac335013e14ba19ac09f258d04ceb0e8132858f043c1b58b38826704cc0208cfb06860b1c0e9808f014a04846ea8e951d16043c19a4343858e3a42099c2c7014a53ac047804112b248cca2782a31dc60d0c54e84dd02663b1a1a1cefd0c3233cc75641338cce04ca163c6a7013b02744818035242a513c67d94d325c65864244838316d6167431d84fb07b61bf41a1921d1569035606a82c711ea4e6c74048f58972035447a8f851f4e0b1c79986a71f3625a426f86dd0cc61a9c0238c8d09521484ac591f50e82146c740958100a618ac0ec942b1eb123d606a82c71d02591c7cd42c781aa0b1c7c282a51ef50b1e16380d511ea3a043538cc11f3523d627096311d010b1e06a82c68c9f137cbff84b6858f3a044108f9a81ab12e4163864f01aa39c2327c0d50c9e23d40e980af25c6266a4ecc1a72b3d23d647a864f13371a9c4b4c4df23ea011c64684a90c3e13f4294839d0c66542a47ac0d50be2074c3ab92e32e96048437e83391ce63a2408782f910bf17bc5b0464f81aa39fa1f1d31104e20f8c3e145058bfa5e5206ac1d301aa2b021a9c1b1171d03569cd83530072074c353864f09be53ecac0805318c22b9406a8075025e0c04179826713b617c4278926313ba266c36e872884cf15142a9855113b225a4ada89de81ab128c01583290a0a17c42b284a30e260eacbef860d07160e5c1338f952a120354bc1464f8c9e0d4c8fa87572c325d2c30f850d1f0636246c58f9f1f3a3d1417986630dba16fc2f2885b10be21744378907110a503c98a927b1eae3e8cad097568c9f0d4c32786a70dfe17f403c91f50eae5864286861f264e3e0c6c58f9d1e8a4c1c99f81b10b7e1e5442e85a3110a052447a464f8d4e1bfc03c83598bfa13842b2891f23ea5864286933f0f9a2db42e743538d4e02ac1418b110df60b441ac83530c9e487c6514b11ac8e3cc4b238283015600e40e986a70eae4b8c8f5806f003a007c02488b907765df41ab86d70dfa13747cf8f9d1f46198c17c81b1262a50a404c42c789720b1c588927d1cf5346e3ab81211a170b9412c8a30971f06a47ad4b11962239fc5c784df0df6074c27987570bfa39cc0878e830d4e3a2436f87590f7e2deca9f92230fc234da099c14f02652e3e37d974a96f725cc4c18b8c962339fc5888e851cf2186426f81d30d4e1d5c64681211ce6043c5bd8b878dfa440a5bdce830d4e3a2431b87590f7e2e3c90e8b86962317c43ab96fd0dfa39e40e981211d0a3a2473986190bde1d640878b81243a2dea239c6d91d090b1e25c82c71621002e13b86e1057a002c000847299cf199ca154c6189be589427a85fd0dfd2c460e986a701fe403a005c27705e61b8415e800a858f12e416381d315831a9c07f8f308ca315ac84a42c78eae0b1a1aec5f115810b1e05584b90d4e194437d96412c4a0b1c3d782d52ce659c4327921d06ba3e8c36f8b108ca302ac353803b198e12249718f791e8a3e7c30a8f9d0066088c1588e27036222641b6888d009258d2163c4dd015612e416386fb2c4a19544dc8f791e8a3e3c44c888d0ca10b1e0e986a701fe02ac7cf8f791e8a3e3c36c8619058e3e8c37e98a8983b05841b58d0b1aa125362f892d5129a2b023f8cedd0fe23b5a5b6c5af020e567a3fcc7ed197a14e440287f91a352daeb2885992695222e7568ec12ae63bf2438c22306d90c0e18185d0836707ccacf4155816a0554b1d8871036512e635384b911163dac76a910524de330244ac0692b160352445c4b911163a04ac980a30d4e4b3425c888b1d02616480e889505e6564c051804101be38ec7578f131dfe2db47614895911612e4740959301464af4779955715ed222e25c86a70152222cac98841112a1a9cac98841203a1b84abc82a30d4e564c42080350152586460e8235009211cc586c2750cbe192c03795b51619225625c92bd256d222e9658f9a897312e44458b6b0d4e3b4c44a858096d7027c48194372ade18bcb17819b25c62dac8768fe905e641448838b6d21f12daeb17819b013e4b8c481956f2af2) (q (ReplayFast.packedGroup 6 0x3b940188ef322563c52112c6370612038c0538533044923467868f1113b23c2a438c7c12e6d14ce29980ad0d4e21c447f88d10df658945088aa131721bec3538f111dc63c2c3ac86df0f7e1e5c69b8efd05aa1932550c6fb015a180c24b8fad144f0d5c50fd21b13e92846310851920cd234647f8a11143d203e468892d101d287ec5c80450d4e12a4255851926ba18ec30387db0f62193c7888f0d1e161d643c187bf1a75284605686a70c061bf4513962505463c347718f0b0cc6186436c960d0bba23cc508942093eb210c666884490e302b408c94e7308e586498d97212c1e588c02489f50df6287c53f880b1caa130486581b7055e21c253fc80b2349287e405914093eb611ca7396192c1e0464b9096231096176c056931b003e1444022848909ba1a9c59c98810c760e6c24087db2a5e13042bb84d509d609c48d490d522824694865866305921b640ad81b726625b02299c0ad0a6623fc50f89f4944f02b430184971f5a523a4fac0451e1227ae26f84a9095633bcc5348ff815a26ba299c11929ce611c24496192e424874b0785330df6467c405c6df16ed14ceb908489243a0464c2394e72c32583c42580ad2636007c28885190d4e2ce4c40863b073612043ed87b1098215dc26a84eb04e2467a112c30901c627ac1128533015a1becb128ee323d23ab2299c0ad2e4226bc40584dd0d4e23fc26f8c8d09ea14742ed89f5144e3acc75882c90f7e14ccb6d4a2782da142cbcd8f1b0aba1efc898936293eb3adcc4e8f2291ff3c4436f89f490173bb47748ea71dce17a43ac86df0f0605b43df88ff1016203a4facf0d1d5a198c1648c0a844b0c2407189eb015a1a9c49992cb308e1224b0c803b0df65c84ad88621049e120c0948f070fb612045138a7f044a27d253fd1e920f5289e89d8225228127d68f4908093d727ac4fa4a1f8df6589478449f5815a3c24b1286d70dfa26bc77284dd1e263c643df880893d702b435389332596611c244961900761becb9095b1046a188424181291e0e1f6c2409199233e089611282708c6f0c2407180a70c6e27ac37d80ad2c4a39fc37d80ad2c4a58fc08c96192e4256c4b078b770dbe3e8a299c55d11e623e446988e10b6e14cc54c49eb815a01144f58e7f095226bc255935d0c0e193a4ecc9d92e6d27ae02280ad0d4e0464a73984709125864c408b3926365c8460b95b10c76093c3a0960f0736120400f87db109613041d684d509d627aa31bc63713ea1bec05696251cfd27d631b80a70612038c37d80ad2c4a58fc35384892c3200ecb9082350c42487424181291e0e1f6c24089eb9f4609c41128f9c8c6f029c06a8933015a1a9c73f84df2c4a323437e89af09ea18dc2ed864f306e39cc7428e891d06142c33187590f061efc5138a7e93b31f0454c47f19de244ac78640a78eae029a2d9d53d10aa213448385b28f4752cc25545b390b213748e085b31c6a1ef44ec926a81970b145da885510a248244328de32faa032a1f0c7bf16f5032e6cf80ca876f1374b8f432d8bc6044215fc4dd0659029e1db80a70af212e415f8ea72d0e3aa215fc5790972029c1db87f1057e0f841528ece87c30a3435385ff07c2064c3d796592f3a07f40a984c909a2156c3d182f304ee0c045d247a3825a355477a8ebd036e2b8c48a43e193d64a0c5da42bf9dbe3b3417986e10bfe0afcb2c979d1dce054c6848eba857f17fc77082bf08ca11ac77687a30dee0f823f8c02f096220dc1528ef689633b7c8958ee8876f029c55083b714f63a921dbcaa1014e1bec4fa830901c629ec6a783b70f5e0b54b38964d05f2524cb029413170e1fc431743b78df61a9c768836b1da6323426f974b0406562c5c38ed70c9e3b7431b87bf09621b7c3ac8a1f0056336c1db8d369543029c4fa857909722dac5508ed896d74b7c5508f0c958305ac77e40cb8062032a550c2c90c3258344799213276529ee2ff8aa093eb3b3496f8ee2814f15e425c80a714f627d42bc84b900621374353848901fe185487682f30dc242f24fac6a70bfe02a457784fb13ea064c56049f5855e5864b0180a925c6583c24485ff09f600ec4fa86970dee0a545bc49f58152580c244861505d60abc35389f5162311dc679906294f729ec3538b11032617fc0548aef09f62b0656981fc94f729ec58885ff0152580c244961925c613ecb0786f70d2e48747ba8b7894f7208426e9121053a44f2053ca7b014e2b045e8857909720c240718b6b1042122430a9109059258344799213268d2dae2b581bf16712b060538a7b0af212e45b58ac10d4e09fe01d856b00ea02ac244961901fe4b8c37d957d09f617f4b118599095a0a1c13f8445160222e49b3975e96d72b04410905110424424bcd816b21f1029e53d857909722dac0538bd18f5e0b545c7d6310df65932053c30901c62084053905102a65e6c88440a78326122c0538821171e17fc244961925c62ce446b821d2e4213ec30a84592a3a1b5c21782a320fa2f0eb0688f320f6420446a91f8971f064c24580a7104200ec35381530bfe122446b97232e4227dc60b957d17be488c06184cd0c16604c19b4b6b94f615e425c8b6b0d4e122407f861516db414467990f896d7580c2ff80a70d4e1224b0c92e3156a5c84ad884fb0a12583c2ce814910961bec103863b0fb61fe43e1810d210200c4bcd90dd02aa) (ReplayFast.packedGroup 6 0x30e7a187f081334e1427085f9013201e42794099b08e17e402386a723ea26bc25486150c3e02646468171193615943ca87cd0366286a04ccef113e23c32014c0a70016011c3538309015a038c0148579013223fc06182270c4a0b449c986fb0d4a1a7c8c582550ce20e6c9be83071bc9089e47f8809044d0a06a988afa844f1a9c11342638e061c2438285192a5502669c286a7005223fc0618099044f011c4b491f50952185428488d0839b588c90e83d4818725a40568603092e1bf406183d50526494439b8a268187189c0614099808e15e43538969046a02b426e84892c320a0c9cd94d5003a5ce4b90806f0c4e187c90e85090252120cb07801f0092124408687db0f623c1c642822704a2188c1a78369283e13ac1768f990ff207348d2936311b6237c42c88650132033c0db904a844f5c8414182a3043e1fe484097c32349087e27584ac83f7142c756405981f201620aac5e90fd900a6023802911fe055425440c38c06030a0aac6a712d2055428a8f088053055435388ff12d247d478480470952011c35386270bfe030c14a896900521894056960f13ee212c2669789043e07ec1138b790fbe0acca914227850208f422b41fb8d4e55f430a824704c500a635389691e12011c01484a8818702b424b86fd143e11d41238356805300a42ff86a712d255f405680472c1e1434b9089f72c461334247978901f2115c10f805905021f7c01580c302f62b0419b40298bfe1a9c4b480ad008e00a411e8241044e087c1a784a90d4e55f4056960f2e422bbcb11848f040e07ec0a08153066d087ebbe821e852702b40238603092e1bf427c84cb076e210c422829305a20b3470c4293ae4a27d4421884506ae1dac1498612891f212c2ff8f0888af03e409243b78c06125c37e89f508e9055602386a72596611c244939b10120edc0178154876f02b4b9080670d4e55f430a828320fa0adc11f4263ae420a8c83e823faa1e2f0a0aac283015a01bc023972100ce5ce402896190a121a9c96584892afa189c30a89f9308e0074a6a8809273605541668e152c960c1c36b8f9902a64c5c19b819323350556086804706fe0944151823f153a05ac19b919b234205ec0aa90c6847f5c8433182f904c61f0c03086db047e4c52131c66302d65e620bcc663005e0eda053c00b270a029c06a86a702f2098c4b48f831f3e3e7436e86630aba177473f80a92c3204642849367225a333c7c74263b08e05e427085f9014e011c353826306ee062c73f8ae50952455c8fa89af2dfa146430f80790dfe1e84390848f086615bc3e687790baa097c0fc8a8c84c7611c0bc949501aa13748ff417981aa15e402384dd0d4e115c13189691b123e7c7ce8d8b0cc639fc05484892c3227e4313851b09fe1dc40bc81bf037a2f4a3b8cf450a1615e45e68f5726c606dcbdd4457814e03542bc86a704c625a47c18f9f1e8a3e747c786dd0cc6142c2ae85dd2259098e35398471cfe05c60238c8d095247d429086270a35029e9c2829f01aa15e422b80a7059a122c0c5967f2f1a098c3b887b10e061c2439e952a814f035422b829f0af2011c26e86a711fe25a47ce8f9f1f1e15742ee86630db21e2c0538175017605c430198b90f6e3e8c3df87591446203a0b8c0751f3e03547c7878b1b163e7405685790d4e4ce40b887b71f461f8457c4171815a125c37e93912e46475c1ab40a79f1e15e47ab8171014d2026056932c84c702b430186fd04c51b167c791731ead115e2bc86a7101223fc4b48e7f0d4e25a424582cd053e02b42449619050647ac2438e150c465c84313921d090604a4b0793130d8a115c7d187b1086a31c43fc48098af21a9c47f89691cfe1a9c4b4829f091258648f597210c4e187c90e84830252583c00f84911f461edc3ed8c8504e213ac3fc40a7836e5eec701401391b64d8a005c0130016029c15f8808921f1bec055963109f6132c61b8604903b1a9c66090e290131a9c8718cc11d99029e009800b1cee1a9c6608f688027004c00582bf014d0f8eb12928b09e9029e76682bf014e02ac66f90e0814f1a9c66390e28027002c0538f6300263d9417982771cee35dc6bc84e10d4e12241f1861b28ce3da431895810ebe53348cb89b487c720847b44013802639da112c6fd1401004e35380ab198e3da2005c0a7044a002c0098cdf07c51ade08491d087c7029c112800b00260f8c35ac2bf1dbd0f8e00984dd0d4e02a496583e30c6e0054890915f0f7e1b7c40446378dee5c6a06bc6a725964572009c63701aa035c14686a71d0639ec2ae85dd05e609dc37080131d0a1ad43018e890f7e39fc646864f0a3a1ada35ace830d4e312c61d86f72bae3a243df8c5080271b8413b84dd057a186487e80070025035e31b80d509ba1a9c9658f8305e60f8c06b86031f461b8c35a8f9c90171d6440584ad29de330a06bc0a909f61bdc06b830115510f8e96596192c1e00ec24480a9126618ec08c93c326ce01bc00f80511e7a496c9e783890766212c3f180eb2ed6180c0c592ad0dfe0bac1f146379cf21a9c9658f788017611c112863700160afcc238cdf1dbd12c676f84b11dd200b467f400bb08e0a340058e7909c2611c2fc8e7b05e609dc6e984f31d1217a43ac8c4d137630ecaee921f1be22074487400bb08e39e4c238e7b00163a1231bc0a701aa3b94b438ef28a67)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4c1038047046a01dc14180ab2c320074994806f003e56d445c8487191e069419b4179813201dc005802902f24e6c37d8d4f19963b520bcc099005208fc76c81791d4908fe04c80770016011c01486a70506591c05584892c3201bc00e9329049e1854ada801f11720eec243828505465df41ab86d70dfa441497182ad047e415a156c6670052442487c8c11221908be9c2800a83b348a48c1416f9c525a5c1d0838f024d016603a805903b103462b892612cbd029e8f087c2813305bcaab80d1053e026469f80a70df60b448c540a782de555c06880990cce03540148e770bd634fc02184dd1d0a12a428483071cea38a473e822f014d0266131829f2aae035402180290506591c05584892c324e6c994806f29aa007430f804f01c2039c12882cd013207ec1cd870d07ae1eea0fdd4052756464a0b7c0d102de023c0058045053e0bdc73c8d3f03f61bec73f8a1109be12a42558511180e38ac9e08e7503524ff415182ad0d421e6473e41fb9d0a11cc30c81fa87a713844b08084860f05440d497bb2d510bde14f8045011e15e401486a701561224b0c8cc70a220bdc18396310df6138427d960f0c0a042c6c59431140a1e4c3e783d319250c1e047804505ee586428480ab0d4e331c244829f001617ac2bc802926ba1c3c3058b01140a10ec32a8f9f060e3e3a21dc17f079a464c2a38aef12be5cb2183d06d2f910bde05586a7198e002c2bc802905ee58c4270890f0caa3d5c7c78f9d113621ccb7042f7801617ac7bc8f9f1eae1b643338e27056205442b092748133137404c422f8f825f220fdc45f1c4d05be068808f01a9034635380d102de15e4aab81fb1cfe081e0b8896883f700a435385790156591c14180392aae1224313824f23d601bc00e9221003e22e424381a50a920cda0fbd2a90f8222da0b7d55701a9034606881f7053e05bc052939724660b4c2bc80290d4e4b247698ee31d5a17ac7868d211df905be01481211cf239cc0b786fb005239dc0b1810f0a1634fc14f84dd0d4e307473e8e7f09be323428e8c231d06374c2908e892ef21b7c4b9808482df00a473b8e73021e142c73c81210af23a140b78e890dfa3a1473c847316e21864c5d935d170907de055857900521a9c24496190142331c3a098bb0c5258c4270890f1ef23d1400587ab09ba26e44338f8e82df058c33186db0f06513447188df08862194b6d867f045e033a068c4b901aa266c05280a11d5e3b940209233021e0b4c77f8cf30fd63072050d4431be900a60fd81d3014219ac01440a181a2028435381fb03a6002c051808b2b26081c2bc8041259a38ec21d40a18d4e02840e9800b060207ecc4386a72b262104abc962f006a028c04582070af21c2c2449619046a185434b86910d3604a460186370c8a1f6c10781f704e21f0c17b81b7209633cc85340d183f6074c00580a30116564c05082070e161a9c03083010e063b9c7588ef523b2088c285803306d605bc17982b91132226c43288bd1bd203441838ec500123c7c0bb836d0c062efcb8c470383f6074c005870b0d4e564c42095792c5e028c24496190d2e1a44b078c030c6e19141048a7e8143074c0509557005102860fd81d30142002a103c1d3097201dc01441fb8e06028c0fd81d300ee12e42bc9593040e1a9c9668f0c898f063cbfb41fb8e06028c9a58149008238ec06f81d300ee12e42bc9593040e1a9c96684c703f63bc2263c6a70e06564c05181d300ee12e42bc92cd24660a8c0208e3b01be081c385955709ba131c21dc88b1dc509363538800840f1cdc38186a72b26210401a8bdb153a621c0e98077097255e4b17807101521c2c24496191266189c123824d02521ee40378c7107b6081c21d85dd23411cde0e9870300ee12e4abc962f006a2f6c03895930d4e2104926866305460524054870b0d4e1224b0c89330c2a189c1238509025227e4638875d0f7201bc27d82070dae1bfc340883f11e623e43de88d511c247049b1915e8e17616438141fb9dfa618c3c588f911c207ec2b08ec083f707ec2c447058cc6577a381c1d300511b16270894c8d3f05fc84d400d89ba003231fc2bd22a5188e02389c080cf00e4033430788d60c1a149c7170525184e27188ce89775e8c25d44f9861231da24bc3091575123e2678cb884c71c2c13142db8dde0b6a23ac4e328d5115e7a4807502a64bb4039814b1eb606c4794440782d2410a1facae511910ede41f83f4869f144c563430782de101a149c70d19c506ce2f48cba814f11cc8f88e7c81331b147cf40298016029c014809903664e143538969060e089c3ab8292844f5864b078226860f1a9c4b480e304c63bc44b4804701521224b0c93210eae04644fc960f004201bc3ae8ccf0492212c0758603041e1bfc00a87b70ff50a4e17984dd0dc23c2c7848f0d0fe215744f88b19000e18fc99b42278152122408c806f048e0aa45188541152d06ce04c9385292a268cc2384e10bf2011c35381b309522b948fa96fd0c3e01e437f83ff0f9a15bc2ea81a719be137477b8ef317923af20d9d8470365035e26e8a9b22c1026604c938504aa1a9c4b480a9091258644fc86272c1e1d7411380d719be457c8b0915120c5095635389690185035e244861501ae27c48cd4227815217fc14085510a722bca0d9ccdf1de1026604c93850d4e17e427086ff09e5) (q (ReplayFast.packedGroup 6 0x11437f8835095217dc55885110a7e25a42938aa687df17ac179806909ba1a9c1f78489104255f4180825905ca0afc6328c6709e231a436e86a913ce3e7a1f7c6a700d20bcc01480af057f0c0412c872c801b0afc006806909ba0fbcabc962f013e4e6c151817d164a5f040249121215606a435543ef80d204b43538d5505a23bc2006c2bf001a01a43ab8ef3060f55e404f84892c3248f40378247242d003615f800d060e0d56abc809f09125864123923d00dd0c1e00685eb00d22ab423b8da71ded00362bc8069025e0034b17809f091258640be8195247a03a406d847700de196c31d925905164f3c1c492ad02e500360348ef71dbe0c1c75e81a90ac20032183c66300d200f4014959d02fa0fbc15186d90c321a0447992131c4d0afe18382bf06aa01a4097812d0d4e1d5c70e9165198245721aac0690eae3bca15fc30700d204bc09686a7057e360c73d916509490afe1838069057e13749cd8d550e720d5433382f913cd19ae27091fa8673214c442884d11a6059c2f581b11efe623215fc069025e04b419c96190a1262343359165057e3812335c2bf2249190e097812d0c864594270865595ca385a321d6190a126234660915e867301a435a4307860e035403480050eae45a2183c5eb00d204bc09684dd0d4e0ce47c48d831cf6198c24496190e82142428883071ea6190c270857109aa0c0417c86090e42195470694c908ee0b9c639878b18d919568b68f828c8701a473d86a7094b33047c1433980d204bc09686a70672129413180051dee388485884892c32461430f851122c219843908cc10ade097a252c3390086059c034812f025a1a9c8fa84a90c3e001477b8e211c1a458418082e722fa424c17c8bb6867301a409786a7008a12ac25482590a12623471c83390ab61384bde84d4893b2c6c23b4339a24a20dc8b742d1808201cc91a84df09523234ac58511021202142944235802e0e820bcc4e1253d02660af85d7036239b4429406980520b440bc8069013208d43ab81210d4e4e14786908509be25a417c8b870be25d2c9718f230672217a04cc06905a202640bc84dd0d4e4e1433382f9000a3c546b38f0d230a279c10391771d8d11ce290914c87fb032c03043e18dfa4c02168c2d100d10eee03f8357a3aa5832168c0ab2c8e0a0c1dd42358132001626e82f915920adc00280012489042e42988851afd01a60348179013201dc18480290d4e038c37d810b09be3234572823505a2011450884a9095614449e08e2b06760d443278529073a4e2a1a8c04509562b94a33875f0a4a007c3209197075d0cee16a8dde85a31bec26f84f3191a591418480e300ee0e84ba98017096e121c2538621232e4e2c8e1838b0eba08ec0d2819f05aa473cba3895c846b01a437d810b09be13cc3538c8d15ca591418480e3013205e40148757170e5d2c090864f046a09fc30d8621232e4e2c8e19307073a0e2c1cb93870952006412f868f0d225db41a8849d030e0b440d88a8885a30b44762427f89be2b9425384ab2926163400c825e846b1a9c3a48ee71dda1b7c1f0410b80d20264014823506ae1bec18480e30d4e1224b1880ab2c321d5c30d957d09c21444b0784fb121e042c302827f171e0ab492d833b107a30f41ff87cf140909fe28487f3105620cc3fb8e091c62391460f8e48846b01a404c80290d4e09fc11a8357857e3b8a11ac6fb00ee00ecb1880ab046a13844878c8f034a29743218a5a84ff01a404c817904fe3b8c0188ead02be4dc213fc6fb013205e401486a7007658c4055961904fe132c27084fb2ce2583c2fe8599254a295c14a834d8a7e297a17bc759185d0b460d48a88847f043c8ca93f080d30b4404c81790d4e0114034882109be1d5c64684a909561d04288863b26ba181c30484b72a16007c294825f0b7a172c57784f30dfa0d34c5c82f70f6217bc3f6406985a2026411f8045013202ac3ab84892c322f7c9ae98810c160c8c03482bf22790c8eb0c80d92c9e56d41dd83fd302501a636c809902f220dc33180ab005201bc034925b003e2f5c4258af109d644e437e84d5230a18142b890a285a302640bc830900521a9c07183231042137c646812105a211cc1d08017003212dc1ab84f3090e129c5ef97bd0c764e2c12f839d0b7a2c1c2bb4487894a62eca1f890518a911ce5c382f70bde1b7c3ac8c0908bf29145c084f117110c8e04c80290d4e08fc143c0ab00761224b0c893325c6093cbde935d2c1e182c19195b507760a1c45c83fd92a614fc4ad43bb891200ec12782ad2c310c8eb0c803b00d201bc00f94c30646212c2c684d509d6190c57843578d4e1bf417b85ef0eb20d5a1d0c4a919ba12aa1abd837148a13c45c042f79e4620dc77642d18e9220dc84242ad961a01bc54395b50c8e2a2a11fcf0d106e3b8a0fdc6a50c4a4e4c1688ccb2ce623042cb838f07361d3c3a88e01093a0ff20bcc09900ee002c18480e3005205e40fd939b05a21bec6a7918a83f7026403b800b005207ec76c82f9056e47d430a960d11e623f4909885715fd07ee11f8579013201dc005817904c6011c18480e300521a9c141964701561224b0c801d0c3e55f403780e101ce56d412882cd066e01dc5818b0f03f508fe0bc8029047e1d5c76a423f82f2026403b800b0052591c3ab910482f31a9c04c8077001605e42bc82070052) (ReplayFast.packedGroup 6 0x37606e866a86db00a400680050af21a9c1038ed285e700a40068ed900d23b3c1798d4d001600142bc84dd1d9a0af47698041246a137c1d08615096647bc31588f311aa1c12183cecf1cee3b643598ea4800b002c0028307001a00a4b17817d2af20a8c04f80891df601a401e80730912586434d8697247a03a406d97c109ee196c037804909c23cf49e7881d07124954111836d02e61e3a183c00b000a00a40068d4f1a9a1a9c1688ed2800b002c0348307001600140068029094a3b622dfc09f2c5e00f403984df00a62252005c005001a00a400585bf19be4e6c73b45cd89be014c60645bf800a337c014800d1ede1b7473b84dd0b9a12222d9c473191900160068029000a01a4767809f164a43b2002c029001a01a40058ecf273600a400680691eca0014879457f829a057c81e43ab8bee2f1a13fc4e10d69030e2fb849e801b003403480290d4e030c02083ab04fe50dcabc809f09124e6c16f8697049e1854180857f05e6550a2bfc0691622448213fc0c30d4e09fc09983d71e1109fe06186a70af209fc1eb92350c4a1b6a299c50b02c6043ca1a800107c50f5e0209235259212a431083d68757003406180290d4e0eac09984b1ac3212243a0831f07af1c7c28d43ab801a030c35383ab02660f5c78443ab801a030c1d586a70af20f5c786800d094a030a1ebc041246a4b2410384a907a71c749ae43ab818601a401486a7025a09fc099831fac3212243a0809f2c5e55e402080731bea62ec24181290a360b6412082470a0232140d0806f09c222e41c48ac507ae5c7217cc4e1190909fe034812d018600a43538ef101af160496440c380d2030c13f80d50af2035c9cd8631201d035e06b827f01aa15e401480690d4e02bc0908e731cfe043c103828d1cf209dc51740d784fe03542bc80c300d2035c27086a7025a04bc6c18e7b1be21224b0c939b0c6250c4310957d07a6374c27e875b0d12005417c86df101509fe66f831f018601a406b84e1025e09fc244939b0a3e1354344974b22ba418c8f49120863f030c014806901ae13843538c8d15ca14841d582f3063e03fc318431f89c23234057831f2c4a13d42de84d506020aa455143ab9ba61384096812f002a021424484a7015e04847549623021e62b206bc0c300d200a435383ab01aa035c73f9619273614247bc8f451f3a058c01983e281af3304057812101ad0eae35380c3075658649cd8cc10a1212c41798f7d0a66057c1f1913b0dc209dc15d93a48a670bcc26e905d20f60aec370857e89631a9c1d58cc12c3214240349063005e057c8af83e3821e1e221d5c6a7005201a406180af0242035c13f8f0b0b7e216c42793d3270a3b8a13fc0691de1035e26f8c8d15ca589427a98930dee193c302827f0c42186c344938b260e097c1c5839724c64bf4250894e8187035c06184892c3218543a083ab01aa15e428d84fd29f61a847cf43ab99be035a134c51f31020eac180826905ca270a12ac72d1041030e06b80c319be0352061c2550052048403480af01ae1a9c2f580c31d0a39cc36e810f20824a2c51f40c389c201a435383e3018509560348029015e035c35280d504aa12c429980310b651a96014812100d202bc26e86a51d0a39cc7418663021e058c285893f285d1a96352926b1e3516ce2d990851a35035e034812f025a00a4353870301ae1384354851f09aa620439687392e960d6437f473980d24572396c0ff040d035e38180d500d21a9c3548cc120c600bc06b46a98e06035403486a88e0701a409786a70af21cb427087030e6f1224b0c89330c4e187c642472d80d21a9c3859619198214247c1988d22bd1c2e73d8ea92f623bd2381c0691cf61aa60028ef68ccf5e0c182810387320e24091400d801a040c35486668d6b3bec6c346ab817623ba354c2f300d21a9c35a86a90d561d5c7849579013e122434b957d0602550a35ac4e10d6a55e404f986709111ad603486a70d6a4e1436dc2a51dc51ad603984e11be200f491a84a9191a189430d8dd319360a34c5c80790e2612b2355cefb05e601a435386a90d5658bc04f961924da583c1808a330a822a9a355cf0b175e3bf2354c4df191a2b94c4982d08ccf040c333800c8d4b059c2f581b10b7e6234352885d110a14c2352c4dd036234142df4667a70a0bcc03486a70cce1a3c66f900e8d1f5864288848909be56040298cc115ca1c4c8e19197118a0214ada89b50cbe277a333c2f300d200a435380af063e0fbc77196871cfd0fbe02284df09523234b12958b15ca12ac288810900f202149c3431f86022522081c3ef001a0bcc18f8aad02060d542528f15153a17ac2348baf02d255b478d8ec709c226322e6c6150b990c7e00683ef05e6129433395792c5e027c151819524da5f0454e806f009211a413a831f2401199e25282a51dd1129636e84dd269e17321f7c00d00d21a9c1f780d5094a47d430a89f10cce1d5c637919b09be5604029958b0c56244c67390ce894b0fbc06a8069094a18544f8868f0eae20848cd468f80d2129430a89f10ccf1d5c78a44a5a3ee122429943ef87de129424486150c3e1a3c3508cdf1b2a365c7cf86e11c1a199cac08f5d0c5650aa350c4dd0dba1732347c5eb05e601a4353830105ce125c6328a8f09e21b8463444a587de17ac179806900521a9c0578301155212943708aae894b))) (q (ReplayFast.packedGroup 6 0x3bac164849d0bde2e1c7924287897a232c6e840ed800a179404c8bd52091012e3ab802980ee00140768121012a067c78b80051c2217ac0148089165a012c19c904910a60db428588e10bee0a1a076c0050d4a3c5c07682b72b5503b62f58077109a214c8ed88e105f20224bb296a9021a02c428480ec8d4b0014025885311c210ec2f582f90b634734b5442f9800a3b22143d44d21bd017e2f580888017017c005828709c6038c03a803b09125864b2a86150e820be42d8861f0d425a941a780151b8a1b94bcb46a18a363c048ae45b1891258643a0965509c6038c03a89330ad613542868673143a16c462142f9891258643a0965501c601d42bc848331764eac179811b045a08bc83142878016017c03a8005091258643a082870c3e0954abe82f90cf713748b1815f09121854b0c80ab050601bc98b95b52a1d166e1eb866a85f308b428480050af2623411782f921150a1e03a80050236137404c8821310219ac143917089bb001484380ff20fd046e2bc89328017017c00584dd00ee038c35086a5021e02642cd86f50de602bc77a8ef3002a07342f8811a8b37138c2eb8853110a214443288551092057c017804723ea12a427986270c3e14242ed80cd03d202c400781a70cf6357c2cd46a58d42038c02384e300ea3abc6a3856b09aa19cc1a784a88d43011c1168167045e0adcad588530b5a238475884a930ae1424a268eb68cf71664913459bae3a0adc6ee44dd800a00a475a8f1702be0264252cf1d05d347d4ba5861501971b5c98b4029845a00141178eb48017017c065800b0052026427180751d5e3a9c2b584d52d4a19842528eb68053002c090807705d202bc7548edf021e00a2174c6f505d2043c757974b1d610ba637a812109c601d427985db0cba057c2eb8853110a07a40f781a705d21374335974b0bee19847728f19094b1b94a4142e980ee0adc1748b55164206942cd96a50be212945ac44dd9e261374773465d9d5e17c475844dd830e088c6f693fe894b200c78f400b824201dc00580af1a1610ae0878ea880170ce40b385eb056e002c087834a80171bd4271812100160ce40b385eb0695002e2f58167093a069cad5885311c22214428886500ea01dc017850b2a0a2ffc2c5855b01621dfc26a8141001619ec339935d169d0d2e7538eb10c32615cc1f87831d6d0ce626d97b1067252b475340cb80be001477c8005012a048421580cb0876061c15b84a502be0d2a252c0051d690d2e5158b21067a0d1458f865d165d032e0028e0b141e032c2f281b10939032e0028a0f087601d403b80cb07fa4b8c33582e92f7a0d2c5a986571689127694d807e8877001478b40cb800a382c507807f10a62214065974b07fa5fcc75a43fda1160ff48a540cba10e451406591888857001403a8579009616b41b6866b2f7a129c1ebd8bb28790db60028f1c812b043c75a405f812a0db41eb80e32caa12243ab829304c6457430f861501c602ec03a85eb02ce2c6c23b969702fe38349108753066e017c12543d786da0254271803701c602ec03a9655091258643ab85190a220f5c8918e1d295a500450e884d22ce135442c93ab27de012422543d7ac32146424486152caa00dc05d80750bd6059c58d847702fe047460b8f3d0eba181c19b436d812a00141b680e309121d5c30a861f07ae38948b58e0d0bd6059c24e43d78b9a02ac141806f003a0c8a1b6c09501c601d400284892c321d5c284836d22d662348b897bd0cd50db6b0c85110a321d5c2448037017601d403b80ab182e1c3c225804f17ae0adc502838908761d741748a9e812b02541b683d7025a0a4c77843d786da02542378ef300ee02bc27185eb02ce3b7c1648619307e1e0c934801486db0254077c0051df1025604a80ef0dea038c0b78293060e138c02185eb056e56ac42988e10597059c25484f30a126234a2697c9014d0a4e13184e30f3e0a4c5728511159503be002816f01de388c78b40ef800a17ac0b38f0505962c6cad5861510a60f544708d8e812b025407780e306b60c1a02cc07500b24d84431867307fd03be04a80e306d90166833804501764d8433986290e8603bc893844500b10db637a835b008a15e427191e309e612a425585190a224d7438786730c0e50043fa86cf0c0a207c19884ac86b70114271879f15ca12ac28c85112802620c3274095800a02542378f16860f1d5c7844095808a01d400284a9095614249ae988d0c1219ac78e404ba95a3baa004c15f005e043c2f5850b29ae5414064884d10a2214c25e885910ca2214470804b17fe07a40f7858b001202541ad42a1a9ae541442a885110a613142ad884910ca2214157822317fe07a49f682a085e7014c27384b52c3213f4a2c422f82ce17ac08785d70a160324429888511c207bc0f492a9289a162c1d28711035e10aa044c1a9079222046bf4069834e5f44a6c40298592348a006cbff0162002e2bc85eb034a07a420a94da800b0034002800b097201dc1174005805201a40068005001612e403b83070d4e122430a8255011227c48844089805201a40068005001612e403b83070d4e0954876400b800a002c1b6962f0af200a41798035013e38fc0d080892af250dc039800d09121854348866b16da20721b6c029001a0bcc00580050af21a9c1eb8ed285e7002c002857900521a9c258836d05e5) (q (ReplayFast.packedGroup 6 0x1d04c2b962326ba51643d880150c5a1e0c3ac84b30b7a3492169c2d305f50d96a64862285f73aa42998ef485a7001477c8af708560484c2b85eb002a0734372875908bd05be034812f025a00240028f8b1cf605bc7c182a185f620820b7c4892c3204b409498bb193653ec7c1406980d200240b780a1811e555c050416f81560014b2a8cc71f4101a6004800500d205bc8d998551f4d05be034816f011e421409080a52aae00149a5923302920b4c54e8f211dd23acc37a836b0a16219c5b28be316e105be03480091d0901a600482a130aa002474080090542615400482a1053e0d9469f8069008a615c25584a91d121d0428894011cea06a4ba188e5110e2fd473f816f1cf90fee69a8a1915f901a615086f5053e048473980691cf2011cc2b83a11d120734158c6e516ed01a62858163021e17ac01998571d120faca268e7511c6237c4728571109221944438bff03d2088c15880b100d107663c58783014d05be271915701da2b94565816f059a0ddc122923f24ae1f540a48027151a57ac0ec85d886cb002415083651d0639cc1fd917e86cb0024150829f1d060fec46d955106ca39f21fdc4e328b639fa1b2c3651cfe098c16680450dea138c3cf8ae509e612ac28886050c3e2b2c3d0848d1c9a22bcb56925b0ef6460c013945886cb03b473f408780e6023c0528041010e485416981a1069719ac1eb96508543001478b80050bd6077caab808f014a010490a82d31dd63ad46908f0483bf0014743400b89d2361a004c00900160a848b4800522ea3884097812d03be58643ab8509244a41a48b7802f0663057c1f142a18016002400291751c4204bc09681df2c321424c46916f10c64584117d4fb08e620820efc00b1dee002600581df0012002c3ab80230dea5d2c75980991e35002600581df0012002c78680e30016008c37a84e3029a04ac27985db045e1e7c0768509048a3c54c468f1a848b1e7c27186f509e60914c30422fa10a022478a4009801600240efc0ab2caa0014085ccc7234d002600580e31d8e042c786822d00460a4c78a8d6500123aca085c00b1e1a002c01180ed0046138c37a84f30bb6042a006c865110a0032085ce131e2a42147748eb300620a82076c79f008a144401484aa80470014790400b8046138c00580e301da00ec24496192caa1d04097810b066208bc30f81df0caa0d3a0efc1a9025e146c3508f0103be418a117c00b004603b408581a9029a5954097961909c608bcb5280150bde6204a5884d5039616342c98b9a8673310c4164331acaa04bcb0c848901c61d5c117861f05f64574097850901c662348af8e17156d0beeb0c8511091200ec27194fb00a62b9491f88fb0406092c036422fac321424b2a882122ba17ac0a6856106ca4482085d655025e586428480e31bb6042c2bf903d0bae026442990af11c2615c9128015289a42b2085d6551bb604bcb0c850909121d0407184e30eae144485683fb143a17acc4684d5215e156c2b7954b267e0b2485040ed8046002c03b80ed045e06a408580af1d5202640ef8ef525c63bca085c00b004603b411781a9029a048437a82fb0216011c27196a52e9613cc25481cd039616645cf85571639042e2bc84e30dea13cc2ed810b029a3a9c32e954929590bee27186f503520534071833109e60bec2ed804709520e8428484b500920ce401788cb097a477a19cc4a51d5d0cc60d48ead03be3c2217dc4e3029a13cc2ed82fb0217043c08585d685f73abc753833905920d2a117cebd045e1bd475180992e963b12117c12100ee067c12182fb045a3b0c1178ea285f73b0c75185eb0672142c08785d7165a3b1442985f711c2513476540ed8eae038c011800b01da0bec1988077015e04bc07184e31de23554b12923f0cf713d426ec6f30c090cc60a684e30dea0cc415b807f109a3c24915879f30c23c4c12284f28663158402284a90a120adc71c4245b0ae091217dc3311de605342f585611dbe0bec3cf4331808a0cc425584a917be00a47844331808a158425584a917be1424014924b1c710bee164966881db038c011800b1d7a03b4761816704c61bd402284e32c1612ac25484f30a121444c468ec530ae09146a5933f143a393440342458a22098c0228ae51596287472686d106620cac91f802704a2460c0748aeb0f6e0912076cec30dea0114271960b095612a42848511311a00a4762985731724d7433986070d9e0bec1988c9680531d0427186f509e6038c572935d143a181c365864f0b8612ca011c00b000a00a4244802301da0954abe84dd0af219ea26ec22d00ee0014708819f09ba06a4352906b045e45aa352c0ab0506292c62c806e89bb0014824822f21a103b601180292c321424002811b12661374087802f0bae0264428886527e242cc86b804b81564b8a011c0292c3214240028757009603b40a6802322d617ac252c561238d03b68598023815647ac141964700460c8c037404b80521d5cb0c8509000a012c85983fb22d644a42f5856106c9012e3ab9619000a02ac6639881009606a407681cb2c1e468c53685e50a822f52076c1a90156138427a84f70bb603b4086931b00de007c19f84d50b820adc53240ed83520534044849d05924512025c005219100a600280290096025407680ef0d4a0be40a684a51d691a96076836d09c2001417c814d0352) (ReplayFast.packedGroup 6 0x17ac0b1850b07d617cc0308ec5008201ccc2081831652120cc5d92350e82040428d462989c60104039810f246a12a43a085093176146c31484ff09fa135425986b909e6176c78981630be6018416c86e705562d520a0c00900d20a5409086cd0a661b6c78441018a024eaca88814108b2073c1ce822b02011b6e2998041021e48d425487413176146c31484fd25ca01249fd814902c2563c77f46cd821e0c24057867b1e1217ac366467b89c619ecb1246cd947e0f2e30283538de6478a14ac069091a01a40878009091258643a0851b09fe140427e94fb052a0d4c121819f039611cc58e4353a9f61224087830900ea196c1a9830905560bbc5a58b5f0a7e0b9429c8b6316c2073441a881f0d990d4e97795f3028d0a5600480692c3212243a0851b09fa53ecbc18d07052a090c0cf961909120aac33286152b6a48e4373833708f601941a98a4a85ff0a747cd42959a0e5e0cb0c84890e82146c27e94fb09fe140438f98bb09060c242a18147034a0f1420a95f305560bbc93c8c0f109206c442a90a91f3901a6034812109c60bfc14a86cf00120c24365810f1e363b1c2f28a7c852b01a4090810f00120c24057893d052a01a40048309015e0bfc090810f079615ac0e5872914590f2e0348121021e002418480af127a138c26a82ff00d2002418480af0d4a3c3217fc4e300d204841e582ff0d9f15942f8891f30ba1ad603c974a867328cc0418b4a85ff002418486cb0396043c18482ff03361ad432e81a91d890bfe0e5810f26960bfc0e5810f061201cc7628d490672188a365c04100e6138c2b597ef289e135419c867329460d3c3aa874f10951ad651683090336020c32e8ce1166d0f2e0348121021e002418480af127a0f2c14ad133052a52c21e5c06900120c240578121021e0f2c0e58a2d0d6706a40d88ec48797043c49e84e30ad613541778a330d7a0f2a352d6250d72193a1e5c6e714850a5635e980680d3138c23f84e3021e002418480690aca17c448f84892c32144c28696a52e961d6c03c9225053e1a82034c295021e002403486a5021e3e7c8d090c702be0e0a034d6190a121224a7d882100d2497467581cb0e52259214ac4e308fe5a94271810f00120c241e585650be25d2c48f8079053e1224b0c803b052a143491286a187c61f5499f82e504b214ae4e4855113990f8e2f885650a56567a14fd74b0be25a94ac0829f0d7e52c49b0959f18b2109c4b8884712710f2e08786a100121a940e596a52c321224271803b052a583c30a83090d6a06c435986a907c60f2a35acf9d234a057c37493168d67583c01d85e503621aa41f19881182e0b94459871d105a304a1f1c50d0a12187c1f1870d0e320d3a354c9a50a7e26b2352d6190a1a142424484e300ea15ac26a867507c66202350c4e300125604a7d805315ca18b4c4984892c3200ec410850924ba0d3c036806924c6259412383530586259a1f1c6a1005e057c1f18e471c924cfa350cd891b164cfa32ac3f31d6d17ce23496bc885711c43c196b0853f560435c841e813b41f414e8f4480d3138c03a856b09aa0c24ac080552d4a1ae40c3841f092e0b9c6bd849f0b32320202ad4fb00aa080ca249206801301a404e8009053e001477c82c7800a58bc0cb943722c50a7e034809d001210ac09794b10ce6218c2748565025a0a7c6e4834f0be25514a0982c726221cec48d86f30fd2109c3ae96d2853f52c4339886309d2159414f92250be2247a2bfc5f1144910ae0348757013a00242bf8069085604842f981cb0caa072c090842b1dea19760d886230bfa36ac24f8b3a8cab04bc096819b26960ce477a86238bca06c459f433989c613c419c96508be702742bf800909c601a42f98185025e04b489b82e3264e35542b584d50ce60d3c5fd8a1c8be704bc271856b09aa19ccad496510b4b4d7491a457f80d20024271847e858f066cad494230b490a7eaa2818529465a842f994232b1e4c42004c09d001239ec034809d001200147c584e31b0604bc09684892c320d3c30f88211f050276034857f148215fc14f8069013a555c04789db024229540e58dd5000a3c747758f051d6a06c4163409da2b602722bfc29f00d200242bf800500963a1a2bfc0051d0e13766608fa0853f615414f4473835206c4862429facaa01a43ab8009094a048403484e30dea5a94279974b08e6072c1a98e7f15ca259414f882d094e12ee59e921d0a962d0a239c0690dea5d2c0048e7f02de11ca252c10f1ce511ce27180750ad6135433a86f5053e13cc572882d0952129c00b804717be12d471b921882df5fac27180750ad613543398ae5069e406c25484a72b42011c5ef406980120014034812f02de45ac7c284a508e64572252c16f00d23bca239c4bb2a990b4e1ff965082df01a40b782d3013e11cc1aa921688e711cc258848d813e138c8f184dd1c3511ceb0c84890e82146c2848615013e2c94abc82a32c5e052409784e112c2386c27b86610bee1b5c00a91610d020bee3e0944c85a705bc0348ef7000a3be417d82d309c611cc55684770f1605a477a8ef1110658a2239c12f025a3bc41fac4e3008248d457284a917be1d049ae9459075a181c0be83f511f622d217dc00505f63be222fc8f911c25d0a17dc2d30bd60bec556929c85f704b402082d3025e218c27085eb1aaa3bc491a84a922ae)))) (q (q (ReplayFast.packedGroup 6 0x596c278802088470034b0c8509004e15e400484230a4e3e7c2e498570c5206a414c8fa28b9317ac7ab81512d52236c9158f9c8a4f002400680270af2108cb0c85110a3212242f584e31042014c572861f035a1d742938f5d1b2a4cfc17795d108ca11c42e48fb48a4f586428484890c2a17ac004852730ae18a4b5488e30dce61ea314c3f31ec1149e006800905561a7a211d6190a221464184807502fe51b415083eb1b1650021f5c52707950f3e0bf80372e5a2544bae429982a25d0c46e8e64804f003401383eb05320c1c0048309015e19ec7408f1509c613d42ed98571d8606a40a694f510a6108c78c429987d600241848027015e00340bf946d013a0c1a02cd3610ce605fca368e0d00b10276271879f15ca461c33d4027801a1d5c013919b004e0024006809d0eae0a641e79857218618a42f7919e8c5306a40a694f510a6467c211c88513290f3e861814d29ea3ddc42643cb89c60f2c27a42998eae3e6a013c009001a02743ab882105323e9c72c82a9004e18fa14cd61909121d04410800d00a606b43ae861f09c62b94a7d8009013a14443ab8045061218a4161863f0d3e615c292802707221c646f0935b1cbe072425087b103520a62013d4fb0d3e1494c2b961909121d044108053035a1d7402b84e315ca14443ab82a11596287492b83a30faa0f3c3be802701c210b432a4027804e0ddc546810d00ca460c21186a1035205344c8855109391a8686984710eb227f234fd61909121d044108053035a1d74a7d989324ba0a84a788669848e19564b38557139918fe2718ae509121d5c022933323c619ec1238079128e48fa314cf591b1a06a456586e726f611942388fab0b931bcc3d08c8a813b586428884890e821d5c1848075017605fca36811d0eba0a8404e85271c8a5002293c07502fe51b4150961909121d0405d811d0eba144402284e30a4e1724c40935d0e1e112c303931300b6212c27892ae8b9305fca3682290d3e133c459409d87a205fc05d84e309ea478c2ed86f325b618142a38a2128024b6404e8e608b831b9c31f45a58dce334a20dc17d0176106c20580eb187e5a22114c0bb00ea011470683772d2e187c114981304ad168670188dd19f10fae3ab800c85ef127c14ac2e7092e2a4a11ac5650b41027657085c9114d0036004800d013a0a54179823530ae3acc32a8eae85e7138c3674295813a00340698eb3013a00340698ead052a0274004800d01a6010491a84a90e82146c27e92e500923abc5cc8eb0852b0274004800d01a6048418486cb03963ab4020807309c648d457284a92d4a487475b85ef1a8a3ac441681b105ed034e271847f0919027600680d3013a3acc6e684892c3262ec0948c9b29f641f204ec00d01a63d2c04e84e300120c242b282ef052a04840579085226624f44f18a32852b0bbc6e68dcf091258643a0850d2d4a500484790472f4a11c42f7956c81a7027400680090612034c14a80af02260fac1798e7e87d70c2414a80af09c6030427a93610486067c7518941035213542e08a4a852b1224b0c874130ae146c27e94fb052a0bce83c92b321010a567a783f31e8d034e04e80090612483c27185650be2247c18484892c321d0428696a52e961d6c03c92250d425d2c36b84890c2a0a7c08694f104ea16aa04ec00d00120c24069809d015e19ec756409d891258643a0851b09fa53ec04e4249af06016c115826c81a7003400480d3013a0c24057812109c62b94b1286a509ea01e408081cb1d4606a44a18a2d105a1534535410180ea19a2069c00d0012024c04ed07b09b60272049d6a52c32143424487410076138c184882115ca53ec0298479312614a492e806d05e604c4124824703ba034c24b8d7b138d01a62d695aa801b002408780690202003414a83eb0bd6058c28582352ca2615c786807309d248d43a0851b09fe13f44b084b325ca2bdc36380490bb2069c049862887d70a540068069046a3c5214ac00d020213a4034810f00120c2414a816307d60484057893d1456067c33580c11e190fae0b184892c321d04c2b851b09fa53ec1f5970723510fae440884f29ae3e7a14ac4e906123e9c0af8295024202bc49e8a2b033e19ac060919a852b39642449619317604a464d94fb233500360808069021e0024006823502420a542f581630a160fac2f998572ca210ac2d246cd965e2cac29f8b313076496c593831d163d1696c5d85a50f86610476542959e12010403984e9021e48d425498570e82146c27f84fd12c212cc9728af7243a1b1c024884b0bb2176c0d382950c5307a40f681492b1e35ea14ac87f10b2282211ac041013e55e4a1b84892c3224cc1278021848e0ab2006c10109d201a4087800906120a5409080af127a00840b18a2b033e15c433580c11cfe00bc85482c310a2214c0068a308183589403c86b9096608d425b402186120a54057810f1e12048449e84e92c4a13d42ed8e8102be0b0c24e8a2b1462069c0cf81a5082a15c433596a3028e0de435c802101820ebc2ec4295891258643a098570a3613f4a7d86290bd60fcc14a8fa28c5318a40af8f9a8c53043c15582ef233e41644529608852b54140a0c4bd05390406034810102823c6c2998f14828301a408084892c321d0428d84fd29f6466c29991a0820301a40878009052a04843668073008205043148d0d2332) (q (ReplayFast.packedGroup 6 0x17c4335835d25aa247c18187ad081e13f457381450c1246d204cc131030e15ac2bc83df2dce2a140a19227079a102c207840909420ee45e7825916ae2cdc5ac8b5b0e4a06bc1324055801a0024184800500aa4234087809921b606a48d380ff024202bc51692e303950266846810f1f66057c282813508e246fa02ac00d0012001402a83b704a60024238800d0612001408780b101324b8c05782690586175c0178855109a2144424885910ca003c0d48287122a4fc404b84c50a120c54364400f805e0b0c00290df0f4e504c28480cd001e514a134c00d00120c240028d991f6e03fc177835904d10266002800d021e002418481cb05fe149c0578383013233048d14383800a02c40878f5f07063eba293c309145a199c1e1c2ef14cd0ede0068009000a094c02a800d00120d9c16185d710aa1d8437389e486cf0014058810f1ebe06a40f3888110fe21bc42c89b125110d2605882ff03ce220443f884f21523d7c9158fae85ff06a40d890d68163057c0a58f5e80ab0034004800500ea5fac2b5818704a6043c02a84710a0a3edc73780990bae00bc8de885109c217c496a866b06ba219418185090e7a1db427e872102be01d418482ff015e033401d848917ae02c422542ff830e0c2451597930cce048c52883bf1499094e6e8829d1e9901560c3800d00120c24002810f026a057c12980af00aa17c41ae87a71f6e17bc3748ad319e9015600680051f42137c02a4253861228e43339804826b061c1848a53164e02bcbc980650cce048c5d383c309e20bfa074c1690bd6043c28585f280b3079c5f28880804f53d442a884d109204d4a29400d80b2009c271800d00120c2412980730016169443a83491af61edc31f8d6d06ce149c56a8bdd010648d4b2896fd24da4874074884b0d860eda293c4e310ea01cc1a487b7007a16a432a84f12ca214642888527317209c43a885c70b92343450e45278f6e3c8c0538527058224da32ac7b715be62e4293875915b918feb17809f24da62e451c855715b90d2637985f7069118a60ec8e068b93171c2e186c70965149e79181d91e3113e637386eb1e450f4e04f80732ca65604a7d96250b7a0bde35c825e84a70164013800d00120c2417b83d306121d5cc2b8d7b093e149cc2b936104a662021e9c4e306121d5cc2b8ae51af6127c2d882a110c602bcb128079246213e417583d28b6301d4afd81a3130d0bde05781131af60bda14ac30905291696c2b849e8a4f068c97b84978612125c50542538612125c173852704a63222293c53f0a96155c6418c812c9e2d321e9c30907a602bc0898d7b30890f4e184958100a6615c6bd849f1f22068c97b8bba86cf17bc2f58f18860f068c97b8a5285ff2f842a88bdc813b00f40be836705250166013800d0012016417f80d3023a0c1c0308f1b1dce0b0404e4307801a016417f811d01a6009c00483071dfa3394786411d8f3e48d41e9811c85ff0164013800d00120c2427c82eb05fe02bc2d88ee7051a09dc53c42ff8012009c00687570912169417f91a100c218548cc85eb02d22c6c7ce42ff8012003401385a50eae0bfc293919a85ff0024013800d0b4a58643ab85090b92339417f45c9a2f662347c745b1861202bc0d88a6503964aac2d88a9308d239f40348efe8b63138c6c24059804e00340048059153a16c40698f1b1ac617940d890971d8e0a4c78645b180b2009c0068009061216c4057857f1e1916c63ab85a52336149c8d045a5892e1a7a293c9a700d23e7a02cc00d004e002402c80d30a4e16941834527801a009c02c80d30012149c2d2c5eb1b4e0fac03045278eae3c4c6ae8eff052604ec7614059804e003400483090a4e02bc2bf852700b20c1a2bfc7570cf50a86bf682a08a4f1d5c24b869f0a4e01662d280588a4f466417fc4db05fd108e0d4909c87e756ac2d6806087d70bbc0d884db0aba025c9a8885a80b35d9c14e8f8e804f009c00681952c5e00241848aad007a0d9c1f5828d00b23c342bf962f1e2a359c03988630f3e48d48ab851907fe615ca00875b0c0e3b1c0a8833680b3009c00681952c5e00241848aad007a0d9c1f5828d0afe0234151866505de0fd42f583f300b24d9444d88e108463c4437985f70dce09dc625442389c61e7c8ab85090a322b94c2b96a928023b2a1fac2ef0cca0c2407a8ee526ca1b9c90988a11ea10fae013800d032a00f4b178367155a002408e8f0d155a0654b17803d011a0a8c04e8ee2823b01cc3ab83f4813b199417793651e1621240d884db1a310166c2b8eec804f00340048309004e17ac08e80af00b2059c1f58113013a108c76381a90792149c7914423861202bc1548140813b059c2f5830905864acc03f814110a623842d88eca80b3047474280090612047405780270846044c2bc800d00b239d474481a90531016618480af02fe51b404e8d3f00b1108e0048309015e0fae2bc83ca828302ec0bf8a21149e069c1729745093904760138579001a002418496190a12108c0b3988d023a0fac0a091a130ae431c0d483c92352149e4408e6487d7586428481670bd60fac29398570b921584154954a8b93437417782a910ee11c437592c28a4f0aa434f43ebac3214240a0c2c3028238e208ed6190a22146424484e3017605fca3683eb023a50042b88a2126c2615c3a9891f25b262048758c4306ee) (ReplayFast.packedGroup 6 0x23403280bf006e0014006800f0496010c17f81cb021a002418483010206049c232806303da03c444094fb109e46747d082ef2526303a093cc0509e20c2a081c00d00120c241808005001e092c02182ff039602fc17282ef06ee306c07884f11832301429f832718410236002800d00860bfc0e5808d0011039e413882314d20c54538408d86120c041e14043817e003c00680090612001403a80bb07a205fc0218aad247600f4b17808d0602106c08180eb06ea10a420885472d12092ca55828905de570c57680e71875040e05f804307a201d400681030cd6499433b410380120c2402180bf02fe48ec556962f224e315ca9f803d011a106c006830107a2003c002824b0fc6590cb448411082e49dc02d812705de040a093d5b501cd040e60d81d71961039e30284f11079016e5d384f117ba2f1c1888baa808702fc00680090612010cb4b805b015e039a02dc0bf00865a5c0bf80bb001e00340048309006e03ac18082e504b2016c2a3840902060bbc5a581e118c5040e184830105de2eda02dc00d00120c24180800504960bbc5db8b4b18ca0784631832720bd010e05f817f07a202ec03a800d00120c2402d80af0206151c51081c50926049c1e08375026a010c33586770c22182412b413586120b9412c82bf15260c4453c4103801a0024184805b2a7e449c18280af2c860bbc0028a6701fb06c478e40e786120bbc15f405b817e0f4403a800d0912016cbe3866a80b7586424480bf006e05fca3683d1017601d4007800d00120c24002824b01fa039c02d844b07fe366c0b38e5c81cf3304b0c925d0496039c244817f079e1bfcada8281107620bc21c82e504820c8a07eccc12c324974244803702fe51b41e880bb00ea001407e805b089639441ff40fd82fe296452b83cf0c0a20d41a640cd949e2eec5db806506222e8a05fc00f001a001405f8003019a421c6e890490bd606a42b081511f9e07a404a943720fd033600780bf0006003400280cd09c203f478b8f811d9103f60398736819b001400680fd021e000c00481cb05fe092c0668121145a2cfc2788b41163a020c59b831b061e55b476440fd82c6052c86840cd801a50dc09e4003801a002400280cd210e37448468f4d20920b0c00140cd801a00140ab819f00120c2408781e3019a03f451584892c321d0428d84fd165614e459684f10d9903f6270830902ae067c0f18c59091258643a081290a3e146c27e85d90ba217dc08187dc819b0024184800d000a055c0cf810f03c6072c17f824b14962c745cd805b00ca199c27684f1027a12d4c1c8142817f003c0068075017e0d2c0068009000a04d406680bf001e00340048309000a043c0d7826108ca03f405781e3084228c413285eb0a1628fc0f785f71102213ca6b8fb308563eda132d1b305863ea2130c005001a003c08780cd017e002418480fd015e28e42388f170bd628fc2fb8f24819b02fc006812100ea003c066412b8bee1714a7d91aa81fb01d4066c59b2c3102fe007800d0012001405f81832c5e025409080cd210e42341f5908a819b0c2418080051e2e058c1778b22817f0014006800f049600241848145021e03340958425083a103421080bf04c228fc5238a35146e28c430288270e5e1f941f88a48817f0334095840d001a003c03a81212392341c05f80fd028e1224b0c803b09921d042258c84825700340078009028a0c240958261815e330409ec005234614cc8ce412b801200340078261019a0514087800507be28e4238846704ca04a4134812b145a06c41b6412b825604f4a558a3714921da436994bc84d33304244806f2c1e496c51e853f1489099608796191476142c21d4261819a0014006800f0012092c03a83090242199c6838cc109125864b0787413176146c2b98501028e105420c938d190a098403284ed0615098613086050cfa0a02130c26109d656d414042619f261552129c1312f1d092e2f285eb235d0336002800d001e00240a281af021e0c2406681e3815e4fca0d7ce1102c63ea20a2c005210e42347a6908b058601a2066d46d001e033424496190e82120cc5d851b0a02150a0a1cc05174e06c47088fae819b51b403a8ac51a0e1224b0c803b0e82120c28d85012a22196c1e681cf2a124c4c580824b0889003e3ab800e81330014792400f801e066c00680090612033427085650be20d7496a87a7060613f42c08098819b0334007819b2c5e0484002800d012a56a4004830903960bfc5168b1d028a2cec0d78261166a050c2f78b3f09e22d043748313211a23d486d41af800a17f43118f1c828b11c40f18b3f0bfa050e848814b21bd0336007819b2c5e0484002800d012a00242828f2508e217bc0a185f1019a2d9a0a1c505001e066c0048309028604c45429695244e102c00d874682870024002800d001e066cb1780950a0a3c94238812106120c041778b5c813315942f884e106060f8c9d785ae801f1d5c00740559f5e179461385fd09e23edc3748c28801f00340048005026a026402a8465001a00241848005021e003c86d8a29234e46e407f920e801f001400680990162043c02a846500120d241b390a910aa2144429884910ca22140f390590352003a04cc055001a002418480050ad6061c282813104665e3c0668099021e04d66e88f4d053a4232066c505030e15acbf5807509c2))) (q (ReplayFast.packedGroup 6 0x24002800d001e009c0218099055202fc2348003006e4bdc184807f10aa214c3b0888501a217ac868919d0352014c0f38c6f03c903460028cf921a24bfc58d40bfa31242fc2b0966b1c7102660028fb31f523d7c7cb85eb0b41010e3ab8043004e003c0068009061200140ce92d50a12026470580bf08d20344075908d21b6043c0d48b1d0fd22c9a075c009001a003c013804301320aa40028e0b033a0d743bf807f10aa110c24486152e125d2a068c19d06122f2c24b40bfa0ea42fc54e810f215200bc428886527e102660028f971e9a11a41b340438eae010a031c005153a436c21191b880ab00141c18f4c804f003c0068009000a009c02a84e10ae2018c04c80bb017e0aa428b80eb23662a742f595ab10aa214c45f8885080e28548df81a70bee0342075c005017e0aa401b807f10aa214c2218849110a2384075846901e2069c0f585eb0b9a4672078d0e52cbd03ae2708075000a46242f58489059619ac30a86d7098502fe7d98fa91f2e17ac3c582c102d202fcb35858a817f05a423488e311ca22fc4438403178a559a04cc099055202fc8d9908d153a17acad592991b5902fe2a481a50b5201fc42a8853117e221405f846901d617ac843810f16422c9c0f384890932069c6c08a2081d711a42a48dad142a421c0d380cd8f165b748ac40bfa31241d42f592b3021e029c59640999f663ea47cb80e91e99018e02a84e1001e3614004800f000a0034013805500c60aa403a866b0be215c42708e0b013242347358a9d021e00bc234808110a622140f381a72b3e17443b984892c32182464d4099800a003c0068009004e01540318e0b055201d4335866100fe215422184890c2a4d64ba5406389c201d43358d851b323d3408780630bde3edc07f83593101018e7d98f97058217c41848ca680ab003c0068009000a015403182a90a2e022404c91b300d246e204cc005049601fc429888511c228540d891af2cd65f22044c00507e64622031cfb300c63ea202ac027001e010c01b80bb030224ec4e7865101d62b1408293bb279601b2021c00d000a010c2f280ff2345010e007800d0012001402182a91c16015403f810f10a641d484588851f0d010e006800501fe3e82013c00f001a0024002810d004e15e42f58043011202647d98a9d2f0a23aa04cc0bb0bd615e408680990552145c24e81a70206288204cc5eb1f2e05a4b3585f28113003c0068009000a02240318fb2811317ac2bc800f001a002400282a92b5601a44298061110a11a428b81ee80c73e5c6728fae808717ac2bc800f001a0024184866717961eac0d2804300c6019402d406394b2294c2fb8d7a808715e400281450a66018407491b8804f0434007800d00120014013811500863ea413291890a2e11a403f8853110a07bc0f385db0496069c27080d0808715ac0c092bf139e464c466835c804f003c0068009061200143338bcb004e396c1329189034a152423480cd14a60bac244961900ca016c30f8129193656d42ed8cbc804f0024184800f17960034333978300ea00140138065008619acba586610dae0b9c03182a91c16022454e846918665f7c3258c868113523403f4063800a3ecc7cb846905820bbc631404380120c240078bcb021a0034683804300c6176c2f2806108d203fcb0c97b72b6a32f2031c00f001a00241548055800a382c24e807f0362214c8458061110a36b2021c0051f663e5c7d7846903620152013c00f0012009c97185e506122f2c03084690529009e971800f001a00240028d07004606c484580611f5e46e4234969d2532399a011c30914de17f46bd8eb8801f00340048309000a003c05f804300460654b178301087617ac17c81a902a2009c0e58f2105320bbc1d58098804f0c2418082ef1725008e02180bf001e00340048309000a018c01180af004e17ac09380f10256022209ac5eb0112136cc4685370b7104ae15485610a9a38e2078c00501e24322093c005001a3e840068009017e018c1848023015e03c601b958100a6439c0364023801a003c02180bf001203c421d81df05f2008c2b082c3239a38e2078c00500120034007804300c602fc01b9377233a024486480050ac2469cb0c82c31cad02460028fa080c700340078043000a02fc004830900c602bc04880f1021a00140468127020601940868309000a04ac0d490db1ebe0b0cad58853110a07bc232830100b504ae0f48b9b17222204278884f173a0c64189831d2b5655b47af4127811a3ea413290d103521272048c0bf00120c2403180af022a00340078043000a34b40e48453012203c62f58027a3663ea4132802721a102460328005011a040c02d408d811a05440b38f5e811b5e9c7d4406380c6010c05f800f001a0024002808d2a7e579404885eb1f5243440d483330a8a03845354091800a49b40788090811b018c05f8115011a040e0709618811b010c007800d0012001404680f121a217ac04840f183520ccc52581511f51024686d90d11ebe059c9598a590bee437a046c043001e00340048309000a34b40e48453011a17ac7d490d1029a0bbc528408d85de2aa455284710255018e021800d00120c2400281cb05fe018c057953f224e0c141e14063800a0034007824b00860bfc086800900c605240f482ef10fe2164440884f012e024426d800121ae46bcc178fae80c7) (q (ReplayFast.packedGroup 6 0x40627085f1123e524c9c2941329122b6c34995dd076903f6971974b0df602ba011c005001a00ac00180231e1e017602284df0f3e2b9464684ab0a22624c6034023801a00ac068800d00ba000c646989309be2b9464683a1002e12dc01184cf0ae650cc58384a7073a62ec319402389be32341d08017096e080c572807504be19c433797df073a0e2c1cb8ca50a52073c38484fd0a86051c3ae84a7034a103420c8689107a008a02ec46f001a00ac02e80d081f70e541c881cf1bcd03460028f0e80bb000c006802b270a040433884df15ca001404a812103be3234c49949309525814253801707fa2b6ca188691096e06c42918b3706f65f7a015c003001a01d400280d101f61224270866b1ba61a2490e84f701fa00ac7278e5122c900ae001800d01fa1224344861b2c324e6c01d807500b21404124865b045600ac02e8c9681fb173431840fb81a20034078c0052c32330428480eb8122468cc46919c81a3000c03a80d1091219ac344974a81a3000c006800501a24e6cb0c8cc10eae142406bd1a3000a41fc7be833081a3003400284dc801f15ac03a84d50a1e32b2006c075000619b437784e309aa15cc2b5800d07be003c0208e2d012e12a4066d555188e146a04bc66d00ea138c26a857527d21bbc05d817d189e0332007c00d000619b403a84e309aa15cc2ba855b001e17ac0b48063012e035ca8280d101863ab2068c66d00ea138c26a856b0ae615d49f480d10186372c8e740d780064fa4336807509c613542ad85750ae615ac007800d02d2018c04b86ef2a1a364471980d18dde19b434e84a70186555204bc003000214cc0618e72801f00341ef80030cda01d427184d50ad615cc2ba855b27d2018c78980030bca06c400780c310fe1524bf98eae80c700ec0314001836217acc4685ad001e526c43f80010a6255ea007c4db0dde216446980970b760bb43de8474801b000c336807509c613542ba93e90dde003c05d800d1df600f40be8c4f1c5a0336b44845d195d003600780030cda01d427184d50ae615d406180450176138c3778075273658c40068387072606249ad8f3d192d030e33684e30dde54348f18e2b017f02bc053c30901c5018e03a84e30dde4e6cb18800d070e0e4c0c4935b1ca5003e001866d09c61bbca8693e900c6003c0208c5b00c214cc6e3907280c7018c001866d00ea138c26a856b001e010462d8efe801f018c0078309000601a627186ef122d018e001866d00ea138c26a856b0ae6000c02cc4892c32188428d400f8006003c013985508ed009e16f8992801f003c00193e9004e016403085331d550166001866d00ea138c26a856b0ae61bbca8693e901c638ccbbc80af0cf63bc2013c00f000619b403a84e309aa15ac77f80030cda01d427184d50ad615cc377950d01c638ccbbc8ef280471814279400f8006038c006c66d09c61bbca868f8c801319b40558c370c0a5052001c0050012003400780030046009c02c806908d2018c21d85eb014e111c86d40a78bd600142d08ec880c70024006800300c6138404f83092522386a04cc0052339018e001800d00b216fc04f8009001e008c013806908d200140e582ff00c6092c5378a690c0a20cc53a878b233901a60028f05000a16fc8c04059804e008c001800f001a00241848005034258bc04a812100d211a40448059164e127c3f485f7163a2cb40d485eb21a101a60029189217e3e0483a40278006003c034817d004e13843554027813200240138023001a001421d8f21000a339478e4069813200340028eb5001a02640028f21004e0024006802301320014001830901d2396c06b8f0880b3001402c843b01d201a202cd08700b2423204cc02300060034b17817d096101a629991b880b333948454027801e00340028f05001e001400680032c5e05f4a1b91808047000c007802709c221d4011404386120c042348ec905de0cd2011c009001a003c0118069008611a4002809500b102260b08c5c80b300147908ec90352053c02c402780d2008c0068009004e001476484231e3901a6011800300e6003c0068009000a0614034835d0d8a18f404a8121008611a404c8089164d0266418974a80d3008c001800f001a0024184800501f60254090802708d201a4044c1611d6901a60c28b27093e317c95585fd240e479c5968b2b2bda14ec5984027800a008c006800f1e09008e001809f25c60024006800f000655bc04f962f032e50dc0138469061200140e582ff14d2008c5e585e5145a043c8454027800a4602001c00f001a00241848003015e026401382a9014e4bdc0d1843b011217ac034846914b20db40618306814f009c004800d001e000c18480af00860594154807f10a62214971800908d2009c04c8003001a001417f80bf25e90266001800d000a3c84004800d001e000c18480af0132009c0448469000a145c154807f10a6221405380cd0bd63c5a066c51700fe214c4428855117e4bd40d380cd1e2d029e002824b01fa4bd2044c2a9000a462454e808900d24acc27080a709e902660048309000602bc97180270012003400780030086059423482a9000a01fc4298885013202fe2f28f1c8133059497a81ef034e24ec04a4043800a3c12013c003001a077a001c00f001a002400280270086026415480bf000646cc86d85eb03520f244408cf88007) (ReplayFast.packedGroup 6 0x20f2058c4e30cda01cc26a803d0b1a12a202cc003185a000c0008045142200340e580090cda138c377950d016202bc2bf80590d6618144a184d51a1a0eb48bc87cb103e0ffc3908a7314d6140c29a8a6c80b300040018009016202bc2bf84e30dde19b48fb93e10bfa051409e80588163000402280030cda138c377950d0612038c0808757095612a4302861b07fe39343c980b108e904060018001001a072c004866d0afe04043598605186e068c97b8a4a8203138c377866d23ee17f409540b1865652da004c0031c7a000c000805500121224b0c8a112caa186cc2b85110113040404480d70161040630d866d09c61bbca8687f50faa38ac1c98634816330b437794fb00ae170c05880fdabea11d206bc66d09c61bbca868391159e50c2058c6ef0cda171c6ba947b08e902564db89fb0632271a044c6ef29f6591420f85bd0b4a36ac2d893d68013015400184e30dde19b40008009022a12249cd96192caa30b428881050fea206402cc2e1296d002602a80030cda138c377950d0002002416d84892c3230b428881050fea39347218e2a80ab1d5c000c00d000a0004044805501ae3ad202ac00d00020154044807300060104b0e858100b2343405840439df23c14153804280b3016402a819b001a00040448005012a04840e582ff145a029432e8f1c8113015402c800d000602240d082df2af1022602a8003288601cc00082c7013e55e41518301011213842b2912f22650226006800100b2052402a800503960bfc17792b480ab01640068003033e015407e808881a31becb394089801a000402c8055000a02540908003033e06740e582ff145a02bc37d96712ce6132c338866f01a20c240718c8d170e326c25d40558006003402c819f033a1ebc000803b09124e6cb0c80ff0a1214342c9805509c24b8c0258dd32e9637241f180790d2e50c463a80850fae007c02fc381086215ec4ab88c480b300040068003000a01640208a612fce022402f962f02420254081408981124be202fc00300b201cc000800d000a017c090809503121ad4058c4e10aca17c46e488c709a9017eb1780598002003400280b10202016404a814b02d2421c02f904882d300140008059001a02c408080d788763e0417c4059801a000400280b10202000c318805909124e6cb0c957d09fa035c2708dd32c62588c83f80b1021e05a40c0cb310a7e2caa0b4d78323e60cda058c0b125c104060028001030202540908003001a05a44b1830901c60624270856506ba13543d781008313072c17f8b1c8303000c00084892736586407f80d702ff0d7434a974a81af1424000800d00ab001406b805482d30004002809503c5052e0028f5f1e9a3e047d44001800600040a5814d808219b4271807309aa1bbc2b281270951052e0208e3d024238b433684e300e61354377814b091e29dc3078329029a049c302853c829b010433684e300e61354254858d1859052e33684e300e6135437796a511e1049e27f80cc804719b4271807309aa1bbc2c88595282a020ca5b400180060034011819f048600040a581211ba629dc0b4814d015e049ca0a414d94ee05320b4c6ef0cda033427e83f912c1053618480e30cda138c377950d0a9e2acc253414b8dde19b431880590912586427e89610fa20a5c0a3c98b0a7e2642000c00d0396008c121819f0006138c336814702421acc4bd8b1d09aa043c252855b1d5e0004758414789c61bbc336863100b2595401d84892736586438b87f51c5e30b427f92371c961354a5b82e107ba007c1c0843282870f9c3e141279282138c33684d50b7a54ea08ac605185902fe6ab84d48047000c08a80fd0006003408a96a50242138c377866d039604f40ce80bf015e127ca0a9625207613542c7856900461a7205fca77017e049c00c8142828b1fd471794b4828712a42cb8c2c817f0c24071866d09c61bbca8694b70d3a186c3108aeb260e13548f29403067a572c05f889d0f860f9411d413d801a072c00184e30dde19b443c87af015e1a74b12812b8fea38bc23989430c25049e271866d0b1e30b208ac0030cda138c377950d001a595401d84892736586430d86212d4a4794616974b0a1a166453b858d0b2e072c26a94b7003e0b841c0802b0e4204143fa8e2f2c1e1ddc50686a90866115c4ab8962820b5864b2a8f6729f5008e01187f4817f261c22b89a080570d841b1838707222fb4219402383fe123c1cb9238801b000c0068023005605f4b17827f00ba0342015c0030046010462d800d000a00ac05f8121012a5874081c3011d6a3c5c77c8f0502c60a9c1778339164502fe01580030046010462d800d00ea510c318939b09125864abc809f00b2188434886970d3604a4601850112c21814180802d017e196c037828b238a12641c49348817f5e0c8f98bcb0aa900b600291628057000c011804118b60034002856b030a00ac9ec87a902423ad478284bf1dd500aeab78023801a01d4001802b004600b402284e10cd637c433780bf1a1a19bc02293851ba612a425598b907fe1a241c7839f051e325a05fc79f15ca0fbc05f83fe805b003401580d1001a00ac011810303be001404a80031ba613840028c8d0a4235a4646851d000a38441d091cf005a129c2848f170bd6526c428885311b22214470855903de162c3ff8f248207008c01580fd0005))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd4057867b09ea176c07582930c5e158473b815b0b0a238c2218ecf23da3b62075c4a909c6146c1d080c1096a007c4b04063808e12a4284861f0c4e036c2718ae50162000c00091e309e602bc2ed830901c603ac031851105260ffc50e862f1c9a15840ad86d10b0a091417688e311b62394424977f10ae2bfc88b40638162000476c80b101b6189c07580470952000c28d84ff09c600048f180af0612038c1d084b5003e135433082b71d4a5f0c0318ed701df615c76e40eb800202c473b40db8162035e00180011da902c600180b10912000406b96551c7a4e6c8768f690c2a4f1c87140d7985a4e6c71e86ef2caa5864244863129f6144408285bd0b864f5c48e92f12bea035c32040b1acaa000c058809f01b6485c6fa40db89c602c404f84f700061234c2b95b11c36176cabc82a300e6218cb0c962f161605242d480db09121d0428486152caa00041aa82d90a36258435e80eb21da03bc2c588e3088644249b4910c81df18a40ec911c81d7000c000911121de445487d82ef0eb24a8466240b18162208424486152caa000487690e3221209dc37385aa8163586428484890c2a000c00080b10dae01e437980f101f603ac08880ef2211044600082a900f25864284803b09c6000c8e594fb0d820e8414982a10c5e15840ad954b05de099a075c6f30912487403c803b09c6000c0008f6901d63dca07dc4890c2a595401d8f6521e643b400a866529f602341d088f905262384485862e81e31bcc244921d00f2595401d84e3000600048779105222a03ae17791cb29f61d6436083a113be0a82058c003000203ec0788111055203ac6fc80b1221103ae24486150dce03ac8f64111acaa038c87990ed056e02c2078c4892c321d0430a9655007635dc7b78f6501e23da207dc4892c321d0430a9655007637cc88890ef220a03c6373805329f616ac1d0865f054206b47d840ef8002443414e91ed0bd21e0c25e88ec81d723cc47e88592426215c5d840b18912187cb0c8509007653ec1d08c9b05261a7c33a862f0ac202c2073c8e308864d5a06dc09f07a60f2a058c41f26c2176cb0d862e811b1e0c372867e80c71b9460540038eae000403180051db6018c0008005000650dc885406380060bcc3ab80030002034c6a68d4f0242138c0208073246a12a4b52921d0a1a0d3c416884b0c16256202cc0b11859000e0018001000a3b6c0028001000603fc88540038006016404680af25c6000427180db1db219b43778009261e018a06dc0011dae136c14e8ece811b0234001802c81871b94608408d80b2000c0008ed70dea023431781cb01863b640fd88791d9a3b4401882c5249e551c9ca40c3811a2fc4000862f0dea138c3ab96a509e604847528edd0bb61b9408885411681023600084e31a9e0c24071807508de002475286730cda00bc1a78ed9056e53e442a84431da6138c004866d1db219840b784a72d4a3b4430a8edd0f0a1a12031c1cb1dae3b3c76e8bf10dd629c202cc001000639da016d2e32e961bd4057400d868227a2001c001001a00b427184892c321d5cb2a86150e825a942869623000615942f88dc92e9630b436b80792b32010c02a87d5267e0b9405e876e80ab1c9c9174043a23a48b482d4003ad4a5864b11850d0eae138c0e580030cda4e6c61681050b1a1664b0784d5028e115c3544003ad4a5864b1196550eae0004317800321da441c82882a927a1000eb5296550eae586424480010c5e00ec410805329f6147492e8ceb000601b41548668805b003400080750ad6018c27196192caa00b42f8974b123e01e4912402d801219cc03a80fb069e37ac6fd8d011bed00360008d791aee138c24496190eae1d04b52850d2c463dcc50e8759001200342f894b11426154c14f8f68801b00042718d771af2072c7b68bf10bc626b44168c2e801301d42b584d4800700048268015065a43c2000c003001a0004004802d00aa587477d80050085015602a802d000600240068005011a01640ef82f90352030c077843b079222047328dd31e49030e0068009005a01540018001008a01642708a11000a0c2437d80e31ad63c3c8ab8c8d09564f04a18833b06a1016600282ff03be0db47648f17079223a409a402d8002000c004800d000a015402c80731df6510cb17809f0b7e12249cd96192af249b406d8c0300de144434b869b0cb60c0414584f7071e0e1c1c4842709c250c492a82ff005a181464980e714cd016602a8003000200240068005011a4e6cb0c850900b203c46e980c3035203ac0958643079215844408e391cca0aec8a7412b9ba64e6c8a2916b236e0aec375847105de53da075cdd3317200146cd8d991f163edc8b2875906020bbc4ef40c39ebe42cc86f892921490166001800900aa586428480052c62591427080ea8013000c6168059000619b427186ef2a1a00042f885f7142200240398efb011e218c2e387b508ea09bca5b869d28f64dca004c00300b20004004800d025615b42b780c2825717dc53b8045095652bc02285f10cda138c377950d0c36479405783090952038c1ff86f1022b068c97b898f0cb2264202cc009000600040068059020730b4080c4e30cda01cc26a86ef2a1a1d5c1d6803d020234348bc8e4d05a5040633684e30dde1d5c3028a1100e61354047879f00ae14442bb8e4d0f2611d417e898908c2) (q (ReplayFast.packedGroup 6 0xadc017815318221d8c23b877f2e7d04d6000801300f6611c73f40498092044a03dc0130276000487f85650202015c17e985718125d2c03c957f09d217e448f89a3308e01ec75b8ea90eb20adc09a407b80021594080974b00f21b5cc2b84e90bf2247c0959847005e054c03d885508861d8409e8155029505a68c88193132248920aace1f0cae4c5a0a5d2670efe1ccc82a413d9092110c00a91ed05de5aec30a91f51dd904ee009800121fe1594080805705fa615c604974b00f255fc27485f9123e611c73d8e890eb20aac09ac2ef13be31aca589055244a112421694a0825717e42748075292a0704c0d857129ca218c49087d92f3e030400d83a082031bd4076c0ad258103ae0b6850b2fb64d0a06dc0ad30c1004e06d800100263c6c08e91a08027036c06b84e3000203ac009800122c23c340959607044e466cbd8907c8027000408e8d631dee463c79185e30eb203b478a97b11d6601143cf850900260a4c4f540139d8e3114bbf801281db463c604811d0bfe03b4a8a828d189903ae742811d1f3d036e06d80eb1e16138c06b80db01d6457c000803b09125864054824f0c2a13dc36b8b0d0b5503ae07584db053a0402095c03b2c0e02a44999881182e0464990806f003e014414584d507665dac1d6410181b603ac06b8001020202a4778410182023bc2060c4e30bfe0302080c00124e6005427196192c0e13dc28486d722ba1e0c54c88e301df110c93340db8002035c08e80eb01b604ac8c780ef05863c7c37385e9026a3b9c08093d2826b1e0c6b0804723ea12a430a8509307e43dc62282931d6103be000812b09ce2b9408e8f130bfe1d5c37380ef1d62054c3329317290618548fa8ee68257000408e8ef481b703ac26d829d01b504068ea810081b704ac06b80150002038c06d811d01d61c2c3cf85091532236c472977f10ae3af4a5682931dbd036e09584db01ae03ac14e80da81db139c57285ff01d9036e00a85e30002038c2738ae5023a3bcc2ff87570eb203bc75480ed1d7a036c76f412ba31e000208ed60301e103ae08e8f9d023a03ac2bc800101e23a0a08ec11d1cfe047407580d70912586430a85091f0604ac15585de82570004a838fa2823b03ac2bc80d70002463c07885dd0aba39ec74486e70f0603ec2c1811199a2238a080c2bd223d03ee284850b0f3e39ca078c0a92c4a01e407240eb81d63e947ce80012c063a0a075c0d701d503bebf280c081d7000407580011d0217fc73d8d3d1a7e5a9474485e30eb203b473c828d0c3209dc626921d189103b6b5284e3008e47d40e6861f0952284c1a740eb89c602a44fb8d8d1f36039601d94e7074253ea06bc0d70001036e16493d081af138c37a9660818301d4a5280b1801219cc1a74049918607cc11a4029b142484412d400389c63252000c005000200a476d8005005200040018f710912586404f847d2215000e0008029000a3b6c0008003000a00a402484892736185487480b1278e43d2058d39b21d2586428491132c62138488c890f183e4402024c001000a00a476d8005000200a4058911b1bfa000c88980492c5e027cabc831f21ea052415198652b3a1b9c880862f0f16375a058c001000a00a476d8001000a00a47b880b121ea442c00280010052586424480032226137c02991cb04aa562c48991c3232e18bca7882ef02b649b44c080e48163001400080291db601260028001005202ac663910a8053012405880010052000c6a6809d8cda138c03984d500821bbca869235095213cc5d68e330202049a024c0b10002000c0148ed31daa39dc37784e32c4a13cc9c280af0bb63b34157803100fa214c47080491dba18149f4862f1cc65a04768877f05aa52da024d3851d9a1bbcb1280af1cee19b46e98c371dae3b44bd88c1f239a3a92014c001016200a4769404390c61ec2014c4e315ca015c0588003005201cc91a965130aa1d040218af717be18ec9ae811d0e3a19cc303985728b212cc90e87b10b7a172c36a800105fa114406080d6808700a491a96510e82615403984e315ca02c40018001008601e4379921d017a1444556809d159648fca2c8365093e18bc3ba8605009203060aa8edc817b01e491a96510e82010403984e30a360e8427f82f70965010e01496510a1248d4c2a807309c62b940588003000213cc2ed8043155a02741b280bd30ae172417a85a5243a09c46ff40bd800218bc00180491d9e18bc2b08ed91da21994031c6e722590126877910f027643ea021c029246a59443a098550162000c00081210a3613f40219857243a3b3c27c8b76808702c4014985501ae138cb288003246a1d0428d84fd096a012400080431db22e6476b404380023b3a014c0b109c6000c0008029094e47d425580170032011425a84b709fa50fcaaa80430dea1ae405784d52a9e19ea021c05709c6478c2798c55015e0a3c1a3838d270e615c2e482711db900a62718ae500ae02c400180010c2a018c05e8bdf00521b5c03c86f30dea487473b80af05ca19ec27a80430f3e146448c84b3096e16f400f9458808719ec27180c127ce067c1218bbd008500a60318bdf000202f406d80b109c6478c057830901da00a409084a9002e12dc99e80eb1d4a142cbe18d111db23b5c37280ee81d7000473b40638c2a036c27180b10006000402386270952142403186d700f2) (ReplayFast.packedGroup 6 0x3edc8db91bd229e1f0c2ae802880cf5c843db830901c64b2cc2396192c1e12243a080a910120a0c8f5861f00ce120c09490912afa007c24887db0ff2087c6424095800a0004009802101160c2407197210152586424492cb0916025449981190316628c11095b1167218ec037952d08b254bc21a833f017b09c48d5409589160c24071972101525864244803b10120a0c8f589f900ce5c5c70a82cd02523d3484894d5003e013c96d82b5056e0742045c30901c65c8496598472c32583c24487410c2a02a401d80c5090662ec094851b12663c1c3d887db09fe0a0c8f58067072e120400f8c85012a5c5c04584eb0ff246fa04ac0a905060074b90806713f203141bf825105463e8404a87f9236e5f0c8de409589d6325a045c0c52e2e06fc36b8157262e3e82010c00100264b2c002875720fe000400992cb000a469c000801325960014045809500423e8400280130eae000496584890c2a58642848c14804300042ff80132596611cb0c960f091202a40028fa1056e1d0400089f90eba004cabe802116f1025600080a90bfe13ecb038013216a1bfa045c0010bfe004c96598472c32583c0548489000a5c84ad8884b022e022c7d08095156a18ec507817b0b3a2c243ed87f9237a4f4486f40958002004c96598472c32583c2ff9721015256c4425811f09f61b5cb0384c90eae122430a828323d65354028922d02f624ba045d2cb308e5864b0785ff2e4202a4ad8884b09f601e436b96070992122430a848b032608740fe877f01162ce4a8e955308b210bc151868711fa215c6488fa08117581c264819303fa1e6c05485ff09f601e4b0c850d091247ac99f8e1500a20e6c902402b8f0603aa009c001002619b437784e3005601cc05194112bfe006cb1280bd0d3900ae009802b000230b4377866d0c061912015c013185a00ac00984e30dde19b400085ff0bf2180c0248025003e00649c291e5095612a405680a9042e0834109861b0d3605141468095096a038c1d0938719360e343cc93bc8093180c2fc85ff09c61bbc33684d52992479410b820d0092022c05ec4e30dde19b404140498dde123c33684e32a1a18b4024808b894e12ac02281268093188434d92b12e624eaca1893090a061e42015c013185a004c377866d0d3a52dc27186790002074c2ff85f90c0600ac00c80d723ca12a40548217041a084c979889d1d12012407a87f48093227400a8075003e138c02b84b5270e0e6417e8ba7188a3c62015c0130002180c2fc86ef0cda1a7431294b709c6020c06d82e1002619b437784e32a1a00042ff85f90c06135434e80832c4a085c10680490f3e144428480db023a156c2ed94b7054600ac71591cf0eea09c478c8e89188a552a024c69d0c4a049c2548017096a624c281852928620e343ba877b24fe10cc02440838fea38bc64e401b8146022c37784e3297e57fca08959300e619b4a6492952562313c05f92031c7605dcc4382d7003603dc09f808308ba02f2073c0a323c900fe01f8a76812b025407389b3063626f207bc81b08c103d6100960f141a25d44b6896b087a25da073c095063a0c5c4e540bd865e2472041d4b520c20e641c481250431012613883e9028500fe3ce84e30dde19b440a875d123a09bcc5240138002004c01f80a32b26138c4ff80491e1a01ee05189ff2b2624cc05192332696122470d824718e1018eb11921d2a89012605e9624807f004c00080a313fe00fcac98af6808700d4b1780a326ee0824b29403f80260004051927309c6564c0399557007e49042e9873f1c76617c15181490f6e5b940e6804300f603d402480012b2661643328063208a412c073977080c7199428580630dd2020a031d0d90aba177403140f58f861e0c37485e91bae40fc503850b0af901ee3db80012b26005423b80490bd240f437281f680871edc0a480012b2601ec07a80f7308e3b0c0218f1881ef052407b810100870f1c02188bb195504068d89089036e02d41e3940d260649e207bd0d3219a1e1423585e30eb2340c07b8d2481eb0004ac9906f21720bbc05a890d00c2611c77f407b8f6e11dc8a1908300f633b2041c5e903ed01ee1e390ac80931e2c1e38c7f12de020c5ec404385de5c4a009c0010026611c0218f0d00260004c2381010bf2010cc2b8c0909d213cc03c8e85135e2b9402b812b1dee3b1c791875900923c5462285610bd22fbca82820b1d6633dc0c5846b15390126c2381011dee268c87f8eb305fa054c0b482a905de0b9c635404380260124000984700f6040409580431de203d478480fb858631143c185e900fe2154429844311c24d049ab40f58002611cc2b8f1080f7010c00980010bf2615c604804902560404c23807b0002611c080812b09d22b942fc84f30dae03ecc2b8c0900ae03d43ac82c300f2000409a8eaf07ea0bbc92b923f0fb20bf44ef41358f0617a46228d2517de314c64c40f5a15221542218761058619948f68e1f181618548fa80f481f70b0cc2b8f19188a01fc09e885480f7005475e8ef30eb2056c3c185e90ac22fbc69295050f6e062c7544043802600042fc8049308e615c6048e811d121d6407d87830bd2343c6928a130e7a010a024c01300f604d400080490aca268c0958101308e04ec7888ead0aca0004854885508861ba4332926718221dfcb9f8efc8277005475486e50cca))) (q (ReplayFast.packedGroup 6 0x3cb20f2c0012001078e0008ffe83c300047f141df80023fe20edc0011ff5075e000903683ab000475041cf80023ff20e4c0011a8107160008db4837b00046df41b9800236920dbc0011b6506c60008d6e835f00046e041ad800236f20d4c0011b45068e3718c34833713643718908833300eca618735244201b209cc925281d04de2b082ab0cca1b9c30c827723da23dc47c88fd111a23844548139026e161c19283c506d21dfc2328432832f1b9c1c241898bd6043c019850b10d104263c58d292469041e2ab8a1881e706445bb85af2c1e0e740838189032e2dfc07981990aae28640848c9683332ddc0c885af020e0624b07819716fe03cc5c489730cbe2d24084c39d09fa5d2c28d8045021212ac11e8444832f15442a98b88831330c42ab8b4081e706445bb960f0b8606243a2873d0e821c1c2d485af073a0e641c680f3089a065ca2581990aae335c6978d350eca066c3e486a70c722b620cdc001074e248c49388ad10fa56cc0dc8c9f03a607541358bf883332e2c3f38b88832f065c5c486531709065e000844d0aae335c6978d35074e1f144918927115a21f4ad981b9193e074c0ea81db17f209ac67e41919a22152c2a68b88831334dc2ab8b8c826b0b0c09a417b81b21a9c0bd81890002159427092e301523f9409784d52e961bfc34484888313000497180a91fca027c7978dd32016062428287a71fa6504c1ae850903323efc017823e8313000441b8ff508ee0adc0b29621077505ee3538cc102d105c62c884d482d3000480240d9800200e406c900681eb000480340d982b6000405586a7198e407201cc15b02e205a4000817b00721b7418486a706020bc406c8a8f01ea213c44b8aff1e6658642448b25048e55f415640f580020bc4451832104ea4ccc80e40d980020bc46da8db302f600e436e86630d4e027c0548f331fd626143b3846908e2228c4809013205a0c8413a901d09be5604029862b00da463435890270f7a17dcb0c8489040e187c279822901b203d20bdc001251905d630c82770b4e1a020b8c15b000240a49cd928c82df110cb1091ee82d30004151815b2af20aa4799415b80023a620a5c14b09a9055e09984b882ab21c4a26414b86fa050c2e741458e2e15bc0a18c390b9d050e2b78f0281071c6c33b89608037028cac980730036138c377866d029a49cc041869c827f16fc002413d8dc611ac659413b815218da09ac07f23aa540a06dc04501b638aa07bc4eb13050226b0c85110eae122430d874130ae0222071c2d50df6592496b80f6802f3234290830901c60e8400b8525075e006426f8ae50df6021424384a6824f17c408241258c62095208fc69709e5042e541806082035ba458a846525a253443fd40f7815a1bec6f240f589ca1bccac084a30c662dcc1cb95e50ba9020601882c90c320d5c04040eb8dba618cb4c96d481b7144425440d789d215c448f9400817f0b0484c40bd8cda5434719409b830658ba04cc1671aa5025e0ba81bc812311a43c585c080cf187444840439df600f483882dd012d00a62f6842a804306442e940139b5624da002c043286d0006009800500ce3c3c03380210052004c0009619308e02a408c86372c1e09a4c5c85570a822bca033c029008a019c01080130002001426f92cb0eae1e7c9c284ab012a35a478b85090a223bac79291cf006217a46228ec90ac247f42c240298052004c00280911e1e00140098ef900ce008400084df270a3bac576809515d23c9204ac6f70c0613ca048c0670042004c000800527364b2cc2380950122467204ac0010152008431b95b1308e004c96596192c1e12242ff8aef09f6212c34b8695021a07f40c980010152004c96580212736019c0028f7519922a42048d16320fe44fc80a91a2805300a401086fb000202b4b12963f00ce004c002977b233a41fc89f91a3055e5f0a033c0130002001403395931d0e4b2c7d0406780ce15e40028013012235a474392c91e1d02460338579000a0004009809100424b2c2449619308e18dcb1181290fb63e8404d93db2466300c9be820f0d2e02f2033c0050002004c0338091814602a47434067800a0004009809100ce27fc7d04091998e55fc78b4029a70a0086009800500523c840098029000a000401080a3021500a6000802930b20082014c021008200040519215054638ec5ed801300522f9c0338013000a468c009800509b646b2033c013013100a6020806680430014009802900423c82014c021000a004c7878091000a00840098ef90dce00a41618001012a17e4b7e86ff017e01143ab949509563c5c30a8c4530fa01fa05fceb5017e05c47758aed0c3220a205fd0a910aa48243b0844314c63c140b58cf105d23baa04ac013000a3be46808f1c8123000405689af004200a40488013000a3ad402280671e1d024600080ad0026001478e8f0f018a55fc1038f17216e3baa045c04509be1e7c646958b0d6d019e4b489ea8053008400981de8043004c00080052596469c01080010152004c96580290116180c03384f481170004054801325961bfc27b806789ae004c002829d22c500a600980908043000400992cb000a469c002800100260084045830901c65c8496598472c32583c0548489012a1edc033893302324c84c4095b1167218ec00f884b073612043ed85db09824c2426a84eb04e2) (q (ReplayFast.packedGroup 6 0x36ac11380a585e232a41b58298813715e403b81568127021c353813f02d1021e18582a505ba09ba01ad34f016a00d415e8cd4806b00d4185809b03a6024c2bc86630cf21a9c052808f01be021c06e923305f20bbc15185e11b39037e35380350126026c05a81d30af219e404380dd040e0ce414340b5806a02d413780930af2026c0e980dd05b22ab402080350522024c2bc80350d4e4b2414a40dd814a023c54a8838816b00d405a830b2aae09ba05ac09b012600d40758286813700d404d80411c7609a204dc035012602d404d857901ca028c06e80df050d039613280a5011e20e206ec09302ba1e2c2b08663014648cc151804109562dbcb2886150dae1424ba6812681370b1c317809b2aae131c156810905a502d601a82bf01ca037405a8093006a028c06f9571050d041e13b826e81cb039401a81ea81cb564c06ec03504d1026e317959305ed00d603b9579006a0b3c04d84b9011e55e41678679023500d609292350c2a5944284962f029255e4151809f0cc601cc01a817b08ee1e2c34288f911c216242c585610aba176c16380dd042500d63538301246a1854abc82a301ca024c8f788f311aa15e404f8035048e01ac02786a7027e093c120827300de187c1aa86dd024a59443a0962f0cf201cc094851b0962120c8e48c850e3e621c8ee81f109ae0f6c23187bd1bdd024e03b80930971039604d8125246a1854b2885092c5e0524abc82a3013e01dc8f788f911c203940838220824b58bc353813f2af20b640c781fb0137024c91a86152ca21424b1781492af20a8c353813f0cc619e42bc80a1013647bc47c88e12706086404f8178813715e405095790546027c14485eb1b3a11dc04d9865058e0624179410789721e2c2c593630bb654e410440e5806a19e4ac98be71be9024e09980d880cb0784ac9826a804b0a7407280d5004a097cb2384df2396024c0d8825700ca25a49658125198e16cc8fa86ff0b9a13c42b787cd2716465c2ea83972bca53c2032c4df01ca098406a824901260c140128969259604948fa806509e617dc19185cd0c2a096c166815102a9039606a8249012600940d884e30686039437985f7008e47d425484f704be0a7405594fb00a609641d0925d03321b9c150810712e50396012804709520394191825b0686024c3028347004a035427182490dca0c143c185db039a1d648fa86270c2a06c412b83250a221bd4a008259059a5b7c155815106e224b21a3c025008e035404981b104ae12a412f829d025208ba1a1c0d523a6138c049830504b6039419185ed09ea13cc37a80af004a47d402381b10eb2487414e8a1329f60a841d040e5812606c412f80e505390c9650c8d1f1a6a5324a9740d5a70a0092049c579012603520f3c4e3192a02bc8f14093853a079c012825f2c8e580c19182592c064e1404941e7ad4a138c2f884f3064a096c12281e704b21d6401281b104ae1bbc12482ab008e47d4254861f244a14344e695a1254d0c9612d824503ce09643ac84e30be206c412b941306ba58443778249055622ac971825d139a082cad641e78eb2571437a83230bde079a122d6232bba504a0f3c5f11a3e284c372982104910096012829c816301d405840d581aa0982093d3050b050196284850b0f3e0c92012c25f004a20843188057ac3253ec41084fd09be581c07f8127185900961a18821048a539c191803709be079cb18825904ee0d1c13091e50dde015c9eb802500ea498c16681ab132e26ac0328659174226b202bc4df2c6209641a3826100ae00dc02994fb0a0623ec7aa806c868f091426f91cb0c56079c37084d912210d0ea7d852129ce0c8c0f383430bd6014c26f81b104ae122441081991ba6021412d8759142658c46e9825b04ae1224a7d852109be06c404294e70646472c12c82770112465c3758cc709e226f21a1c75706090cfe132938304250bee17d96da867b1d0449843398bc2348219bd303265d0cd633288b70ac22182000c00106850cce000904e8663000479f432f80025dda196c0012edd0cae00095da865300046dc4327800236ea192c0011e4d0c8e0008f2a864300046db431f80023f8218ec0011d390c6e0008e9e86330004814431780023f620ddc00103750c4e000902086230004805430f80023fba185c0011d250c1e0008da8860b0004799430380023f3217fc0011f910bf60008fc485f300047e342f780023ee217ac0011f750bce0008fbe85df00047e042eb80023682174c00120450b86000901885a700047ea42cd80023ca2165c0011fbd0b1e0008fd2857f000474642b580023f5a156c0011fa10a9e0008fda853f0004809429d80023cc214cc0011f850a5e0008dae852b000474b428f80024072145c0011b610a260008ff4850f000474a42818002350a13fc0011fed09be0008e9084d700047de426980023a3a133c0011fe509960008fe484c3000479c425f800239c212dc0011e7509660008f2e84af00046b8425580023f72128c0012059092e0008fca8493000479b424580023cd2121c001206108fe000900c8477000481c423580023fc2115c0012055089e0009010844300047f3421f80023faa10cc001203d084e0009008841300047f6420780023a6a101c001204d0806000902e83ff000481941fb80023fa20fbc001204907b6000903483d7000474541e78002) (ReplayFast.packedGroup 6 0x13840728c7b18f220344028c7d0d1631fa072c4e10bea159426a868d2df9038e15984e10aca135435385f524160b1c178846b01c604f43468c6281c713842b284d50bea038c3458c2b0d2657b43f740e38aca2c5c97140c7acb213842fa920b0aca01d407180e5056603ac06382c70dc60bc423580e713ba270c4eb92a716260d744f095c107da274a063c2b324160f1c07383a9138a27b408189e9018e082c34c94be8207203440289ef254e27ca075c1b51162567a073c2f108d6275494789d681cb11dc17882450eb2277a071c075063e1f0c00a815905e2022c4c080df831a0c0a06ec97907c60e643ee40d5ab3e07cc97140cd83aa081c3df831a818b113c2068a02816b1bec19d40a5812e00d418d409da70a0a3437b830b04de07543ac827708e22a2c90f8a80812f001418e408f8e7634d202ec1ab027100460088065040e58fc185805d02b6023c9f49495063607ac0b6939901274e14137408f80ba056c00882072c7e17e40478dd306360194622830b03aa0c04178939903662fac137408f8022081c2fc8c2c80bb0044103963f061617e403282810392268cb2c81eb050e017415f808b185a0c6a045c02f05e22c1202ec075012619aa008c0110093137c14a401185020724008807500ba133ca19808b0dde1a740248c2c8117004402e856b05020724a198573099e01d404581eb0636056c03285a92f86142c15187230d4607544c195dd2aaa1efc3ac8d12811701d42d4808b0529017614081c9002201d42d484d50cda19c4337808f0126056c04b805d03d5025ebe18064812717fc924405d80ba284404b80bb0a5a141a047c06505520acc1858287037e038a008c01102b617fc15f808f050e019492780930616158c04e860103d600bcc16884d23b60f1c6be409d83aa11ac2f187590dd6027418d84d90f7e204449588d30b6e0a5428e8c8c813b1bbc53b8d1e80230194047828701260c2c008831b0bba463c0ea87871bb211ac3ac86eb1026238a008c065011e0a1c15f84d900210256be181ea811f023c1858093815a1becb128294811f023c049809d012a006a04ec5ff24a50256047800501aa16a4622809504de25a414a4095800a03549cc831a8127023c18d80930dee07543df84c90b5213444c1800501aa1d642f1809501b217fcc13962325b902560ea8759188a5ec40f5818b31723002049c00501aa0a04267808f01263114264831b099e13442d486e109ee13cc04a820d042e07544c18645113d023e04e808f00c9027616d866d0dde138c18484d504de0a3413b89bd0dd607543018935137617740ad408f89c61bbc336950d011e024e0e4815b0f5e2b42047c2db188a09bc04781d50f4a021c376408f85b609bc85d885311c219b437789d10efe1a74043c615278d01c60e980c502be364a033c2ab0cca117c9ab4065800a097a02cd865007a023c44940438fca1e0c37287590eb60fea01fd2112c5100e62ee84e109be0862019c3c70669009e2ff86ff15de24d2011c61509120cca00dc0d91e2d001601984e300e619b426a80050ae60024377801b018a0334b284005800a00cc00d80c50299001601380050036031401c81d3004600fc9ec93b704de074c0e5828702c20dac9068b94807f00e40e98023004e00cc377866d000a006c062920311220b5c01f8121008612fc1434023804e00cc00d80c500460682021c2ad039e0a24436827e807300cc00280e704d1009e0138033003603140a680330dde0b7ca5b87990cda39a4271807320ca1352019c0390636001600d80392af258bca21809f05460b7416f81491c7a08fc0f282e100660dac1118059000a010c1e28277046222244479213117a0a6c2008405062a11ac3bf8abd0dee08ea002ce3d2af20b7c00d80c5000a027cb1784892c32300cabe8697077a083c24c84ac80b3027c0628d308087122434d8172807f1bbc33682df05ba5f149db869c803700fc02184e300e619b4377950d003652c46f893e912c2504417e821f036e0c5c0338efb011e076c14f80f5057211a40a78aeb078e169450b8ac2803700fc021801b05f20164101403f807e006c02182f92b2638f41908579013900fe02186ef282201cc2bc961d1c7a053477d8a110b4a0724377866d12c2138c6f8950d15661c8434e830d007e17dca534043803600e4121824b007201cc2708df1035a06f406d401b8072006c0de824b035a0b44174401b803601940e980430b5238f408140659c7a07aa00dc6ef00ca0bd4051962500350196ac981a90eae38f404e4039ac3a00e2030c073004900e603080392af24e14152826e80c300e4abc830a80730b7c16e80392b260184144847705e60c2cc43807101ea0b1c1e383372f99018601c81d300ee12e401c81d305ba0b7c0308065008238ea030c0610072028c353830105ba4d2c91a8c03051a1a5c1078ab880cb09fc03290c10559018616f86a7027e089c01c9887014618dc0fb82f11e820ad201cc08700721a9c09f81fa8073021c01c8697091100e6043809f014a5674049809b00720b7cc5b84d709c202d40308d33054d02d604980870d4e04fc16f82b5298a089a052c0870d4e04fc16e81df010e027c16e82df1a62024cb1786a7027e02d437b98b709f6132c3538301044e11a40528c5f1066472434e849900dd02d604980870d4e04fc18082df093e)))) (q (q (ReplayFast.packedGroup 6 0x1e5c00d8a7b04d201040ea805b040e1e5c00d80cd06361b7c0e4828103a62ff415f8075001e260c09080011719016e0ea831b0dbe0104001826908da17bc3ac805b003617c41228d1e80b762843c3881310a900f64249209044608da010c0330636002c0128063061600cc03682690546016c01e801b0bda56ac42a876111ce455401087bf0cbe204201ec03d00c60c2c019868d00da09a403382a300fe214c4428009057e1d2c010406784d213bc27582070bce019a036c05b1e4a002c4c28e8880c700f40318003013a09a2034c0750cd5019e56a95ad14b1018e001800b015d016e37586e11e4901060058024807b00f400184e10016245a01ec1d500660c6c185801100661b8c00580cd015e0402019c011001601a2014cb772c1e0642010c1a31e3d002e005830b30aa0292005c021000a0c7405280a304d200cc0ad800b057e054401e81eb0002142c02e8029040e615c0ea403d8042028c134803302b617ac002831d007a2ab46d38286807b008405182690066056c00582bf02a217ac002831d04de02441438195026d002e019815b000a00840518269014a07240059841007a058c0f5835b052900f600280330016610457b800b03060014019815b063a61041379137008219941558021014609a42f5830908360a34373805b05da05d2005c03302b6001418e8021014609a40528287058211a43c580e903d600f40be800b0176081c94b899d1ae500ce01082810392029405184e3006601cc416965080670294b5281d504d217bc3ac875700c604840008b808043001404b806700da00840ad806d24820a8c03380a524e6564457a81770292564c00196750f1a13e450388f911c21624085850b00663a8a036c06d04dd019e0528083010e6194ace815b063a09a415f85eb06a609ec03387c2810f021c05a8113014902d605280830795021e041826900da021cac88ee91dca3a9c77681630a161ba43c181112899021e13483091af6127c91982e304d204840e681eb021e2da43ac81d4810709a4184890302420294271864901062bd4ac89241030a56b415f8d7b0292021c0878a38810f3acc7558eb70cca0f1c4d44083861214ba036c06d014a138cc58406d80da6194002822d15ed01b6002822d061258ca00bc5091a710056002857909c20054b1881c9002e0a5200ac579000a0094001804d002a020c0dc81a903f632dc04c806c802b000c0028295015e4e140838014810715e40268005004a020c9cd8489010e077a041c005004a059c2bc806da9f61484ac0871309c22b94029803b0c624e6c2449619010a1a3c8cb927100da09dc070897c809b000c1858265025a0c1c0b4812f22ca18c2011c269198e07ea00bcdd31812323429084e115ca000c37d8017008a284406d84ab278202d46f891cf02290056270938515ca5894646828d1ba601e429089451812021435640038106611c008984711fe0c2c2fc8015308e000c09580c701f6474c0ea4015b08e0c7418d8663308e23fc18586dd0586000c2fc8015292a07040f5816d0a1600bc87b934308f655740ea88510c2a0a1c10d88651c82008c08697892486405a00ad84711fe0c2c1618003188a01fc42a844323de5884011400381aa013400a80d501be038c531847701ba0adc4d182f302d6399c42a8443000608fc040960d2c420a2206ec0e3002a037c06e831081c7037406a801514c60aa42fd984713460c7414381eb01c6474c18d40e39cce21549048bf302de09ba001c0d5002a1bcc00140df8dfa03b206ecdd3002b005406ad84702b5020ec2c8024802b0054026d6130049005697180ad002a15942fa84e1123e01dc2798079009a0b9c1728193232207f43cd80d501ba13f404140dd848a212a06ac5f509c213cc03c8565123e07e42e884fd2299013606f82b70152013400a85f50aca03540fc886b040a0844acf81fd2b7222c43b5873d2ab610bc3d940d58bea27242a9896681071e6c03b914d05c9013627085f50aca13540418673135e13cc03c86bb2b3e173c0f9804c810717d4270856509aa005427980790106035433b860d0c121e8a06ac5f509c215940a580d509a9020e2fa80150105035638a814301aa0132041c4e10aca052c0a2808301b901362b284e1123e013206fc015018f611c18e404da5aa13f47ca4015acb2022c89a84e10bea482c00a80c7009a60846f8823b047e0b8415482cb0fba0f1c22a80e4809b0054b2c804d01be0b82026c5f509c2482cb2c808b226a0054063804d01bf17d4616404d856608ec11f82cb08d60ea41e389e9138a013422a849b07624ae4a5f40c7802a5964045913509c217d4905959f0386031c07180df05c1038e37780fc81bf08ec11f82cb08d60ea41e381f513d1031e00a9659011644d427085f524161594c10823b047e0b8415482cb078e056407280e704662b5a045c4e118ea280c22c959e802b596427085f524161a9c18080c71be2022c00a8c7507b20704acf408b89c2159406384d52cb217d490584770f861b8c15482f1011631a4632868b06ba31b412280e70ffa201465a408b8d1a5d2a00ad13509c217d490586a70602038c18f8015078e0564178808b01be2f02071c2b3226a13842b285f524161a9c18080c709aa038c1e3815901ca039c0fe86931771039e2708565041607d4a5f959f08aa2afa072c5650bea) (q (ReplayFast.packedGroup 6 0x5864244850d0a261854ba58c2d01ae1b5c18781530cca11ea015c003000203fc0fd402184e2227464e401b81b208aa00bc39707160e4c1cf839d01560854037401191ae064c2459223043a51cc693400d839e000c0f0400b844e0a645fb81f68003008400b8287001a0c74332800b004a004418581c90502000401581eb005e399c42a8443003607542fe86e7032e52a4137401b8dd2304200bc00d063a1994005802500220c2c1618001002e09a401e81d50dd200fc0ad85ff294a5c043bf868311fa215c648801a807f003418e8011061600f40ea86e90cca002c01282c31816006a01ec01704d20004a9380218042056a00dc02b03d5005e0058025001a0c74008830b0586005c10380010042056c01e801b0a0a07ac98f82be807b002c00880250616003418e8665000207543749483090a09ba010c00b004a003418e801106160b0c00b820700020082015c0010f3d006e2fe952480030a5400b82070002003418e801b0c56136401580410dba34aa00dc0170c9d000618d803d04d2002c00880af09c61424020801b002e081c69c815b0c92072414080b1000100f601e96a50502072401e80c1008214540f581530bfe138c00b820703aa588c2f18759142622ac5f7403d8a120104008830b002e081c006831d0036056c01f86f3007a075201fc017040e010400d815b2f8607ac28c800d063a138c021918f03a900f6be185df0c2a1864b1084ab008a3a9a00dc011001a0adc1548ef6802f002c0128017056e00f400d8017000609a4008800b061602bc0ad92b30226075201ec01b0006002c016401b803600ae008830a80370c6c0018269002e00f405c82bf0776185401591f720ce006c28490028057000c13480170dba00f405c807f10aa1d8413c885311c2214443289070776185c09a872b0c2a1dfc15f802b07be00fc00d94130a1233640f5403f800609a400b88370cc61e042b080631c7260a4753403d802e000c13488370dba198c01583df00ea00f442a885110a6110c3b0890710ca2384341868104f21dfc39586170cd600fc00d878100b60124031c02f02ce17ac5ff850b021e16141af80b7019212f41b786af0e01016e001826902ce0044006800b015e17ac0a04049802e198c3408615001a3a9c1eb83d4807f17c4b7c403d800609a400b90a92b56006c20981ea8057000c008800b241e000c134801700365d44ad5885508861d840158f05077618548fa925e8057005c001826908d21b9c05f86572de9005e006831c8023003418e8295002e0c6c0058025002225a441b826e802f002c01282b700561bf400882072a3209a401985fd02b65f0c0f580170f3d00ce27184f28057075400882070056056c01988e315321424285879f03d500ce0ea802b02b61e0c372800b01de0092015c011005600cc000c1d50eb2081c13481cb213e1d5c604812100022d0a015c01103aa00ac37a80cd063601d4103800b004a178c3ac803304d200f427589830eae07ac000812102be2fdc5998187050d00f64a5800102422e04a688b8280674b7c14a402b8dca0044103802b04d257142ff824d063500ae015846f03d500ae2b580750dca002c012802b030e0a1c0618bf70cc20c6c27184d48057002c0388024804312a402280948023004418d800b004a000c13482b7044a0754010986b02b5008611281d5000609a4010800b004a0adc27085f10bde13cc3ab834500022d42010c00b004a0adc008831b000609a427092e302b6059c1f084f503aa176c01582fb239a07aa008c00b004a00440108069057e0adc0058025000609a4016815b2b564844ba140218cea19cc00886f500425d2c0ad878303920a043f284e1001a0114c5c83ff095e1b943ac808f008500860018269002217bc0058025056e1bd40f5802b2e96056a008c4e107c20752007c6e12da9003604980111ba6003c0068033003608b4146830b00221bdc103831b04ee1b842ae84d9137e5bca006c0410062004437b800d050e1e9416a86f9159a1854157831b105201f413a88552e8e2124a0540118016009400881d50042081c01e819b061500f60ea801100421a9c06686df001a0a1c37d82d50c9a0abc65040218022003c0ad86a700290046010801104d10086010830b0062003c006828702b6075418d82d5159a1dfc3a685ed02ce2744b40820727d20afa010c30900660c6a007c00d050e003c18d88790065003e00682870f5e07241408065002209a400786fb01a20b54b3884372c9a414c26982af024200045aa86df067a07542fe859e801f0a94185400d80820b1400686f7001e138c019951904d2374c1038021057e427c2b18b87122a056c0f591cd183d00860b284e30cda072405e80090d3a056c3bf803f3141003e0068dd30636003402082c50062081c008826902ca003c00d98a110aa214c470966f2c521424b0f803c801f1bdc2fe841f0529003602481d500820b1400786ef0cda00cc010826902ca11b402d815b00120afc00682070396179c84f800907be2bac1e38c25172e267c0b8400d80660f7cb20982101160f1c00689c480b762843cb85ed0f0e214c10388e127d25a0415f40218082000c53d82070f2e056a007c1d500820b14116831b001e0c2c1468277004209a4001819b040d00860ea830b08d6002c0e98165015e008453c400f83aa010437d805b040e) (ReplayFast.packedGroup 6 0xf44a008a9d001e07b2008c6152b56215422180012c32142471c84c520ed002601980070622011421f86652b560004b0c850902ce074c42a885308862384b06808d067e08e411f40078002001c00481b70059001e0038003001200440d480132c321224c5d8129193653ec0fd4013800e000c13480118026001c270801109ed004e00080092c3212243a0851b09fa53ec14c80012c320024003801109121d0428d84fd0e3e138427985f70eb6147c241809f004a02ac00c85db0a12535c42988e10b161dfc442885110ca53fc2b0802f000616a401e810f17fe135406481ef03d202cc1b4872f08ca0e941fb8dab034e11042ec81bb10f64bec1b7822d31022ea4559845b0861004600080110dde00540034011800e000c00986fd0de6004417a82ff05e6092c00c80350e620092008c0130de6001c2fb86fd0fca13840018009004e122470d8615004a535c42a844300220074a6b885311c2221442888652c3214242f5810f126653fc2c580cf03de08b42af401d800e17dc2708e1b004a122430a8027019500461878265002208d200cc14902ce0062009c079000e0024b0c801305d604a4117829880271224b0c8079000e002409498bb1936004cb0c96230a3e138400180ab09e21bfc42585cf0ba20de43e38cbe8027001c00196190012120c03c8129045e12240fd8933002608f400e4013821e001c28f84e10006586401d80272c4601e400498bb091204a464d84f5007a135433087410a36140496d8933090600e430a86d70b5209b402780510082011c01295790142564415195ad03b2004a023c0790dae000c03b847b034a067c15183730746071c6ac4041800e000cb17802508f60a8c14288b9030100f696781468073586403c800700120c9c094822f0625001e0048007036e0004016d619091204a4c5d8c9b29f60a3a003c00700020024b0c84890e82146c27e94fb0532086401680052f620092016d655005a0094be18033856e0aa4188402d89c601ec0694007800e00046608218800f00046608299000e000466097b1004a001418940078002330400382e8804f05240b68019ac5e0092003c001198200d4012800702da0a62003c035004a198c26c80012c3214249b1942f11ca001c42b895480230b0c8f7400b8bb600e427a400980220a6400580012d4a004400496192c1e006400f848903325954a2b806100ea054c0a3859d0b32212c01e825304b9006600c80218912000200cc0110032008400584e30a1a144c2c684d50cea009a00cc00b09c613d400880190042002c379921d03ee002410c875900f2002c27185e300020a6414580a908fe22ac0fd802502be2fba013c67306590086b0c8000803300cc00540118016138c5728011000a19b43778c2d00324f5c2c785670ad211e434e81e7014e50c200cc00b0022479427186ef192a30b49c2800500125a94604801f003200f425a84a9270e165c02b8399004252dc1a081e6802300440168060802300448fa861f008e12a4004800b2d4a30242718ae5004e0d3c0298079035e0ca45d99893056100b60088047095214348fa861f0012002cb528c0909c62b9400f84b5096e624c47d938719360e6401685ff008233a400040418016138c00f84b50012011c25493870bfe165c1cc96a5181213c401e8021026200feb2a8000807b01d40048267060607fc18f832b00b900b603a850d00165a94271800909e61bd435f802d0b3a5684953917d066225fa016c4d309a201d427185a30efa031492a81dd245e064c133402795ca12d425b98930c5a0d3a008c8210001002e004800b19820002005c0010532002c0fd810f001208642f296192c1e144c2448011013655f4012815f004e00b42cc803d2b6a49445be864b168d00f600581fb0022586400485130432179414c810f013600940af960f091255f4013802d0b32164c425853f1a0e07ec10c85e51a3a30bc32581ab0b6a313415a8d27077e4e34b518122805b00b4596853f24422fba016c2190bfa588c0fb87590f7e1b7c4c88c0101ee2fe2013c0270bfa1664b118be903ed009e5ba8d152442191c68b40118012000466082e88017002c00092cb05d1002e00080110056077c993800b05160a5c016803d238a011c2ff80092c321224b03939b04fa1434b0795cd047a091c27d914d099a212c07c86ff004e1e5424a9147044d00f602385ff000258649cd89f900de01ac28695b509f6453408b805126261bfc3ca8495229100b6054800080230044015c11d0001004600582a502d1002eb908a7b248e009496f80ad0bfe0024189821905d207dc00585e30eb21efc00840098be200242b284e1007a01dc015891f00065d2c01684892caa30b4b5286d700f2586430a8245244a1434097803f00aa0c0c0eb832b0cca0b0c23d403f80f230b403b87d5229a0aa4172852a801300f403b84e100060004b0c850d01fe0f8c004974b00f2586428692e3009600ec24484e10be2159448f80030c4a02146038dd3023e05fca18869518ea007c0ce87d700bd002627096190a1a000cba5807901fe0f8c2b2804b00761bfc1ac87d3102e2094c4082e506ba002426a819d2576007c942403d8be213840128e1b000100ae27085f10aca247c0018579035200ac01284b930ba08d2015c02b00960002015c07700060bd413282a9005600b400181a90be2))) (q (q (ReplayFast.packedGroup 4 0x5864244801b30ae144428c86152caa0944a0080f50dd20c5cc3e94f48017002c003400f8eae001a004c0070012002e0128001013e0d5402c40098002003c00394e70232002401b8013015a000c2bc96191012595400593c32e421424b078c173102007cc5c870f109613041d6801109aa1b6427580288027003c2bc800101e20c4a007c001001e001c022800901561224b2a8aab0625003e0048001015659540118001091200240558007008a595455586152c321464284800e80230794165803105923afa007c16701560ba40aa808103ee077c37e8283002e383c0374009801e00040038009061e539c189400f800200242bc80072c32122428485110a32185400787e50f0617a400881a904ca06e415493690bbe23e410488e109c2162c04c94010dfe010a008d6190a121224003800329ce05a430a82c30bbe0862007c0070012003c13394e703ed003e24486152c32001c02280090af2003c0d4826503720aa40089857046a0eec41b832f013208a40f04011800e0114b0c800f055206a428482090aba17740fd8cc110420a4c04c954a801f001c001811929ce02a4301806f26ce583c5d0884a8013002401985eb000e0114010861500224f1c0f182630c3e12a419383292b56214c47088550ec2001c284851107fe34e4b54820104aa) (ReplayFast.packedGroup 3 0x186c00396190a2230b49cd866d1422041430288070f960cb2001c003001208ac00082e9002a3302001c009000a0094353800f0006036400080152c324e6c660850903be07ec9408218800700ac00580030d4e00240028025000e05a400086e10276586424480a902324e6cc5c81f7264201bcb0781df01e6212c00f8051279e0aec2758c410d2e260c0e8400b8012001c37d80ad2c4a000409d8119317207dc36f80f28013001c3ab8009051e002c00483190002006cb2a80f505861224b0c80110406001c08e94fb00a60a84410821f24ba231403a8247062e06ac4cc401180020024001821f00160c640db81c5000e)) (q (ReplayFast.packedGroup 1 0xc00080090dde138c0028025000e58649cd965509ee30b428480a90bb6002c2d4804d27d2022400682a91dde18ba005c0090dde138c27b80a90912) (ReplayFast.packedGroup 0 0xf001200140038003001a0a3c01f80010016539c044821e801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42078 : (runProg 6 (evenMask 217) (s42078,get4 s42078 0) p42078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h52 h71 h85 h98 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u52 (R u44 (R u36 Z1826 36) 44) 52)
  have u4 := (R u52 (R u44 (R u36 Z1838 36) 44) 52)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s42078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3278,(R Z7093 u71 71),(R u1 Z3 1)⟩,⟨Z812,Z4550,Z812,Z812⟩,⟨Z1521,Z5191,Z1521,Z1521⟩,⟨Z2477,Z6348,Z2477,Z2477⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3470,(R Z7264 u35 35),(R (R Z272 u5 5) u38 38)⟩,⟨Z1026,(R Z4788 u8 8),Z1026,Z1026⟩,⟨Z1640,Z5455,Z1640,Z1640⟩,⟨(R Z2776 u38 38),(R Z6725 u4 4),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u91 Z550 91),Z3820,Z7442,(R u91 Z550 91)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4889 u8 8),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u121 Z2100 121),Z5749,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2929 57),(R Z6834 u4 4),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z704,Z4134,(R Z7703 u35 35),Z704⟩,⟨Z1357,Z5039,Z1357,Z1357⟩,⟨Z2348,Z6055,Z2348,Z2348⟩,⟨Z3166,Z6971,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3297,(R (R Z7142 u35 35) u71 71),(R u65 Z25 65)⟩,⟨Z829,Z4722,Z829,Z829⟩,⟨Z1540,Z5232,Z1540,Z1540⟩,⟨(R u98 Z2584 98),Z6484,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z393,Z3545,Z7308,Z393⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4811 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1657,Z5505,Z1657,Z1657⟩,⟨(R Z2803 u102 102),(R (R Z6747 u4 4) u71 71),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z613 u108 108),Z3881,(R Z7503 u35 35),(R Z613 u108 108)⟩,⟨(R Z1224 u8 8),Z4906,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2207,Z5848,Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R Z6881 u4 4),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z720,Z4210,(R Z7788 u35 35),Z720⟩,⟨(R u91 Z1392 91),Z5072,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2377 u102 102),(R Z6104 u71 71),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3197,(R Z7007 u35 35),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3314,(R Z7179 u35 35),(R u98 (R u65 Z68 65) 98)⟩,⟨Z916,(R Z4746 u8 8),Z916,Z916⟩,⟨(R u27 Z1559 27),Z5354,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2652 52),Z6532,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3604,Z7352,(R u65 Z450 65)⟩,⟨Z1110,(R Z4836 u8 8),Z1110,Z1110⟩,⟨(R u37 Z1882 37),Z5578,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2839,(R (R Z6770 u4 4) u35 35),Z2839,Z2839⟩⟩,⟨⟨Z666,(R Z3978 u8 8),(R Z7538 u35 35),Z666⟩,⟨Z1241,Z4933,Z1241,Z1241⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z5958 u4 4) u71 71),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2980 121),Z6905,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z754,Z4302,Z754,Z754⟩,⟨(R u91 Z1429 91),Z5103,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2412,(R Z6166 u71 71),Z2412,Z2412⟩,⟨Z3232,(R Z7042 u71 71),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z178,Z3390,Z7227,Z178⟩,⟨(R u91 Z964 91),(R Z4766 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1598 91),Z5419,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2700,Z6672,Z2700,Z2700⟩⟩,⟨⟨Z498,Z3746,Z7399,Z498⟩,⟨(R Z1142 u85 85),(R Z4858 u8 8),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5661,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u52 Z2866 52),(R Z6795 u4 4),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z683,(R Z4046 u8 8),(R Z7657 u35 35),Z683⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4972,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2285 37),(R Z6010 u4 4),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3102 u108 108) u116 116),Z6931,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z789,Z4414,Z789,Z789⟩,⟨Z1501,Z5145,Z1501,Z1501⟩,⟨Z2439,Z6270,Z2439,Z2439⟩,⟨Z3262,(R Z7067 u71 71),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3282,(R Z7113 u71 71),(R u1 Z9 1)⟩,⟨Z816,Z4622,Z816,Z816⟩,⟨Z1527,Z5199,Z1527,Z1527⟩,⟨(R u121 Z2519 121),(R Z6368 u35 35),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z296 u102 102),Z3488,Z7282,(R Z296 u102 102)⟩,⟨Z1036,(R Z4795 u8 8),Z1036,Z1036⟩,⟨Z1644,Z5461,Z1644,Z1644⟩,⟨Z2780,(R Z6730 u4 4),Z2780,Z2780⟩⟩,⟨⟨(R u91 Z558 91),Z3825,(R Z7458 u35 35),(R u91 Z558 91)⟩,⟨Z1201,(R Z4893 u8 8),Z1201,Z1201⟩,⟨Z2117,Z5789,Z2117,Z2117⟩,⟨(R u121 Z2933 121),(R (R Z6850 u4 4) u35 35),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z708,Z4154,Z7721,Z708⟩,⟨(R u91 Z1379 91),Z5051,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2354 u38 38),(R Z6066 u35 35),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3177,Z6979,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3301,(R Z7160 u71 71),(R u65 Z31 65)⟩,⟨(R u65 Z866 65),Z4730,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1544,Z5264,Z1544,Z1544⟩,⟨(R Z2589 u116 116),Z6490,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u104 Z397 104),Z3551,Z7332,(R u104 Z397 104)⟩,⟨(R u21 Z1098 21),(R Z4819 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z5510,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2807,(R Z6752 u4 4),Z2807,Z2807⟩⟩,⟨⟨(R Z617 u108 108),Z3886,Z7510,(R Z617 u108 108)⟩,⟨Z1229,Z4912,Z1229,Z1229⟩,⟨(R Z2219 u108 108),Z5852,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2950 57),(R Z6885 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z726,Z4230,(R Z7795 u35 35),Z726⟩,⟨(R u27 Z1399 27),Z5079,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R Z6124 u71 71),Z2382,Z2382⟩,⟨Z3201,Z7025,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z88,Z3326,Z7186,Z88⟩,⟨Z924,(R Z4750 u8 8),Z924,Z924⟩,⟨(R u27 Z1566 27),Z5397,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2656 52),(R Z6584 u35 35),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z475,Z3616,(R Z7368 u35 35),Z475⟩,⟨Z1114,(R Z4843 u8 8),Z1114,Z1114⟩,⟨(R u101 Z1895 101),Z5591,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2850,(R Z6777 u4 4),Z2850,Z2850⟩⟩,⟨⟨Z671,(R Z3994 u8 8),Z7558,Z671⟩,⟨Z1245,Z4948,Z1245,Z1245⟩,⟨(R u44 Z2236 44),(R Z5966 u4 4),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6912,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4342,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u21 Z1467 21),Z5111,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2418,Z6210,Z2418,Z2418⟩,⟨Z3237,(R Z7050 u71 71),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3420,Z7235,(R Z189 u100 100)⟩,⟨(R u91 Z973 91),(R Z4773 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1620,Z5427,Z1620,Z1620⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6701,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z504,Z3752,Z7409,Z504⟩,⟨(R Z1146 u85 85),(R Z4874 u8 8),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1998 101),Z5691,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2874,(R Z6803 u4 4),Z2874,Z2874⟩⟩,⟨⟨Z687,Z4066,Z7675,Z687⟩,⟨Z1307,Z5009,Z1307,Z1307⟩,⟨(R u101 Z2310 101),(R Z6022 u4 4),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),(R Z6937 u35 35),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4470,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1505,Z5169,Z1505,Z1505⟩,⟨(R u44 Z2447 44),Z6302,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3266,(R (R Z7073 u35 35) u71 71),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3289,(R (R Z7119 u35 35) u71 71),(R u1 Z16 1)⟩,⟨Z820,Z4659,Z820,Z820⟩,⟨Z1531,Z5214,Z1531,Z1531⟩,⟨(R u121 Z2532 121),Z6450,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3495,Z7292,(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1040 u116 116),(R Z4800 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1649,Z5478,Z1649,Z1649⟩,⟨Z2786,(R (R Z6734 u4 4) u71 71),Z2786,Z2786⟩⟩,⟨⟨(R Z586 u4 4),Z3861,Z7476,(R Z586 u4 4)⟩,⟨Z1206,(R Z4898 u8 8),Z1206,Z1206⟩,⟨(R u98 Z2152 98),Z5811,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2937 121),(R (R Z6855 u4 4) u35 35),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z712,Z4178,Z7726,Z712⟩,⟨(R u91 Z1383 91),Z5057,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2359,Z6082,Z2359,Z2359⟩,⟨Z3184,Z6986,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3305,(R Z7165 u71 71),(R u1 Z41 1)⟩,⟨Z904,(R Z4736 u8 8),Z904,Z904⟩,⟨Z1548,Z5307,Z1548,Z1548⟩,⟨(R Z2641 u116 116),(R Z6500 u35 35),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z406,Z3570,Z7340,Z406⟩,⟨(R u21 Z1102 21),(R Z4823 u8 8),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1811,Z5535,Z1811,Z1811⟩,⟨Z2828,(R Z6759 u4 4),Z2828,Z2828⟩⟩,⟨⟨Z634,(R Z3895 u8 8),Z7517,Z634⟩,⟨Z1233,Z4918,Z1233,Z1233⟩,⟨(R u44 Z2224 44),Z5863,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2955 57),(R (R Z6892 u35 35) u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z733,Z4250,Z7836,Z733⟩,⟨(R u91 Z1421 91),Z5084,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,(R (R Z6136 u35 35) u71 71),Z2392,Z2392⟩,⟨Z3205,Z7030,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,(R Z7193 u35 35),(R u65 Z117 65)⟩,⟨Z930,(R Z4754 u8 8),Z930,Z930⟩,⟨(R u91 Z1584 91),Z5402,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2660 52),(R Z6596 u35 35),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z484,Z3663,Z7386,Z484⟩,⟨Z1134,(R Z4847 u8 8),Z1134,Z1134⟩,⟨(R u101 Z1902 101),Z5604,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2856,(R Z6782 u4 4),Z2856,Z2856⟩⟩,⟨⟨Z675,(R Z4014 u8 8),(R Z7634 u35 35),Z675⟩,⟨Z1249,Z4959,Z1249,Z1249⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z5974 u4 4),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6917,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4366,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1483,Z5127,Z1483,Z1483⟩,⟨Z2430,Z6226,Z2430,Z2430⟩,⟨Z3245,(R Z7054 u71 71),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3445,Z7243,(R Z193 u100 100)⟩,⟨(R u91 Z982 91),(R Z4780 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1626,Z5431,Z1626,Z1626⟩,⟨(R u101 Z2734 101),(R (R Z6713 u4 4) u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z510,Z3763,Z7429,Z510⟩,⟨(R u21 Z1152 21),(R Z4879 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u104 Z2057 104),Z5729,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2889,(R (R Z6820 u4 4) u35 35),Z2889,Z2889⟩⟩,⟨⟨Z691,Z4094,Z7680,Z691⟩,⟨Z1330,Z5025,Z1330,Z1330⟩,⟨(R u101 Z2317 101),(R Z6032 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),Z6944,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z804,Z4502,Z804,Z804⟩,⟨Z1509,Z5176,Z1509,Z1509⟩,⟨(R u104 Z2463 104),(R Z6314 u35 35),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3270,(R Z7080 u71 71),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3293,(R Z7126 u71 71),(R u65 Z20 65)⟩,⟨Z824,Z4710,Z824,Z824⟩,⟨Z1536,Z5227,Z1536,Z1536⟩,⟨(R u52 Z2554 52),Z6469,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3521,(R Z7298 u35 35),(R Z326 u5 5)⟩,⟨(R u21 Z1057 21),(R Z4806 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1653,Z5491,Z1653,Z1653⟩,⟨Z2794,(R (R Z6742 u4 4) u71 71),Z2794,Z2794⟩⟩,⟨⟨Z602,Z3874,Z7481,Z602⟩,⟨Z1214,(R Z4902 u8 8),Z1214,Z1214⟩,⟨(R u98 Z2163 98),Z5832,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2941 121),(R Z6873 u4 4),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z716,Z4194,(R Z7782 u35 35),Z716⟩,⟨(R u91 Z1388 91),Z5065,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,Z6094,Z2368,Z2368⟩,⟨Z3193,Z6991,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3309,(R Z7172 u71 71),(R u65 Z64 65)⟩,⟨Z909,(R Z4740 u8 8),Z909,Z909⟩,⟨Z1552,Z5324,Z1552,Z1552⟩,⟨Z2646,Z6522,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z434 65),Z3596,Z7347,(R u65 Z434 65)⟩,⟨Z1106,(R Z4832 u8 8),Z1106,Z1106⟩,⟨(R (R Z1815 u97 97) u100 100),Z5568,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2833,(R Z6764 u4 4),Z2833,Z2833⟩⟩,⟨⟨(R Z643 u5 5),Z3927,(R Z7533 u35 35),(R Z643 u5 5)⟩,⟨Z1237,Z4924,Z1237,Z1237⟩,⟨(R u44 (R u36 Z2228 36) 44),Z5871,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2976 121),(R Z6899 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z749,Z4278,Z7846,Z749⟩,⟨(R u91 Z1425 91),Z5090,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2404,(R Z6158 u71 71),Z2404,Z2404⟩,⟨Z3209,(R Z7037 u71 71),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3382,Z7200,(R Z139 u71 71)⟩,⟨Z934,(R Z4761 u8 8),Z934,Z934⟩,⟨(R u91 Z1591 91),Z5408,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 (R u36 Z2664 36) 52),Z6662,(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩⟩,⟨⟨Z489,Z3727,Z7391,Z489⟩,⟨Z1138,(R Z4854 u8 8),Z1138,Z1138⟩,⟨(R u37 Z1972 37),Z5648,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u52 Z2860 52),(R Z6790 u4 4),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z679,(R Z4034 u8 8),Z7641,Z679⟩,⟨Z1253,Z4964,Z1253,Z1253⟩,⟨(R u44 Z2246 44),(R (R Z5994 u4 4) u35 35),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z6926,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z781,Z4386,Z781,Z781⟩,⟨Z1496,Z5136,Z1496,Z1496⟩,⟨Z2434,Z6246,Z2434,Z2434⟩,⟨Z3257,(R Z7062 u71 71),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3458,(R Z7259 u35 35),(R (R Z268 u5 5) u8 8)⟩,⟨(R u52 Z1007 52),(R Z4784 u8 8),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1631,Z5443,Z1631,Z1631⟩,⟨Z2753,(R Z6717 u4 4),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z541 91),Z3814,(R Z7435 u35 35),(R u91 Z541 91)⟩,⟨(R u21 Z1164 21),(R Z4885 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u104 (R Z2061 u102 102) 104),Z5736,(R u104 (R Z2061 u102 102) 104),(R u104 (R Z2061 u102 102) 104)⟩,⟨Z2900,(R Z6827 u4 4),Z2900,Z2900⟩⟩,⟨⟨Z700,Z4118,Z7687,Z700⟩,⟨Z1352,Z5033,Z1352,Z1352⟩,⟨Z2329,Z6044,Z2329,Z2329⟩,⟨(R u121 Z3149 121),(R Z6950 u35 35),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z808,Z4526,Z808,Z808⟩,⟨Z1515,Z5187,Z1515,Z1515⟩,⟨(R u104 Z2470 104),Z6338,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3274,(R (R Z7086 u35 35) u71 71),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3279,(R Z7107 u71 71),(R u1 Z5 1)⟩,⟨Z813,Z4594,Z813,Z813⟩,⟨Z1524,Z5192,Z1524,Z1524⟩,⟨(R u104 Z2481 104),Z6354,(R u104 Z2481 104),(R u104 Z2481 104)⟩⟩,⟨⟨Z287,Z3471,Z7278,Z287⟩,⟨Z1027,(R Z4790 u8 8),Z1027,Z1027⟩,⟨Z1641,Z5456,Z1641,Z1641⟩,⟨(R Z2777 u38 38),(R Z6726 u4 4),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z554 91),Z3822,Z7443,(R u91 Z554 91)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4890 u8 8),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u121 Z2102 121),Z5750,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2930 121),(R Z6836 u4 4),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z705,Z4138,(R Z7704 u35 35),Z705⟩,⟨Z1358,Z5041,Z1358,Z1358⟩,⟨(R Z2350 u38 38),Z6056,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3172,(R Z6973 u35 35),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3298,(R (R Z7143 u35 35) u71 71),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4723,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1541,Z5234,Z1541,Z1541⟩,⟨Z2585,Z6486,Z2585,Z2585⟩⟩,⟨⟨(R u104 Z394 104),Z3546,(R Z7311 u35 35),(R u104 Z394 104)⟩,⟨Z1095,(R Z4814 u8 8),Z1095,Z1095⟩,⟨Z1658,Z5506,Z1658,Z1658⟩,⟨(R Z2804 u102 102),(R Z6748 u4 4),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z614 u108 108),Z3882,Z7506,(R Z614 u108 108)⟩,⟨(R Z1225 u8 8),Z4907,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2211,Z5849,Z2211,Z2211⟩,⟨Z2946,(R Z6882 u4 4),Z2946,Z2946⟩⟩,⟨⟨Z721,Z4218,(R Z7789 u35 35),Z721⟩,⟨(R u91 Z1393 91),Z5073,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2379 u102 102),(R Z6110 u71 71),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3198,(R Z7008 u35 35),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3315,Z7182,(R u65 Z69 65)⟩,⟨Z918,(R Z4747 u8 8),Z918,Z918⟩,⟨(R u27 Z1560 27),Z5366,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 (R u36 Z2653 36) 52),(R Z6578 u35 35),(R u52 (R u36 Z2653 36) 52),(R u52 (R u36 Z2653 36) 52)⟩⟩,⟨⟨Z455,Z3613,(R Z7364 u35 35),Z455⟩,⟨Z1111,(R Z4838 u8 8),Z1111,Z1111⟩,⟨(R u37 Z1883 37),Z5581,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2840,(R Z6773 u4 4),Z2840,Z2840⟩⟩,⟨⟨Z668,(R Z3982 u8 8),Z7554,Z668⟩,⟨Z1242,Z4934,Z1242,Z1242⟩,⟨(R u44 Z2233 44),(R (R Z5960 u4 4) u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2981 121),Z6906,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z760,Z4314,Z760,Z760⟩,⟨(R u91 Z1430 91),Z5104,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,Z6178,Z2414,Z2414⟩,⟨Z3233,(R (R Z7044 u35 35) u71 71),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z181,Z3413,(R Z7229 u35 35),Z181⟩,⟨(R u91 Z967 91),(R Z4768 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1603,Z5420,Z1603,Z1603⟩,⟨(R u37 Z2703 37),Z6678,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z499,Z3747,(R Z7402 u35 35),Z499⟩,⟨(R Z1143 u85 85),(R Z4869 u8 8),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5674,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2868,(R (R Z6797 u4 4) u35 35),Z2868,Z2868⟩⟩,⟨⟨Z684,Z4050,(R Z7658 u35 35),Z684⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4976,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6018 u4 4),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3103 u108 108) u116 116),Z6932,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z793,Z4418,Z793,Z793⟩,⟨Z1502,Z5146,Z1502,Z1502⟩,⟨(R u44 Z2441 44),Z6272,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3263,(R Z7068 u71 71),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3283,(R Z7115 u71 71),(R u1 Z10 1)⟩,⟨Z817,Z4634,Z817,Z817⟩,⟨Z1528,Z5201,Z1528,Z1528⟩,⟨(R u121 Z2523 121),Z6390,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z297 u102 102),Z3489,Z7285,(R Z297 u102 102)⟩,⟨(R Z1037 u116 116),(R Z4796 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1646,Z5462,Z1646,Z1646⟩,⟨Z2781,(R (R Z6731 u4 4) u71 71),Z2781,Z2781⟩⟩,⟨⟨Z560,Z3835,(R Z7459 u35 35),Z560⟩,⟨Z1202,(R Z4894 u8 8),Z1202,Z1202⟩,⟨(R u44 Z2130 44),Z5790,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2934 121),(R (R Z6851 u4 4) u35 35),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z709,Z4158,Z7722,Z709⟩,⟨(R u91 Z1380 91),Z5052,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2355 u38 38),(R Z6068 u35 35),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3178,Z6980,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3302,(R Z7161 u71 71),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z878 u85 85),(R Z4733 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1545,Z5282,Z1545,Z1545⟩,⟨Z2594,Z6491,Z2594,Z2594⟩⟩,⟨⟨(R u104 Z398 104),Z3563,(R Z7334 u35 35),(R u104 Z398 104)⟩,⟨(R u21 Z1099 21),(R Z4820 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z5519,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2811,(R Z6753 u4 4),Z2811,Z2811⟩⟩,⟨⟨Z618,Z3887,Z7511,Z618⟩,⟨Z1230,Z4913,Z1230,Z1230⟩,⟨(R Z2220 u108 108),Z5853,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2951 57),(R Z6886 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z728,Z4238,(R Z7796 u35 35),Z728⟩,⟨(R u27 Z1400 27),Z5081,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,(R Z6126 u71 71),Z2388,Z2388⟩,⟨Z3202,Z7026,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3339,Z7187,(R u1 Z99 1)⟩,⟨Z925,(R Z4751 u8 8),Z925,Z925⟩,⟨(R u27 Z1571 27),Z5399,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 (R u36 Z2657 36) 52),(R Z6589 u35 35),(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩⟩,⟨⟨Z480,Z3619,(R Z7369 u35 35),Z480⟩,⟨Z1115,(R Z4844 u8 8),Z1115,Z1115⟩,⟨(R u101 Z1896 101),Z5594,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2853,(R Z6778 u4 4),Z2853,Z2853⟩⟩,⟨⟨Z672,(R Z3998 u8 8),Z7559,Z672⟩,⟨Z1246,Z4952,Z1246,Z1246⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z5968 u4 4),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6914,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z772 u71 71),Z4354,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1470,Z5115,Z1470,Z1470⟩,⟨Z2420,Z6214,Z2420,Z2420⟩,⟨Z3239,(R Z7051 u71 71),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3434,Z7236,(R Z190 u100 100)⟩,⟨(R u91 Z977 91),(R Z4775 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1621,Z5428,Z1621,Z1621⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6702,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z506,Z3754,Z7423,Z506⟩,⟨Z1147,(R Z4875 u8 8),Z1147,Z1147⟩,⟨(R u104 Z2045 104),Z5703,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u52 Z2877 52),(R Z6804 u4 4),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z688,Z4074,Z7676,Z688⟩,⟨Z1324,Z5021,Z1324,Z1324⟩,⟨(R u101 Z2311 101),(R Z6024 u4 4),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),Z6940,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4478,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1506,Z5171,Z1506,Z1506⟩,⟨(R u44 Z2448 44),Z6304,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3267,(R Z7076 u71 71),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3290,(R Z7122 u71 71),(R u1 Z17 1)⟩,⟨Z821,Z4662,Z821,Z821⟩,⟨Z1533,Z5215,Z1533,Z1533⟩,⟨(R Z2537 u97 97),Z6452,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3496,Z7293,(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1041 u116 116),(R Z4802 u8 8),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1650,Z5481,Z1650,Z1650⟩,⟨Z2788,(R (R Z6736 u4 4) u71 71),Z2788,Z2788⟩⟩,⟨⟨Z592,Z3866,Z7477,Z592⟩,⟨Z1208,(R Z4899 u8 8),Z1208,Z1208⟩,⟨(R u98 Z2160 98),Z5815,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2938 121),(R Z6869 u4 4),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z713,Z4182,Z7730,Z713⟩,⟨(R u91 Z1384 91),Z5059,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2362,Z6084,Z2362,Z2362⟩,⟨Z3186,Z6987,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3306,(R Z7166 u71 71),(R u1 Z43 1)⟩,⟨Z905,(R Z4737 u8 8),Z905,Z905⟩,⟨Z1549,Z5316,Z1549,Z1549⟩,⟨(R Z2642 u116 116),Z6512,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3572,Z7341,(R u1 Z408 1)⟩,⟨(R u21 Z1103 21),(R Z4824 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z1812 u97 97) u100 100),Z5538,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2829,(R Z6761 u4 4),Z2829,Z2829⟩⟩,⟨⟨(R Z639 u5 5),Z3899,Z7519,(R Z639 u5 5)⟩,⟨Z1234,Z4920,Z1234,Z1234⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5865,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2973 121),(R Z6895 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z735,Z4254,Z7840,Z735⟩,⟨(R u91 Z1422 91),Z5085,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2398,(R Z6146 u71 71),Z2398,Z2398⟩,⟨Z3206,Z7034,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3376,Z7196,(R u65 Z118 65)⟩,⟨Z931,(R Z4757 u8 8),Z931,Z931⟩,⟨(R u91 Z1585 91),Z5403,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 (R u36 Z2661 36) 52),(R Z6598 u35 35),(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩⟩,⟨⟨Z485,Z3666,Z7387,Z485⟩,⟨Z1135,(R Z4848 u8 8),Z1135,Z1135⟩,⟨(R u101 Z1903 101),Z5606,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2857,(R (R Z6784 u4 4) u35 35),Z2857,Z2857⟩⟩,⟨⟨Z676,(R Z4018 u8 8),Z7637,Z676⟩,⟨Z1250,Z4960,Z1250,Z1250⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z5982 u4 4),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6920,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z777,Z4370,Z777,Z777⟩,⟨Z1489,Z5129,Z1489,Z1489⟩,⟨Z2431,Z6228,Z2431,Z2431⟩,⟨Z3247,(R Z7056 u71 71),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3446,Z7245,(R u101 (R u65 Z227 65) 101)⟩,⟨Z985,(R Z4781 u8 8),Z985,Z985⟩,⟨Z1628,Z5432,Z1628,Z1628⟩,⟨(R u101 Z2738 101),(R Z6714 u4 4),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z512,Z3810,Z7431,Z512⟩,⟨Z1158,(R Z4880 u8 8),Z1158,Z1158⟩,⟨(R u104 (R (R Z2058 u100 100) u102 102) 104),Z5731,(R u104 (R (R Z2058 u100 100) u102 102) 104),(R u104 (R (R Z2058 u100 100) u102 102) 104)⟩,⟨(R u104 Z2893 104),(R Z6823 u4 4),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z694,Z4106,Z7681,Z694⟩,⟨Z1344,Z5026,Z1344,Z1344⟩,⟨(R u101 Z2320 101),Z6038,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),Z6945,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z805,Z4506,Z805,Z805⟩,⟨Z1510,Z5177,Z1510,Z1510⟩,⟨Z2464,Z6326,Z2464,Z2464⟩,⟨Z3271,(R Z7081 u71 71),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3294,(R Z7127 u71 71),(R u65 Z21 65)⟩,⟨Z826,Z4711,Z826,Z826⟩,⟨Z1537,Z5228,Z1537,Z1537⟩,⟨(R u98 Z2573 98),Z6471,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z390,Z3522,Z7301,Z390⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4807 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1654,Z5492,Z1654,Z1654⟩,⟨Z2797,(R (R Z6743 u4 4) u71 71),Z2797,Z2797⟩⟩,⟨⟨Z603,Z3875,Z7486,Z603⟩,⟨Z1216,(R Z4903 u8 8),Z1216,Z1216⟩,⟨(R Z2166 u108 108),Z5837,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2942 121),(R Z6875 u4 4),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z717,Z4198,(R Z7784 u35 35),Z717⟩,⟨(R u91 Z1389 91),Z5066,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z6096,Z2371,Z2371⟩,⟨Z3194,(R Z7003 u35 35),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3310,Z7173,(R u98 (R u65 Z65 65) 98)⟩,⟨Z911,(R Z4742 u8 8),Z911,Z911⟩,⟨Z1553,Z5333,Z1553,Z1553⟩,⟨(R u52 Z2648 52),Z6524,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3598,Z7348,(R u65 Z437 65)⟩,⟨Z1107,(R Z4833 u8 8),Z1107,Z1107⟩,⟨(R Z1817 u97 97),Z5569,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2834,(R Z6765 u4 4),Z2834,Z2834⟩⟩,⟨⟨(R Z644 u5 5),Z3931,(R Z7534 u35 35),(R Z644 u5 5)⟩,⟨Z1238,Z4926,Z1238,Z1238⟩,⟨(R u44 Z2229 44),Z5872,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2977 121),(R Z6900 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z750,Z4286,Z7847,Z750⟩,⟨(R u91 Z1426 91),Z5091,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,(R Z6160 u71 71),Z2406,Z2406⟩,⟨Z3210,(R Z7038 u71 71),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z172,Z3384,Z7201,Z172⟩,⟨Z935,(R Z4763 u8 8),Z935,Z935⟩,⟨(R u91 Z1592 91),Z5409,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2665 52),Z6666,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z492,Z3742,Z7395,Z492⟩,⟨Z1139,(R Z4855 u8 8),Z1139,Z1139⟩,⟨(R u37 Z1973 37),Z5649,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2861,(R Z6791 u4 4),Z2861,Z2861⟩⟩,⟨⟨Z680,(R Z4038 u8 8),Z7642,Z680⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4965,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,(R (R Z5996 u4 4) u35 35),Z2276,Z2276⟩,⟨(R (R Z3099 u108 108) u116 116),Z6927,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z783,Z4394,Z783,Z783⟩,⟨(R Z1498 u85 85),Z5137,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2435,Z6248,Z2435,Z2435⟩,⟨Z3258,(R Z7063 u71 71),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3463,(R Z7260 u35 35),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1016,(R Z4785 u8 8),Z1016,Z1016⟩,⟨Z1632,Z5447,Z1632,Z1632⟩,⟨Z2764,(R Z6719 u4 4),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z544 91),Z3816,Z7438,(R u91 Z544 91)⟩,⟨Z1181,(R Z4886 u8 8),Z1181,Z1181⟩,⟨(R u104 (R (R Z2063 u100 100) u102 102) 104),Z5737,(R u104 (R (R Z2063 u100 100) u102 102) 104),(R u104 (R (R Z2063 u100 100) u102 102) 104)⟩,⟨(R u104 Z2901 104),(R Z6828 u4 4),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z701,Z4122,(R Z7699 u35 35),Z701⟩,⟨Z1354,Z5036,Z1354,Z1354⟩,⟨Z2341,Z6046,Z2341,Z2341⟩,⟨(R u121 Z3150 121),Z6953,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z809,Z4538,Z809,Z809⟩,⟨Z1516,Z5188,Z1516,Z1516⟩,⟨Z2471,Z6340,Z2471,Z2471⟩,⟨Z3275,(R Z7089 u71 71),Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3280,(R (R Z7109 u35 35) u71 71),(R u1 Z6 1)⟩,⟨Z814,Z4610,Z814,Z814⟩,⟨Z1525,Z5194,Z1525,Z1525⟩,⟨(R Z2484 u108 108),Z6356,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨Z294,Z3472,Z7280,Z294⟩,⟨Z1029,(R Z4793 u8 8),Z1029,Z1029⟩,⟨Z1642,Z5457,Z1642,Z1642⟩,⟨(R Z2778 u38 38),(R Z6728 u4 4),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3823,(R Z7455 u35 35),(R u91 Z555 91)⟩,⟨(R Z1199 u71 71),(R Z4891 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u121 Z2106 121),Z5751,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),(R Z6837 u4 4),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z706,Z4142,Z7718,Z706⟩,⟨(R u27 Z1377 27),Z5043,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2351 u38 38),Z6058,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3173,Z6976,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3299,(R (R Z7144 u35 35) u71 71),(R u65 Z28 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4726,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1542,Z5251,Z1542,Z1542⟩,⟨(R u98 Z2586 98),Z6488,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u104 Z395 104),Z3548,Z7318,(R u104 Z395 104)⟩,⟨(R u21 Z1096 21),(R Z4815 u8 8),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u98 Z1758 98),Z5507,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2805 u102 102),(R Z6749 u4 4),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z615 u108 108),Z3883,Z7507,(R Z615 u108 108)⟩,⟨(R Z1227 u8 8),Z4908,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2214,Z5850,Z2214,Z2214⟩,⟨(R u57 Z2947 57),(R Z6883 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z723,Z4222,(R Z7790 u35 35),Z723⟩,⟨(R u27 Z1395 27),Z5074,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2380 u102 102),(R Z6112 u71 71),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3199,Z7022,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3316,Z7183,(R u98 (R u65 Z70 65) 98)⟩,⟨Z920,(R Z4748 u8 8),Z920,Z920⟩,⟨(R u27 Z1564 27),Z5383,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2654 52),(R Z6580 u35 35),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z459,Z3614,(R Z7365 u35 35),Z459⟩,⟨Z1112,(R Z4840 u8 8),Z1112,Z1112⟩,⟨(R u37 Z1885 37),Z5584,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2841,(R Z6774 u4 4),Z2841,Z2841⟩⟩,⟨⟨Z669,(R Z3986 u8 8),Z7555,Z669⟩,⟨Z1243,Z4937,Z1243,Z1243⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z5962 u4 4),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2982 121),(R Z6908 u35 35),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z763,Z4322,Z763,Z763⟩,⟨Z1447,Z5106,Z1447,Z1447⟩,⟨Z2415,Z6188,Z2415,Z2415⟩,⟨Z3234,(R Z7047 u71 71),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z184,Z3415,Z7232,Z184⟩,⟨(R u91 Z970 91),(R Z4769 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1606,Z5424,Z1606,Z1606⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6686,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z500,Z3749,Z7405,Z500⟩,⟨(R Z1144 u85 85),(R Z4871 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1995 101),Z5675,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u52 Z2870 52),(R Z6800 u4 4),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z685,Z4054,(R Z7659 u35 35),Z685⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4987,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6019 u4 4),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3106 57),Z6934,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z796,Z4442,Z796,Z796⟩,⟨Z1503,Z5159,Z1503,Z1503⟩,⟨(R u44 Z2442 44),Z6276,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3264,(R Z7070 u71 71),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3284,(R Z7116 u71 71),(R u1 Z11 1)⟩,⟨Z818,Z4638,Z818,Z818⟩,⟨Z1529,Z5204,Z1529,Z1529⟩,⟨(R u121 Z2525 121),Z6394,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z298 u102 102),Z3491,Z7290,(R Z298 u102 102)⟩,⟨(R Z1038 u116 116),(R Z4797 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1647,Z5463,Z1647,Z1647⟩,⟨Z2783,(R (R Z6732 u4 4) u71 71),Z2783,Z2783⟩⟩,⟨⟨Z565,Z3841,(R Z7460 u35 35),Z565⟩,⟨Z1203,(R Z4895 u8 8),Z1203,Z1203⟩,⟨(R u98 Z2148 98),Z5793,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2935 121),(R (R Z6853 u4 4) u35 35),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z710,Z4162,Z7724,Z710⟩,⟨(R u91 Z1381 91),Z5053,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2356,Z6078,Z2356,Z2356⟩,⟨Z3180,Z6981,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z35,Z3303,(R Z7162 u71 71),Z35⟩,⟨Z883,(R Z4734 u8 8),Z883,Z883⟩,⟨Z1546,Z5292,Z1546,Z1546⟩,⟨Z2632,Z6492,Z2632,Z2632⟩⟩,⟨⟨(R u104 Z399 104),Z3564,Z7337,(R u104 Z399 104)⟩,⟨(R u21 Z1100 21),(R Z4821 u8 8),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z5521,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2815,(R (R Z6755 u4 4) u35 35),Z2815,Z2815⟩⟩,⟨⟨Z621,Z3888,(R Z7513 u35 35),Z621⟩,⟨Z1231,Z4914,Z1231,Z1231⟩,⟨(R Z2221 u108 108),Z5854,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2952 57),(R Z6887 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z729,Z4242,Z7834,Z729⟩,⟨(R u27 Z1401 27),Z5082,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R Z6128 u71 71),Z2389,Z2389⟩,⟨Z3203,Z7028,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,Z7190,(R u1 Z100 1)⟩,⟨Z927,(R Z4752 u8 8),Z927,Z927⟩,⟨(R u27 Z1572 27),Z5400,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2658 52),(R Z6590 u35 35),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z481,Z3620,Z7383,Z481⟩,⟨Z1132,(R Z4845 u8 8),Z1132,Z1132⟩,⟨(R u101 Z1897 101),Z5596,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2854,(R Z6779 u4 4),Z2854,Z2854⟩⟩,⟨⟨Z673,(R Z4002 u8 8),Z7565,Z673⟩,⟨Z1247,Z4955,Z1247,Z1247⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z5970 u4 4),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6915,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z774 u71 71),Z4358,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1476,Z5116,Z1476,Z1476⟩,⟨Z2427,Z6222,Z2427,Z2427⟩,⟨Z3240,(R Z7052 u71 71),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3441,Z7237,(R Z191 u100 100)⟩,⟨(R u91 Z979 91),(R Z4776 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1622,Z5429,Z1622,Z1622⟩,⟨(R u101 Z2729 101),Z6706,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z507,Z3756,(R Z7425 u35 35),Z507⟩,⟨Z1148,(R Z4876 u8 8),Z1148,Z1148⟩,⟨(R u104 Z2046 104),Z5705,(R u104 Z2046 104),(R u104 Z2046 104)⟩,⟨Z2887,(R Z6805 u4 4),Z2887,Z2887⟩⟩,⟨⟨Z689,Z4078,Z7677,Z689⟩,⟨Z1328,Z5022,Z1328,Z1328⟩,⟨(R u101 Z2313 101),(R Z6026 u4 4),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),Z6941,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4486,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1507,Z5174,Z1507,Z1507⟩,⟨Z2451,Z6306,Z2451,Z2451⟩,⟨Z3268,(R Z7077 u71 71),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3291,(R Z7123 u71 71),(R (R u1 Z18 1) u5 5)⟩,⟨Z822,Z4666,Z822,Z822⟩,⟨Z1534,Z5221,Z1534,Z1534⟩,⟨Z2541,(R Z6458 u35 35),Z2541,Z2541⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3517,Z7295,(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1044 21),(R Z4804 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1651,Z5487,Z1651,Z1651⟩,⟨Z2790,(R (R Z6737 u4 4) u71 71),Z2790,Z2790⟩⟩,⟨⟨Z593,Z3868,Z7478,Z593⟩,⟨Z1210,(R Z4900 u8 8),Z1210,Z1210⟩,⟨(R u98 Z2161 98),Z5818,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2939 121),(R Z6871 u4 4),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z714,Z4186,Z7731,Z714⟩,⟨(R u91 Z1385 91),Z5060,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2365,Z6090,Z2365,Z2365⟩,⟨Z3187,Z6989,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3307,(R Z7170 u71 71),(R u65 Z62 65)⟩,⟨Z906,(R Z4738 u8 8),Z906,Z906⟩,⟨Z1550,Z5320,Z1550,Z1550⟩,⟨(R Z2644 u116 116),Z6514,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3575,Z7342,(R u1 Z411 1)⟩,⟨(R u21 Z1104 21),(R Z4826 u8 8),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5539,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2830,(R Z6762 u4 4),Z2830,Z2830⟩⟩,⟨⟨(R Z640 u5 5),Z3903,Z7520,(R Z640 u5 5)⟩,⟨Z1235,Z4921,Z1235,Z1235⟩,⟨(R u44 Z2226 44),Z5869,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2974 121),(R Z6896 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z738,Z4258,Z7841,Z738⟩,⟨(R u91 Z1423 91),Z5086,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,(R Z6148 u71 71),Z2401,Z2401⟩,⟨Z3207,Z7035,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3378,Z7197,(R u65 Z129 65)⟩,⟨Z932,(R Z4759 u8 8),Z932,Z932⟩,⟨(R u91 Z1586 91),Z5404,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2662 52),(R Z6600 u35 35),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z486,Z3668,Z7389,Z486⟩,⟨Z1136,(R Z4852 u8 8),Z1136,Z1136⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5636,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2858,(R Z6787 u4 4),Z2858,Z2858⟩⟩,⟨⟨Z677,(R Z4022 u8 8),Z7638,Z677⟩,⟨Z1251,Z4962,Z1251,Z1251⟩,⟨(R u44 Z2242 44),(R Z5984 u4 4),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6921,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z778,Z4374,Z778,Z778⟩,⟨(R Z1494 u85 85),Z5131,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2432,Z6230,Z2432,Z2432⟩,⟨Z3251,(R Z7057 u71 71),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3447,Z7246,(R u101 (R u65 Z238 65) 101)⟩,⟨Z989,(R Z4782 u8 8),Z989,Z989⟩,⟨Z1629,Z5436,Z1629,Z1629⟩,⟨(R u101 Z2740 101),(R Z6715 u4 4),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3811,Z7432,(R u27 Z518 27)⟩,⟨(R u21 Z1160 21),(R Z4882 u8 8),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u104 (R (R Z2059 u100 100) u102 102) 104),Z5734,(R u104 (R (R Z2059 u100 100) u102 102) 104),(R u104 (R (R Z2059 u100 100) u102 102) 104)⟩,⟨(R u104 Z2895 104),(R Z6824 u4 4),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z698,Z4110,Z7685,Z698⟩,⟨Z1345,Z5029,Z1345,Z1345⟩,⟨(R u101 Z2322 101),Z6040,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),Z6947,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z806,Z4518,Z806,Z806⟩,⟨Z1511,Z5180,Z1511,Z1511⟩,⟨Z2465,Z6328,Z2465,Z2465⟩,⟨Z3272,(R Z7083 u71 71),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3295,(R (R Z7139 u35 35) u71 71),(R u65 Z22 65)⟩,⟨Z827,Z4714,Z827,Z827⟩,⟨Z1538,Z5230,Z1538,Z1538⟩,⟨Z2574,Z6472,Z2574,Z2574⟩⟩,⟨⟨Z391,Z3524,Z7304,Z391⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4809 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1655,Z5493,Z1655,Z1655⟩,⟨(R Z2800 u102 102),(R (R Z6745 u4 4) u71 71),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z605,Z3879,Z7487,Z605⟩,⟨Z1219,Z4904,Z1219,Z1219⟩,⟨Z2170,Z5844,Z2170,Z2170⟩,⟨(R u121 Z2943 121),(R Z6876 u4 4),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z718,Z4202,(R Z7785 u35 35),Z718⟩,⟨(R u91 Z1390 91),Z5069,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,Z6098,Z2374,Z2374⟩,⟨Z3195,(R Z7004 u35 35),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3312,Z7176,(R u65 Z66 65)⟩,⟨Z913,(R Z4743 u8 8),Z913,Z913⟩,⟨(R u27 Z1554 27),Z5334,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 (R u36 Z2650 36) 52),Z6526,(R u52 (R u36 Z2650 36) 52),(R u52 (R u36 Z2650 36) 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3602,Z7350,(R u65 Z441 65)⟩,⟨Z1108,(R Z4834 u8 8),Z1108,Z1108⟩,⟨(R u37 Z1879 37),Z5572,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2836,(R Z6767 u4 4),Z2836,Z2836⟩⟩,⟨⟨Z647,(R Z3974 u8 8),(R Z7536 u35 35),Z647⟩,⟨Z1239,Z4928,Z1239,Z1239⟩,⟨(R u44 Z2230 44),(R Z5954 u4 4),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2978 121),Z6901,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z751,Z4298,Z7848,Z751⟩,⟨(R u91 Z1427 91),Z5099,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,(R Z6162 u71 71),Z2409,Z2409⟩,⟨Z3211,(R Z7039 u71 71),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z173,Z3386,(R Z7206 u35 35),Z173⟩,⟨Z936,(R Z4764 u8 8),Z936,Z936⟩,⟨(R u91 Z1596 91),Z5412,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 (R u36 Z2666 36) 52),Z6668,(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩⟩,⟨⟨Z496,Z3743,Z7396,Z496⟩,⟨Z1140,(R Z4856 u8 8),Z1140,Z1140⟩,⟨(R u37 Z1974 37),Z5656,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2863,(R Z6792 u4 4),Z2863,Z2863⟩⟩,⟨⟨Z681,(R Z4042 u8 8),(R Z7654 u35 35),Z681⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4968,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),(R Z6006 u4 4),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3100 u116 116),Z6929,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z784,Z4406,Z784,Z784⟩,⟨(R Z1499 u85 85),Z5141,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2436 44),Z6250,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3259,(R Z7065 u71 71),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3465,(R Z7262 u35 35),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1018,(R Z4786 u8 8),Z1018,Z1018⟩,⟨Z1634,Z5450,Z1634,Z1634⟩,⟨Z2768,(R Z6720 u4 4),Z2768,Z2768⟩⟩,⟨⟨(R u91 Z546 91),Z3817,Z7439,(R u91 Z546 91)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4887 u8 8),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u121 Z2093 121),Z5747,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u104 Z2905 104),(R (R Z6830 u4 4) u35 35),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z702,Z4126,(R Z7700 u35 35),Z702⟩,⟨Z1355,Z5037,Z1355,Z1355⟩,⟨Z2342,Z6053,Z2342,Z2342⟩,⟨Z3155,Z6956,Z3155,Z3155⟩⟩,⟨⟨Z810,Z4542,Z810,Z810⟩,⟨Z1518,Z5189,Z1518,Z1518⟩,⟨(R u104 Z2475 104),Z6342,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3276,(R Z7090 u71 71),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3281,(R Z7112 u71 71),(R u1 Z7 1)⟩,⟨Z815,Z4614,Z815,Z815⟩,⟨Z1526,Z5197,Z1526,Z1526⟩,⟨(R u121 Z2516 121),Z6358,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z295 u102 102),Z3475,Z7281,(R Z295 u102 102)⟩,⟨Z1032,(R Z4794 u8 8),Z1032,Z1032⟩,⟨Z1643,Z5459,Z1643,Z1643⟩,⟨(R Z2779 u38 38),(R Z6729 u4 4),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z557 91),Z3824,(R Z7456 u35 35),(R u91 Z557 91)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4892 u8 8),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R Z2112 u97 97),Z5752,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2932 121),(R Z6838 u4 4),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z707,Z4146,Z7720,Z707⟩,⟨(R u91 Z1378 91),Z5046,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2353 u38 38),Z6060,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3174,Z6977,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3300,(R Z7158 u71 71),(R u65 Z29 65)⟩,⟨(R u65 Z859 65),Z4727,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1543,Z5261,Z1543,Z1543⟩,⟨(R u98 Z2587 98),Z6489,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z396,Z3550,Z7319,Z396⟩,⟨(R u21 Z1097 21),(R Z4818 u8 8),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z5508,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2806,(R Z6750 u4 4),Z2806,Z2806⟩⟩,⟨⟨(R Z616 u108 108),Z3885,Z7509,(R Z616 u108 108)⟩,⟨Z1228,Z4910,Z1228,Z1228⟩,⟨(R Z2217 u108 108),Z5851,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2949 57),(R Z6884 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z724,Z4226,(R Z7794 u35 35),Z724⟩,⟨(R u27 Z1397 27),Z5077,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2381 u102 102),(R Z6122 u71 71),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3200,Z7024,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3317,Z7185,(R u98 (R u65 Z71 65) 98)⟩,⟨Z922,(R Z4749 u8 8),Z922,Z922⟩,⟨(R u27 Z1565 27),Z5388,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 (R u36 Z2655 36) 52),(R Z6582 u35 35),(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩⟩,⟨⟨Z471,Z3615,(R Z7367 u35 35),Z471⟩,⟨Z1113,(R Z4842 u8 8),Z1113,Z1113⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5587,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2843,(R Z6776 u4 4),Z2843,Z2843⟩⟩,⟨⟨Z670,(R Z3990 u8 8),Z7556,Z670⟩,⟨Z1244,Z4945,Z1244,Z1244⟩,⟨(R u44 Z2235 44),(R Z5964 u4 4),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6911,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z766,Z4326,Z766,Z766⟩,⟨(R u21 Z1455 21),Z5108,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2416,Z6190,Z2416,Z2416⟩,⟨Z3236,(R Z7048 u71 71),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z188,Z3417,Z7233,Z188⟩,⟨(R u91 Z971 91),(R Z4770 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1614,Z5426,Z1614,Z1614⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6688,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z501,Z3750,Z7408,Z501⟩,⟨(R Z1145 u85 85),(R Z4872 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1996 101),Z5677,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u52 Z2872 52),(R Z6801 u4 4),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z686,Z4062,Z7673,Z686⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5005,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6020 u4 4),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3112 57),Z6935,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4462,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1504,Z5165,Z1504,Z1504⟩,⟨Z2445,Z6282,Z2445,Z2445⟩,⟨Z3265,(R Z7071 u71 71),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3285,(R Z7117 u71 71),(R u1 Z15 1)⟩,⟨Z819,Z4642,Z819,Z819⟩,⟨Z1530,Z5208,Z1530,Z1530⟩,⟨(R u121 Z2529 121),Z6398,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z320,Z3493,Z7291,Z320⟩,⟨(R Z1039 u116 116),(R Z4799 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1648,Z5474,Z1648,Z1648⟩,⟨Z2784,(R (R Z6733 u4 4) u71 71),Z2784,Z2784⟩⟩,⟨⟨(R u44 Z578 44),Z3854,Z7474,(R u44 Z578 44)⟩,⟨Z1205,(R Z4897 u8 8),Z1205,Z1205⟩,⟨Z2150,Z5799,Z2150,Z2150⟩,⟨(R u121 Z2936 121),(R (R Z6854 u4 4) u35 35),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z711,Z4174,Z7725,Z711⟩,⟨(R u91 Z1382 91),Z5055,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2358,Z6080,Z2358,Z2358⟩,⟨Z3181,(R Z6983 u35 35),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3304,(R Z7164 u71 71),(R u1 Z40 1)⟩,⟨Z901,(R Z4735 u8 8),Z901,Z901⟩,⟨Z1547,Z5295,Z1547,Z1547⟩,⟨Z2639,(R Z6498 u35 35),Z2639,Z2639⟩⟩,⟨⟨(R Z400 u71 71),Z3566,Z7338,(R Z400 u71 71)⟩,⟨(R u21 Z1101 21),(R Z4822 u8 8),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5530,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2827,(R Z6758 u4 4),Z2827,Z2827⟩⟩,⟨⟨Z622,Z3891,Z7516,Z622⟩,⟨Z1232,Z4917,Z1232,Z1232⟩,⟨Z2222,Z5857,Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R Z6889 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z732,Z4246,Z7835,Z732⟩,⟨(R u27 Z1404 27),Z5083,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2390,(R (R Z6134 u35 35) u71 71),Z2390,Z2390⟩,⟨Z3204,Z7029,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,Z7191,(R u65 Z116 65)⟩,⟨Z929,(R Z4753 u8 8),Z929,Z929⟩,⟨(R u91 Z1580 91),Z5401,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 (R u36 Z2659 36) 52),(R Z6594 u35 35),(R u52 (R u36 Z2659 36) 52),(R u52 (R u36 Z2659 36) 52)⟩⟩,⟨⟨Z482,Z3661,Z7385,Z482⟩,⟨Z1133,(R Z4846 u8 8),Z1133,Z1133⟩,⟨(R u101 Z1901 101),Z5601,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2855,(R Z6781 u4 4),Z2855,Z2855⟩⟩,⟨⟨Z674,(R Z4006 u8 8),Z7566,Z674⟩,⟨Z1248,Z4957,Z1248,Z1248⟩,⟨(R u44 Z2239 44),(R Z5972 u4 4),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6916,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4362,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1477,Z5125,Z1477,Z1477⟩,⟨Z2429,Z6224,Z2429,Z2429⟩,⟨Z3241,(R Z7053 u71 71),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3443,Z7242,(R Z192 u100 100)⟩,⟨(R u91 Z980 91),(R Z4777 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1623,Z5430,Z1623,Z1623⟩,⟨(R u101 Z2732 101),Z6712,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z509,Z3757,Z7428,Z509⟩,⟨(R u21 Z1151 21),(R Z4878 u8 8),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u104 Z2047 104),Z5725,(R u104 Z2047 104),(R u104 Z2047 104)⟩,⟨(R u104 Z2888 104),(R Z6818 u4 4),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z690,Z4090,Z7679,Z690⟩,⟨Z1329,Z5023,Z1329,Z1329⟩,⟨(R u101 Z2316 101),(R Z6030 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),Z6943,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4498,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1508,Z5175,Z1508,Z1508⟩,⟨(R u44 Z2454 44),Z6308,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3269,(R Z7079 u71 71),Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3292,(R Z7125 u71 71),(R u65 Z19 65)⟩,⟨Z823,Z4670,Z823,Z823⟩,⟨Z1535,Z5224,Z1535,Z1535⟩,⟨(R u52 Z2542 52),(R Z6460 u35 35),(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3519,Z7296,(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1051 21),(R Z4805 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1652,Z5490,Z1652,Z1652⟩,⟨Z2792,(R (R (R Z6739 u4 4) u35 35) u71 71),Z2792,Z2792⟩⟩,⟨⟨Z596,Z3873,Z7480,Z596⟩,⟨Z1212,(R Z4901 u8 8),Z1212,Z1212⟩,⟨Z2162,Z5820,Z2162,Z2162⟩,⟨(R u121 Z2940 121),(R Z6872 u4 4),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z715,Z4190,Z7732,Z715⟩,⟨(R u91 Z1387 91),Z5061,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,Z6092,Z2367,Z2367⟩,⟨Z3188,Z6990,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3308,(R Z7171 u71 71),(R u65 Z63 65)⟩,⟨Z908,(R Z4739 u8 8),Z908,Z908⟩,⟨Z1551,Z5323,Z1551,Z1551⟩,⟨(R Z2645 u116 116),Z6516,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3589,(R Z7344 u35 35),(R u1 Z415 1)⟩,⟨(R u21 Z1105 21),(R Z4827 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5540,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2831,(R Z6763 u4 4),Z2831,Z2831⟩⟩,⟨⟨(R Z642 u5 5),Z3915,Z7521,(R Z642 u5 5)⟩,⟨Z1236,Z4922,Z1236,Z1236⟩,⟨(R u44 Z2227 44),Z5870,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2975 121),(R Z6898 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z739,Z4270,Z7842,Z739⟩,⟨(R u91 Z1424 91),Z5088,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2403,(R Z6150 u71 71),Z2403,Z2403⟩,⟨Z3208,Z7036,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3380,Z7199,(R u65 Z130 65)⟩,⟨Z933,(R Z4760 u8 8),Z933,Z933⟩,⟨(R u91 Z1590 91),Z5405,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 (R u36 Z2663 36) 52),Z6656,(R u52 (R u36 Z2663 36) 52),(R u52 (R u36 Z2663 36) 52)⟩⟩,⟨⟨Z488,Z3670,Z7390,Z488⟩,⟨Z1137,(R Z4853 u8 8),Z1137,Z1137⟩,⟨Z1958,Z5647,Z1958,Z1958⟩,⟨Z2859,(R Z6788 u4 4),Z2859,Z2859⟩⟩,⟨⟨Z678,(R Z4026 u8 8),Z7640,Z678⟩,⟨Z1252,Z4963,Z1252,Z1252⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z5986 u4 4),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z3052,(R Z6923 u35 35),Z3052,Z3052⟩⟩,⟨⟨Z780,Z4378,Z780,Z780⟩,⟨(R Z1495 u85 85),Z5135,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2433,Z6234,Z2433,Z2433⟩,⟨Z3253,(R (R Z7059 u35 35) u71 71),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z247,Z3449,Z7247,Z247⟩,⟨(R u52 Z1002 52),(R Z4783 u8 8),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1630,Z5441,Z1630,Z1630⟩,⟨(R Z2748 u85 85),(R Z6716 u4 4),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u27 Z522 27),Z3813,Z7433,(R u27 Z522 27)⟩,⟨(R u21 Z1162 21),(R Z4883 u8 8),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u104 (R (R Z2060 u100 100) u102 102) 104),Z5735,(R u104 (R (R Z2060 u100 100) u102 102) 104),(R u104 (R (R Z2060 u100 100) u102 102) 104)⟩,⟨(R u104 Z2899 104),(R Z6826 u4 4),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z699,Z4114,Z7686,Z699⟩,⟨Z1350,Z5032,Z1350,Z1350⟩,⟨Z2325,Z6042,Z2325,Z2325⟩,⟨(R u121 Z3144 121),Z6948,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z807,Z4522,Z807,Z807⟩,⟨Z1513,Z5184,Z1513,Z1513⟩,⟨(R u104 Z2469 104),Z6332,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3273,(R Z7084 u71 71),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3296,(R (R Z7140 u35 35) u71 71),(R u65 Z24 65)⟩,⟨Z828,Z4718,Z828,Z828⟩,⟨Z1539,Z5231,Z1539,Z1539⟩,⟨(R u98 Z2577 98),Z6482,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u104 Z392 104),Z3525,Z7305,(R u104 Z392 104)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4810 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1656,Z5503,Z1656,Z1656⟩,⟨(R Z2802 u102 102),(R (R Z6746 u4 4) u71 71),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z608,Z3880,Z7501,Z608⟩,⟨(R Z1222 u8 8),Z4905,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2171 44),Z5847,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2944 121),(R Z6877 u4 4),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z719,Z4206,(R Z7786 u35 35),Z719⟩,⟨(R u91 Z1391 91),Z5070,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2376 u102 102),(R Z6102 u71 71),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3196,(R Z7006 u35 35),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3313,Z7177,(R u65 Z67 65)⟩,⟨Z914,(R Z4744 u8 8),Z914,Z914⟩,⟨(R u27 Z1558 27),Z5337,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2651 52),Z6530,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3603,Z7351,(R u65 Z443 65)⟩,⟨Z1109,(R Z4835 u8 8),Z1109,Z1109⟩,⟨(R u37 Z1880 37),Z5574,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2837,(R Z6768 u4 4),Z2837,Z2837⟩⟩,⟨⟨Z665,(R Z3975 u8 8),(R Z7537 u35 35),Z665⟩,⟨Z1240,Z4930,Z1240,Z1240⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z5956 u4 4),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2979 121),Z6902,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z753,Z4299,Z7852,Z753⟩,⟨(R u91 Z1428 91),Z5102,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2411,(R Z6164 u71 71),Z2411,Z2411⟩,⟨Z3219,(R Z7041 u71 71),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z175,Z3388,Z7213,Z175⟩,⟨(R u27 Z941 27),(R Z4765 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1597 91),Z5414,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 (R u36 Z2667 36) 52),Z6670,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩⟩,⟨⟨Z497,Z3745,Z7397,Z497⟩,⟨Z1141,(R Z4857 u8 8),Z1141,Z1141⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5659,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u52 Z2864 52),(R Z6794 u4 4),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z682,(R Z4043 u8 8),(R Z7655 u35 35),Z682⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4971,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2284 37),(R Z6008 u4 4),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3101 u108 108),Z6930,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z787,Z4410,Z787,Z787⟩,⟨Z1500,Z5144,Z1500,Z1500⟩,⟨Z2438,Z6252,Z2438,Z2438⟩,⟨Z3260,(R Z7066 u71 71),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3469,(R Z7263 u35 35),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1021,(R Z4787 u8 8),Z1021,Z1021⟩,⟨Z1635,Z5452,Z1635,Z1635⟩,⟨(R Z2774 u38 38),(R (R Z6722 u4 4) u35 35),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z548 91),Z3818,Z7441,(R u91 Z548 91)⟩,⟨(R Z1196 u85 85),(R Z4888 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2096 121),Z5748,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2907 u116 116),(R Z6833 u4 4),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z703,Z4130,(R Z7702 u35 35),Z703⟩,⟨Z1356,Z5038,Z1356,Z1356⟩,⟨Z2345,Z6054,Z2345,Z2345⟩,⟨Z3158,Z6957,Z3158,Z3158⟩⟩,⟨⟨Z811,Z4546,Z811,Z811⟩,⟨Z1520,Z5190,Z1520,Z1520⟩,⟨(R u104 Z2476 104),Z6346,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3277,(R Z7092 u71 71),Z3277,Z3277⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42078 ok42078)
