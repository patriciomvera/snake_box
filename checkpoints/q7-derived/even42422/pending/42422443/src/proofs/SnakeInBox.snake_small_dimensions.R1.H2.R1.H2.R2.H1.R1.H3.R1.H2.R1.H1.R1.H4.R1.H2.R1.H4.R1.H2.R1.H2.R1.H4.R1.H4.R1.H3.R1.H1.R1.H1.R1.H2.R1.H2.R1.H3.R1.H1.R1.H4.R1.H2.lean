import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s20217 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1144024269602144328) (lf 155655) (lf 155655)) (node (lf 1564851) (lf 1343539) (lf 1564851) (lf 1564851)) (lf 140202833862863) (lf 3408153)) (node (node (lf 13892837519) (lf 9297942723055982067736) (lf 13892837519) (lf 13892837519)) (node (lf 17114325167) (lf 13154484292) (lf 17114325167) (lf 17114325167)) (lf 15503794345) (lf 3457383)) (node (node (lf 86322065875085) (lf 7379481348182792060968) (lf 86322065875085) (lf 86322065875085)) (node (lf 1794255) (lf 9933160468) (lf 1794255) (lf 1794255)) (lf 16175194321) (lf 1080971123422527516)) (node (node (lf 1384489) (lf 9371954901322555981888) (lf 1384489) (lf 1384489)) (node (lf 14295916741) (lf 130855172161606) (lf 14295916741) (lf 14295916741)) (lf 17114816699) (lf 878307492533633076))) (node (node (node (lf 1597603) (lf 1026938372113596502) (lf 1597603) (lf 1597603)) (node (lf 4362543129) (lf 129756332187728) (lf 4362543129) (lf 4362543129)) (lf 15101321425) (lf 3375413)) (node (node (lf 1220629) (lf 7084306414808068325404) (lf 1220629) (lf 1220629)) (node (lf 1859779) (lf 8781343811501069385742) (lf 1859779) (lf 1859779)) (lf 1925227) (lf 3187075)) (node (node (lf 122606218076303) (lf 8855401018067335692328) (lf 122606218076303) (lf 122606218076303)) (node (lf 6376005711) (lf 1933344) (lf 6376005711) (lf 6376005711)) (lf 9224480056518695862450) (lf 1116999920575774750)) (node (node (lf 909359) (lf 9298239987019668127816) (lf 909359) (lf 909359)) (node (lf 15101255893) (lf 1071978765695696990) (lf 15101255893) (lf 15101255893)) (lf 115457138711704186634747966) (lf 1135014320561684532))) (node (node (node (lf 1006706695) (lf 1135030264486920288) (lf 1006706695) (lf 1006706695)) (node (lf 138001394393243) (lf 9127067656) (lf 138001394393243) (lf 138001394393243)) (lf 130307497681093) (lf 3178821)) (node (node (lf 2080579607) (lf 7822257242551085383708) (lf 2080579607) (lf 2080579607)) (node (lf 8486430125394151096454) (lf 8781587005880947834894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1135037413930598604) (lf 954870333587488792)) (node (node (lf 53328528777241) (lf 8855301942174068244526) (lf 53328528777241) (lf 53328528777241)) (node (lf 16040845519) (lf 108862658052166) (lf 16040845519) (lf 16040845519)) (lf 16980549861) (lf 1035935127954047016)) (node (node (lf 532521) (lf 9372081028500401651824) (lf 532521) (lf 532521)) (lf 16711950537) (lf 70927023808577) (lf 900825487919087680))) (node (node (node (lf 10268778629) (lf 1144040762276560998) (lf 10268778629) (lf 10268778629)) (node (lf 9298023808194401697948) (lf 9127854088) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 13208400242012121219110) (lf 3359063)) (node (node (lf 12416393365) (lf 9371909845535072895004) (lf 12416393365) (lf 12416393365)) (node (lf 14027399365) (lf 999889287162609684) (lf 14027399365) (lf 14027399365)) (lf 140203907735727) (lf 783712106397941788)) (node (node (lf 1026913085091496068) (lf 9298239976024551850036) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16175079633) (lf 1540224) (lf 16175079633) (lf 16175079633)) (lf 13872528070710259515448) (lf 963865987097739310)) (node (node (lf 101716973625493) (lf 15839158412) (lf 101716973625493) (lf 101716973625493)) (lf 14967070875) (lf 3514795) (lf 1135012668542779456)))) (node (node (node (node (lf 1204357) (lf 1026937272601968724) (lf 1204357) (lf 1204357)) (node (lf 1564823) (lf 12013830272) (lf 1564823) (lf 1564823)) (lf 140202699579551) (lf 3195163)) (node (node (lf 14026924169) (lf 9371810764144247308312) (lf 14026924169) (lf 14026924169)) (node (lf 8657575969) (lf 13959790672) (lf 8657575969) (lf 8657575969)) (lf 16711983305) (lf 3309935)) (node (node (lf 846763051944411276) (lf 7379562412976084877352) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1925315) (lf 122056126218266) (lf 1925315) (lf 1925315)) (lf 1007699) (lf 1135014318951071772)) (node (node (lf 92919941079177) (lf 9298276011418640646208) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443416725) (lf 122059750096976) (lf 16443416725) (lf 16443416725)) (lf 1711438235534573684) (lf 954870335466537012))) (node (node (node (lf 4630683653) (lf 1117010364661170262) (lf 4630683653) (lf 4630683653)) (node (lf 8120639513) (lf 1933491) (lf 8120639513) (lf 8120639513)) (lf 15504023779) (lf 3522869)) (node (node (lf 46732801187861) (lf 9297915703657241051164) (lf 46732801187861) (lf 46732801187861)) (node (lf 11953940559313576148996) (lf 1071934784021987342) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040960235) (lf 3539325)) (node (node (lf 855771350710796430) (lf 9371954888128416448552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7449731143) (lf 1071978764487606304) (lf 7449731143) (lf 7449731143)) (lf 8121131093) (lf 878297596123529256)) (node (node (lf 131403384938639) (lf 9372081006510169096264) (lf 131403384938639) (lf 131403384938639)) (lf 15101255881) (lf 140203773386943) (lf 900827140340645946))) (node (node (node (lf 10134560903) (lf 1035953271707844708) (lf 10134560903) (lf 10134560903)) (node (lf 1126004372998078618) (lf 90169081331720) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15906676933) (lf 3227975)) (node (node (lf 14429659287) (lf 7822284264148849655836) (lf 14429659287) (lf 14429659287)) (node (lf 44535120453701) (lf 9530507278) (lf 44535120453701) (lf 44535120453701)) (lf 62129856897071) (lf 1026904287253135384)) (node (node (lf 10625756967207516225564) (lf 9371846805035894243374) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12396716473473078771784) (lf 14899511390) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16443547829) (lf 1116999921246863400)) (node (node (lf 1369155863667130408) (lf 9127223304) (lf 1369155863667130408) (lf 1369155863667130408)) (lf 1117015867253227720) (lf 70926889590897) (lf 963875882702389312))) (node (node (node (lf 13490266249) (lf 1135039060579942512) (lf 13490266249) (lf 13490266249)) (node (lf 8523358271) (lf 90169886736404) (lf 8523358271) (lf 8523358271)) (lf 15504007367) (lf 3490135)) (node (node (lf 32437673631771) (lf 9372026939125384740892) (lf 32437673631771) (lf 32437673631771)) (node (lf 1712329) (lf 891816090245054484) (lf 1712329) (lf 1712329)) (lf 9372026984762366017710) (lf 864776899690758172)) (node (node (lf 1368103) (lf 7896107289032050409536) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 114362363281476) (lf 6107603027) (lf 6107603027)) (lf 2039993) (lf 1026927929101942830)) (node (node (lf 9002857885867424759972) (lf 98416223059988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1826911) (lf 3211529) (lf 954873081494143048)))) (node (node (node (node (lf 1204359) (lf 1080980468130512980) (lf 1204359) (lf 1204359)) (node (lf 2023575) (lf 936856486645727300) (lf 2023575) (lf 2023575)) (lf 9371954918371161129118) (lf 3408159)) (node (node (lf 13959807116) (lf 9298239960631389061144) (lf 13959807116) (lf 13959807116)) (node (lf 12953567420) (lf 15973056622) (lf 12953567420) (lf 12953567420)) (lf 16712081577) (lf 3539315)) (node (node (lf 1302559) (lf 9150449844055423057960) (lf 1302559) (lf 1302559)) (node (lf 8634058124478226382986) (lf 107763145932832) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2007267) (lf 878297595452440606)) (node (node (lf 12416524453) (lf 9371909869724328706120) (lf 12416524453) (lf 12416524453)) (node (lf 12618104422856248672278) (lf 8781650092559614853200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139105000128748) (lf 1026927929504596020))) (node (node (node (lf 13221568645) (lf 1144031966183538774) (lf 13221568645) (lf 13221568645)) (node (lf 16711622837) (lf 135805658988654) (lf 16711622837) (lf 16711622837)) (lf 8634112179769926238370) (lf 3506487)) (node (node (lf 117108525703317) (lf 7895990175650529263644) (lf 117108525703317) (lf 117108525703317)) (node (lf 8412670172895966150788) (lf 1071946880798015502) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16846282987) (lf 878287699444989976)) (node (node (lf 999903581552427150) (lf 9298275998224501112872) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7449731087) (lf 107764757332036) (lf 7449731087) (lf 7449731087)) (lf 8389566517) (lf 864783496760524840)) (node (node (lf 130853629116558) (lf 9150666047623862812768) (lf 130853629116558) (lf 130853629116558)) (lf 14430052505) (lf 1148553160883421374) (lf 1026927929907249210))) (node (node (node (lf 11208351879) (lf 1135032463510175844) (lf 11208351879) (lf 11208351879)) (node (lf 139100906021045) (lf 108860778528776) (lf 139100906021045) (lf 139100906021045)) (lf 134706081079493) (lf 3342667)) (node (node (lf 18143619751945) (lf 8855337961075482624028) (lf 18143619751945) (lf 18143619751945)) (node (lf 13490512069) (lf 8191048004439824875540) (lf 13490512069) (lf 13490512069)) (lf 110620845065368920025317422) (lf 1080971123154092056)) (node (node (lf 11208532131) (lf 9150593962542034059310) (lf 11208532131) (lf 11208532131)) (node (lf 1513271053890756680) (lf 891820490975920196) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 974951) (lf 1144021519011135528)) (node (node (lf 1532083) (lf 12013633568) (lf 1532083) (lf 1532083)) (lf 1117015867253129368) (lf 70926889525313) (lf 1026926277485690944))) (node (node (node (lf 1269899) (lf 1135043458626453624) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 10335911962) (lf 8523341871) (lf 8523341871)) (lf 16175128805) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 8855193846986918133790) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 876635) (lf 8781532965983954173972) (lf 876635) (lf 876635)) (lf 9372022478413690945710) (lf 954870333855924252)) (node (node (lf 11745435815) (lf 9298059838636526469184) (lf 11745435815) (lf 11745435815)) (node (lf 14698602707) (lf 13154385988) (lf 14698602707) (lf 14698602707)) (lf 8523833435) (lf 1116988374428614702)) (node (node (lf 466983) (lf 999897533499818004) (lf 466983) (lf 466983)) (lf 69825364451415) (lf 3162383) (lf 1026930679290298440)))) (node (node (node (node (lf 1335435) (lf 1135023667417153620) (lf 1335435) (lf 1335435)) (node (lf 3825639465) (lf 936857586157355078) (lf 3825639465) (lf 3825639465)) (lf 70925010329681) (lf 3375401)) (node (node (lf 10403094675) (lf 8264852999531353325596) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 5682263785514463297550) (lf 581699) (lf 581699)) (lf 1080990369708572840) (lf 3449251)) (node (node (lf 52228882915343) (lf 8855337967672552390696) (lf 52228882915343) (lf 52228882915343)) (node (lf 15906480325) (lf 13153894432) (lf 15906480325) (lf 15906480325)) (lf 2023635) (lf 954870333990141982)) (node (node (lf 483375) (lf 9371954905720602493000) (lf 483375) (lf 483375)) (node (lf 14430134471) (lf 14899216478) (lf 14430134471) (lf 14430134471)) (lf 2089087) (lf 1080971125033140276))) (node (node (node (lf 11074183301) (lf 1080987068958376032) (lf 11074183301) (lf 11074183301)) (node (lf 12416524441) (lf 78074452492296) (lf 12416524441) (lf 12416524441)) (lf 1603345245797105732) (lf 3440955)) (node (node (lf 6641530511650192507012) (lf 9150368772665060474908) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 98531217785703672605851654) (lf 8781532962685419290638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9298240007368016167116) (lf 864774700667502616)) (node (node (lf 35736342749209) (lf 7379562416274619760686) (lf 35736342749209) (lf 35736342749209)) (node (lf 14027448463) (lf 891820489365307460) (lf 14027448463) (lf 14027448463)) (lf 16980582645) (lf 963877533915988008)) (node (node (lf 925743) (lf 9372063005305799114848) (lf 925743) (lf 925743)) (lf 15101239449) (lf 70927023841377) (lf 1135009370007896122))) (node (node (node (lf 40134926082057) (lf 1117019160754192486) (lf 40134926082057) (lf 40134926082057)) (node (lf 139101174472861) (lf 8191291192222633558024) (lf 139101174472861) (lf 139101174472861)) (lf 9003074083391570215076) (lf 3293521)) (node (node (lf 10330428900450345598984) (lf 9150539909450900865052) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1646791) (lf 999880487445200916) (lf 1646791) (lf 1646791)) (lf 140203907735783) (lf 1143997877564981272)) (node (node (lf 125906229469349) (lf 9372026949020989390894) (lf 125906229469349) (lf 125906229469349)) (node (lf 16174948557) (lf 13960183888) (lf 16174948557) (lf 16174948557)) (lf 2023655) (lf 900815592314437678)) (node (node (lf 1387172460663054386) (lf 114361222922320) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 6107586587) (lf 70926620958785) (lf 1080969473014235200))) (node (node (node (lf 1216014782356905990) (lf 1144052856904466556) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 17114341567) (lf 15838838816) (lf 17114341567) (lf 17114341567)) (lf 16175128777) (lf 3457381)) (node (node (lf 1286173) (lf 8855301933377975222302) (lf 1286173) (lf 1286173)) (node (lf 1794253) (lf 114359142055956) (lf 1794253) (lf 1794253)) (lf 7584211025) (lf 1026906486276390940)) (node (node (lf 11745419399) (lf 8855401031261475225664) (lf 11745419399) (lf 11745419399)) (node (lf 46734814781461) (lf 8191291226307494019142) (lf 46734814781461) (lf 46734814781461)) (lf 16980599003) (lf 1144009972192886830)) (node (node (lf 1564857) (lf 107764153352260) (lf 1564857) (lf 1564857)) (lf 105785658228184424664121374) (lf 3293455) (lf 1117002668079775816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 963886877818667092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1466535) (lf 1466532) (lf 1466535) (lf 1466535)) (lf 140202833862815) (lf 3424537)) (node (node (lf 7600842271574514024582) (lf 9371729699350954491928) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 17114325151) (lf 999906878811783236) (lf 17114325151) (lf 17114325151)) (lf 16712081637) (lf 3539303)) (node (node (lf 103914386186389) (lf 8264925063722461151272) (lf 103914386186389) (lf 103914386186389)) (node (lf 1925327) (lf 10335027226) (lf 1925327) (lf 1925327)) (lf 16175177937) (lf 1116978478823964700)) (node (node (lf 2751782921) (lf 9150666030031676768320) (lf 2751782921) (lf 2751782921)) (node (lf 14295916693) (lf 13288603718) (lf 14295916693) (lf 14295916693)) (lf 9372081034554964132026) (lf 900818890849321012))) (node (node (node (lf 7158066364012550996100) (lf 1026938375871692886) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8120705081) (lf 114361222824016) (lf 8120705081) (lf 8120705081)) (lf 15101313232) (lf 3391797)) (node (node (lf 29139004497941) (lf 8412471988117571960860) (lf 29139004497941) (lf 29139004497941)) (node (lf 1613893) (lf 103363622731790) (lf 1613893) (lf 1613893)) (lf 7449960547) (lf 3219847)) (node (node (lf 122608365592731) (lf 8855446054063609479208) (lf 122608365592731) (lf 122608365592731)) (node (lf 7449747535) (lf 15972810784) (lf 7449747535) (lf 7449747535)) (lf 2007157) (lf 1135014319085289502)) (node (node (lf 3154436111) (lf 9372026963314640552008) (lf 3154436111) (lf 3154436111)) (lf 14430150857) (lf 115457138711704186634616894) (lf 1144013270727770164))) (node (node (node (lf 4764803079) (lf 1144037459983581280) (lf 4764803079) (lf 4764803079)) (node (lf 1126004373065261234) (lf 129751499145224) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 130307497681061) (lf 3195205)) (node (node (lf 5838675991) (lf 9297996768450533867548) (lf 5838675991) (lf 5838675991)) (node (lf 8486466154191170060422) (lf 122055320911886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1135039063399366860) (lf 963853892469833752)) (node (node (lf 53330676293657) (lf 9150449847353957941294) (lf 53330676293657) (lf 53330676293657)) (node (lf 14966972559) (lf 13959987280) (lf 14966972559) (lf 14966972559)) (lf 16980549845) (lf 1080956278874701864)) (node (node (lf 925737) (lf 9372081032898448162936) (lf 925737) (lf 925737)) (lf 15101141145) (lf 70927023743073) (lf 900827140743299136))) (node (node (node (lf 110511187370117) (lf 1117024658312331376) (lf 110511187370117) (lf 110511187370117)) (node (lf 1564735) (lf 1062971566977695752) (lf 1564735) (lf 1564735)) (lf 13208400238163494748198) (lf 3408215)) (node (node (lf 12416393353) (lf 9371954881531346681884) (lf 12416393353) (lf 12416393353)) (node (lf 1646789) (lf 129753379143700) (lf 1646789) (lf 1646789)) (lf 140203773485287) (lf 810733704162213916)) (node (node (lf 8412526037914533249156) (lf 8855301948771138011194) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8855446076609906966728) (lf 108864805060676) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1693419988264583224) (lf 1008901983371526190)) (node (node (lf 103915996881045) (lf 12013633664) (lf 103915996881045) (lf 103915996881045)) (lf 14698569883) (lf 3547567) (lf 1135014321366990912)))) (node (node (node (node (lf 1335429) (lf 1026937276360065108) (lf 1335429) (lf 1335429)) (node (lf 2023615) (lf 1540275) (lf 2023615) (lf 2023615)) (lf 9371954918371161194702) (lf 3244315)) (node (node (lf 14026907785) (lf 9371846792941266337816) (lf 14026907785) (lf 14026907785)) (node (lf 106115624304824) (lf 129756331868240) (lf 106115624304824) (lf 106115624304824)) (lf 16711983273) (lf 3482023)) (node (node (lf 86321998758028) (lf 7822284270745919422504) (lf 86321998758028) (lf 86321998758028)) (node (lf 1925339) (lf 15838953498) (lf 1925339) (lf 1925339)) (lf 111830139851395718072385586) (lf 1144000076588236828)) (node (node (lf 11342766245) (lf 9372062987713613070400) (lf 11342766245) (lf 11342766245)) (node (lf 1098995421161226388) (lf 15839395920) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 208915598884980) (lf 1008905281906409524))) (node (node (node (lf 9463472261) (lf 1117010368419266646) (lf 9463472261) (lf 9463472261)) (node (lf 12953526453) (lf 15973376110) (lf 12953526453) (lf 12953526453)) (lf 15772459235) (lf 3359031)) (node (node (lf 83418980732527781374738436) (lf 9371702679952213475356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7822338331541218279556) (lf 78073915768846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726115) (lf 3359103)) (node (node (lf 999886538786652302) (lf 9150666016837537234984) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5302181903) (lf 130857722298400) (lf 5302181903) (lf 5302181903)) (lf 8121131061) (lf 878300894658461736)) (node (node (lf 131404458745999) (lf 8855446078252865290324) (lf 131404458745999) (lf 131404458745999)) (lf 16711950551) (lf 1148555360443678942) (lf 954870335869190202))) (node (node (node (lf 11208302727) (lf 1080989267981631588) (lf 11208302727) (lf 11208302727)) (node (lf 106115557187765) (lf 882808890184990728) (lf 106115557187765) (lf 106115557187765)) (lf 15906676901) (lf 3342663)) (node (node (lf 14429642899) (lf 8412580074508629049372) (lf 14429642899) (lf 14429642899)) (node (lf 40136939708425) (lf 129751902584846) (lf 40136939708425) (lf 40136939708425)) (lf 69826572574767) (lf 1026927927625547800)) (node (node (lf 10625756967207516225560) (lf 8265105211006091182126) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1513262256791076936) (lf 1933476) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16443416757) (lf 1134999474403246120)) (node (node (lf 434227) (lf 12013600776) (lf 434227) (lf 434227)) (lf 1008923978503880856) (lf 70926889590881) (lf 963877535526600768))) (node (node (node (lf 7379454317793297612932) (lf 1144046256076603504) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228341791) (lf 882786900220870676) (lf 4228341791) (lf 4228341791)) (lf 16040911047) (lf 3162463)) (node (node (lf 10404368998033204142098) (lf 6420223629252828135454) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 14027399305) (lf 12617678868) (lf 14027399305) (lf 14027399305)) (lf 8855513644349823500462) (lf 878307490923020316)) (node (node (lf 3154452519) (lf 8265042170506912530496) (lf 3154452519) (lf 3154452519)) (node (lf 14430150867) (lf 122058944790596) (lf 14430150867) (lf 14430150867)) (lf 2056315) (lf 1035923581135798318)) (node (node (lf 9002857885867424759956) (lf 882803943187972116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825498701911) (lf 3227913) (lf 954873085252239432)))) (node (node (node (node (lf 1335431) (lf 1080980471888609364) (lf 1335431) (lf 1335431)) (node (lf 9076653869361316282518) (lf 13154803780) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9371954918370892693662) (lf 3440927)) (node (node (lf 13959807112) (lf 9372026936926361485336) (lf 13959807112) (lf 13959807112)) (node (lf 12953567416) (lf 1147008) (lf 12953567416) (lf 12953567416)) (lf 16174882985) (lf 3252619)) (node (node (lf 18144022454287) (lf 9298023796645367906344) (lf 18144022454287) (lf 18144022454287)) (node (lf 14027432133) (lf 108862657576992) (lf 14027432133) (lf 14027432133)) (lf 2007251) (lf 878304192522305566)) (node (node (lf 11342749833) (lf 8855446071655795523656) (lf 11342749833) (lf 11342749833)) (node (lf 12618104419007622332438) (lf 1071986467645800528) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139105000128700) (lf 1035926879670681652))) (node (node (node (lf 10000375941) (lf 1026943873429831776) (lf 10000375941) (lf 10000375941)) (node (lf 12953526441) (lf 90169349832712) (lf 12953526441) (lf 12953526441)) (lf 1876069) (lf 3522871)) (node (node (lf 99516071190661) (lf 8264925057125391384604) (lf 99516071190661) (lf 99516071190661)) (node (lf 1630279) (lf 12617629710) (lf 1630279) (lf 1630279)) (lf 1126030764565946594) (lf 878294296514854936)) (node (node (lf 18144022470681) (lf 9372062974519473537064) (lf 18144022470681) (lf 18144022470681)) (node (lf 14027448519) (lf 108864268959814) (lf 14027448519) (lf 14027448519)) (lf 7852564565) (lf 878307491728326696)) (node (node (lf 130854635823246) (lf 9298240000213807661152) (lf 130854635823246) (lf 130854635823246)) (lf 16711868569) (lf 9408965512754617893054) (lf 1080971125435793466))) (node (node (node (lf 13355835527) (lf 1144039659006836836) (lf 13355835527) (lf 13355835527)) (node (lf 139100906021021) (lf 8191246156226359771144) (lf 139100906021021) (lf 139100906021021)) (lf 134706081079461) (lf 3178833)) (node (node (lf 84626873552489231146975240) (lf 9150485866255372320796) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 13490512069) (lf 90169885851668) (lf 13490512069) (lf 13490512069)) (lf 110621361578709332567638062) (lf 1116976279800709144)) (node (node (lf 15235063971) (lf 9298167915131978907694) (lf 15235063971) (lf 15235063971)) (node (lf 16174948559) (lf 13154877508) (lf 16174948559) (lf 16174948559)) (lf 974935) (lf 810743599766863918)) (node (node (lf 1466531) (lf 12617932940) (lf 1466531) (lf 1466531)) (lf 1117015867118911640) (lf 70926889394241) (lf 1026927930309902400))) (node (node (node (lf 10537246853) (lf 1144050654123114616) (lf 10537246853) (lf 10537246853)) (node (lf 12953575611) (lf 999883789067599898) (lf 12953575611) (lf 12953575611)) (lf 16711999717) (lf 3514795)) (node (node (lf 8043618172539944263818) (lf 7084333437505344225310) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1486246157188972610) (lf 108861583835156) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1974385) (lf 963856091493089308)) (node (node (lf 15503532199) (lf 9371846814931498893376) (lf 15503532199) (lf 15503532199)) (node (lf 14430134419) (lf 999906878006476868) (lf 14430134419) (lf 14430134419)) (lf 8523833403) (lf 1116999921649516590)) (node (node (lf 319511) (lf 114361222430752) (lf 319511) (lf 319511)) (lf 69825364418591) (lf 3211535) (lf 1035937878545055816)))) (node (node (node (node (lf 1597579) (lf 1144030862913814612) (lf 1597579) (lf 1597579)) (node (lf 3825639449) (lf 13288128563) (lf 3825639449) (lf 3825639449)) (lf 53332689952801) (lf 3457321)) (node (node (lf 14161191059) (lf 9371657643955939688476) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 666610812324053006) (lf 1614019) (lf 1614019)) (lf 1117019166727536808) (lf 3473785)) (node (node (lf 86441664369572614550798358) (lf 9150485872852442087464) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13758931085) (lf 13288128544) (lf 13758931085) (lf 13758931085)) (lf 2056403) (lf 1026927928028200990)) (node (node (lf 1342130966965370914) (lf 9371972920119112007752) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14967038151) (lf 15973843054) (lf 14967038151) (lf 14967038151)) (lf 70927023726687) (lf 1116991672963498036))) (node (node (node (lf 13221666949) (lf 1117015862219309152) (lf 13221666949) (lf 13221666949)) (node (lf 16711622825) (lf 7305577260705321746440) (lf 16711622825) (lf 16711622825)) (lf 15906676963) (lf 3506491)) (node (node (lf 7822122132367603810436) (lf 9297942725255005323292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 127008023044231) (lf 882783600880680974) (lf 127008023044231) (lf 127008023044231)) (lf 1135039063399416036) (lf 878307490654584856)) (node (node (lf 53328528793625) (lf 7822284274044454305838) (lf 53328528793625) (lf 53328528793625)) (node (lf 14966972615) (lf 13154680900) (lf 14966972615) (lf 14966972615)) (lf 16712114405) (lf 1008898684836642856)) (node (node (lf 4362461225) (lf 9372081019704308629600) (lf 4362461225) (lf 4362461225)) (lf 16711852233) (lf 70927023841345) (lf 1135014320964337722))) (node (node (node (lf 9740205143286557491204) (lf 1117019164512288870) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 139100905971869) (lf 122054918258696) (lf 139100905971869) (lf 139100905971869)) (lf 1892455) (lf 3342673)) (node (node (lf 10268893321) (lf 9298113862040845713436) (lf 10268893321) (lf 10268893321)) (node (lf 13490512009) (lf 103365100077076) (lf 13490512009) (lf 13490512009)) (lf 132507192058063) (lf 1144021517937393688)) (node (node (lf 125906229436549) (lf 9298276001523035996206) (lf 125906229436549) (lf 125906229436549)) (node (lf 132506252353737) (lf 14899707998) (lf 132506252353737) (lf 132506252353737)) (lf 2023639) (lf 900827139535339566)) (node (node (lf 11363716797751741530132) (lf 1466508) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 8255135771) (lf 70926084087873) (lf 1080971125838446656))) (node (node (node (lf 1216014783430647814) (lf 8855139800492854706200) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12819325087) (lf 114360216289360) (lf 12819325087) (lf 12819325087)) (lf 16175128745) (lf 3506533)) (node (node (lf 18143888236565) (lf 8855337962174994251806) (lf 18143888236565) (lf 18143888236565)) (node (lf 1925325) (lf 122055723565076) (lf 1925325) (lf 1925325)) (lf 8657969233) (lf 1026927927893983260)) (node (node (lf 15503581351) (lf 8855446067257749012544) (lf 15503581351) (lf 15503581351)) (node (lf 64327135043605) (lf 8781587036667273412678) (lf 64327135043605) (lf 64327135043605)) (lf 16980598971) (lf 1144021519413788718)) (node (node (lf 1515687) (lf 135802840711236) (lf 1515687) (lf 1515687)) (lf 105785658228184424395685918) (lf 3326223) (lf 1117002671837872200))))) (node (node (node (node (node (lf 1106053) (lf 963886881576763476) (lf 1106053) (lf 1106053)) (node (lf 1466519) (lf 2023588) (lf 1466519) (lf 1466519)) (lf 140202699612375) (lf 3490073)) (node (node (lf 9597722761) (lf 8855301930079440338968) (lf 9597722761) (lf 9597722761)) (node (lf 1581121) (lf 13288702022) (lf 1581121) (lf 1581121)) (lf 16175112393) (lf 3162479)) (node (node (lf 103914386186381) (lf 7084360464600666636328) (lf 103914386186381) (lf 103914386186381)) (node (lf 1695883) (lf 107762474844186) (lf 1695883) (lf 1695883)) (lf 132507124990160) (lf 1116999920441557020)) (node (node (lf 3825541129) (lf 9298239982621621616704) (lf 3825541129) (lf 3825541129)) (node (lf 16443416773) (lf 8781650087062056714310) (lf 16443416773) (lf 16443416773)) (lf 2072701) (lf 900827139937992756))) (node (node (node (lf 1409359877) (lf 1080981567642140758) (lf 1409359877) (lf 1409359877)) (node (lf 3825541145) (lf 14899634270) (lf 3825541145) (lf 3825541145)) (lf 1859683) (lf 3473717)) (node (node (lf 46731190542357) (lf 8855193845887406506012) (lf 46731190542357) (lf 46731190542357)) (node (lf 55531042054213) (lf 9529720846) (lf 55531042054213) (lf 55531042054213)) (lf 8255299691) (lf 3391869)) (node (node (lf 122606218043535) (lf 9150593959243499175976) (lf 122606218043535) (lf 122606218043535)) (node (lf 5436465167) (lf 1048608) (lf 5436465167) (lf 5436465167)) (lf 8389599349) (lf 1144021518340046878)) (node (node (lf 7449468943) (lf 9298276015816687157320) (lf 7449468943) (lf 7449468943)) (lf 16711868629) (lf 115457101795695841518534718) (lf 1144021519816441908))) (node (node (node (lf 4764852231) (lf 1144037463741677664) (lf 4764852231) (lf 4764852231)) (node (lf 9224227824150620029082) (lf 891802895300214792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 125909316706469) (lf 3162439)) (node (node (lf 5838725143) (lf 9371783744745506291740) (lf 5838725143) (lf 5838725143)) (node (lf 8486466157489704943750) (lf 15838855182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1957999) (lf 1008889888743620632)) (node (node (lf 10625612834976808796184) (lf 9298023799943902789678) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16040714383) (lf 129756332064848) (lf 16040714383) (lf 16040714383)) (lf 16980549813) (lf 1080971124227833896)) (node (node (lf 925761) (lf 98415687041032) (lf 925761) (lf 925761)) (lf 16711950489) (lf 70927023743041) (lf 954868683447631936))) (node (node (node (lf 11342651529) (lf 1117024662070427760) (lf 11342651529) (lf 11342651529)) (node (lf 4362592315) (lf 1071986462813962248) (lf 4362592315) (lf 4362592315)) (lf 13208400242012120989734) (lf 3424599)) (node (node (lf 828746454143238280) (lf 9371972895929856196636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13490495625) (lf 1071946881200668692) (lf 13490495625) (lf 13490495625)) (lf 140203773452463) (lf 878300893853155356)) (node (node (lf 1026919682161262724) (lf 9371846811632964010042) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728595) (lf 8191246189211708604484) (lf 1728595) (lf 1728595)) (lf 2040053) (lf 1008913530592428078)) (node (node (lf 134702859460773) (lf 882803942785318926) (lf 134702859460773) (lf 134702859460773)) (lf 16846119067) (lf 3383707) (lf 1144019867797536832)))) (node (node (node (node (lf 1597573) (lf 1035944471856726100) (lf 1597573) (lf 1597573)) (node (lf 1368215) (lf 891820490371940420) (lf 1368215) (lf 1368215)) (lf 8265145767599913156766) (lf 3490077)) (node (node (lf 9530605704) (lf 8855446045267516456984) (lf 9530605704) (lf 9530605704)) (node (lf 106115624304824) (lf 14899314782) (lf 106115624304824) (lf 106115624304824)) (lf 15369576617) (lf 3391859)) (node (node (lf 103364630364308) (lf 8265006128515753967656) (lf 103364630364308) (lf 103364630364308)) (node (lf 1794187) (lf 130852219371546) (lf 1794187) (lf 1794187)) (lf 2023669) (lf 1144021518205829148)) (node (node (lf 11342766217) (lf 9372081002112122585152) (lf 11342766217) (lf 11342766217)) (node (lf 1761367) (lf 130855843250256) (lf 1761367) (lf 1761367)) (lf 139105067180221) (lf 1008913530995081268))) (node (node (node (lf 10000343173) (lf 1135024766928781398) (lf 10000343173) (lf 10000343173)) (node (lf 12416622761) (lf 1466496) (lf 12416622761) (lf 12416622761)) (lf 15369789603) (lf 3408183)) (node (node (lf 99516071190675) (lf 6862972507520915324956) (lf 99516071190675) (lf 99516071190675)) (node (lf 8412634141899923931268) (lf 882795696448110606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846266603) (lf 3383707)) (node (node (lf 999903581552459926) (lf 9298239969427482083368) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7449862223) (lf 15838740512) (lf 7449862223) (lf 7449862223)) (lf 8389566565) (lf 837761898996252712)) (node (node (lf 104465350049934) (lf 8855446079352376918102) (lf 104465350049934) (lf 104465350049934)) (lf 15101255833) (lf 1148555360443678910) (lf 1008908580441292858))) (node (node (node (lf 13355786375) (lf 1117018061242564708) (lf 13355786375) (lf 13355786375)) (node (lf 106115557187741) (lf 12617580552) (lf 106115557187741) (lf 106115557187741)) (lf 16443547845) (lf 3162443)) (node (node (lf 14429708439) (lf 8855301932278463594524) (lf 14429708439) (lf 14429708439)) (node (lf 44535120453641) (lf 693635708623208468) (lf 44535120453641) (lf 44535120453641)) (lf 69826438291503) (lf 1035911486507892760)) (node (node (lf 10625756967207516209176) (lf 8855401021365870575662) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1513271052884099144) (lf 15973253230) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 991351) (lf 1135014319756378152)) (node (node (lf 483379) (lf 9127780360) (lf 483379) (lf 483379)) (lf 1117015867253227672) (lf 70926889590849) (lf 1008911878976176192))) (node (node (node (lf 1155211) (lf 1144046259834699888) (lf 1155211) (lf 1155211)) (node (lf 8523341883) (lf 9933258772) (lf 8523341883) (lf 8523341883)) (lf 16040911015) (lf 3211615)) (node (node (lf 102815008792731) (lf 7084306415907579953182) (lf 102815008792731) (lf 102815008792731)) (node (lf 1646729) (lf 999902481302142996) (lf 1646729) (lf 1646729)) (lf 9372026984762365821102) (lf 900805696709787676)) (node (node (lf 6912548903) (lf 8855337980866691924032) (lf 6912548903) (lf 6912548903)) (node (lf 14698586323) (lf 15839297604) (lf 14698586323) (lf 14698586323)) (lf 8523849851) (lf 1035935128356700206)) (node (node (lf 9002839869819446395028) (lf 891811142442729492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332690001951) (lf 3260681) (lf 963880284506996808)))) (node (node (node (node (lf 1597575) (lf 1117009265149542484) (lf 1597575) (lf 1597575)) (node (lf 1515577) (lf 1071964475467087940) (lf 1515577) (lf 1515577)) (lf 9371950412022486253726) (lf 3178785)) (node (node (lf 13959790728) (lf 6420178592157042720796) (lf 13959790728) (lf 13959790728)) (node (lf 12953551032) (lf 129757271392350) (lf 12953551032) (lf 12953551032)) (lf 16711753897) (lf 3375481)) (node (node (lf 52229017165851) (lf 9371810772940340330536) (lf 52229017165851) (lf 52229017165851)) (node (lf 15906513101) (lf 1343520) (lf 15906513101) (lf 15906513101)) (lf 2007219) (lf 864777999202385950)) (node (node (lf 12416524425) (lf 9150593976835685220424) (lf 12416524425) (lf 12416524425)) (node (lf 12618104422856248573974) (lf 15839510622) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139105000063164) (lf 1035935128759353396))) (node (node (node (lf 11074117765) (lf 1035951072684589152) (lf 11074117765) (lf 11074117765)) (node (lf 12953526425) (lf 936825697434468360) (lf 12953526425) (lf 12953526425)) (lf 1603345245797105732) (lf 3359035)) (node (node (lf 117110136316053) (lf 8412499009715336232988) (lf 117110136316053) (lf 117110136316053)) (node (lf 56630687899719) (lf 107761669537806) (lf 56630687899719) (lf 56630687899719)) (lf 132507057873125) (lf 810731505138958360)) (node (node (lf 35736342749213) (lf 9372080988917983051816) (lf 35736342749213) (lf 35736342749213)) (node (lf 14966989007) (lf 1540260) (lf 14966989007) (lf 14966989007)) (lf 7852564533) (lf 900827139132686376)) (node (node (lf 385065) (lf 9372026976508780085344) (lf 385065) (lf 385065)) (lf 15101239497) (lf 70927023841401) (lf 1116994971498381370))) (node (node (node (lf 13356032135) (lf 1144039662764933220) (lf 13356032135) (lf 13356032135)) (node (lf 106115557138589) (lf 8781541966586139164680) (lf 106115557138589) (lf 106115557138589)) (lf 130307497435301) (lf 3211601)) (node (node (lf 10330428900450345598996) (lf 9371846795140289593372) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 14027399367) (lf 103364025384980) (lf 14027399367) (lf 14027399367)) (lf 110621361578709332299202606) (lf 1116999920173121560)) (node (node (lf 1017911383462019235) (lf 9371954891426951331886) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14027432137) (lf 1071964476071067716) (lf 14027432137) (lf 14027432137)) (lf 2040055) (lf 878300895061114926)) (node (node (lf 1466515) (lf 107764153155652) (lf 1466515) (lf 1466515)) (lf 1794139) (lf 70926621089889) (lf 1035933476740448320))) (node (node (node (lf 918820095354028164) (lf 1144050657881211000) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953575599) (lf 1146912) (lf 12953575599) (lf 12953575599)) (lf 15504023721) (lf 3375461)) (node (node (lf 8043618171440365453450) (lf 8855220868584682405918) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1695949) (lf 8191246162823429537812) (lf 1695949) (lf 1695949)) (lf 70926084202577) (lf 1008892087766876188)) (node (node (lf 11745419427) (lf 8265096213702441074752) (lf 11745419427) (lf 11745419427)) (node (lf 8043744303020015894674) (lf 129755526463556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114833147) (lf 1135002772938129454)) (node (node (lf 93696104730989123072213014) (lf 1466400) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 105785658228184424664186958) (lf 3244303) (lf 1080973871060746312)))) (node (node (node (node (lf 1335443) (lf 1144030866671910996) (lf 1335443) (lf 1335443)) (node (lf 8120639541) (lf 13960110160) (lf 8120639541) (lf 8120639541)) (lf 70925010329633) (lf 3195179)) (node (node (lf 14161240211) (lf 6420223628153316507676) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 81373390077966) (lf 1630403) (lf 1630403)) (lf 1117024664419893416) (lf 3506553)) (node (node (lf 86441664369572614550765582) (lf 9298059825442386935848) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15906480269) (lf 13959299104) (lf 15906480269) (lf 15906480269)) (lf 2056371) (lf 1080950781316562974)) (node (node (lf 1433647) (lf 9371981927318366765128) (lf 1433647) (lf 1433647)) (node (lf 14967038103) (lf 1933440) (lf 14967038103) (lf 14967038103)) (lf 70927023726655) (lf 1116999922052169780))) (node (node (node (lf 13221798021) (lf 1117015865977405536) (lf 13221798021) (lf 13221798021)) (node (lf 1531963) (lf 81372987424776) (lf 1531963) (lf 1531963)) (lf 15369789637) (lf 3350935)) (node (node (lf 7822230218758660702340) (lf 9371729701549977747484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8486466157489772093634) (lf 108861181181966) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1080994218402152652) (lf 900803497686532120)) (node (node (lf 53330676293663) (lf 8265006131814288850990) (lf 53330676293663) (lf 53330676293663)) (node (lf 16040714439) (lf 13288898630) (lf 16040714439) (lf 16040714439)) (lf 16712114389) (lf 1008913530189774888)) (node (node (lf 7583686697) (lf 9298276037806919712880) (lf 7583686697) (lf 7583686697)) (lf 14295834777) (lf 70927023808625) (lf 1144016569262653498))) (node (node (node (lf 9740205152082650513412) (lf 1135033563021803622) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 864795044787683484) (lf 15838806024) (lf 864795044787683484) (lf 864795044787683484)) (lf 61029808365639) (lf 3391829)) (node (node (lf 101715094446217) (lf 9371900838335818137628) (lf 101715094446217) (lf 101715094446217)) (node (lf 13490512009) (lf 891802896105521172) (lf 13490512009) (lf 13490512009)) (lf 132507192058031) (lf 711654512359882780)) (node (node (lf 810740302977712260) (lf 8855301945472603127860) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15101206729) (lf 1933500) (lf 15101206729) (lf 15101206729)) (lf 2039929) (lf 954858787842981934)) (node (node (lf 103916265447589) (lf 2023564) (lf 103916265447589) (lf 103916265447589)) (lf 14967070931) (lf 3195139) (lf 1116998270033264704))) (node (node (node (lf 1216014783430770703) (lf 8264925054926368129048) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 17114325179) (lf 1343628) (lf 17114325179) (lf 17114325179)) (lf 16711999689) (lf 3359079)) (node (node (lf 1279039888305635348) (lf 9371846796239801221150) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1679499) (lf 15838904340) (lf 1679499) (lf 1679499)) (lf 16175194349) (lf 1035913685531148316)) (node (node (lf 15503515783) (lf 9150593972437638709312) (lf 15503515783) (lf 15503515783)) (node (lf 1531287650685304900) (lf 122059079008326) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 17114816747) (lf 837768496066019380)) (node (node (lf 1515671) (lf 108863664980038) (lf 1515671) (lf 1515671)) (lf 140202833862875) (lf 3178773) (lf 1135017070347386952))))) (node (node (node (node (node (lf 1138821) (lf 1008922877850550356) (lf 1138821) (lf 1138821)) (node (lf 1564839) (lf 15839158436) (lf 1564839) (lf 1564839)) (lf 140202699612319) (lf 3162395)) (node (node (lf 14026924173) (lf 9298023787849274884120) (lf 14026924173) (lf 14026924173)) (node (lf 70922862583841) (lf 1071965572361470022) (lf 70922862583841) (lf 70922862583841)) (lf 16175112361) (lf 3285391)) (node (node (lf 103914386137229) (lf 8855274917277769089064) (lf 103914386137229) (lf 103914386137229)) (node (lf 1794243) (lf 114359544709146) (lf 1794243) (lf 1794243)) (lf 1007715) (lf 1134992877333479452)) (node (node (lf 1333096278779019272) (lf 9372026958916594040896) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14295802005) (lf 129755660681286) (lf 14295802005) (lf 14295802005)) (lf 1711438235534573684) (lf 954862086377865268))) (node (node (node (lf 4630585349) (lf 1080981571400237142) (lf 4630585349) (lf 4630585349)) (node (lf 8120639529) (lf 16577708126) (lf 8120639529) (lf 8120639529)) (lf 6913040483) (lf 3506485)) (node (node (lf 46732801155093) (lf 9150341751067296202780) (lf 46732801155093) (lf 46732801155093)) (node (lf 11953868501719538221060) (lf 129751901798414) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 909419) (lf 3416479)) (node (node (lf 122608365592719) (lf 9298167911833444024360) (lf 122608365592719) (lf 122608365592719)) (node (lf 6375989319) (lf 129757271015456) (lf 6375989319) (lf 6375989319)) (lf 8121131109) (lf 783718703467708456)) (node (node (lf 7449468943) (lf 9372062992111659581512) (lf 7449468943) (lf 7449468943)) (lf 14430150809) (lf 140204578824383) (lf 878307492936286266))) (node (node (node (lf 9597689991) (lf 1035953267949748324) (lf 9597689991) (lf 9597689991)) (node (lf 1126003273486450842) (lf 11006967816) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16443613413) (lf 3211591)) (node (node (lf 10671562903) (lf 7379562406379015110684) (lf 10671562903) (lf 10671562903)) (node (lf 1646665) (lf 130851414065166) (lf 1646665) (lf 1646665)) (lf 69826572574823) (lf 1008913529116033048)) (node (node (lf 10625756950164884652056) (lf 8855337970971087274030) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1712209) (lf 1071971071530221648) (lf 1712209) (lf 1712209)) (lf 16443547861) (lf 1116985075893731368)) (node (node (lf 7583834153) (lf 891787497708085256) (lf 7583834153) (lf 7583834153)) (lf 16711753881) (lf 70927023611969) (lf 954870336271843392))) (node (node (node (lf 13490135177) (lf 1135039056821846128) (lf 13490135177) (lf 13490135177)) (node (lf 4362592287) (lf 9530605582) (lf 4362592287) (lf 4362592287)) (lf 16040911075) (lf 3473751)) (node (node (lf 1269787) (lf 8855473069064303984668) (lf 1269787) (lf 1269787)) (node (lf 13490495625) (lf 882808890990297108) (lf 13490495625) (lf 13490495625)) (lf 9372026984762366017742) (lf 837755301926486044)) (node (node (lf 1026919682362613892) (lf 8855446063959214129210) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5839167571) (lf 8781541999571487998020) (lf 5839167571) (lf 5839167571)) (lf 16712114361) (lf 1026916381881040942)) (node (node (lf 134702859460757) (lf 12013649934) (lf 134702859460757) (lf 134702859460757)) (lf 1126021967331868826) (lf 3178761) (lf 1144021520621748288)))) (node (node (node (node (lf 1138823) (lf 1035944475614822484) (lf 1138823) (lf 1138823)) (node (lf 2023591) (lf 1112497972765573188) (lf 2023591) (lf 2023591)) (lf 9371954918371161194654) (lf 3359007)) (node (node (lf 114358739894408) (lf 9150666008041444212760) (lf 114358739894408) (lf 114358739894408)) (node (lf 106115624304824) (lf 1933452) (lf 106115624304824) (lf 106115624304824)) (lf 16712081609) (lf 3473779)) (node (node (lf 103364630364300) (lf 8855301938875533361192) (lf 103364630364300) (lf 103364630364300)) (node (lf 1925259) (lf 10335813658) (lf 1925259) (lf 1925259)) (lf 2056437) (lf 878294296917508126)) (node (node (lf 101716168319113) (lf 9371900862525073948744) (lf 101716168319113) (lf 101716168319113)) (node (lf 12618104422856248672326) (lf 13959692368) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 139104664527037) (lf 1026919680415924276))) (node (node (node (lf 11074084997) (lf 1144031962425442390) (lf 11074084997) (lf 11074084997)) (node (lf 12416622745) (lf 2023552) (lf 12416622745) (lf 12416622745)) (lf 15772475619) (lf 3473719)) (node (node (lf 99516339658901) (lf 7822203199355556839452) (lf 99516339658901) (lf 99516339658901)) (node (lf 8412670170696942895236) (lf 11007016974) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943843) (lf 3441023)) (node (node (lf 999903581552459918) (lf 9372026945722454507560) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 6375989263) (lf 130850474541088) (lf 6375989263) (lf 6375989263)) (lf 8389566549) (lf 878304193193394216)) (node (node (lf 130854635823270) (lf 9150621006130030886998) (lf 130854635823270) (lf 130854635823270)) (lf 16711868617) (lf 1148555360443547838) (lf 1008913531397734458))) (node (node (node (lf 10134610055) (lf 1117018065000661092) (lf 10134610055) (lf 10134610055)) (node (lf 139101174472891) (lf 107761266884616) (lf 139101174472891) (lf 139101174472891)) (lf 15369543845) (lf 3195211)) (node (node (lf 1253401) (lf 8265042150715703230492) (lf 1253401) (lf 1253401)) (node (lf 44535120437257) (lf 738675011216424980) (lf 44535120437257) (lf 44535120437257)) (lf 110621361578709332567834702) (lf 1080947482781679640)) (node (node (lf 1335331) (lf 8855446057362144362542) (lf 1335331) (lf 1335331)) (node (lf 1513271053890756686) (lf 1343616) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1040503) (lf 1144006673658003496)) (node (node (lf 1482931) (lf 16577003528) (lf 1482931) (lf 1482931)) (lf 1117010369560772760) (lf 70926889525345) (lf 1008913531800387648))) (node (node (node (lf 1171595) (lf 1135043454868357240) (lf 1171595) (lf 1171595)) (node (lf 4228243487) (lf 999880490532716564) (lf 4228243487) (lf 4228243487)) (lf 9076870067985174806694) (lf 3277151)) (node (node (lf 6862900449933387776138) (lf 7379454321087469649950) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 745551) (lf 107762072190996) (lf 745551) (lf 745551)) (lf 9372026984762097385646) (lf 954848892238331932)) (node (node (lf 6912598055) (lf 9150485886046581620800) (lf 6912598055) (lf 6912598055)) (node (lf 14295916691) (lf 130855037943876) (lf 14295916691) (lf 14295916691)) (lf 8389615675) (lf 1080971124630487086)) (node (node (lf 9002857884217955877012) (lf 936847138716516372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 69825498701855) (lf 3326217) (lf 1008916280780783688)))) (node (node (node (node (lf 1204363) (lf 1117009268907638868) (lf 1204363) (lf 1204363)) (node (lf 4362543157) (lf 1112519962998456388) (lf 4362543157) (lf 4362543157)) (lf 1843297) (lf 3277089)) (node (node (lf 1812111379) (lf 7895918118056491204636) (lf 1812111379) (lf 1812111379)) (node (lf 565315) (lf 130857722544238) (lf 565315) (lf 565315)) (lf 1117024664420122824) (lf 3408249)) (node (node (lf 52229017165839) (lf 8265042157312772997160) (lf 52229017165839) (lf 52229017165839)) (node (lf 14027432077) (lf 1540128) (lf 14027432077) (lf 14027432077)) (lf 2056439) (lf 878307491057238046)) (node (node (lf 828755251310133384) (lf 9298167929425630068808) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14967038163) (lf 130856782774366) (lf 14967038163) (lf 14967038163)) (lf 139104597409980) (lf 1080962875944468532))) (node (node (node (lf 13221601413) (lf 1080987065200279648) (lf 13221601413) (lf 13221601413)) (node (lf 16711688377) (lf 9396355080) (lf 16711688377) (lf 16711688377)) (lf 195720855199842) (lf 3391803)) (node (node (lf 117110136348821) (lf 8855220867485170778140) (lf 117110136348821) (lf 117110136348821)) (node (lf 98530627489893313900199942) (lf 8191237152325639897102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104396091621) (lf 878300893584719896)) (node (node (lf 53328528793629) (lf 8855274920576303972398) (lf 53328528793629) (lf 53328528793629)) (node (lf 16040730831) (lf 15839232164) (lf 16040730831) (lf 16040730831)) (lf 7852433461) (lf 954870334661230632)) (node (node (lf 532527) (lf 9298276029010826690656) (lf 532527) (lf 532527)) (lf 16711950549) (lf 70927023841393) (lf 1116999922454822970))) (node (node (node (lf 1122313) (lf 1080990367493259366) (lf 1122313) (lf 1122313)) (node (lf 139101174472885) (lf 114358336749576) (lf 139101174472885) (lf 139101174472885)) (lf 134705543946405) (lf 3244369)) (node (node (lf 10330428896601853558792) (lf 8265096193911231774748) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 14027399367) (lf 9932374036) (lf 14027399367) (lf 14027399367)) (lf 140203907735787) (lf 1135014318682636312)) (node (node (lf 125906229436579) (lf 9150666020136072118318) (lf 125906229436579) (lf 125906229436579)) (node (lf 15101206733) (lf 13289095238) (lf 15101206733) (lf 15101206733)) (lf 2089207) (lf 878307492130979886)) (node (node (lf 1482805) (lf 108863664783430) (lf 1482805) (lf 1482805)) (lf 6376087579) (lf 70926621089857) (lf 1035935129564659776))) (node (node (node (lf 1171471) (lf 1144052853146370172) (lf 1171471) (lf 1171471)) (node (lf 12953575583) (lf 122055186694176) (lf 12953575583) (lf 12953575583)) (lf 16712081639) (lf 3391845)) (node (node (lf 8043618172539877081226) (lf 7379562407478526738462) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1679555) (lf 8781541973183208931348) (lf 1679555) (lf 1679555)) (lf 8657969263) (lf 1008913529384468508)) (node (node (lf 15503515811) (lf 8855392024062220468288) (lf 15503515811) (lf 15503515811)) (node (lf 1744981) (lf 114362497499206) (lf 1744981) (lf 1744981)) (lf 16980599019) (lf 1135014320159031342)) (node (node (lf 1515699) (lf 2023456) (lf 1515699) (lf 1515699)) (lf 105784551419033653416149022) (lf 3260687) (lf 1080973874818842696)))) (node (node (node (node (lf 1597587) (lf 1008923977362178134) (lf 1597587) (lf 1597587)) (node (lf 4362543145) (lf 16577593424) (lf 4362543145) (lf 4362543145)) (lf 70925010214945) (lf 3309873)) (node (node (lf 7748434236364146507923) (lf 6862945485923151052828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 84671925010446) (lf 1728707) (lf 1728707)) (lf 1117024664285675688) (lf 3539321)) (node (node (lf 122606218076311) (lf 9371846801737359360040) (lf 122606218076311) (lf 122606218076311)) (node (lf 5436465223) (lf 14898937888) (lf 5436465223) (lf 5436465223)) (lf 1728691) (lf 1116979578335592478)) (node (node (lf 385039) (lf 9150666034429723279432) (lf 385039) (lf 385039)) (node (lf 9076798001593970114710) (lf 15972958318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023595583) (lf 1135006071473012788))) (node (node (node (lf 1105927) (lf 1135030260728823904) (lf 1105927) (lf 1105927)) (node (lf 11585104751532957909018) (lf 84671522357256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15369789605) (lf 3547567)) (node (node (lf 7822230220957683957892) (lf 7379535384781250838556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7896134315035445444742) (lf 114358739402766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1135039063399416012) (lf 900827138058944536)) (node (node (lf 35736342732825) (lf 8412580084404233699374) (lf 35736342732825) (lf 35736342732825)) (node (lf 13893165199) (lf 1071965573972082758) (lf 13893165199) (lf 13893165199)) (lf 16712114357) (lf 1026927928699289640)) (node (node (lf 7583834159) (lf 9372063014101892137072) (lf 7583834159) (lf 7583834159)) (lf 16711852185) (lf 70927023808609) (lf 1144021520219095098))) (node (node (node (lf 10268778631) (lf 1144040758518464614) (lf 10268778631) (lf 10268778631)) (node (lf 1135012671898730676) (lf 130851011411976) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 13208400242012121219142) (lf 3490133)) (node (node (lf 10268876937) (lf 8265105201110486532124) (lf 10268876937) (lf 10268876937)) (node (lf 14027399365) (lf 11007066132) (lf 14027399365) (lf 14027399365)) (lf 140203907735759) (lf 756690508633669660)) (node (node (lf 1026919682362613922) (lf 9371846808334429126708) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 16174948553) (lf 15973449838) (lf 16174948553) (lf 16174948553)) (lf 1693423836756623476) (lf 954870335063883822)) (node (node (lf 103916265447573) (lf 122057804316766) (lf 103916265447573) (lf 103916265447573)) (lf 16846151899) (lf 3416479) (lf 1116999922857476160))) (node (node (node (lf 11745353871) (lf 9150368770466037219352) (lf 11745353871) (lf 11745353871)) (node (lf 12819226783) (lf 1540236) (lf 12819226783) (lf 12819226783)) (lf 16711999657) (lf 3408231)) (node (node (lf 156132798865434) (lf 8855446048566051340318) (lf 156132798865434) (lf 156132798865434)) (node (lf 1695939) (lf 130851816718356) (lf 1695939) (lf 1695939)) (lf 132507192107217) (lf 1080949681804935196)) (node (node (lf 8486285992611741450374) (lf 9298167925027583557696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1531287650685304852) (lf 15839313990) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 17114816731) (lf 864790093830291508)) (node (node (lf 2023609) (lf 114361223118928) (lf 2023609) (lf 2023609)) (lf 140202833862871) (lf 3375385) (lf 1144024265844047944))))))
set_option maxRecDepth 524288 in
private def p20217 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xafc3d1870b105e1ffc36c885f01460ad457446c58b861b3c41287970dfe028c1f58aec884b1124156412b8a860a44095412f89d611d425e412b97e61d0a047c08f025604bc2128742825f023c396812f0d8a2bdc37e85bf0e9e2ff43d1473b8a9a14a45db8563107e1982396c12b011e1cec09786fd0e591cee5ff873a8e5b023c095873b0e861f342eb872d106d18660fa8bc10c311cb60dd872d0ec51d0e3a1874a8ea71e8c054881a8ddf00640038161036504be362808f025604bc57b87528c532a6c5f8412b8d8a01c4036812b0dde042a2f1c5e30c51076e0e581da9533155c2ba85aa908701b44218a6f00e201bc08b811515311c1e05f86fd84ae0a42095c12b0d8a2fc4377c0df17b11b761b3856306fe1a5c1c7c6a70cb904ae0958a9b0dbd04ae36283ad07860ee4047854d044e1c1c54d86ef0dda1bcc29485630d2a179433083670a9a0e3c15a86fd0ab204ac36e80c5176e0fa41f9870b0aea16ac5ea84d90dd2175c37f412b80e201bc09580c7080604a438582770b821ba21c7c07100de0e4c1c780c507d204ac36e47078d8a023c38385cd0b6a2a6c38586e915ef08d45f64a9b97de01c40368a9a8e0f01c4036870715362fba566cc0701ad2ac612a8290953703ec538487786c2108a433c1cf04ae08ac2a281ea8feb01c40368ab08f3f1ffc2de87f48f0f01c40368017000e02ec05e825b021d1df6038806d02161df437446e38f0e1e7c371484380e201bc54d8ad902322b3241fc6ad0d291dd62a687748fc31f842e685c90fb11f8643385d70fc1186e345861a8f730d8404847ad852607ec0d646c58d8a2bdc037806d06ba02423cfc0a517e11e2e0e8858104911df60998bee8c5707d431585e50eeb1a542b1473189fa1642362c08f0d8a1d0c398874b8fca176442147318d8a1096212873b03821f32212c08f025e17542ec87d90e6210945fe877e884b089c2ba85570a9a0c3418281cf0a8a164425b87d10a4e158c34b85df0cee10dc21284270a421f5426c85ad0b561c9e141839708191b1604786c50e960a443cf875304961c9a3a9c753108616d441f47538b9616fc43b47278e4e1d4c2e587b90e5a06643ba472d80de1cb23a9c06f0f5a066439687628e4f1c9c41b85cb10cd1c9e2e485d5107d1b1604782910032001c12c8257049e057439386c50ea62ff43be46c5800e005c05c8c0b181e16fc3628c0d0f15303e36c87a3181b028c56f4c0b8dea16fc38547538aae09e42ba85ad17fa1e2c2ea87530f2d1c9e0478291049e1cec2ea85bf0e9e09e42ba8726980b155c2ca85751809302641b85bd1085301e302869c83df073c0f747438b7e17043e6472d89c206c2393c72d0e861d3c2ab85ad09c206643934c0589fa16b2601c61b0d161a6a600c1cf045607aa5ffcbfd0f151d4e27081990ea51d2e39d85cb0e951e7e5fe878b0b961e7a5fec2270a9a072c29581d98ac607645fdc6230d2d04be097883f0b9a1f32097c5cb0bb21f82095c12b041204ba5fcc07100da042c38180a917e12fde1b385e10cbe0dfa575c7030f36005c00386d30172028c5754bf58a8a164a5f9c5750b252fc60368a6c97df01b453a4bed84f20a4a301c6990c052fae33386818d161a025f4c60101a92f9e51985fe8c031804311c6a70c452f962c085ae97c7179431581f48cfb1ab433e4bdf81aa2f5e0fa8bc10bfd1ef63bc81990f792ac612c810e904312f42c847b588da084a3b8c5490365023e0478bda89cb1f742ed883a811f023c279830505fa0ba41b18421156212742ac8bd710421f742e8886f0aea16ac2d784e504fa1ed43b8482180de01b4007800704f22f144104bd7811e13cc1748ab1093a127c2148559060a0bf41b1830f0036003c43985c50fba2bdc1d68235057e0a4c103827509da11ba59cc15d08b12bde037806d001e001c4104ab189e60ba418282fd06c601bc036800f000e0f14410c06b01191d9e15a8af68c0b1784302476183a2155c2c085208ebb080429041ed839e07a20d9c1cf03d9023e5eb808f00de01b40d9805701191d1e2ba859083672f6c28082e917be1d1c24181b28eb32084152880283670bf4003801b055a003c18282c10032058455887590ed61d9c0d9806b07660efc3b0875d056a0a9459c4ab1800e00640b0806f033e06845584be181be01aa3dac1990f692f7e23b87478ee206d43a34bd797ae023c5eec50117b701bc0368090811f0c1417e806f00da003c0038863011e2f6403583c506c602425ecc06f00da0232047c06f00da0bb4174808e97af01bc0d84a338d5a19822cbc5750b5906ce0368a32836306c410381b282ff05440bf45958b2e143c2ca490583a215ec1234295844608744824291852a07e414849bf930626f42dd89be97ab09e42d74bd387360afa1cac55307292ebe01b8bae85830a741604bd190e620ec2e387dc979f12a41884bcd89fe12a425e461d8d4618725e5c1a500f52f261f08310978f140c25e4bc5846a0a4a5e1c6a70d191916350864497831ab43154bbf808a01ea5dec2830aea2ed22f8c6a10be12eee35086069773182435185f2976f0d9c1c84bb58aae100c2d74bb384fa16041224bb1868a020a5d7c31b05592eb62ab84e5175705ec2374ba9873e03241e94ba7884e10da5d2c2171747072c0ec49af8aa2154c4d74461884e11822afc54d0abd) (ReplayFast.packedGroup 6 0x1fd400783b70a860ee4097837d0b2a07a405c865d04ea04aa0f4c1e90979197603889050fea219c57585bd0f790df63fa837d002e001c289c257017218a2097c5570aea09e42c8812b025e165a007c08f003208cc5f680190fea023c00b8007001e122c0f480bf0fea18a41bec7030b7a1c2a1b2c415084507a62a08233039e095c0ac81e8801f023c00c81090fea0bf400d8017000e0ac400785bd0e16206c429836507861e7c152870700da219c3a98a6a86cb206c294870b0a9a005c00380bb0db2219c11480a50f4617942b1400f8fea0c3c186830500de005c003800f02220df4273865d036202ec433865f092a0eac20a86610a26202440d87e906ca200a330c305061e139c3fa86f90dda1c2c1b286f28a27210c05280a90d690df600d82fd000e0ac423f8481102a21343fc82a50cbe21cc088830d060a01b41d68829082a0fcc541400f80e201bc007847f0e3e09dc09480c70cbd003e00d82fd000e0ac43fa830f060a01bc00b84e70362197405d8867001e1de436c87a31036214c42f84c9014e0df4289400f8fea005c003865d0176219c182800f0cc2144c16382c1092e0eac35c83650f1e211c40486c9014e1d9a35cc017000e02ec00d82fd05621b0c37988030eb2029457846618996131c3b5465d878a0f0c24b45138fea005c00380bb10ce144c1e0865e8a27005c00380bb00da1e0c3f486bd014e29b21b2c3050036003c1c682c505fa001c15887f5002e0b1c24b83c50176219c28982b5098e0d92289c76b0f26203436684cb014e0df61528af086cb01b454340198a260424047830f060a0bf400d800f000e006438a8bbd0fca16f43ee849508fe0edc1d5848b0f820afc15587d509ce1f143e487d1056a131c1528b668033144c084808f061e0c3418282fd00de006c00c8017001e001c08883650fba125423f83b70756122c3e082bf05561f543e287c90cc21f4415a87e5082a0a941f98b6486cb144c084808f0b7a1f942ab857506ca0e843e48305001e006c1da82bf0f820ee435c85430b220c3c17e877d070612f423a844b08761f5429082b513f90d962ba8557061e0c3417e801b002e1f141b287c906ea03141be83e90e7608743bf85450b22178625e81cf0bbf10ec290437d8f8a0d943e483670036005c18683750a5215342f0872d08ea12042a287d10f821dfc152821d0ac60df434b43658a5215d42ab854d07520eb41ff87c10d7216bc54c85e10452082423584750ac60e7c3e8869706ca0a941bec5df0cba0df2362c0c506ce0e4a2f2cbfb03b5144e084808f0bae144c2f2465f80e201b43c3865e8a2715d42ab830d060a01c4036801b002e003c2898541091611d424687f910b20b042f083ff0b2220a4225843b056a27f429083750706197e31487628a2715d4038806d0a260f041da83c3102a1b4c3a18787021615145fc86e28bc315d42ab830f060a1b12289c30f061a0c14037801b0032005c007866108fe1fe42898bd308d62a62289c84d0aea1d2c28985230a86151440a879b054a17842ab83ff0b5e08241cf45e1902a20a41b38ba50c4e178432f837c8ec7042c381475d97d2076a3a5c5750e870c3c17e88208e5b15d42ab85af1532080423385208cc315d424b8539076e0eac1ba872c8bcb17142eb8109011e21cc24a847f078a0edc1d5848b0ffe217c36c881b105e214c2a884270a660d9c15a80c3054a0e4c33085e50cea10d2084c1090e632f6c18282fd0e4f0ba41b146f589f613dc5c941d9839614ac0ec46e984ee0a4a095c1710359042604784910212005c00384930256150c2a283d30dd2096405f86f50c521d2a37ac23917d91ba65ee808f0926124409585430e8614341e982390a8a143c243807100da006400385ad040e1ba4085816501be065a0ecc54d043a0762095c01b061e0064047848708f610c424886f503fe08cc09587428deb023c24886f50416155c14987428deb023c24384910212006400386f50e4e1d0c12c81650e961cc43a7c197040e0a4a398c25905fa121c003801b09260ab4007830508f60b04248830d002e0a4c104827708221cc43148383017d1d2e60587028e630e7c1e883c901be0e2a393c01b061e0064047848708f610c4095c7270aea16b4095875c8e4f15d439846f580360c3c00c808f090e11ec21884910212073c12b87430aea1484398812b8aea0c341828a990e4e16b2084c08f02561244084854517e61d3a095c08f0212073c116854503d2056418782fd097a1652084c08f02121244245812a8d8b16bc54c84e5850213aa095c0070032059437a4109811e042409582330d8a139441d85c30e9621ca272c08f021204ac11984e48d8b023c084812b0466218c272c74b0d8904ae095883710c617643ec412b89ca04ac2ea87cc8deb0bf418784bd166d04ae2eb85d9106d0426047812b0e9e1d8c0848019000e1bd410381f9032e121c0b2410982121ba600b8007017e1ba237acc050e9d1ba631486f50dd21764381410980e201b400b80070212037c05e476384661d2a3a7c2910e871d0c5e8412b80e201b4087812a8d8b30242ea85bf10d504ae2a1812b17e61b123a5c27905191cb62ab849108fe122c21885210402080c2d681ad09d51b16047830d060a005c003829117a20eec1df83a50172102c248847f0e5a1b143e685c5106d1cb6182800f0036)) (q (ReplayFast.packedGroup 6 0x8a1c7c11507ae03aa1bfc36707220dfc1c786628c0f14fc2b481ec828f181c0a34689853a1a22541c93514d7051c4fec6170bed26be0168be0926b0cbc49a41e9822607a403c4935822e01e2482c39706e921ce25487c980e21f22437c0d100b51ab619e86ac90d711ac24c4863863a217e01a80748d1312a43444031863200c242cc32f023201f2429c0b90a9602ea426c2750519211e25688438956148241fc2b9033a116c275483b85360c641884837894e0bca417c18100b9206e18c881a8f7b12a419e84fd0f7920a604d8374904b00740b0481b88aa1d2a3bfc77f03d520561f18520902310c422d82b88ddb0db43764031889200c2406c44905c61a1a376c5790dd90ac616982ac807b00f422a82b0901309f42c085b28bbf111c2ef4803850216b23ffc2d90d1518c621b86790c611fe617a87f5860612f23f4c6810bb91df6198877c8fcb12a427e84bc8fc30e041c285208fbb112c0b047d98a86164a3eac5f100f11f462f980788f9b151c1c542bd88d60af23e4c34117911f161cd82bc8f0f1e1c154443f82a610fa22bc6850cfd111622284570a411f0604c80f08f7b11ac27547ad808201e221fc43f08ce10c23bec04117951be619f805301051bbe0cf807c8d93064c03546c58822090e2c0827d04851af60d287a2800304641be800100f11ae616c82c08d5b11ac16046a7833e1e8a352c19f00f51a8e2ad8ba88d430c7c3be469384561bba348c02d0d791a3e2a986c48d1b154435c468b86762f4a230c55108c1118e2a8846288cb1544232445f8aa2117a153c297054d0aa614b82a88723154c1c846738aa62eda2b0c54d0ac1158e2a685628727154c1c945a38a9e168a2d2c54f0b4916862a785a085730a6415c42b785320ada193c327063e1be231ec33d0d9117ee31e85fa85e71a8c17940038d46000a334c6730cd11836339860c8cf31a2c33c46858d4e1a3233bc6a70d4919ae35386768c6f1a9c31b460f8d5a183a324c6930c9118be350862e8c9f1a84342464d8d4219aa285c6910a1518c6347850a85e7193c179462f8c9a0bca0fac63103e9177631781f48007177400147a386562efa018c03105590abe14d82ae882701b420945978aae165a3cfc55717a90a56113829481e701c407940ef80e203ba07ac07101e903de03880f6858b0a7416242bd853a0af23cdc06f1761020e03780828b57155c2d5424983a20922123c1d1048d16ce2ab85b28b5b155c2d640f180e203c21bac29f06e901d6036807485570a6c15545b18aae16c204fc1d5013d07ae0e781ea8f2f15645d5446f8ab211ba3c9c53517490b0e14e82c2857f0a7415f4431854210c2158c29b05610ab614d82ac82ab074c0aa439f8ab60e7a3c7c54d135d1a1e14d8bae8cdf1a1c3374787825617a2344c33d062119c63388688889b10f422685208f07166c269477f80720582024c0490096084a2f7c63d0bdd1df6166834c8ef30ba41e8462d832605820b3c1f50a162f0c316415f82ce002c0af46ff845608d405c43278dfe0c9c1948b908ed70654109463f8d2a157a319c1f50c7e18ca304c6a30c111d9e00e80bc8ec7127c24e842908dd1d76017819302cd1d6614d831305551d4e21083628e970a6c01e82ac8e8707445d9472d8f9e1f9c2df87de8e3f15fc2d7471d9262249c2df8934848b0744122471583f606ba1b5c36b0a411a36346850a8e17004c0b0469980260572332c36106ba25b2217c6990cc905c60b881ae88571484217842b0935090e0e882428e0f0514303c6070d421852381c4b1095e148237fc6f916f60cb45bc46f986460c845c246f3803e0c42376c5430a411b9e15085208dc71404393428b846a0a2a177c233051907a617781e88c2f1a1c30b46dd85360c6c01b844f05591b6602c814c8da7156c2ab840a8d9f06b427846cd83aa074c01146c988d60b4c16046c3883e2c6230fc6710c3d1af60ca80dd00d51ae60b6846088270c6c03a440f88260c0420744df86060c2c20644d789be135c18846b58aae09f45f245af8aae16ba157c03105ca0aba355c1cf015e08bc0f546618fc21f7443785d110c5194632882f28cbf04ac32a45eb8d2617aa32ec83f0d55190e24883d08c6b0eb420a462984f2178611b82928a2709d43d6423f839a03a411f4425839a08fa1c1c6ad0d550df61eb811901d50c16104829283d3025c075412f8be604ae3518642821314041b1408f84ae02e200dc0a703b500663568634801f1b840cc86e6800f04240038877021210845ed40078212023c038806d001e00643ec801b076e150c1dc83a110c61b3c41282290b82030c4358575177a164c38e8139000e096c3cb852b021602843ae40078dfe18a42a185750b22155c1dc830f05fa005c00383830bc202e200dc07100da006c085801b001e023c08480190fb20284408807100da043c3c3825b078a0eb43cb8863104a085c29b854d0db9006e007808f021200643ec830f061a0bf400d8017000e1bfc31480bb017e0f141d681cf0a8a218c1ba85c110d6155c2ba85910a4210ec25e40198fea1bfc00c812b0b2a0c3c17e8017000e18a40f480be82571fd437f8017000e095c05f862880331fd437f8017000e0ee428983b500360ee42a187f5061e0bf400b80070b26165428d81e9017210941c5400f8212023c187830505fa01bc00b80070032) (q (ReplayFast.packedGroup 6 0x321a0c7c02f031e29e254ac1ab0df1193e19f8b2e88db193c2368a9518d932261658b7698db2ddc1658a56952b021454a4a97851210740a44a95951211b632782cf05922944327808505922a120bfc46d02fd193e3278b8a94f307840ae494185122502532c59b130d298e04c81031771290e1f08c6c8c9f193c167833f058e014c160845b08a6290c53287ff09f2129c5318323187a19643388c868c9f0b1c19f808500a60b0422d845314f22a5c5c2832309f2129c0d0864f1529321e0d084d08c9f13443278c3c950f056c543482580122092417c03f105e1c2a642c2f9061612fa597c5590ab6014c1624b29965e10645944c6b85ea31aa641c3290bf932061eb862e98ff07540e880f498fb106c20f8b9898f70b241a64c0d8592303240ac3e5102930f620d8c3c98f30be418584c098ef15ec5fa4c7587321482639c00d00420572638c343010531be0ee815e98db026407b4c4d85ea0c0c2604c0184563002327c64f0ca51e0e19687828c03086c3004651865e19423b5c32b0ed51f8617187e08f0f0b3c3c34c238a4e158a055c4211845009601280aa83bf00b40ef4bef84562fba602c32b180931161368c4497e308745f8490587ba2412093c343024e0a040414bbb84aa2eea617c2571899304601b8c2e8d5708bc60844af8a8a1aaa21fc4af087d31ae18184be8cbf197c1a6477f8efe057a32fc65f05512ffe24c849f17fe11ba620c22b0525139627284e6807300e46204413806e104a609c043182531a618f82cd186d038e071806a98cf02b40114c6587360b6415e4c6380a62cda630c32118c11d2e02089348dcf0a7c3734109866e04221c7c0fb071d1b7617186dc85a3014c16842e185c2113c3a542ad806e0c641708449055900f618c803c98c3106c1a54c5f865e01e2541c03300e913be08b8a8289d313bc18184e898bb0c7403a4c5b873a103262cc535174531562968c5498630fb46184c5782de132423046938a9602d43494c558ade161a629c23317d9314606180d4989f14c40ed4c4d845607b62a281ec989715bc2124c49850216c22d1c56d0b4516262b785310b11311e33b8696988b15cc2d14c43845a15240ac81b28d5b0b5c3564c0184ee0a3a0f5c23103d501ee195807a9777152c05b8c008d4b1a942f88bba98370cbc60d4c3f861213c22f7c043059a17bc35044cf80a6196461f867105e2133a3e2c33b0f892d9e5b3865297670c24011434997660d223eac7d500b51c2e002870a8bdf17bc02e4c4183c60572229c0530d59110e22984430a4130fe19f86590ca619c432683f907ea04441c68083058a067422d84d4987b0c841a74bc385f22f0a61dc1cd04d618ca379c16d08c7109c231424180e20f9412086f28e970c4c3a544a5894a18c241fc44b063a1f9203dc0450be2191441f807a83cb05840af815303ca148261cc027059e0a9a61bc04305711a2e22584ba813b02741ba42d1853a0b443454c3580a60a743454c3385a61d2a618c0c50ce530be18d82aa8473019411c80e4985b0ccc19a839e98571a7c2b146e3866e1b8a5dfcbbf00b5308e16a8c2298531a8c1e44c2780860b2c02d4c2586520ada3b3c0390ece0592611c39b0791232e5e481da82cf109c0b348c980a60cfc15f42bd867a0af2463c8c711920a944654c218ac619ac34b46f38de603d260fc32309f20d320a2c0d102893076192834a983704643d64c198a86164260bc403050616c260ac0410faa017235cc0530d711e1e01387871825304605a8c1098270b3c013805a9777194c1a64001977617c419780009823152c0d94c0f80520a9a2b0c52b0ac1303618f834c98170c2c1808c098ab2155c2734c07808201725dcc0390171216642c837d97720df2024c04900d50fee088838d07f5301602282b88fa303ec3e841df81ba077c05c45fd80860ada0f4c65f054d02ae06880fb012e02ac2fe85f1177607a25ffc2db00d60ecc15f460183b6180406b4bfb82da061a3cfc48302c1130e293855e897712ec17d84c28d9b0ffc3cf45a187c203ca0bac0230d9a05d4109413b818204ec06c45798aee15e4188427184e216825fcc005002605925f9c2c906952fc6295856297df09541474be9850213842cb4be589b216c25f0c4d70b591aae12d86aa97bb12a425f4bdb8aea16ba5ecc50317ab0c541b1465182320f5c328807897a72ec43504bd186ea211a26fc30309be102c14185ac979712a425c445788ae1a325e4c61b0c492f0e18584bc90df00944374bc182021f025dfc5ef06951f563ea85e69087130c25e857710852ede22487e48cb717ec32d4bb38c5e194a3b5c0970ed517be2f7865a9763192432b4baf802201aa5d5c3e102612ea625484ec8ca317ec328412f804e0cac16587ad025e0aa2122c57b048920de1948836974b10a42904b9387be0c42173c045065601e2018c2e700612e460d2807c970b013414e82db0d150b7602682dc96f70cc45e54b678be21af22b0c21d0ac12d9610681ae966f0b643564af180a61ffe14e87fe871f025c1c74aed8b0209f42d6444187ca0f8c22084510a4107a602081e88fa30094020886f0bd2179c30485f103d11dae14c80450226000c3e842dd85ba1ab20c6c18d0ed5038e07180db04252bae1ba852095d308bc0f54a9b854a1f4a092c125024e084a3f0c2ab055a10f43f04a8782ae) (ReplayFast.packedGroup 6 0x33645b64063845e02cc03180e497670c5c03a430f861e2eca186c30d060e008a0bac27502e930c644f8199113906260c4815091af0a4412a88d7186200ac62e4c318522095c46b8c4d097608bc281829304ee09d45c9c09100be020a46bc22f0522095c25d8503116518d631a84229167025411680e4912b0bdc18484c084d703cc065423f84d608fa1f7c895115a09ac1f748b185fe30fa457cbd117251abe46b85cb11b1168e293853311b10fbe4578895115a22f445d88b5116614cc1f785b90b46157c35788b9085e30c41d988b08abf16fc2af4c45917a22e42df88b29807300c525c22702d6061a472cb5914960b345a848dd91ba235415288e48cbb2c6420d8b688abf157c32e8c4498cf33640494bd185ea0be4208492984ee04b20a8c15102c1238e2aa855909352386014876a918b066446248998896127a3acc4bf190a2f421b2c27711310aae3ac82ab05ea0be41b248df8aae09e459b417b84ea15640bd8b369133226409442af855e039244dc5b51251226665180ee912f05dc0be85728993132444b88df07e6238a44bc3ef07da2382264c899112e0fac44d43b189920782160c3b105820e7a2b9c0b318cd09c62b98383034209c2657c2c7195d00de036803699c713840d744b1859212c2393c3150a061c9a3eac1170fa913962728bda9723045c5c84ce18afa16aa66fc4ff17a92f3e0378345179d337612c859482ab10b40aa4cdb818e2956201812c8bfb0ad452a422d820e08b2206c40d0c8a17f23f0c2e70cb62fca258c04518c100de01b84b106360d043f04bbf80862efa5c9c33506c51f8614d8b930fc112c617d84b08f3706ac3cd444d87ca0f8c2264a8386de0db407a422d863a2a0a0f6c22d03d933262e289ba998f0ce41b149bf998a26fc663898698c3318432d8934828f04540a34cc58b3233222b3c5c1198901460c5805081c3159c0704837853220da66cc0870039323629b8c6893e7280c4f94a2194062882267c32d099d079664681e4993b15f41884997993a265a377c1170ddd051e1c7841b01f603440a34cd785aa30d266ac0cf0d910ac601b82b0896312c43f04bbf863e0b345df4cd389ca06b2668c46b0d12333e27384e50e3d0e1e165807a807700ec1c34b9186622e42463c289118d200e2708802999b331c4df8ccb998e332a664cccd137e331c6644ccd8b7a17142db8988999717444e14cc78bae17046634cc98b7a16d44c24cc78b9a2702662c5b50b7e25fa1c3c2df070e1d62661c4f906460d3a660c10510bd31c60238c709857030461d8c2a97932e8c5e4818698d3086c00d44578aa2109c22b4b7b98d613b2200c4f916f6196c1a843fd88020ff418840cb86e6032c04f4c5f8082317a508ca0314212f4e5e98c68997f014c19f82c081d7182407540738896074c0e7886300e605921bdc37b03c10ac618c82b085c70b8c40d42b188920ac25dbc319176d32f61a38090997713ec5164cb9975a1272514c319089212e2509c3470129280e50189da8ebb112c3ae4a03942628a4501802b03a6073c2258164996f0a245b04a13940600d40e781d302ca112c65b8347012600745094cb783a6073c01b8a03089e059263fc10503a92eae166886e83ab080410281d103aa03bc5d58c7e996b0e7c1e5c423079532ce62e801c996315242904caf86ee3042656c82501e932ae20883a1082919b608a838f07ae19b2654c41f09ea0d3a653c3e1024203c25dcc099177119b6304866d07f1329617883f8879b156c1e644b38a2212ca651cbab01e9322e0af882519152fce18f8bf2994305d40bc821282ff0ccc0bf4c9f85d20cd42108bd8993b264c2e8896a8fab0cbc3ea4c9b883e2e72531c0df14c52fae5f58c30993309e42764b8783aa2e1a3e0c1030f81325e2ac8555093932560e781d302b92cde0e78b3682ff0b5c1b1405180a205fa649c0c701c9324602682c28fab01043ea4c8f8aae13a2645c25101e921ae16c886a83d307a41a64389893e1274214845881c303841c483d294c7078c5314c8186ea1c0a632c0df0d9119ee2138533086e2fdc33d4c138542054c011414b883a0a240a54b87839e02f259bc22b042512961968c808947128c252482f8aaa0f4200ec01d17151c1e08a8707071d11b613c85b0803b322c236801d191d17f61c685fc803b2c845a58a5d003a20bc60f8b9a905f2d74013865502560aa421986570bd620bc64a86570bd6196433880d11736304c19184f916fe0cfc16c8a7908b60b0200eca5d003a1a8627d8b9c803b007463086a116fe31945ca401d966e19540958c39004e0aa4299843306ee195c2f586530c8a13146498b870512107c2118afd003a0a44648896b05b22dfa5c3c655025630e401382a90a66195c2f586530c8a13146488c63170d325632a812b1872009c154843306ee007457e4c938caa04ac61c8027055214cc32b85eb0ca619142628c9118ca2dfa59bc6570bd603444378c13007e2cdc5bf4c91863e010c61b805d0306078200ec035020e078c05f801d02c9323e64580948d730cfc35c47758cfa1dd25d3c53303c32e9c230867d0ce9037606e81e08d9300bc17686c896cb08245b24c8d839e074c0b14c8b810a2a3a643c45b14f108f611e819a9773040c07a4903838206dc48141e183c22ee2071c2ed01c531b660f845b165f19643388a79894e)))) (q (q (ReplayFast.packedGroup 6 0x17344bd463789fa2f7231ac9b9137617344c04613862a2f1a308c10710bd168e18482f70abe12fa2d0c55f1129161e1e2806a8ae70f043e1455f8b1a163c373450982de1334230413184ee04c226dc59b0f061354178845b07ea0e3464844c986e210141f344c38ade08fa19ac33506b20c421bec37d183503ae60d811907ae025c07585f2888b0cd41ee831086df0c54281844706de12fa21cc2df103510b618a8bcc86e713fc276436f8b1a14821a9cb9301290c3629483670d090b06118853f0efe181a155c3df081509c612d8bf481b3030c06c425584aa3002069c05901a507ae29f81ea84d714fc11881b2848b02bc12a853f15d1074e2998c8d087219e4312418981860d9c053839317ce035a0bfc5351196061a0adc2530489055e6708a99097d03ce1658c36819f0cd43a940cd8b3619b2059c7d1195e0092056ccc5199a263204fc0ad1406027c28189fe815b281c04fc09f00e6280c28189d8813f074c0e780ad090e027c0b240ad83a6073c0ae809f806a2782033c471090a32fa030c2d5197d017e5018a1c807f102414180cd0b5e146c1cf401784de03045f1400f845e0a4412a800f01ca02cc0f18a7d18ba328a007c0ad007e01842a4829104aa092c11781cf0312078c0ad806700be003c036807505ee0be41498a8704ee027c07980cb0791003e02f8067045e0bd400782910312078c056803f00c2152412a824b039e0a4c105827704f2136c00b809f02fe0f24031827106e603cc2d0835307ca0aaa04fc36f02ae027a007c22f052206240f1800f00c2033c2a4825505ea017c13582bb150e1b7c0da86e085770a7c14d838a84d7092c0f1854904aa073c1b7809f0526055e105827701e60e2c1f28444801f08bc148818903c601840ad80ad007e0954125800f00da01d4033805f05ee0be414983c9150e09dc135400f845e0a440c481e3015a00fc030854904aa092c12b81cf05ea019c02f83c90ab60a4c13b8279001e055c06583730b4203cc1f28271185a0aae5d282c082af056c0ab8549039e0aaa0bfc0ad007e0a440f180670792156c02f806102b6055c2a482550496095c0e7873104e222bc0bf82ab950e0c3c186815882ff0f24065837301e61a8c17c817e84e3017c0488b930df231c417f839f06e62a1a0c4c061045e037c3b841598b061b9a056c22f00c202b40ac88d8815b02b4138806105220954125822f0a1202cc1488255045e10b4056415587c22ee2056c22f052209540308271015a1dc41d6815b01ca130c03186e9078601842a4829104aa092c0e780f307c60f942648559174902b61e1829103c602cc1dc80610a9208bc149827704f2132421480ad08b20eb415540ad80c208bc14882570a920ee40f18c97052609d4264842904f209dc10380ad0166073c2af818902aa12fc3ac846f05760c3a2afc29104ae321463582fd05ee0c5431a88df112e1322284c771075a03940ad84c300c621dc37485a089b703bc031442d86c2037c1498095075a10b403a44c9807e1272261c08b00ea0a4c216c4c3084509c6138822f05e909c6148825504e22274148825704aa22ec12588ad0ade00fc45c8525045e046c34b8677052609e445e85b50b0d09c601f829104aa092c12b822f052609e40da88a71152227c455842d0a4a09c431f442d885a16d4462442d8332230a17ac2750525046e1138562819f018406f8c42807f0f1414880610906046c05a80ad0766037c12a80b3078e136c17a803f17aa317404a403f951e0184148811b016602d405681e30766095426d8549039e095c06f82fd0aaa120c2648433019e104c18b8459085a15cc01f8b8b14ba1e1c5b644db84aa095c2a484830aaa073c03a8759151d132614d82a105ee1d6422c439181262ecc046411b80c2120c1488255049608bc3b88c4302b60f141d980e517da0e44431807501160bd417c82fb08160a4c239826304ee09d427384db0236239c26488b70a1223a226dc6f51739046e26d81b5023514262668b96823723c449189210236241a26dc937129e23d44a6811b81d204dc08d439180c208bc3b8844b151d06262548b7a80c729c453680fb14e9018603183bf00c1046e06283ed0236184c308842f0c6e0e44284823e82eb00bc0c4406191ae2a3c1488063016a08e4355822f01ca01840b08021029e054446f870b0d26209403383b9074e152c46b82550496104c03a808507160bd417c83650a322a0c15f841502ea136c57e8b2116162dfc4708ac489b7236c61884c9188a2dca261c2f905ea09dc13c841487df022400e42af80ea0c5c049406380c60a440f188d71695018e11780e500c208e446b829104aa092c12b8063078a22d413b827904ea0fbc46d82f902f701d45474063845e039403082af0472018c46b829104aa2a3c045807505f2136c12a824b04ae126c0bd8bed16da236c45188dd0b46130c46788d3117e2c845c5841b0abd236e57e8b2101f62d2c6568b0a89b708bc072823911ae0a4412a822f0936127c0bd84da916b155429f8ce5166d0fbe61883ee9147228c0da88b489b72fb403083610526108c282827718e2136c048863505f201d246cc0650e9d230600e809089870a9426146af8d2e158a261c8db118223643578c55188e130a672c151036530c60da8c3080c70a44033806311ae328e12a8a8f082601d418b8093187f) (ReplayFast.packedGroup 6 0xa6c14e8b50833f01cc145806905420a74399874d0fba228c2e885d3175a1d1439e874109fa123c2418c1718921cd439f870f07d20ffc29684270e7210d415a80c50cea28cc1ca4073851601a414d801505fe01cc399872908ea1d3445185d10ba61d1439e84fd182e067a23ac28b00e61ccc3948475037e1d1223ac069051601cc23a855505360084006809f0f3e157c59844758e521ccc14d801505fe1f743a485d90b82175c39e87510e8a2ef427e819f8106222a039c28b00d201cc0cf875708ea12e40f9447580d211d43bd855706120bfc2af8201013e165c3b784eb0bae11fc3b944758b8a17043b784910ee5067e039828b00d20c2414d82ff08ea067c26585550922157c27681a11429067e14d801505fe155c240855f0106067c4f244cb85361aa40db87db0fce027c27e847b0abe1f5c2668a1689030c2414d82ff0aae132c2af84fd09d6080c2408a1089970a0c2cb4475851601a414d801505fe11d425c888b0106132c29a88710bb217044208c1710f114d603488ad0b9a16ec60b8874899701a43f187df0b6a172c3f38c170f9d12e618482f70922122c25c4253833e2ad2039c07305362cc2039c07308960c2417b8021001a130463b816480e706440c58193089601a414d8021001a005417f84cb0a6a094c03981650d862fd4049851701060494211876503321eba29ac5a10a6922ee17b84bc89030a8417f829d08de12045d48bbd17b116860c985a08997112c44a428b8516132c45448b98dd2020a23ac30905ee0bfc27e84eb08ea12e245bc20b052522a618482f7097e121c44a44cb851608cc26582928e5f0c2417b8491091612f2265c20b040222d2145c2a105360084006829d0e5e22dc145809f09fa12dc0b089fb0abe0a34103846f11510a2e45c8751116e0a6c00a82ff0e8a0a4c13a827717521ca404184cb051522e645b872f053600342ab8279051a157c64a89f8916f1cbc0ff81f7116b157c148472f80d20a8414e874d116a13f445b87490b6a172c3a8873d04f216b460b85810e1e1cbc0e68bed03f6085411a822b08de1acc395874117e21a5437081af0e5122de03488b506120bdc24184c0916b1d343a285c90b6e1d243148750914f22bc453874c915f1d1411987da915b17342e9883c91571b542e686ba91531d0414d801505fe09d413c82770e521d444588083099a0a2a453c5c90e91228e3a685bb0ea1227e21085ae913b155c2ba86e689e30c2417f8c5304660bd427848978ff61ff42da88009117068414541f383e61d5a3eec7dd0e9920be245815c8fd31dbc3b985c90eed1f463e8885c8fbb1ccc2e687488fa3216c2e687d68f0f1f0c3fd85cd0ff91dfe354886d10ca17043ed46c38d862da233cc67910d221942e687da8ee31dc441e88410b9220e23b8c77110d2175443847718b9e172c432474f8d5221b42e088648d531aa42e285d710e91b3e36785c50ba221e2367c86d0b7621a2354c7e70b7a1f7a33fc0590dad19e633c87e30b921f7a33cc5d70ba221c2313c5d71079168628180948b17152c1c5451384660bd21d8c5df0971083e1af87c282e705cc2374069952601a45c7830905ee00345ce83b1041e0a4462e82590b150ec65ce808b07620a742d0851306120bdc28184bd038a07043fb848d0e8916865ce82538a0614d2107cb61173a0c2417b800d18ba083c129858b8a0612fa107cb9d010e1e9c0cc8757036213fc10785a300e628222c4c2330e9d144e5a082cb14910fb654d87c680d30ec414e80691705083e18482ff0ab2082c10785570d9d01a603483ed068e0c7c2798c7b0ca617c400e86a715950fb603484f316c2280c14e822d145e16842198b83063e0b2432f8029160101a6501806916c228bc2d1406987da16243fb83470b16007404980690e8a07040da87db0a261dba312c2f7001a01d22c5c29b16e9162614e83b105922e0a1f6cb9d140613e41f685a316c114d618482f7089612f21f6c30905fe0fb2283c021001a1f72207c4f918f50fb66048a3087630a6c5b8430583fa0c121b9c4a9066e0dca145c19f157109ee2ba82590fb107ce3bb85cd0ee5056e201842281a7086c29a81db02fe189c0f9860501a504de29485628193089461140c7818e222c11b80c9026e1244245847f1346266c4ce82f51292315c0ad867f1352188c12b895f043631620adc52d02de0ec209bc91f046e0bd40da894881931dc414740c7878a26640ad895f048a003c46a80c7019223f4207899107da04dc58f415b84f6247c10c815b077e0ecc4c789910a6e076c5fb862684f712444d183c5133208dc1df848b08fe0ecc4c7899b133a2644149827504ee252447e8beb18ad056e1df898f015223540ad823984b20a420adc0a1046e26a40ad8219123e0c1411c415b931e02a446a815b1336120c4d183c51332173c4c785371746178c354858912ca09cc126828a82b7263c29b8ba30c4a178c33c86a9086e141c2c540ed81da09ec0ad477184ea09cc4a4819912c903f607e8c4a8eb3154c0fa8669072918ee64e8be08c1b016439846038c06035207ec63b0c1a03f23a9c21b189d03fe31d860d01fd1ade05480a50d6d1cc629a8bc88dc315440b780168dbf14141af849a8d5714ac05185e517e11a8e25484fd09cd1a4e06389288d0b086c3f44411873e30b420846778ab620ba31fc9b11366)) (q (ReplayFast.packedGroup 6 0x20d4287883309221cf410f816d091e1fbc46983bf0d8e0164398878d01fb08c405b88bb0365030606a8019015201cc1db811d01fa0f0423a813507560a042708803182e16c42b5858107d20f14248813f0182099c0b8c1a30e6e203c360880502e21eaa0d1c2a50e7e212436588230f6205c610f816d02cf030c15a81cd0eb104fe39a87eb0fe21afc3f687a90fe6087c0b6852f0186154c1b381cd04ca059a07ec11d00d21744039824101f9047603485d1050a0a8414f848b0a7611cc1e284830d9e204c3a286d110ae0eac3b0821f0aa205b441387b306ce030c0e6826503ea19a41c982b50555035600c80a900d2174403980d5023a0edc09f81710d9e0f04241813482e301a42e8807306120bfc1d58597182e23542b583c102e211cc24184ea82e313140b887f70e6a1fac3f887ed0f5213642978367039a115c3f9417182e20a943b481bb0e7d05c63af81bb0e6d04fe1e0849111561fda09ac80110aa0a9440e411d80d2174c08e40d5803202a403485d301aa047645f8765092206ec39e40d58032035405480690ba21dbc1db8813023a212c24581bb0e89047603485d100e60a9407ec3c10fed035600c80a9002a0bfc041849107820d8400680150b0e024a060c71b054a1c62054c0690b9a0a1400a82ff0e0a19e424080a901821edc2c0880301060a14240827d0b02074c33c8243049204143dc40c180d203040348481050a19e40b881c10fb90306142819903e502a6034848103a60a1433c836102b5006603485d30b9a0a14006801f01f202a405080d50cf2074c24088bd003202e436a80bb03ce088409f87b7039a09940608721050614d41d0840317ca138441587d10f1e2362060c0c10986180c31c401981f201a42e980d503a6120445e82850cf202842e688d70e4204d407e8267016a0e9c3ce80191056072c10b8c4f0f6e154c06286210b021ad45f1860f10060fa408e81a303e503f609a80a101f2003400f80bf03ce1edc13280e901f9035606a83bf078a0f1c46987ee81ab028407c80690542003414f801f10a602ec1db83bb074a07b445f86c70c86207c3b08477044204fc39e855301861ebc41a816d01aa07341328bd691b307cc061816f17bd006605080f9001a007c3ce80b9042e313c310801909861c8446bc28319b523561418bb491a701cc03488bf100e120c467c2a5106522ae039848b0922090642582a5102502a6054806905122b5a054c0f906120bdc17f80a9039e22ac2aa853f03d609ac373824100c522ae07c80690b9a0a1403981d3090222f44658817014a22ac4678549109e0a941e18786919f08bc07c82f70366217c03148cb85360a7c2c540a980d2174c46586c30d6e0f143c680a9100d232e2e6828503a61e7405180a911560ee440b46b78d6e1e2405186c0918b07b43f387e30b721f3a461c82f0fce170c3ed48bf917e21a42ed8840917f17442e9883884d7217c13547438a0e0e2a396c8bf0e59079e150829f0e86079c3b048bd860e007c07a859701e1120624085cd0b8221e2417c8bd0bb6171442241658042003441781648c4f230c31388389187176c2ec8864917f22fc42285c1107922fe2ec85c710e922f643685c7107122ee010800d090612440b048ad856a0eac4114171850213840b848a385420a6c45148a989161d3424181c710d1228e29d84588f3f0a8414d8459091631ca3cbc1c10ea11d3e29c87468e73219443685b510d11c562df88648d8714f415d46a984ea326233fc2e9019d19ae11988a70456070c3cc8bfd03862192303c4b90e7916860748133160501ce039829b16d9165e20186b48a0f003400f80b9077202fa26ec2750e2a0bd225cc1b50ec9125624a84b9108a16d442044b98b7e172c43c449590e221d42dc883c80e701cc0c0829b0a0e2cea244c543071511d6150829d09ba1e5a21ac7e300d219e43ed84730b9e1f5c3e782b507561f2a145c7c30516122433c42ab851619e424487f685171214241878683e319fc3fe41ed83da21e42e3884083db174c2dd884483a722b443885d91081067e010800d0896058a039c06905360bfc039819f03e2074c2aa853903da0edc1d283bb17b228442af86e70aea0aac21a828b0e7910d614d82ff092211fc3518b5516b613dc2cd886c83db0b042aa843503da1cdc248849508fe204c3f5880f0bb60ad440383ab10090b062aa8021039e157c303844b0e5e0b020f6c72f03d910d614d829d141a157c23a41ed8aaa003400f872b05161cf41e286b3017a029c0f6428b8bb6171c3a28be90ea107b614d8ae713d6157a0e9c19f00e60c2417b828b03a62fa425e41d3851607c40cf807300d20a8414d829d0972027c27e85030f2e10d43a4884f10b621d424984270b8e1fec41e85970abe11d415a882b075a0e8436a881703a61e740f6819311c9165e14d829d0ab6283c15a882a886b088c2e0885510c2149c2138c21086912e618488ba851707c40cf828b00d212dc3a7819f00e60a6c14f8557050215d45ed84b90bbd07c60cf8073051601a418482f705360a7c399872f03e2155c5f48575097a112c4fc85de83e31f7c35487e70fb616fc25b849308f61f3c3e987c30fae149c21384350cea19ac33e869703e1132e1148c2283e3149c2b181f10452118c35d82b5075a1f2a25ccc9f1421067e454819e890321d42dd887088eb) (q (ReplayFast.packedGroup 6 0x1f9c03982a50fa611c424387d10fba089c08d869b0c3603f435d80af045e06d45fd875700ae13845b280e481fb01a433c84870fba03f400c87df044e01640c340a9803201cc034826b01521f6c2e787cf076e0eac1e283c10f8e1f2c35d87c3054a0d9c06187d3091611cc21a87330fae0e4c0b686670d0213dc23240a980e6120c24780a903461f4a135c29f054203fc00c87e70a7e1d840348307003e1bac07a826b0f9e173c3ed848f05561f0a135c2f7001a007c1db83c5017609ac03142ab858e00643758073001a0054241828f09221f4c35d873300d60a9402c87c7076e1f3c0a08a408347068c3e3428f89061f4c03983bf0f8e0a941e387c284cf1e0403485cf0fb6120c3e980730d76099c3e382a5091e1f0a133c4830fa60a6c14f853d07760e2c24887c301421ccc069c05901a507c643685cf1089079e1658b7e81d3006438b87a70ade03a437541d384f21e2a07fc01900d216640e981e70e7207c42da87df01fe01a42da826704e61e7417b8021001a007c1488293049a08cc11a80750e0a057436a80b9014629a2133c0690b6a1edc182879d04da14c40e5856d0a9e0a7c14e828f0ee609d423a82f510b607ec10a8233046a099c0d787490daa1884262816d070616945f183e901860e7c415428f80d216d40cc87b684cf08545d140ff83a6006403481f10b6a1f7c558822b049601a42da87b70e0a0a4c1828277001e1c8436a813301fd092e115827304960a3a07fc56d01d308fc07480fe83e301a40e9859903ce1ce400c87e303e208ac24a826706b60c1c17f842307521ba420a426784ce206400c87e303e208ac03481d30b32079c39c809f00e6225c152885104fb1524118829284cf166403481d303ce1ce404f80190fc607c42a58c4104630c24183820b04e6056210fc277195507c60e9887100321f8c034859903ce1ce43d0821d03e208cc23d885d090e214461186950cfa142417a877683e31d340e987a103e22144438852b043a308c34b8623174507c60f8881903a621c43d0852b043a072c034859903ce1ce424a8471090a217444b816d0a9e0ee41d085630dae20b434a80c3056a19f45f1859d08c907c60e988710f4214ac10e80190fc601a42cc81e70e721254039823110ba158c34a867d04ce1d340b6827d090a225c10f82cb03e2119411a82f5099a1dda13ec871043a14ac2b186970c46126c1e18c8d0dad099e03481d30b32079c39c8073090e124c42882a5112d08c60e980690b32079c39c807308e208c2103c20703f60a4a118c851054a11e43fe421f83a621c4295811b0d36186c10e8bfa83cf16f42db887083a7166403481d303ce087c1db823103da099c3d0807307560f041e2882d0ffa1b5c152821b10a2122c239874d048621720f6c3b7039e07b2133c0690b6e079c10f83b7046201cc3cc83ab07820f1441387f70da2090410d848b08e61d1442b824380b20ad40c44231903216dc409421f843e16dc2dc8838843f21a42e1884083cf123c24181e710a216640398307001a005417f829d0ffa0a9440c821f08ee12441df83a5108221743a6806b03e220b420583eb056a294a0f3c483013e074c2cc80690b72079c41983b703da0f14241879107821fc41db880b001a005400f829d0d9602f4053847709222124035873f00b222b451d41e7891e01a42dc85990a9e0c1c006801505fe0a740f38217043e201c1df83a50d8e124440f840b08ee1cf403580c3106a016411282b502da1bcc4e38a530d06167c319421f813e074c2cc83b703da0f141db83ab100a120c10f84910e6d087e3608021001a005414e818100b2058c0358a45056a11dc40742178fde0edc3f541e780d216e404f81d3046e16640398377054a1fbc23b84910fe61cd40f6878503ce0eac3f641e7843201cc152852d0ada0d9c0f385e3174507b62aa8309060e003400f83c50a7e1b9c2c1827304962fbc05d81ea83cf109c2a786830a1614240e581cd0eb61e143d4824b1099074e2cc801900e601a43f188c50b6e0edc3ed87c70367120c1e087d303470a943e1401980e601a414280190b3216ec46284810d9e0f041db848301ab1ff4060c819054a214200cc01910f201a4060828510e2088c06a88510a4e068c3ba811c8347006443c80690182074c14288710446035442881a30f0e0ea441685270a9a305c57687230f76099c0e680c50c5601a433c80fd09261f720d1c87100e601a4152881918461a5434f867d1466047460b872315da1eec0d183a11059068e2a680c5187604fe03482a1053a05a423787d102de0ad40f9839507d2312208ec679098a138426c81f30fa203660b7846081ab047403482850182006443c867908e21f440e988710446035406c87dd01fa1e1c14084e1100616c460b858107d20ffc39187bb105a099c0e682b5018a1d6208ec069050a030406c87dd037607ca07ec67902da05ac3e8847503e5036603484870cf103560608069050a121433c40c1803222a400c807300d2214406080d5117d030600c885100e6030442080d587821ff415283b71031030600c887908ee2174428807305420a7c248848f0e9a1ff41528819077e14f436b876102861eec0b6855104ca07341df86d7044201641d2882d01862f5c06c40a98a7a03f200cc06905420a742e980190152035406086f703da22fc5d688030906) (ReplayFast.packedGroup 6 0x5c3f140ff802e03fc43c415d8616137a0adc4171185056629d879e8267009c6134129853e111208ec31d0981046e1148c50814b171405240fb889e30ca07bc5290235036619b8cde80a306a402840178b0a005a063cc970ec502962798cca81470c8c654403f81f61c1a00bc03f00d2029400b8771092a314c5f681fb04f2338c05181870e91028e2e58606803703d40314017802e0f0c01f80ff0042003400f80c701b21b6c148801b04e6092c12682930f4a1c3405c8233014604cc0ae8ad2803703fc01f80c701b21b6c00d801706b604440398307003e1efc07b85a10e1a047413a82f5034607ec00e81ac823b06643bd40d9807e006c05281590522047406c80e98f6e06643b940d9807e006c0ac8bed0456314c10a8525002e006c1ad8479090a158c44a80e90d2a1a5c282867d0c461314094874101b21ca2094c68d17461e52063c01700360d6c01f8129036622f41488159049a056c06341b3814a00fc07f88750e4a09dc149822b03b21e9209bc121084504a600b801b06b600fc07f8073001a007c09b872504ee0c141498129003a068c1158c5d0e1a02e403141a3807e0a4c0ff82910036027c184830705ee0a7c12685830bbe130209bc01b007e09e40e9830502b22954063c71103321c4a00dc0c700d2029400d81370fd103f600e80928037029401f806901fe006c13c8557002e01cc148829303ee03f402b835d012a024c2d18cd881fb029401f806901fe006c13c829304561e74298829d05422eb442d80190466229c0b682151791005e052803f01fe01a4150829d002e006c13c80fd052608cc09b8cb90ee504de052803f00d203fc00d82790526006411988a7037a219208ec2790b02092412688bc81fb005c063c0690b9200fc07f80a5003609e400c8293045622bc5fe8798803721d42e4886c802f029401f80ff00e6027c00b823318a611ec17a829310ea21843bd827704e608c42a6852502de1c943df8487026a152c3d2821d185604da00bc0a5007e031c08e847101fa1d243a085250a9a0a6c14f8bed02b2085411a822b0e521acc395816f0396158c34a8697002e188c38787530036235405087370313143c1c540fd95ee03f40ac8187836a1dca07ec00d002a01ac17f8187033a0d8407e8092830f2fb4115815917fa1d520accbed03f609e4671411d818e029407f88750ea204745fe87a4827f031461d869e823b027c01f822b04f9031e052803f01fe01cc03480c710ea04d442a88970ea2046417a877b023a04de1dc86da823b132c02c8c028233215443a8751046a1b6c26580590d36126c30d847514961dea063c00d002a00fc5f6823500d601cc1b08095112a319a052c0a5078202941db803f01fe01cc08c81ed018e04d440e87a5091611cc1d583c50ea2218441886db0432090a08cc629007d03f60ad808281d31da40da873e814b00fc11b80ff00d202945f681f0815f233c40340a5807e03fc0348307001a0bfc00f80a5015e075c3148845018e0f1c1dd86db075e207405e80a708162b5c20e8afa815f00fc11b80af091e03a2052c03f046e0b1c0528bed01d3120c04f8555007e03fc0398309060e04d43d2853d04960562057cbed007d0296163803f046e120c07f8073014a0efc5f68134814b00fc11b80ff014a2fb436d40a5807e08dc17a848301fe124423b80af014a2fb442a40af97da1d42052c21b00b21cc40b5816d0ed900fe00c8069007e1e0405280af0f9e173c3ed848308ee0a3c3e987d70d76086c07484910e6605b430640e98032029403480af0f9e173c3ed828f0d7600fc3c0800d003e1f0c1dd87c7017a029c133841f041e2be2057c0a5003200fc3c08573003202bc1d587cb076e1f1c03982a50fa6122c21a8733078a086435d8059031102be1db87c7036601ca052c069003219e43ef85cb0f9e029443b40a982322c0a052c01900d21f7c2e587cf007e1e0429880ff0fce0fa41ff84030f961c5c06280a50d7602a43c380e90ce602ba074c0190fbe08743318623003602be1da87c6815300643ef81cb043a02a43d380af0cd21a745f840af80321f7c062854d00d219e407f87e7072a0ad43eb8c2b09b204fa054c0c500321f7c2a680690cf203fc3f382a1053e16043b08aed1006131426c81f30fa209bc0b785dd03ea1a0433484610ce61f4c2a387c6814b006407f87e700d21f7c2e587cf07fe1f2c2018717018a0fa401f8781043a0ee439d87c6807f03fc00c87e70aae01a4150829f039e02a43ef85250b961f3c05786eb014a1b9c3b0856b0f4e00fc3e580fd07d2100c38b80e9047e031409986390d7610bc1dc86730f8d03f600c80a90fbe01a42e587cf10ee19e201fc29f054203fc00c87e7014a1d8405487df0a4a01a42e587cf015e1bac14e803f075a1c5c07481330d75029600c80a90fbe149403485cb0f9e02bc375867901fe1f9c039850f0a96152446a87c70fa61c5c152878706b60ea421187cb07d20f0c062837f014a1aea057c0190fbe01a407f87e701fa1f1c057878707521f2c0c3850f0a9223543e98717018a0f0c35d8229026e1cec34a83e90cfa04742d541878fbe1e1c1d487cb0a9a19e40e7855705420a7c37387610ad61e9c0e6828b092611e43e987dd0fa2109c113830d0d5d02be00c80fd015e1f1a07ec29b053e02dc2c540af80321f7c034867901fe))))) (q (q (q (ReplayFast.packedGroup 6 0x46603481a9023216fc36384cb0d2a19f409d823308f60bd441a85090ec904ee24d873d08ea12e208cc06903521b6c3df82290996073434a869d0c0a07d43a8811900b21ba409d41f58db6027c119847b10c20bd4458877b0a0a1b842af872504ee0bba0d4c1f510ea06a4436406583ae065410b80c503e2087c0ff820b0526156424d80650ab6015c2a1829b053e0e2c03480a1030d087e062821f044608fe39680688447087c10b81950a860a8414f805f0a4215ec062830705ee003417f801f04460e9c0f68235081603d434982f500ea0d4a111c195042e150c14f829b0716085c006801500d6064c617801f047202e210fc05703ae065410b854303e20314183829b053e005417f838b07420ee40508691135e098c23d8069030e0a4c10f8422830f099411188750daa20ac42d818701860ad421380d70bfe19f4519845f0b360e52111c527044617042b18831047e1b6a132c7df0f961aec0618229159a132a131c015042e065414d8543053e0e2c34880c506120bfc0cc84ed05ea09363bf806883af065410b80c5109e075c034423f8d3a030c30280d683af21542a1830705360a7c00a82ff0b8216fc2de87d31066212c147842307161a443748caa8277211436d813b0e49068e5a382c9167d065606280ff00d2075c0d1809f018a04d413981f105420a742e085bf07da02bc1b08207051e141423782910936065445b855e842f031407f41d7818a03fc0f881a3018a04d413982f7001a075c1f680690b7e02bc1b0829104b201d427e88c083af17040344199893e066424b41a384e607c4062813504c60902062c1a3049a031400c81d717d904ee114813a83af0064119849e818b068c126830905ee15d406284bd1831031603480c5034609340f882410bae09ca062c5570aea08ec0d1824d03e2075c06287910f020a943c4823f042e01a211fc5430aae15d411d829b053e09ec3a1423b85420a7c13442178f3217543c641d7834609cc3ef81d704f20a2a062c575034609340f880c503ae09041f6827900d2175405786cd042d0876031823a842f2f141e740c5843a14ac28a820103ee09340f88069052603120d1c24d0aae09942ba8217034607dc100826f047e1e6410e82ab0fb60a345e282590da21aac38042ab84ca085c126857504020bdc17f82ab113e0d8a155c21700d20a244f9423f84de08fc2eb8068847f0aac0f8824d04de099410b85570aea068c2a087810a56087403480c5840215d414d829f047e16bc5de83ff07d21c5c3e580c50ac61cec34a869d0f8e28cc302839507160ee416580a101ae1aea155c2ab04c90c36100828a84df099410b820103ee093443281c505261f7a132c265002e0764438426b8ee201a2132c0170f4209bc00c424d813e093400b8265042e21c413587a104df08ac5f6426b813e085c00b8c5317fa1d32132c24d002e09e45e281f106120bdc13284c10dae21c4428822909960a9429386971032188c1358ba30f4109ae17b800d177605ea132c24d04f22f1404f81f1113a075c291854504e60994152826f04d60aee5f88229014e1792132c1d90f11093604f81f100322fa444e81d7042e09cc1f6824d036e1d7a126c1f1054a0764135423b8de20a9437d42178a8222720f9c09f03e507c611d809f03e2085c132824d03e707cc00c424d842e07c43e187ef049a1fea132c7c30fde20042e38068847707c43e182170fde09943fb41f1842e1fbc1ad81f104f22f1415d87f7051608ea15dc09f113a150c29c83d283e30d6c10b87ef100207c404f80690b7e1fec2aa82f7001a0a4412c855f02f507c640082170fde07c43fb427d80ea230211dc89d00d214e42ea87fa842f09f43fb82170ff608ec40082638b7a01a211dc27d0fee0aec10b87fb00d2175c62987c2842f09f420b823b1002005c1db82170ffa0f14186423b857611fc3f98551047609f43fb80170ffa0f1435f806909160eac2e287f10fda1f0c06185130dfa0a4c3ad878504c605bc28481cb0d090aee15d835b802e1ff215dc2bb0ff61cd413e87f7082e0f1403483b7042e0c3440085c50f8608dc17a81bd0eb50c3603486bf0a721fdc17b800d113a073c1008b870f0a2f6c27d80a70cfe27ba15dc27d0aba127c13e87f700d2005c2eb85bd0ffa1f0c40082ab8a8209e444e828b83ee0a4a13ec28b05561fec00b87fd04fa1cd40da875b08ea126a155c735001a00541e2801700d61ff414781c10f850a3e1b082f7001a0a4404a825900e90a2e14584910ff50a2e23d8361013e005c3fe827d0fe20a2c3e18233052213c414985050416157a145c527002e1ff4034809f044617042b188010d2e227431185450f261e1213ec361013e0bdc2a084b7048601a444e88010b821f0c66e827590be2302139c8170ff60a94427426f8d7e0a94365426b8a8215143c84269839e151429042678aaa0f32132c5db00d109362ec8068849709a413287be84870a8414d84b708b108fe31387cf0fbe17543ed415b82b620bc3e742318f4a02dc40e422f8a06165210dc7cb07d61f9a10ac00d003e1bfa107c0b9071507d60fa85c30b7a20f20fac715107107ce29c889c83db02c40f641f18b8601a20f6c5430575075e2a1889c83a70b2c52c41b3946619ca0d4c5bd0baa21120d1c2a1053e073c658419985420a740b94187845208843ef40198032) (ReplayFast.packedGroup 6 0x86c02c8a5308ee0ad43eb408f815e07c203ac01b00ea0d740328555011e157c148801b00ea0d74032808f0a7222741db806906c207d424580a70fb607043a240a783861d442e28732811f006c03a835d00ca0edc034836106120bfc0fb82010406327c1498bdb03ea122c23984e7035e02f43a281c50e6501d600d82ff0e4d006e04780ed0036029c03a8068816f07442bd8134814f08e404782ed027501d60ad848f0e59006e04783c1011e03b405380b90036007c1e1800d076a02ec433824c8037007c1e1800d076a02ec43382f700ea151418380210782121403480b7092605840f78251003502e60768069011e0f04053830705fe0ea4211841504aa1dfc1768493012601fc05c80bd0ea2170439940bd838206d43ab40b98fbe07043a440a7811e0f0c0768307001a0bfc00f80a701820f041da83a9017a01a42118415017209643bf809f092603a4502855f01f902e608681210125029e04783c301da046405383b50de21b94358853718d2188c34b83c10e0a02dc2b040a7811e007c00680b9076a1adc053857b023203b41e0806902ce04dc144825d15a904de3ef87810d7614a415d40a7811e003400f8137078602e41da80a70d6e280c4f740a7803e003405c809f0de21b9438086b11976029c4f74137826e0464076808f026a01a405b877f07860ed42838493090a1adc12e816482cf207440b85c10f8d0596010800d02c62b6a09bc13705ee003403a81d10492091c105855f151d04de17b800d00ea0c1c00f80f1026e024209ac5550a721b9a08cc30d02320a442af812383fe22da08cc2f7001a09f2076c08f05da03f4047830905ee03b42468493097903b62ab85750476067c0ca855f16690306176808e815f02bc0c383ec811f01940cc817f0472019429c830905ee023c060857503e62082060c08f00ca0304034800d002a0464248806b00ca01a40478119092211dc076411983ae0192076c08f02fe07c4032853901821554150829f0932027c290857b01da0fb409a824b0756108c1f4817081db0194047829d03e201a418382ff076e0e9420581d301fa00840068161053a0bdc3f281a30b361e5c3f3408f82fe0304034806503e2122c2418473011e04640ad83b701d9046629c800d113a32540ca40ed8ad201a40ad83ab01d9023e2aa825b011e05940ca855e81db0c1c17f806902b6108c20a80ed07d214e42aa800d003e164c2ca851d058202f4086811f0246084c0b481190d761f2c3e387810e66030c053853700b2180208cc24b023217143a287b3104e215c368822502cd046643087a50db620c43a881cb0432030c15a8758818306a4060806502fe0c2417b82390231074e0e982c9059e294a0e9c1d316f106a603283bf00d205fc00c8539078a12bc0b28195113a04d4241815a832b280c4ff40c182fe065406081eb0351030603283bf002e15540f882a1053e0c34122852102b214e406041eb80ca006429c8a2111390656032851d0a1e06a444e8194835301941e283bf00d205fc07f81350906023c148815a826b03fc03481f1026a02bc2e3823907d905fe0f58a2103d601940d4853902fe155418382a1053e007c290857b01ea07b405f808f811e228a0ebc15b076e07d205fc0650a7207c417b800d003e01d40eb80bf043907d60f883ed0482171409a41ed835216540f5c065035205fc2aa81f10042003414e81ed0abe07ac24884b702c62d641648b3283db00345018c5d13b107ae0348065035214e40bf855503e2003400f829d113a157c0f5815b078a0edc05c81ed16b21adc1648af283db1c0437585c50e1907ae2aa88b483af0a6c006829f003e0efc10741a9833201920bfc06502fe066607f81958c5200620bfc06502fe0b0407e41878b8e04d20bfc62502fe0fbc048417f80ca05fc0f5872f002a26ba0bfc0650aaa073c18482f70abe04662608483097d03160828c5c811f007417b88c10126217c0c980e880cb019406282a10536003400a82ff00d203fc2a0808f0efe0c3408c851304660a4c148820b04ee09642af80830722064c22c4119818a01a4047877f061a0194034877f01fe325c148854105420a6c010800d04ae157c59c408f80ca031407f854105ee12dc1218487011e165413a80e984b631ca05bc70d0e0a1704375408f80ca031407f8541096e121c121806906c21cb42ca825718e50196062830705360a7c00f829d032a019405b808900d203fc2a1838b01be023c1b0872d07a20a44182824f04b20d94208408f85ee0bfc04740b780ca065406282f705fe02dc047c3630536003414f801f00d203fc3bf854305220e2c1dc8259011d02de1b0829b001a0a7c00a82ff00d203fc3968543045e0e2c12c8bb3042a023417a88b880cb031408c823f018a0464034877f013e065414d82170a860a7c1c581f100ca0ee41d081d7054205fc24d855908ea14842bd80a1001a0254049801d18ba02dc0748527052a158c34b862303b61cac0e0878082ff1dfc050829d08f6061c1678c888233019410b80c506120bfc08c828f093e066428984ec8233019410b8195023207b409dc00d012a32cc049411983e2075c0ca82170a860314150829b0042003414f86770716028403481a9013e14842bd81190daa04ec24d874908ea0164112877302d605fc3ce8161185d04ee04f823308f60bd445888b50a09)) (q (ReplayFast.packedGroup 6 0x1ce51b813b02c501ae1a38092802f01a403586dd107e131464d804516da0b246308b95183a1f8400b86550ca60444089812b0be22c2c3d183e102de2f0457e8029181e0dec154406b80d620fc562406b8dba20fc61f405d80ba03b4035807305c62a3a039c0ed00ba01ac5488a67015e2a02035c6dd00d601a40398b95158a12c45b6407380d20d1c4318093089603e40c9870b00e601d455a8b6b008a106c66a84ee80eb02bc18f82991586103c2538653094a2a7c0828ab280d701a40358b9b158a2db45b3815a80d701a45018347012601cc035841f159202bc5b8406b8326112c0ba803500da1c2c4128c1308de01cc0d8831f00ea2ad40b48253008a1af420085f9058e19c424d806b14f20f141d982b5129501d62258175006a01b40c9870b104a304c237815f10c60b245f986550ca604ac2f880ff00ea303c1bb82ed0d92241424d84af0aaa1594423811c81ff08b409b4075815e2a72039cac716de1a9c2f8865302362fca02ec0ed00ba01cc0348a91151a03fc547812508362fcc32c8671094e06843c18a9280e701d403480730dba0d1c18f829902e2218c0428a4f14b6046425382c908360d241eb8a3f020a2932039c6dd068e05c443184f902ee05ac082807282d705ac63e816316d6051c5774177845a13e4039c177083601cc5b5417782c62d4a0b8c01d16d905ae5848b050836058a03ac069172e106c0428a5f02c61b745b7405d81da01745018a91151e03fc03a812585c62a0203aca8f08960fa418f840f0caa196430e867100e628dc0178193094e068441b84d307aa166453f807502c212b42c68583029e08f203ac193005e112c4ee83430eba05d40f281dd024a0e5c20a405d80ba01a403a841f0dba2dc203ac0750dba0214527407580ea0c7418d8b6c80eb1b74034807502d313e45b7407580860b341a886570bd62eac577861116a501761a3805d063a007202ec347010a01a45018169082e107c00e8a6105920fa418f802700e613cc021834310c6112c25e8bc3097612b43698075030206440c5805d024a10342f34169868e02140348bf30caa19643388163003a05ac0b48cc1149905ae2538a5e82d3046409582c9063e0a6451f82f314be27344e483db07b229e4526845d045a28f40148c0f055214cc3184073804e01cc2f74167868602f20b2c41f08362e820b1c043059a0c7c0138bf3002e2efc32a865301a204ac3228c39055219ec15b40ed81da2d2a0adc2c9063e326c1a541598682302c369414381a21f520a0c009175d04ee20f8a92826f2d7c35e8ab281fb13ec46640ed81da29f44068b3a81db01a407680fd14fa13f425482c9010a2abc0228c6116920d0403d8b4f0ca613ec60640fd94fa01a409a8a4715be009c06880fd177d04d61168b3481fb107c5a740ed81fa03b208dc41f173d03f653e8b4d015e021455740ed80d203f4076411989f2297a07fc4f9152103f627c80f589f62e7a076cc0d0cae17ac53e8b35045a291c56f80d102650036006863a81d3003419a40d7801a328206ac00d179d034e0068872819300341fe40c3801a15e2060c00d0f9102fe00684d6817b003418840b985ca206a05bc091008e3192034c06914e902be19280ae81430a9c5d382a880d32c840348347012600c405b8b1b16320b2419286a70be2194c050834c816f01a455240af8d7a196c207406980d2021452040a789ca1a8a047c559191d01a65908a75011e01a2050c4fb1649023e41f8b1480d320340348b1a80eb09c40af4073863e0b34606865f03d22f4c32986570a66109c0b686450bd610dc0f08c83026619d406181b280d30c7c1668b191646103c01384f917a6195432c86530cae197c0f48427106e19c432285eb0a66129c0d08437190604cc269867501860fc40d940658b962472011c02311da23cc0de88f88047008c47581bf11e1008e0dd81c711e900862a3836a803f196c5c8401b801a05dc0be80228033003438f8c9d0b5d0056203871e801b01cc00a800d0031005e18f8bf317620ae2006c017002a003403a8870801b005400f884100360ddc2ae806500d213cc1af8493077a1d3436b848510a2032434a86970d3a19f4311860508f221740b684630d1a0ca40068bbb11961c241d180a10282046c416400d802a1d344288527044e157403282c7004200343d0816303b600a40f48b4280d31574047801f80360edc1da806480370a1400a801b04f2007c03a82930cd601a2047c01504d501d6314801a803f006c00a8017003e120c24780d4803f005c00a830905ee01942498479090a130436f84e10e9a06d43bb401b81fe005600d801505d2019200ac01b00ea005417480b7060e007c66e86fd02b203d405f40158a7201d43a380b700360c24006801505fe0a74034808f02b60d741e283b7075607c40fa84730916139c03580af014e1ccc35d87db0f961f5c02c84c70bf9029e2a785c504961ecc368882710ae1d140e680a6815f1f9c3df88310db61d44430824b039a154c053c0590442030c0b6861917f5023e03480b700ea006c17b800d002a0d7c1b08491090607c40478377077e0e94361806b0142029c42287e710aa1b6c3a8814301a608c40bd40a7860e0bfc205854f014e1ebc3e7881f0d8e1cf40e6826d00b2088406180d70bfe2f8c0b5816d0eca11d441a40a7853a171c39986bb0f96) (q (ReplayFast.packedGroup 6 0x13d40d9406b96da01ac1a38017014501ae01082dd00d5028e035804716fd01ae051806b03c1028e018802080d70084018806b17362e54590813700d62e6c5908b95158a2e442f88b9d0ca6028a057c1a5017501ae5c28021802e00845bf806b05c600840f8406b804202bc0ed4021804201aa05dc1a10175008602980cb0c7a03ec0658a1302721a84501834706360cfc03782d30d0e32fc4648c11087a11cc2388021173a030c1d0816303da05f207dc0cb0562032c18c80fb14f904e616880cb80d602bc5b680af068e011c5b78139015e0c8c0658177015e0d1c5b5865d198504e6057832302ae032e1a3804702d102be0658a5d015e010419280cb059e1a8435240af81960d1c15180ae8197005c0658a5102720d1c02380cb14bd04e6065814714b613e409c831d033608b451e8a41187a1954304838f147e3304523419b819629320abc39b0676014c61a82c5058e31b20a3c34715e2024a09cca370197032c0a38017068e011c5c08157045a005c01382cf052e0c8c27c8c1f027207a432a86590a6619c45798a1b0342085a0abc01716ad051e0eb80cb80d60d1c023805302ae032c548822d063a2bfc5918b4d03ba051c3ff820e8197055c029833f00de009c1678297064613e460f813903d2195432c85330c3a19c4509822d063a086401a8cc10342129c53c82f308b60f541b482c5017a032c187814f0336073410a42198a660a5c56f83791402068410a4157868e011c0ab8b5e842f0de410a415786460b3c60f86590ce213e40ab40f5808e03d210ac21509460bcc26984d10ae2109c31842158a9e154426a4213858a11e415f420f972e011c5ca4137826e2e72101c4a70405053620b80f9029907be2ad81ee841702a462f41ab83562a3209bc0a309ea04da101c1a70f0503fe18c8451108e03fa05dcaa7008e2aa204dc3e701360db405d41b3883206ca0fac2dd150907ce28685190716099a0f8c017167906ce0d9834e83df1564161401f8836007a03cc0a900f107ae5978cc2803f007c66141e1802e2dfa0eecb5f19822c320ebc017150906ae20d8a7482e7125c0b9849e833313ac05687b482ef19643388157990e1ae2098c177199225fa08ac115171204c408a804708462e5c27a841f051225ec26e81dc8273009c167865e82632c7c08ac1150262108c02381d70b36107409c8289035504e627b81d682632c7408ac04709f6055c08a859b084604e208ac13102ae0a240f5831d09f61064023842303c225ec0428305022a33042c484dd0331045649488ff022a2c32098c157051207ac27d84190846011c0f0897b01260c14015813111fe045408b8aa083db33842d5857f0179055e0f6859b03d613ec20c80470846055a0d9c6590ca619c432681b282af0c740ab89b483db011c59141eb89f6011c211809103d604e42cd8a9083d713ec20c8069164604dc6614139883204e20f0c291196e25ea09cc9b5035616c4404846d0b562a64143828312ce15ac0bc88ff022a04e42128017111a18e41d983bf085e26b434789aa826f0cfc029859b064210643298137099e19340ce845b0df20fec1624137867e014c27a8419065a166c32c8653099e19c4326845b0f060b14178813683bb06844a741db802e2d8a0ebc047171906ae4da846d12f506a64448059122906664a781b51245061e4c9896b0b8a2662092c99f134616d44d040e392da174c4d040518bae2652023c0e3035213f40d583450952061c09281991812075c02380d300a1075e071883f012906ae0d4834509fa2ea40d584a901c6061c0928199181220fc028809483a70c0466741cb82ca2ca20bbc5d102ed070622587e48043156c01041b3865a136a0d7c43b06dd06a6071883f0121044623f8110814f13f425480a6834717544b7403d920600f4486419f863a12f20ccca031431062e6098aea8313155c2bf852106e20db41e7418789fa12a4071844b067a11ac6318111031621aa0b1c163030e06245c4417d936205f44d94195846631ba0bdc5cf02f5064638e85b90b9624ca0b1c163171d062620e8b1c830f107c20c8b1e82ff26d44d985bb12f505f62da89b482f717542ed898882f318fc0bc89b70bae25fa0bcc5d10b9e17244be41778b6e173c4c041718e3a226c492416f850600620b5c6350ace26dc2dd897c815b0a0c13f84ec814b331405689bf014a17244c5416398fa2c92071c12501c62cf20adc58f0a4104ee19e84a909fa11ac667405580aa0442071c4fd02c604ec071806d063a1a2419e84a90f7a11ac0ad81790221058e071806d063a1a2409d805302b70cf423586a3058a15fc264413b89fa038c19e84a900da0c7434483e119a104de1c683f481c7025416e8125167900ae01580c4807f0a2401f40a9822e02a2028c047032600bc02880e2824b005c544883f1685046e0f187668233146c0c4409b813602641f3411199a613aa07fc071088202f207ec455085903b603b8cbc8037006c237405d895a017203ac075159d034e141879a815f05c4562407595ca2b8c0698ae080e7179c09940178566005a02ec3df017900f60da893c802f03b402e8017197a03b402e801700d200f4547844b09fa29fc0c9875d0d162f0c0f1825704b6322c5498063051203f201ec0ed00ba005c0348a03068a01bc21f89dd151e12a427e8073150200f441d86ed1451) (ReplayFast.packedGroup 6 0x1c010807701b6022c0c04021800e01dc010805703020472010c0070042024402a80770302037c01681cd015a1084280815905d2276c039819300960504024810f01b901ce06f802d039a02b417d84210a020564174834100ea07f4106839d009204443bc404b80aa01dc0c0802d032631940f18698804301dc02a800707c20d040108421030214040e682e902b2047c17d80ad009601cc4e9807581be00b40c680490ad203841c44073805a0f8404c80710682055408187c103be074406b808e8097073405682fb00aa01dc0c0834107c2108408f850114c63194009804b032600b41a081ad035e32540c7808e8043015407a80b70041001e003807300ea015c03e807b066e0c5c28082e90212105c58f8b0300820cbc05483d700f217d42fb86490cde0fe41fb8599071a0af41978041052e194425084e708b603cc58d407d80ae0154046807a80eb01cc003805700aa01d403d831705d2042420b807d16b502360198101176501f665b8033022e1d2c2fb8617029203e45d9407b80ee024a03ac055020e00cc02b8077055d01ce0ed80078396001c0238055011608b45264007839628dc53a805514fe2a3403b8073028e011c17580d9082e0cdc0b280df005a0c542548a7115260f5c03e8615152e03e40bb80070b1a026c05e407381be00b4023833709520594604831500e2026408180bd10a607540cd8815085205a202ac05503e2078202ac05515de01cc02a81ea80e701540f0804700e6022c5274073950201560f081f100e607bc0f08047062a0cdc0b284a900aa29bc56c806d017a01d4568811300f604ec57a407b825e10cc0cf40758952011c18a833700da02f44f881651812131407381b300e9015603981ef03c212a40b28047066e01dc02a807b03ca2bcc19780270152305410585f50c9217cc09584c5180a05b4050407b89520594023833718120c5403880bd00f627b40d98adc80f712a40238315066e02f41ea816505d201ea039c1f503de07840398b03012e023404b8047062a2c7c1be80f910be2c52046cb0314ee018c1be407383de07840238315066e12a40688073011a01b40ee813b017907d60fa81e10952011c18a833700e202f40b28c0913ea06cc58a41f583c212a40238315066e01c405e81ef01a201cc09d81dd83ba2df2039c047066e0594254807283e3327c023408d80ee07d404641ef83c2011c0f7808b107e291a0f7c15f14f907ae5b58b1903a62dc20f0c1eb03c2036a0f5cafd039607a65ca8b2103a62e720f2c2cb15e5047e08f8c5a83c3072c02b80770303073418b808c80f70cbc013829700820b2c03d85e70c82301c15481810866325c24c849f08b6119c2b28c370c8e192c17985fb09421d2c03c80bd13d220520edc05703b501ce1c3807283bb2c6c0e98b8283b701dc04641d785962a120e9c0d1022e1d2c4fe814a8397072c52e41cd8a0219fa0e5c0db01162a3a0e0c0c3071e01a20cec117152d029e0238337014d03be40a81d101dd01ee19582990c5e128403d418b86c2249202ac46b00aa1ab203ec32f02ca17c4326807d07f206742cc818a81d3242c49d8975037a0d844bb40ad8b520bec17c82fd066e03a41ab80ad17a106ce1f183e508862f0a0d7c3e10d8a290a0d5ca6b0f59066627b8202811f023c0cc4079865e01e20cdc30b03a503f607e804682bf057c0e0418b82ae2ea20bec15f0c6d05de0af8bdc813b0f8c04e417586e6011a0b4c42d008d03560af80d481b30364023416589fe011a0b0c1af0c25057e18a804682af0cdc0234153928e24040e38938828f045c0898a72801f003c5a24139801e287a09bc00f16b104760078a8a81f7003c51140f5801e28d2076c00f1511036e0078b8a8197003c5c740c3801e2e2205dc00f16d102be0078af88147003c5c6406b801e2c72034c00f160d01360078b76807b003c52b402b801e2d0a010c00f14f5007e0078ac0802f2afc007c017068e01ac0238021001e0214548400f802e003c1a3806b008e2b1a00bc00f00d6008400f808509f2005c01e8069045a00ac61e86550c120132034c021003e02140078ab2807b00f400b404d953a0e3c54f40178042005c5c2801f010a003c561403d802e0d1c010801f010a0bb4191800f155602bc05140178042007c0428017001e2af200fc02105da0c8c27c81d7170a06ac65e8cbf08b607aa007c04d0042007c017807700d6280c1a380470896064c17681b111c603b4036886302ea1c2c0b0882502be1b240a980db095e003c3458c79189a04742568069093611bc5c2821303960eb401e409180ee0242026c34700d6011c03b8021003e06c40c9844b009a00bc50181a505da238c076806d10c605d40b0882502be1c2c0a986c901b612bc0078c79023a12b4034849b08de2e142118c7d120624f2034c565077e0ecc0c5404d80d6007c03b8347004202444318069009a0b6c0f7802f08961b240c9815f095e04743458c4d095a084c1cc81e5162d007e1a3801f017603d403540bb962a007c06180bb064a0d3c32985f1064a0d1c03580470dde2e5a061c01f002e0d1c035804700422e145c040bb868e01ac0238164803f2c54010801f03e22e145a4406b868e01ac00e8ac5004202ec06181e105ba2e5400f8b9a818700845c281e081770c94010806905b62e1459382dd1656069459680a38042)))) (q (q (ReplayFast.packedGroup 6 0x5c0038087026d001e256851d0a36145c0b0831d0b1a12b426084bf002e01b400f8067000d007e1a1805c8007005c0438002801700c44494009925e24ac2da892c8007000c254830b060604dc0048007009a005c05d8085007a0b2c021822d015e01ac0688027063a028c036805b0bce17b4322861701963094144802b071a218c0a68024800f005c042803d063a08b4003800a8013005c02987ff063a12a411680a3019601ac05780c3006601a4003ccc10055000e00b831d003e04dc001864f15e20b644648cbf073211a400384bd0982027c0ad400788e2177c08a80fa8007005c042803d045a0c74036800700060024005c0bb00d602bc02681c101a2182c2f581328007011c05184c10b1e002c25e809f008e028c1a180bd07ba02ec013829700d602bc09c8069009a034429080970652010c16581330bd2179c0018645029e2042005c32700d602bc03480c30092032a004c16707ba017c09c85de800f005c042822d063a01b406281050012002c653804107c6001c01f8485005900fe25e84c10846027c23c858f0862148410881ff116607ca003c3e3007e12f42608423013e163c2448007102a10c423b8c28807f0f8c223843b0f9a00fc2ad821103fe22cc1e54041817a0204078403f87c6205407787cd040a07dc6498cb4803f021c00bc09300e601040b4816502ee16342548157063a01b46048017003e00fc09480350bbd00fe038804500aa034401f4071808205940bb858f02d2055c18e806d095202f460480c118fe205421480a6808b01c4048403f808a023401f80a080e3005c045801e80ab015404c4041802e01f200fc047003d005e020801700ab08b4049401790c6015408681a110c6005c26281b10896140c25d825900e6023427b894080ab005c02a831d1982112c3098503097615dc3ec81a1098a06c4174829100ee32dc49f893b054a24e202ac055002e0ab40474055802e0c5c03684c5036210e444585030896327c3fc805503da01e403840ab82ca2f2a054c87b11a20164452400180022b12050c001153d026e0008a668133000454e409380022aca048c0011471023e0008aac811b0004564407d80022b1a00fc001003d01de0008aa280e70004552407180022aea02ac001156d01160008ac28083000455740358002279a00bc001002d00ce2cd832d083a19b2018c8910b6a223a017c001005200bc00b808b14cd00be042808901d900a6000803d1472021c51b402580fa02f2003c21103fe039433b4001800e015406d809110c603e418e8001014604dc1168cc100d602bc0348097034e00cc42c803d018602e45c280bb009a00a43b5814f006a112c316400780aa00bc0128045011606940038a41193e296c5c8808d14c1001e022877d0bf219c40038c9f163e06645924007804201143be85f70c2e17e430f81a5000e218c07c8077082e10841b0835d00622e6427b82890362251c36c81c88063010401884ef01a22d841168b00808b001c43180f90116297c5918041193e2e5c0188b9e800f03f4003402596ba023c022802f062e184442f8cc1164229745bf8afd01f22c2c012809706fa0ddc0388b95015611dc039408f811600ba022c02f011629740178317011e19fc170850116da0b2c022802f006a01dc1748b9b173a2c843be81a5051217d42f5886f07222bf40838291036224e2047cb9505c2001c5cd877d034a2c845ce808d89ee0232017c02f151d02362fb866f0bf219c4198859b083a045c6528782805f00045488c9f151a00bc51b877d0bf219c40cc8a92805f0004017405580aa00ac64f8b4a80ab00ac53e8b4b055a2d240038b4d034a2cec0458b15148e015408b85f90bee187c30b82e90a06023c59e808d026a2b7a047cb4d16920c5c036833303da2d3c2cd828909ee052c4d180590391023601482cb028501f60ae840b00f70f7c2be80bc80f313dc2cd895880430ba4010407589ee2992039c2d50f8900be22581930a060bac017870b02a2184c3fc84ab17fd01c616a80cf172901565c88b48809723bc48b813d1211012620e80cc807701644974031833a27f449a402d822a032a010c31517b2140c22587f480030084000800706260732000c007000203e4209802c800300040038021007600b40188b0301162c7c56b80eb148100c6003802105be30441c28381000e1a1c0368313066e27dc4fa8054805b29d4000c007004200b4000803101f2104a018c03b00c500060168007004200ec018808b0002296c58480b315f50006000804b160202cc587400194c2000451f4031951a29c45498001833a000430a402d804200b40038313151a2d6c6608b48805b01dc01680f903aa001c010803b05be0cdc018808b18221a1c1c08049089207a457e4049939e01d2018c007007629b454981d3146e00c4547402d800e008403882df06260cdc0168049151a289c5128c110d0e0e041c280558e06113405e4049800e00ec16f833700923044343838100aa32dc03989cf139601d607f8a5c80e7045c3a5804b0bee2c0430b814480ab0414209404b8e9617dc30b819c8093045c1978a6d152628dc20e80d1035500b6010802d01162a32016c02101160b7408b8a93150a00b454b403380ae01ea016c9fd05cd008602380da800f0084003802d16a601540198107176500b60038a80804302ec003c00703e2) (ReplayFast.packedGroup 6 0xd7c021805f080e101403983d10792013c28080a103f2015c05a80b115da098453f400786b2017c280809080030064004800b0aae105c00b803b00be009400f835d06ae0d84210803f0002001c35a85a7011e06140c18023007a127c24e84e300de007400988990bbe0dc41b6801505122c4c1658b10802b260c4bc896301d2153409f80f680270064004800b00760d5c02f842100020d841ae849d09c601bc233849f000e00fc04681f90412010c00f8025002a15240c483890026015a00ac015003b06f40e389430b92251200ac04300a20a2453a4013802600e453f400b80ba02941b0803a8013002401380990016081c00c850309ba01f417480c6801705f404c4009805e0c34091801500120d84049800300da108a004c019002a005c00580090dd209dc0358305061a048c00e835d009200dc096804502ea00c424f80330bbe0e640404045804a13dc0598077173500de1ab835d019d007618681230126000c211801d006e1bd2005c015002e00640058059008a0122005c0170dd208d4035800b037a21fc44085b51105005e034840308460d5c00b404586ba00ea00ac6e9046a0064022805500b2019400a806b00e2173c2e581b512ad01c6374822b00d601c44ad81bd137901c62ea8bfd12c1005613b806900e20d7c03d8015001901ee03d85b90b96269a03dc9a50b7e26a2038c30d0246024c001816300db007401b850480cb01ac03281b512a501960358065036a2542032c06b0b6a01940da895480cb172413b806900d6005400681b5129d003600683590126000c18d801c80ab01ac02a81b510f901560358055036a220202ac5cb036a21fa022c019014e011402a800f04ee0064053801500d2024c1aa802d014212a404c40558032246c0328916808b09dc00a86e9046a0c1414882c700760094022806d0d6a16bc5dc811907a50116163812d08120f4201dc00f0125009e02680da8033003c07680950032022c04c4019812a01c401d8501004e00a4012805f05f20c2c2bf804506ba021446a8019000e023c1e280a900aa00f2022c09505f21b8a01dc0950a0201c40138045078a01141ae8029012e02b42dd89a30076224a038c0950bc201ec280807080f7178404a82370dd2021c008801f05f61404174807a804f025400f84f3004e08dc31485e10dd20bd4038808709d20bec008847d00f702241db830b0aaa15941d58c80804f025404d84f3003e155404c80ab011612a4239807b0336019c01340b7804a02ce5bf82cb16d9026e0128315009601dc5b681e70051025604a83150131025604a809b0a06026202ac28900aa2c62057c043004a075c54040ad9122268402c892c812f0d841ae8029015202b40d485b7012d02b64b885b712e502a6332888500b2243a050c01900ce16b204ac361013212ec25f8c850a760f1404c801f0aaa211c1b0835d008600a402f842107560edc04e809506ea042c0318011015202840e181c51141029e0c88170801f000c0074045814e01142e985c71381029e02289870b722612051c4690105028618284dd125201ca04dc2e901110266547800f8132007436e800e8133010c547405192ba07644c1404b862a2c84028835706aa0d64025899312da04f447d806b0079012e028835706aa0d6401e806b0386012a028c31506b20d541ab809b00d6028404c8b9d00a2068c4b54099862a026417d835906aa0d5c04d806b014211fc3a7807b173a13dc5958289030e170c4b9409986b20d541ab8099062a2e7204cc099132d02864c9896d11f604f4590409b86aa0d6404d8947036e25b204dc355038a06e449c40518bb6014201ec153013600f44b6409b837a06fc484409981c6176c2e78970812f221c02c891280af015c072405b80ae065a014c05b0051009e2818026806708dc019407180e21aa203dc07109cd019e033807a812b0c2c414884680ef0b5c03b409380ae025200ec01d0175009602182e114f9005e00b816e800300940004007802e001a030c061000100b60168000804f005c013407b802e01ea00dc0170035024600b81ec811f2a54000408d81a6000200cc0170031003600b800c811703540004089998e0002043c79b0001021600b80c8810732fc00040819192000200ec01d000101fe327800080fb1be40004079824e000203bc453000101d600b80be80e7020c000404f809e0002038c345000101be00b80bc80db0484000406b80fe0002034c0810001019e1a1800080bf0ce4000405380a6000202ec16b00ba172c2df85d91319017602e85c70ba6270a02ec9890b72262a02dc089000101561658b1a809b000c0764049824a01244d485bd134901262db85c9134d011e0bc817b008e174c2e58982808f05ec4c285d913790116098817e8063000418a83e50061010e04380008083335c000401780de000604d8017000100fe0528661003100f60dd8918806b143c259403383f608cc0634031895a00b603783390179009e18a81290761009619c806f06ae07b200fc09f003e19fc0fb82010526145418a851d0b2207440e7825f1415007e01a8089010e147c102801f18c60e7c174851d040207dc2d7829313a2277c4f089e313ae27140ba828900fe2edc4ea82cb12d223dc1f98972803f080428e85b303ee0a4c5128a2d13ea027c14480751455000e4068002800f0a0400c40038006)) (q (ReplayFast.packedGroup 3 0x1402680db000b0024021800514e90026004802900be0004029800d001601dc04880790141003623f8060800b0a2400680990a060004002804706ba19944b885c912dd00360578028801300a41aa800106ae0d64023847f01060c5405b804a800f010c53f4005891612ea000c02f00120064000803b000a001c49885d90bae249c1b0892c800f17342e885d3031624aa002c0191222244c2e485cb121e0d8448640018076002400c8001008e002c2ab805f06be0d64003804100ce004c016800d00ea057403c83970022001400a85110036126c25a8034802b027c2154013803200240058001008e0d6400380671006) (q (ReplayFast.packedGroup 2 0x112c010815f05d2184c2558503000216342c7800502e60edc1e2811b003e0c542aa8843075602740858063004a29d44638a80800b01fc002400b801600aa004c05f0011002e0218a7c800b007c16b800480131ba417a8072800b028c63a8080800300040028233040e00bc02d809900061a2c2818092800b) (ReplayFast.packedGroup 1 0x78a930006001c0008003009a1652001c0990002001412b800b000600340ca8bf9001203b2006c44b0015001602680030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20217 : (runProg 6 (evenMask 217) (s20217,get4 s20217 0) p20217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h46 h52 h72 h80 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u18 := (R u24 (R u22 (R u21 Z1096 21) 22) 24)
  have u30 := (R u24 (R u22 (R u21 Z1097 21) 22) 24)
  have u6 := (R u24 (R u22 (R u21 Z1098 21) 22) 24)
  have u54 := (R u24 (R u22 (R u21 Z1099 21) 22) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s20217 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4588,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1383 91),(R (R (R Z6377 u18 18) u46 46) u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2416,Z3433⟩,⟨⟨(R u72 Z335 72),Z4977,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1597 91),(R (R (R Z6995 u6 6) u46 46) u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2683 116),Z3789⟩,⟨⟨Z702,Z5330,Z702,Z702⟩,⟨(R u101 Z1895 101),(R (R (R Z7282 u46 46) u110 110) u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u116 Z2891 116),Z4176⟩,⟨⟨Z989,Z5737,Z989,Z989⟩,⟨(R u108 Z2145 108),(R (R Z7785 u46 46) u110 110),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3144 121),Z4428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4626,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1400 27),(R Z6618 u54 54),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u108 Z2466 108),Z3563⟩,⟨⟨Z459,Z5077,Z459,Z459⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7066,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2700,Z3866⟩,⟨⟨Z765,Z5393,Z765,Z765⟩,⟨(R u37 Z1960 37),(R (R (R (R Z7476 u46 46) u54 54) u80 80) u110 110),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2945 121),Z4244⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z5784,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u108 Z2250 108),(R Z7848 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3233,Z4464⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1483,(R (R (R Z6787 u46 46) u80 80) u110 110),Z1483,Z1483⟩,Z2573,Z3632⟩,⟨⟨(R u27 Z518 27),Z5129,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1814,Z7150,Z1814,Z1814⟩,(R Z2804 u86 86),Z4088⟩,⟨⟨Z790,Z5538,Z790,Z790⟩,⟨(R u101 Z1998 101),(R (R Z7538 u18 18) u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2977 121),Z4296⟩,⟨⟨(R u24 (R u22 Z1212 22) 24),Z5871,(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,(R u108 Z2266 108),Z3271,Z4514⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4708,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1549,(R (R (R Z6873 u46 46) u110 110) u128 128),Z1549,Z1549⟩,(R Z2616 u52 52),Z3716⟩,⟨⟨(R u108 Z607 108),Z5171,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u116 Z1856 116),(R Z7210 u18 18),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2841,Z4134⟩,⟨⟨(R Z932 u86 86),Z5648,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u72 Z2057 72),(R (R (R (R Z7722 u30 30) u46 46) u110 110) u128 128),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R Z3074 u52 52),Z4390⟩,⟨⟨Z1347,(R (R Z6090 u6 6) u54 54),Z1347,Z1347⟩,(R u101 Z2317 101),Z3337,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4598,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1388 91),(R (R Z6398 u18 18) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2427,Z3443⟩,⟨⟨(R u72 Z386 72),Z5011,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u24 Z1626 24),(R (R (R Z7010 u6 6) u46 46) u110 110),(R u24 Z1626 24),(R u24 Z1626 24)⟩,(R u116 Z2687 116),Z3824⟩,⟨⟨(R Z718 u80 80),Z5363,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u101 Z1899 101),(R (R Z7383 u46 46) u110 110),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2924 57),Z4184⟩,⟨⟨Z1018,Z5750,Z1018,Z1018⟩,⟨(R u108 Z2159 108),(R (R Z7803 u46 46) u110 110),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R (R Z3181 u30 30) u46 46),Z4436⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4638,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z1404 27),(R (R (R Z6662 u46 46) u54 54) u110 110),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2516 121),Z3570⟩,⟨⟨Z478,Z5086,Z478,Z478⟩,⟨(R Z1735 u38 38),(R Z7080 u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u101 Z2729 101),Z3879⟩,⟨⟨(R Z771 u80 80),Z5402,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 Z1970 37),(R Z7481 u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2949 57),Z4260⟩,⟨⟨Z1193,Z5788,Z1193,Z1193⟩,(R u108 Z2254 108),Z3257,Z4476⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4676,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1499 u85 85),(R (R Z6805 u18 18) u128 128),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u116 Z2579 116),Z3645⟩,⟨⟨(R u91 Z548 91),Z5139,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1819,(R (R (R Z7162 u46 46) u110 110) u128 128),Z1819,Z1819⟩,Z2813,Z4098⟩,⟨⟨(R Z801 u8 8),Z5550,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z2032 u38 38),(R (R (R Z7552 u18 18) u46 46) u110 110),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2981 121),Z4304⟩,⟨⟨(R u24 (R Z1226 u8 8) 24),(R (R Z6005 u46 46) u110 110),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,(R u108 Z2270 108),Z3275,Z4522⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4716,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z1560 27),(R (R Z6903 u6 6) u18 18),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2623 116),Z3722⟩,⟨⟨Z621,Z5189,Z621,Z621⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z7239 u30 30),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,Z2854,Z4146⟩,⟨⟨Z936,Z5709,Z936,Z936⟩,⟨(R u57 Z2070 57),(R (R Z7742 u46 46) u110 110),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u116 (R u108 Z3098 108) 116),Z4400⟩,⟨⟨Z1355,(R Z6174 u80 80),Z1355,Z1355⟩,Z2382,Z3352,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4606,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1392 91),Z6538,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2432,Z3462⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5052,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z7025 u6 6) u46 46) u110 110),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u116 Z2691 116),Z3841⟩,⟨⟨Z724,Z5370,Z724,Z724⟩,⟨(R u101 Z1904 101),(R (R Z7401 u18 18) u80 80),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2932 121),Z4200⟩,⟨⟨(R u116 Z1030 116),Z5767,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z2193 u44 44),Z7810,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R (R Z3205 u110 110) u128 128),Z4448⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4648,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1424 91),(R Z6712 u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2537,Z3578⟩,⟨⟨Z498,Z5107,Z498,Z498⟩,⟨Z1763,(R Z7093 u18 18),Z1763,Z1763⟩,(R u101 Z2740 101),Z4052⟩,⟨⟨(R Z775 u80 80),Z5415,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 Z1974 37),(R (R Z7512 u18 18) u30 30),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2953 57),Z4270⟩,⟨⟨(R (R Z1197 u85 85) u88 88),Z5847,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R u108 Z2258 108),(R Z3262 u128 128),Z4492⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1533,(R (R Z6850 u46 46) u110 110),Z1533,Z1533⟩,Z2584,Z3670⟩,⟨⟨Z576,Z5153,Z576,Z576⟩,⟨(R u108 Z1846 108),Z7183,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2829,Z4108⟩,⟨⟨(R u65 Z859 65),Z5569,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z7688 u30 30),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 (R u27 Z3014 27) 57),Z4312⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6042 u6 6) u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2274 108),Z3279,Z4530⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4724,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1571 27),(R (R (R Z6926 u6 6) u46 46) u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u116 Z2674 116),Z3756⟩,⟨⟨Z666,Z5204,Z666,Z666⟩,⟨(R u37 Z1885 37),Z7255,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2858,Z4156⟩,⟨⟨(R u91 Z967 91),Z5715,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2102 121),(R (R (R Z7758 u46 46) u110 110) u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3117 57),Z4410⟩,⟨⟨(R u27 Z1364 27),Z6214,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2394,Z3382,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1396 27),Z6570,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2443,Z3508⟩,⟨⟨(R u65 Z437 65),Z5066,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7037,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u116 Z2696 116),Z3861⟩,⟨⟨Z739,Z5378,Z739,Z739⟩,⟨(R u101 Z1937 101),(R (R (R Z7447 u46 46) u80 80) u110 110),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2937 121),Z4220⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),Z5773,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u108 Z2198 108),(R (R (R Z7836 u46 46) u110 110) u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3211,Z4456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4660,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1428 91),(R (R Z6742 u46 46) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2565 u18 18) u52 52),Z3593⟩,⟨⟨Z506,Z5112,Z506,Z506⟩,⟨Z1788,Z7135,Z1788,Z1788⟩,Z2800,Z4078⟩,⟨⟨Z783,Z5532,Z783,Z783⟩,⟨(R u101 Z1988 101),(R Z7522 u18 18),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2973 121),Z4284⟩,⟨⟨(R u24 (R u22 Z1205 22) 24),Z5851,(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,(R u108 Z2262 108),Z3267,Z4506⟩⟩,⟨⟨⟨Z161,Z4698,Z161,Z161⟩,⟨Z1542,Z6858,Z1542,Z1542⟩,Z2592,Z3694⟩,⟨⟨(R Z590 u44 44),Z5162,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z7197 u80 80),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2837,Z4118⟩,⟨⟨Z924,Z5583,Z924,Z924⟩,⟨(R u72 Z2053 72),(R (R (R Z7706 u30 30) u46 46) u110 110),(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R u121 (R u91 Z3040 91) 121),Z4382⟩,⟨⟨(R (R Z1329 u18 18) u30 30),(R Z6070 u6 6),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,(R u37 Z2294 37),Z3283,Z4538⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4732,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1586 91),(R (R (R Z6943 u6 6) u54 54) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2679 116),Z3780⟩,⟨⟨Z671,Z5264,Z671,Z671⟩,⟨(R u101 Z1891 101),(R (R Z7266 u46 46) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u24 Z2869 24),Z4166⟩,⟨⟨(R u91 Z979 91),Z5728,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2126,Z7771,Z2126,Z2126⟩,(R u121 Z3137 121),Z4418⟩,⟨⟨(R u91 Z1379 91),(R Z6362 u18 18),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2406,Z3388,Z4578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4590,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z1384 91),(R (R (R Z6378 u18 18) u46 46) u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2418,Z3434⟩,⟨⟨Z352,Z4978,Z352,Z352⟩,⟨(R u91 Z1598 91),(R Z6996 u6 6),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2684 116),Z3792⟩,⟨⟨Z703,Z5333,Z703,Z703⟩,⟨(R u101 Z1896 101),(R (R (R Z7301 u46 46) u80 80) u110 110),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u116 Z2897 116),Z4178⟩,⟨⟨(R u24 Z995 24),Z5747,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u108 Z2147 108),(R (R (R Z7786 u46 46) u110 110) u128 128),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3155,Z4430⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4628,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1401 27),(R Z6626 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3564⟩,⟨⟨Z471,Z5082,Z471,Z471⟩,⟨Z1712,(R (R Z7071 u30 30) u80 80),Z1712,Z1712⟩,(R u37 Z2712 37),Z3868⟩,⟨⟨Z766,Z5399,Z766,Z766⟩,⟨(R u37 Z1961 37),(R (R (R Z7477 u46 46) u80 80) u110 110),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2946,Z4248⟩,⟨⟨(R u24 Z1154 24),Z5785,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u108 Z2251 108),Z3234,Z4466⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4670,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1495 u85 85),(R (R Z6790 u54 54) u80 80),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2574,Z3633⟩,⟨⟨(R u27 Z522 27),Z5136,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1815,(R (R Z7158 u46 46) u110 110),Z1815,Z1815⟩,(R Z2805 u86 86),Z4090⟩,⟨⟨Z796,Z5539,Z796,Z796⟩,⟨(R u101 Z1999 101),(R (R (R Z7540 u18 18) u46 46) u110 110),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2978 121),Z4298⟩,⟨⟨(R u24 (R u22 Z1214 22) 24),Z5872,(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,(R u108 Z2267 108),Z3272,Z4516⟩⟩,⟨⟨⟨Z182,Z4710,Z182,Z182⟩,⟨Z1553,(R Z6875 u54 54),Z1553,Z1553⟩,(R Z2618 u52 52),Z3718⟩,⟨⟨(R u108 Z611 108),Z5177,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z7212 u18 18) u54 54),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2843,Z4138⟩,⟨⟨Z933,Z5659,Z933,Z933⟩,⟨Z2058,(R (R Z7735 u46 46) u110 110),Z2058,Z2058⟩,(R (R Z3076 u44 44) u52 52),Z4394⟩,⟨⟨Z1350,(R (R Z6098 u6 6) u128 128),Z1350,Z1350⟩,(R u101 Z2320 101),Z3339,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4600,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1389 91),(R (R (R Z6510 u30 30) u46 46) u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2429,Z3445⟩,⟨⟨(R u72 Z392 72),Z5020,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7013 u6 6) u54 54),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u116 Z2688 116),Z3830⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z5364,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u101 Z1901 101),(R (R (R Z7385 u46 46) u54 54) u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2929 57),Z4186⟩,⟨⟨(R u116 Z1019 116),Z5751,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z2168 u110 110),(R (R (R Z7805 u46 46) u54 54) u110 110),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R (R (R Z3183 u30 30) u46 46) u54 54),Z4442⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4640,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1421 91),(R (R Z6666 u46 46) u110 110),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2519 121),Z3572⟩,⟨⟨Z481,Z5087,Z481,Z481⟩,⟨Z1760,(R (R Z7081 u80 80) u128 128),Z1760,Z1760⟩,(R u101 Z2732 101),Z3880⟩,⟨⟨(R Z772 u80 80),Z5412,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 Z1971 37),(R (R Z7486 u54 54) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2950 57),Z4264⟩,⟨⟨Z1194,Z5798,Z1194,Z1194⟩,(R u108 Z2255 108),(R Z3258 u128 128),Z4480⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1527,(R Z6829 u30 30),Z1527,Z1527⟩,(R u116 Z2580 116),Z3651⟩,⟨⟨(R u91 Z554 91),Z5142,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1822,(R (R Z7171 u54 54) u128 128),Z1822,Z1822⟩,Z2815,Z4100⟩,⟨⟨(R Z802 u8 8),Z5559,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R (R (R Z7554 u18 18) u46 46) u54 54) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2982 121),Z4306⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6006 u46 46) u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2271 108),Z3276,Z4524⟩⟩,⟨⟨⟨Z191,Z4718,Z191,Z191⟩,⟨(R u27 Z1565 27),(R Z6907 u6 6),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2626 116),Z3750⟩,⟨⟨(R Z640 u5 5),Z5194,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u108 Z1862 108),(R (R (R Z7242 u30 30) u46 46) u110 110),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2855,Z4148⟩,⟨⟨(R u27 Z941 27),Z5710,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2093 121),(R (R Z7754 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3105,Z4402⟩,⟨⟨Z1356,Z6194,Z1356,Z1356⟩,Z2388,Z3353,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4608,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1393 91),(R (R Z6546 u46 46) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2433,Z3463⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5053,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R (R Z7026 u6 6) u46 46) u110 110) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u116 Z2692 116),Z3854⟩,⟨⟨Z726,Z5371,Z726,Z726⟩,⟨(R u101 Z1932 101),(R (R Z7402 u18 18) u80 80),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2933 121),Z4208⟩,⟨⟨(R u116 Z1031 116),Z5770,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z2194 u44 44),(R Z7815 u54 54),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R (R Z3207 u110 110) u128 128),Z4450⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4652,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1425 91),(R (R Z6717 u6 6) u18 18),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2541,Z3579⟩,⟨⟨Z499,Z5108,Z499,Z499⟩,⟨Z1765,(R (R (R Z7122 u30 30) u46 46) u110 110),Z1765,Z1765⟩,(R Z2748 u85 85),Z4060⟩,⟨⟨Z778,Z5416,Z778,Z778⟩,⟨(R u101 Z1985 101),(R (R Z7513 u18 18) u30 30),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z2954 57),Z4272⟩,⟨⟨(R (R Z1198 u85 85) u88 88),Z5848,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,(R u108 Z2259 108),Z3263,Z4500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4690,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1536,Z6851,Z1536,Z1536⟩,Z2585,Z3689⟩,⟨⟨Z586,Z5154,Z586,Z586⟩,⟨(R u116 Z1847 116),(R (R Z7188 u18 18) u80 80),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2830,Z4110⟩,⟨⟨(R u65 Z866 65),Z5570,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u72 Z2047 72),(R (R (R Z7691 u30 30) u46 46) u110 110),(R u72 Z2047 72),(R u72 Z2047 72)⟩,(R u57 (R u27 Z3015 27) 57),Z4370⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6058 u6 6) u30 30),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2275 108),Z3280,Z4532⟩⟩,⟨⟨⟨(R u72 Z284 72),Z4726,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1580 91),(R Z6927 u6 6),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2675 116),Z3763⟩,⟨⟨Z668,Z5224,Z668,Z668⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7259 u46 46) u110 110),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2859,Z4158⟩,⟨⟨(R u91 Z971 91),Z5716,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2106 121),(R Z7762 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3118 57),Z4412⟩,⟨⟨(R u27 Z1374 27),(R Z6318 u80 80),(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2401,Z3384,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4618,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1397 27),(R (R Z6577 u46 46) u110 110),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2444,Z3512⟩,⟨⟨(R u65 Z441 65),Z5072,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7038 u80 80),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u116 Z2697 116),Z3862⟩,⟨⟨Z747,Z5379,Z747,Z747⟩,⟨(R u101 Z1938 101),(R (R (R Z7455 u46 46) u80 80) u110 110),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2940 121),Z4232⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5778,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z2201 108),(R (R (R Z7840 u46 46) u54 54) u110 110),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3219,Z4458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4662,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1429 91),Z6755,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u116 Z2568 116),Z3595⟩,⟨⟨Z507,Z5113,Z507,Z507⟩,⟨Z1811,(R Z7136 u128 128),Z1811,Z1811⟩,(R Z2801 u86 86),Z4080⟩,⟨⟨Z784,Z5533,Z784,Z784⟩,⟨(R u101 Z1995 101),(R (R (R Z7525 u18 18) u46 46) u110 110),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2974 121),Z4286⟩,⟨⟨(R u24 Z1206 24),Z5852,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u108 Z2263 108),Z3268,Z4508⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4700,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1545,(R (R Z6869 u46 46) u110 110),Z1545,Z1545⟩,Z2594,Z3696⟩,⟨⟨(R u108 Z600 108),Z5163,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u108 Z1853 108),(R (R Z7204 u18 18) u30 30),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2838,Z4120⟩,⟨⟨Z929,Z5584,Z929,Z929⟩,⟨Z2054,(R (R (R Z7718 u30 30) u46 46) u110 110),Z2054,Z2054⟩,(R u121 (R u91 Z3041 91) 121),Z4384⟩,⟨⟨(R Z1330 u30 30),(R (R (R Z6078 u6 6) u46 46) u110 110),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u37 Z2296 37),Z3284,Z4540⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4917,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1591 91),(R (R Z6951 u6 6) u18 18),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2680 116),Z3782⟩,⟨⟨Z672,Z5273,Z672,Z672⟩,⟨(R u101 Z1892 101),(R (R Z7278 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u24 Z2879 24),Z4168⟩,⟨⟨(R u91 Z980 91),Z5734,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2137,Z7774,Z2137,Z2137⟩,(R u121 Z3138 121),Z4420⟩,⟨⟨(R u91 Z1380 91),(R Z6364 u18 18),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2407,Z3390,Z4580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4592,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1385 91),(R (R (R Z6380 u18 18) u46 46) u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2420,Z3437⟩,⟨⟨(R u72 Z380 72),Z5008,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1606,(R (R (R Z7003 u6 6) u46 46) u110 110),Z1606,Z1606⟩,(R u116 Z2685 116),Z3818⟩,⟨⟨Z705,Z5341,Z705,Z705⟩,⟨(R u101 Z1897 101),(R (R Z7356 u46 46) u110 110),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R (R Z2909 u88 88) u128 128),Z4180⟩,⟨⟨(R u24 Z1006 24),Z5748,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u108 Z2157 108),Z7789,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3158,Z4432⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4634,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z1402 27),(R (R Z6654 u46 46) u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2488,Z3568⟩,⟨⟨Z472,Z5084,Z472,Z472⟩,⟨Z1726,(R (R (R Z7076 u46 46) u80 80) u110 110),Z1726,Z1726⟩,(R u37 Z2714 37),Z3874⟩,⟨⟨Z768,Z5400,Z768,Z768⟩,⟨(R u37 Z1962 37),(R (R (R (R Z7478 u46 46) u80 80) u110 110) u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2947 57),Z4252⟩,⟨⟨(R u24 Z1158 24),Z5786,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u108 Z2252 108),Z3237,Z4468⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4672,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1496,(R Z6797 u18 18),Z1496,Z1496⟩,Z2577,Z3642⟩,⟨⟨(R u27 Z531 27),Z5137,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1817,(R (R (R Z7160 u46 46) u54 54) u110 110),Z1817,Z1817⟩,Z2806,Z4094⟩,⟨⟨(R Z798 u8 8),Z5540,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z2000 101),(R (R Z7543 u18 18) u54 54),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2979 121),Z4300⟩,⟨⟨(R u24 (R u22 Z1216 22) 24),(R Z5954 u6 6),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,(R u108 Z2268 108),Z3273,Z4518⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4712,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1554 27),(R Z6881 u54 54),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2619 u52 52),Z3719⟩,⟨⟨(R Z612 u80 80),Z5182,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u108 Z1859 108),(R Z7213 u18 18),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2850,Z4140⟩,⟨⟨(R Z934 u86 86),Z5671,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2064,Z7736,Z2064,Z2064⟩,(R u116 (R u108 Z3092 108) 116),Z4396⟩,⟨⟨Z1351,Z6130,Z1351,Z1351⟩,(R u101 Z2322 101),Z3341,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1390 91),Z6534,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2430,Z3456⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5038,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R (R Z7022 u6 6) u46 46) u110 110),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u116 Z2689 116),Z3835⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z5366,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u101 Z1902 101),(R (R Z7386 u46 46) u110 110),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2930 121),Z4188⟩,⟨⟨(R u116 Z1025 116),Z5752,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2170,(R (R Z7806 u46 46) u110 110),Z2170,Z2170⟩,Z3193,Z4444⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1422 91),(R (R (R Z6670 u46 46) u110 110) u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2523 121),Z3574⟩,⟨⟨Z488,Z5103,Z488,Z488⟩,⟨Z1761,(R Z7085 u18 18),Z1761,Z1761⟩,(R u101 Z2734 101),Z3881⟩,⟨⟨(R Z773 u80 80),Z5413,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1972 37),(R (R (R Z7487 u54 54) u80 80) u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2951 57),Z4266⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z5819,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,(R u108 Z2256 108),(R Z3259 u128 128),Z4486⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4682,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1529,(R (R (R Z6833 u30 30) u46 46) u110 110),Z1529,Z1529⟩,(R u116 Z2581 116),Z3661⟩,⟨⟨(R u91 Z557 91),Z5144,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1825,(R Z7173 u80 80),Z1825,Z1825⟩,Z2824,Z4102⟩,⟨⟨(R Z803 u8 8),Z5562,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R (R Z7555 u18 18) u46 46) u110 110),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 (R u27 Z3003 27) 57),Z4308⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6007 u46 46) u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2272 108),Z3277,Z4526⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4720,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1566 27),(R (R (R Z6911 u6 6) u46 46) u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2627 116),Z3752⟩,⟨⟨Z647,Z5197,Z647,Z647⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z7243 u30 30),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z2856,Z4150⟩,⟨⟨(R u27 Z945 27),Z5713,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2096 121),(R (R (R Z7756 u46 46) u54 54) u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3106 57),Z4404⟩,⟨⟨Z1357,Z6198,Z1357,Z1357⟩,Z2389,Z3355,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1394,Z6562,Z1394,Z1394⟩,Z2434,Z3469⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z5059,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z7028 u6 6) u54 54),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u116 Z2693 116),Z3858⟩,⟨⟨Z728,Z5372,Z728,Z728⟩,⟨(R u101 Z1934 101),(R (R (R (R Z7405 u18 18) u46 46) u80 80) u110 110),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2934 121),Z4210⟩,⟨⟨(R u116 Z1035 116),Z5771,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z2195 u44 44),(R (R (R Z7834 u46 46) u54 54) u110 110),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R (R Z3208 u110 110) u128 128),Z4452⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1426 91),(R Z6723 u6 6),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2562 u52 52) u54 54),Z3589⟩,⟨⟨Z501,Z5109,Z501,Z501⟩,⟨Z1773,(R (R Z7131 u46 46) u110 110),Z1773,Z1773⟩,Z2780,Z4070⟩,⟨⟨Z780,Z5417,Z780,Z780⟩,⟨(R u101 Z1986 101),(R (R (R (R Z7516 u18 18) u30 30) u46 46) u110 110),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2955 57),Z4276⟩,⟨⟨(R u24 (R u22 Z1202 22) 24),Z5849,(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,(R u108 Z2260 108),Z3265,Z4502⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4692,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1538,Z6854,Z1538,Z1538⟩,Z2586,Z3690⟩,⟨⟨(R Z588 u44 44),Z5156,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u108 Z1849 108),(R (R Z7191 u30 30) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2831,Z4112⟩,⟨⟨(R Z878 u85 85),Z5571,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u72 Z2050 72),(R Z7695 u30 30),(R u72 Z2050 72),(R u72 Z2050 72)⟩,(R u121 (R u91 Z3029 91) 121),Z4372⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z6062 u6 6),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2276,Z3281,Z4534⟩⟩,⟨⟨⟨(R Z298 u86 86),Z4728,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u91 Z1584 91),(R (R (R (R Z6940 u6 6) u46 46) u80 80) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2677 116),Z3775⟩,⟨⟨Z669,Z5231,Z669,Z669⟩,⟨(R u101 Z1889 101),Z7260,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2867,Z4162⟩,⟨⟨(R u91 Z973 91),Z5718,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2112,(R (R Z7767 u54 54) u128 128),Z2112,Z2112⟩,(R u121 Z3132 121),Z4414⟩,⟨⟨(R u27 Z1377 27),(R (R (R Z6326 u46 46) u80 80) u110 110),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2403,Z3385,Z4574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1398 27),(R (R Z6606 u46 46) u110 110),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2445,Z3519⟩,⟨⟨(R u65 Z450 65),Z5074,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7047 u46 46) u110 110),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u116 Z2698 116),Z3863⟩,⟨⟨Z749,Z5380,Z749,Z749⟩,⟨(R u101 Z1941 101),(R (R (R Z7462 u46 46) u80 80) u110 110),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2941 121),Z4238⟩,⟨⟨Z1148,Z5782,Z1148,Z1148⟩,⟨(R u108 Z2203 108),(R (R (R (R Z7841 u46 46) u54 54) u110 110) u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3220,Z4460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4664,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1447,(R (R Z6758 u46 46) u110 110),Z1447,Z1447⟩,(R u116 Z2570 116),Z3613⟩,⟨⟨Z509,Z5114,Z509,Z509⟩,⟨Z1812,(R (R Z7139 u46 46) u110 110),Z1812,Z1812⟩,(R Z2802 u86 86),Z4082⟩,⟨⟨Z787,Z5535,Z787,Z787⟩,⟨(R u101 Z1996 101),(R (R (R Z7533 u18 18) u46 46) u110 110),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2975 121),Z4288⟩,⟨⟨(R u24 Z1208 24),Z5869,(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R u108 Z2264 108),Z3269,Z4510⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4704,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1547 u86 86),(R (R (R Z6871 u46 46) u54 54) u110 110),(R Z1547 u86 86),(R Z1547 u86 86)⟩,Z2606,Z3708⟩,⟨⟨Z605,Z5164,Z605,Z605⟩,⟨(R u116 Z1854 116),(R Z7206 u18 18),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2839,Z4122⟩,⟨⟨(R Z930 u86 86),Z5604,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u72 Z2055 72),(R (R (R (R Z7720 u30 30) u46 46) u54 54) u110 110),(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z3052,Z4386⟩,⟨⟨Z1344,(R (R (R Z6080 u6 6) u46 46) u110 110),Z1344,Z1344⟩,(R u101 Z2313 101),Z3319,Z4542⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4972,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1592 91),(R (R (R (R Z6953 u6 6) u18 18) u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2681 116),Z3784⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z5276,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u101 Z1893 101),(R (R (R Z7280 u46 46) u54 54) u110 110),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u116 Z2886 116),Z4170⟩,⟨⟨(R u91 Z982 91),Z5735,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z7782 u46 46) u110 110),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R u121 Z3142 121),Z4422⟩,⟨⟨(R u91 Z1381 91),(R Z6366 u18 18),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2411,Z3412,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z1387 91),(R (R Z6390 u18 18) u54 54),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2424,Z3441⟩,⟨⟨(R u72 Z383 72),Z5010,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1616,(R Z7007 u6 6),Z1616,Z1616⟩,(R u116 Z2686 116),Z3823⟩,⟨⟨Z714,Z5359,Z714,Z714⟩,⟨(R u101 Z1898 101),(R (R Z7371 u46 46) u110 110),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2923 57),Z4182⟩,⟨⟨(R (R Z1013 u18 18) u52 52),Z5749,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u108 Z2158 108),(R (R Z7795 u54 54) u128 128),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R (R Z3180 u30 30) u54 54),Z4434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4636,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1403 27),(R (R Z6656 u46 46) u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u57 Z2490 57),Z3569⟩,⟨⟨Z475,Z5085,Z475,Z475⟩,⟨(R Z1734 u38 38),(R (R Z7079 u54 54) u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨⟨Z770,Z5401,Z770,Z770⟩,⟨(R u37 Z1969 37),(R (R Z7480 u54 54) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2948 57),Z4258⟩,⟨⟨(R u21 Z1164 21),Z5787,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 Z2253 108),Z3252,Z4472⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4674,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1498 u85 85),(R (R (R Z6800 u18 18) u46 46) u110 110),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u116 Z2578 116),Z3644⟩,⟨⟨(R u91 Z544 91),Z5138,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1818,(R (R Z7161 u46 46) u110 110),Z1818,Z1818⟩,Z2811,Z4096⟩,⟨⟨(R Z799 u8 8),Z5547,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z2011,(R Z7544 u18 18),Z2011,Z2011⟩,(R u121 Z2980 121),Z4302⟩,⟨⟨(R u24 Z1219 24),Z5993,(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R u108 Z2269 108),Z3274,Z4520⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4714,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1559 27),(R (R (R Z6895 u6 6) u46 46) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2621 116),Z3721⟩,⟨⟨Z618,Z5183,Z618,Z618⟩,⟨(R u116 Z1860 116),(R Z7238 u30 30),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2853,Z4142⟩,⟨⟨(R Z935 u86 86),Z5689,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u57 Z2067 57),Z7739,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u108 Z3094 108),Z4398⟩,⟨⟨Z1352,(R (R Z6146 u46 46) u110 110),Z1352,Z1352⟩,(R Z2325 u110 110),Z3351,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4604,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1391 91),Z6536,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2431,Z3460⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5051,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R (R Z7024 u6 6) u46 46) u54 54) u110 110),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u116 Z2690 116),Z3839⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5369,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u101 Z1903 101),(R (R (R Z7387 u46 46) u110 110) u128 128),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2931 121),Z4192⟩,⟨⟨Z1029,Z5760,Z1029,Z1029⟩,⟨(R Z2191 u44 44),(R (R (R Z7807 u46 46) u110 110) u128 128),(R Z2191 u44 44),(R Z2191 u44 44)⟩,Z3202,Z4446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4646,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1423 91),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2525 121),Z3577⟩,⟨⟨Z497,Z5106,Z497,Z497⟩,⟨Z1762,(R (R (R Z7089 u18 18) u46 46) u110 110),Z1762,Z1762⟩,(R u101 Z2738 101),Z3883⟩,⟨⟨(R Z774 u80 80),Z5414,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 Z1973 37),(R (R Z7488 u80 80) u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2952 57),Z4268⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z5829,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R u108 Z2257 108),(R Z3260 u128 128),Z4488⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1530,(R (R Z6842 u46 46) u110 110),Z1530,Z1530⟩,(R u116 Z2583 116),Z3663⟩,⟨⟨Z565,Z5150,Z565,Z565⟩,⟨Z1831,(R Z7174 u18 18),Z1831,Z1831⟩,Z2827,Z4106⟩,⟨⟨Z830,Z5568,Z830,Z830⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R (R (R Z7556 u18 18) u46 46) u110 110) u128 128),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 (R u27 Z3012 27) 57),Z4310⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6008 u46 46) u110 110),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2273 108),Z3278,Z4528⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4722,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1570 27),(R Z6912 u6 6),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2646,Z3754⟩,⟨⟨Z665,Z5198,Z665,Z665⟩,⟨(R u37 Z1879 37),(R (R Z7251 u46 46) u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2857,Z4154⟩,⟨⟨(R u27 Z954 27),Z5714,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2100 121),(R (R Z7757 u46 46) u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z3112 57),Z4408⟩,⟨⟨Z1358,Z6202,Z1358,Z1358⟩,Z2392,Z3359,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4612,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1395 27),Z6564,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2435,Z3472⟩,⟨⟨(R u1 Z411 1),Z5065,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7034 u6 6) u54 54),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u116 Z2694 116),Z3859⟩,⟨⟨Z733,Z5375,Z733,Z733⟩,⟨(R u101 Z1935 101),(R (R (R (R Z7438 u30 30) u46 46) u80 80) u110 110),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2935 121),Z4212⟩,⟨⟨(R Z1036 u88 88),Z5772,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u108 Z2197 108),(R (R Z7835 u46 46) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R (R Z3210 u110 110) u128 128),Z4454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4658,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z6725 u6 6) u46 46) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R (R Z2563 u18 18) u52 52) u54 54),Z3591⟩,⟨⟨Z504,Z5111,Z504,Z504⟩,⟨Z1787,Z7132,Z1787,Z1787⟩,Z2790,Z4072⟩,⟨⟨Z781,Z5528,Z781,Z781⟩,⟨(R u101 Z1987 101),(R (R (R Z7519 u18 18) u30 30) u54 54),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z2956 57),Z4280⟩,⟨⟨(R u24 (R u22 Z1203 22) 24),Z5850,(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,(R u108 Z2261 108),Z3266,Z4504⟩⟩,⟨⟨⟨Z141,Z4696,Z141,Z141⟩,⟨Z1539,(R (R Z6857 u46 46) u110 110),Z1539,Z1539⟩,Z2587,Z3691⟩,⟨⟨(R Z589 u44 44),Z5158,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u116 Z1850 116),(R (R (R Z7196 u46 46) u80 80) u110 110),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2834,Z4116⟩,⟨⟨Z918,Z5581,Z918,Z918⟩,⟨(R u72 Z2052 72),(R (R (R Z7699 u30 30) u46 46) u110 110),(R u72 Z2052 72),(R u72 Z2052 72)⟩,(R u121 (R u91 Z3038 91) 121),Z4380⟩,⟨⟨Z1307,(R Z6066 u6 6),Z1307,Z1307⟩,(R u37 Z2291 37),Z3282,Z4536⟩⟩,⟨⟨⟨Z300,Z4730,Z300,Z300⟩,⟨(R u91 Z1585 91),(R (R Z6941 u6 6) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2678 116),Z3776⟩,⟨⟨Z670,Z5258,Z670,Z670⟩,⟨(R u101 Z1890 101),Z7263,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u24 Z2868 24),Z4164⟩,⟨⟨(R u91 Z977 91),Z5721,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2117,(R (R Z7770 u46 46) u110 110),Z2117,Z2117⟩,(R u121 Z3136 121),Z4416⟩,⟨⟨(R u91 Z1378 91),(R (R (R Z6328 u46 46) u80 80) u110 110),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2404,Z3386,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4624,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1399 27),(R (R Z6608 u46 46) u110 110),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2455,Z3550⟩,⟨⟨Z455,Z5076,Z455,Z455⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7062 u46 46) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u116 Z2699 116),Z3864⟩,⟨⟨Z763,Z5381,Z763,Z763⟩,⟨(R u37 Z1959 37),(R (R (R Z7474 u46 46) u80 80) u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2944 121),Z4242⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z5783,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2222,(R (R (R Z7842 u46 46) u110 110) u128 128),Z2222,Z2222⟩,Z3221,Z4462⟩⟩,⟨⟨⟨Z88,Z4666,Z88,Z88⟩,⟨(R Z1470 u30 30),(R (R Z6773 u46 46) u110 110),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u116 Z2571 116),Z3620⟩,⟨⟨Z510,Z5128,Z510,Z510⟩,⟨Z1813,(R (R Z7146 u46 46) u110 110),Z1813,Z1813⟩,(R Z2803 u86 86),Z4084⟩,⟨⟨Z789,Z5536,Z789,Z789⟩,⟨(R u101 Z1997 101),(R Z7537 u18 18),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2976 121),Z4292⟩,⟨⟨(R u24 Z1210 24),Z5870,(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R u108 Z2265 108),Z3270,Z4512⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4706,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1548 u86 86),(R (R Z6872 u46 46) u110 110),(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R Z2615 u52 52),Z3713⟩,⟨⟨(R u108 Z606 108),Z5165,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u108 Z1855 108),(R (R (R Z7209 u18 18) u46 46) u110 110),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2840,Z4126⟩,⟨⟨(R Z931 u86 86),Z5616,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u72 Z2056 72),(R (R (R Z7721 u30 30) u46 46) u110 110),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R (R Z3073 u44 44) u52 52),Z4388⟩,⟨⟨Z1345,(R Z6082 u6 6),Z1345,Z1345⟩,(R u101 Z2316 101),Z3331,Z4544⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4976,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1596 91),(R (R (R (R Z6986 u6 6) u30 30) u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2682 116),Z3786⟩,⟨⟨(R (R (R Z695 u6 6) u30 30) u46 46),Z5294,(R (R (R Z695 u6 6) u30 30) u46 46),(R (R (R Z695 u6 6) u30 30) u46 46)⟩,⟨(R u101 Z1894 101),(R (R Z7281 u46 46) u110 110),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2888,Z4174⟩,⟨⟨Z985,Z5736,Z985,Z985⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R (R Z7784 u46 46) u54 54) u110 110),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u121 Z3143 121),Z4426⟩,⟨⟨(R u91 Z1382 91),(R Z6370 u18 18),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2414,Z3432,Z4586⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20217 ok20217)
