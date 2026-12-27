import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s27307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 57349) (lf 57349)) (node (lf 35736342749209) (lf 1008922877850550356) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414197357364863026) (lf 8707529810309797806088) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 6913040483)) (node (node (lf 106507) (lf 3162439) (lf 106507) (lf 106507)) (node (lf 8412490009117514285188) (lf 1116994971833925690) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575601) (lf 1062926485121794060) (lf 12953575601) (lf 12953575601)) (lf 132507057627309)) (node (node (lf 83418980840616371454885892) (lf 3539325) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218125) (lf 806221308240166920) (lf 15906218125) (lf 15906218125)) (node (lf 6375989263) (lf 7231862351899992031258) (lf 6375989263) (lf 6375989263)) (lf 7852564565)) (node (node (lf 1286173) (lf 878296496611885096) (lf 1286173) (lf 1286173)) (node (lf 434227) (lf 16577200160) (lf 434227) (lf 434227)) (node (lf 8255135771) (lf 11811733552) (lf 8255135771) (lf 8255135771)) (lf 2072813))) (node (node (node (lf 1597603) (lf 3490077) (lf 1597603) (lf 1597603)) (node (lf 123705863954585) (lf 131956428505155) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980074669) (lf 107761266884616) (lf 16980074669) (lf 16980074669)) (lf 130307497681061)) (node (node (lf 25840603750407) (lf 3539285) (lf 25840603750407) (lf 25840603750407)) (node (lf 15503515783) (lf 1080989265095852056) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 7231916388498450808846) (lf 1613893) (lf 1613893)) (lf 140203907735759)) (node (node (lf 1677910023) (lf 126456924602470) (lf 1677910023) (lf 1677910023)) (node (lf 61027123585039) (lf 806229005090111500) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327135043605) (lf 10335420442) (lf 64327135043605) (lf 64327135043605)) (lf 974951)) (node (node (lf 10805813397) (lf 954870334929666092) (lf 10805813397) (lf 10805813397)) (node (lf 12148056213) (lf 135802839941188) (lf 12148056213) (lf 12148056213)) (node (lf 16980222109) (lf 1153029265336959044) (lf 16980222109) (lf 16980222109)) (lf 9408965512754617893054))) (node (node (node (lf 10000375941) (lf 3211569) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624773776) (lf 139654084452478) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1135009372759752860) (lf 140746616209416) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 13208400242012120989734)) (node (node (lf 97316511015053) (lf 3359079) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318121808009) (lf 1080989265364287516) (lf 97318121808009) (lf 97318121808009)) (node (lf 745551) (lf 140747018862606) (lf 745551) (lf 745551)) (lf 132507124990128)) (node (node (lf 10330428896601853558792) (lf 1026927927625547800) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 131403384938639) (lf 98415820800014) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295802005) (lf 10737991712) (lf 14295802005) (lf 14295802005)) (lf 8389615707)) (node (node (lf 52231030448159) (lf 131954482987054) (lf 52231030448159) (lf 52231030448159)) (node (lf 1466535) (lf 573491) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424395685918) (lf 15972810822) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358969537))) (node (node (node (lf 10134610055) (lf 3440955) (lf 10134610055) (lf 10134610055)) (node (lf 55528357437477) (lf 810734804009386014) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 7231862344203410636812) (lf 12819325103) (lf 12819325103)) (lf 16846282987)) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (node (lf 128655344107682) (lf 1080962878158569516) (lf 128655344107682) (lf 128655344107682)) (node (lf 1053962173398220994) (lf 882786896194338836) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2023651)) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 106114751783057) (lf 806234503587856410) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711868569) (lf 9445615761434799013924) (lf 16711868569) (lf 16711868569)) (lf 1711438235534524524)) (node (node (lf 122608365609119) (lf 1008913531397734458) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120705081) (lf 135805658841168) (lf 8120705081) (lf 8120705081)) (lf 70925010329633) (lf 3162371)))) (node (node (node (node (lf 286727) (lf 3326223) (lf 286727) (lf 286727)) (node (lf 53328528777241) (lf 1117009268907638868) (lf 53328528777241) (lf 53328528777241)) (node (lf 2056379) (lf 8707556831907562078216) (lf 2056379) (lf 2056379)) (lf 15369789603)) (node (node (lf 1206980094170578948) (lf 3539273) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1368103) (lf 131955757809750) (lf 1368103) (lf 1368103)) (node (lf 12953460897) (lf 130851279847436) (lf 12953460897) (lf 12953460897)) (lf 8855504637150434525356)) (node (node (lf 117108525703317) (lf 107212853870620) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686285) (lf 98415418064904) (lf 11879686285) (lf 11879686285)) (node (lf 16040714383) (lf 792718202181648410) (lf 16040714383) (lf 16040714383)) (lf 16712114405)) (node (node (lf 18143888187405) (lf 954870334661230632) (lf 18143888187405) (lf 18143888187405)) (node (lf 1482931) (lf 98417297113124) (lf 1482931) (lf 1482931)) (node (lf 2056411) (lf 1071953475720052784) (lf 2056411) (lf 2056411)) (lf 115457138711704186634616894))) (node (node (node (lf 1409359877) (lf 3277089) (lf 1409359877) (lf 1409359877)) (node (lf 88521223381137) (lf 1144037463741677664) (lf 88521223381137) (lf 88521223381137)) (node (lf 16980123829) (lf 9127378952) (lf 16980123829) (lf 16980123829)) (lf 130307497435301)) (node (node (lf 81605370723245044522893318) (lf 3359067) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 31339370061861) (lf 1080950782456741916) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276964839618) (lf 882783596988366862) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 9372026984762366017742)) (node (node (lf 14429659287) (lf 136352529252472) (lf 14429659287) (lf 14429659287)) (node (lf 11879702695) (lf 806234502648332300) (lf 11879702695) (lf 11879702695)) (node (lf 1745107) (lf 122056126218266) (lf 1745107) (lf 1745107)) (lf 2023655)) (node (node (lf 1319069) (lf 131952938418187) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 135802840023108) (lf 516153) (lf 516153)) (node (lf 1135030266031079580) (lf 140750642741316) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 70927023841345))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 6644080675) (lf 131951597060120) (lf 6644080675) (lf 6644080675)) (node (lf 4362592303) (lf 78074720927756) (lf 4362592303) (lf 4362592303)) (lf 1108016365720846502)) (node (node (lf 88520417976457) (lf 3195245) (lf 88520417976457) (lf 88520417976457)) (node (lf 828759099802173604) (lf 8412471989217083588638) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876635) (lf 9445426601454356086804) (lf 876635) (lf 876635)) (lf 1007733)) (node (node (lf 10268893333) (lf 1135014318682636312) (lf 10268893333) (lf 10268893333)) (node (lf 26941189365801) (lf 1112477078823108628) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 1071944679627030560) (lf 52232641372183) (lf 52232641372183)) (lf 16980599019)) (node (node (lf 52231030431771) (lf 878304193998700596) (lf 52231030431771) (lf 52231030431771)) (node (lf 2023615) (lf 129754385449030) (lf 2023615) (lf 2023615)) (node (lf 140202699612319) (lf 1062971565098647632) (lf 140202699612319) (lf 140202699612319)) (lf 141304224751857))) (node (node (node (lf 2751668233) (lf 3350935) (lf 2751668233) (lf 2751668233)) (node (lf 88255274414894044227608610) (lf 1026907586123563038) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 792710505600253964) (lf 17114325167) (lf 17114325167)) (lf 1941613)) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (node (lf 59926672416805) (lf 1135039059036438572) (lf 59926672416805) (lf 59926672416805)) (node (lf 1941709) (lf 999880487445512212) (lf 1941709) (lf 1941709)) (lf 2056403)) (node (node (lf 85232590957989897477251082) (lf 878297595452440606) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 132503030833321) (lf 135800021450778) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950489) (lf 1062939679261245476) (lf 16711950489) (lf 16711950489)) (lf 16980599021)) (node (node (lf 122606218043535) (lf 1135014320964337722) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526453) (lf 15973376110) (lf 12953526453) (lf 12953526453)) (lf 1585337444088922144) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884652056) (lf 1026938375871692886) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16845856923) (lf 8707583853505326350344) (lf 16845856923) (lf 16845856923)) (lf 59930162520133)) (node (node (lf 95117487743109) (lf 3342667) (lf 95117487743109) (lf 95117487743109)) (node (lf 11342766243) (lf 131956697333860) (lf 11342766243) (lf 11342766243)) (node (lf 141300197630113) (lf 7231817309306648477710) (lf 141300197630113) (lf 141300197630113)) (lf 1957999)) (node (node (lf 6641530511650192507012) (lf 107214061830190) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218149) (lf 135798813491208) (lf 15906218149) (lf 15906218149)) (node (lf 6107603027) (lf 107762474844186) (lf 6107603027) (lf 6107603027)) (lf 16980549845)) (node (node (lf 10805813403) (lf 1035935127954047016) (lf 10805813403) (lf 10805813403)) (node (lf 1482805) (lf 90167940087844) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 999906875724578884) (lf 14967070875) (lf 14967070875)) (lf 141304358887647))) (node (node (node (lf 4630618117) (lf 3375401) (lf 4630618117) (lf 4630618117)) (node (lf 123705863938193) (lf 1135032463510175844) (lf 123705863938193) (lf 123705863938193)) (node (lf 12148121757) (lf 9127460872) (lf 12148121757) (lf 12148121757)) (lf 1062975421309026468)) (node (node (lf 113811198828687) (lf 3277151) (lf 113811198828687) (lf 113811198828687)) (node (lf 10920688686960707141640) (lf 1080959578549895196) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8412670172895966150788) (lf 9445615749340171108366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9372026984762097385646)) (node (node (lf 14429708439) (lf 878288798956634136) (lf 14429708439) (lf 14429708439)) (node (lf 97318524477583) (lf 98415686500364) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916693) (lf 738678305187987488) (lf 14295916693) (lf 14295916693)) (lf 1693419988264583224)) (node (node (lf 1286285) (lf 1135014320024813612) (lf 1286285) (lf 1286285)) (node (lf 516119) (lf 13154312260) (lf 516119) (lf 516119)) (node (lf 53332690034719) (lf 129749620490310) (lf 53332690034719) (lf 53332690034719)) (lf 70926889590881))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 783712106733486108) (lf 1368227) (lf 1368227)) (node (lf 4228341791) (lf 9445399575458545303564) (lf 4228341791) (lf 4228341791)) (lf 8255283307)) (node (node (lf 720655664502898824) (lf 3211631) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 828759099802157192) (lf 1080987066475216926) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1794253) (lf 8191075026037589147668) (lf 1794253) (lf 1794253)) (lf 1007699)) (node (node (lf 88520954912905) (lf 878297595318222876) (lf 88520954912905) (lf 88520954912905)) (node (lf 1369121227842879528) (lf 98416223371284) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967038163) (lf 140748226822176) (lf 14967038163) (lf 14967038163)) (lf 17114816699)) (node (node (lf 88521357615255) (lf 1026927929504596020) (lf 88521357615255) (lf 88521357615255)) (node (lf 9076653869361316282518) (lf 135804584968272) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265145767599913156766) (lf 17180917840) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141303956250817))) (node (node (node (lf 92918464454789) (lf 3506497) (lf 92918464454789) (lf 92918464454789)) (node (lf 125906229436579) (lf 1144001176435408926) (lf 125906229436579) (lf 125906229436579)) (node (lf 35737953509409) (lf 8707745985290935238668) (lf 35737953509409) (lf 35737953509409)) (lf 1639378441399517284)) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 1450157) (lf 1135039059573309492) (lf 1450157) (lf 1450157)) (node (lf 5436465223) (lf 999880487445594132) (lf 5436465223) (lf 5436465223)) (lf 2007157)) (node (node (lf 102815008792731) (lf 954870333990141982) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751733905) (lf 1062947928685772826) (lf 106114751733905) (lf 106114751733905)) (node (lf 136353804877976) (lf 1071946878650286116) (lf 136353804877976) (lf 136353804877976)) (lf 17249050869)) (node (node (lf 8191210140627843104918) (lf 1008913531800387648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526441) (lf 76974940848136) (lf 12953526441) (lf 12953526441)) (lf 15101321377) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3162395) (lf 1335431) (lf 1335431)) (node (lf 106113677910173) (lf 1144031966183538774) (lf 106113677910173) (lf 106113677910173)) (node (lf 16980123835) (lf 792708306576998408) (lf 16980123835) (lf 16980123835)) (lf 59930162274341)) (node (node (lf 918828891648401540) (lf 3342673) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745419427) (lf 1080949682676662296) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 87970459942926) (lf 581699) (lf 581699)) (lf 110621361574202983892762670)) (node (node (lf 7822230220957683957892) (lf 116561319952468) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 26941189316623) (lf 1062947927477813256) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 1062934181703106586) (lf 14430134419) (lf 14430134419)) (lf 16443416757)) (node (node (lf 10537361557) (lf 1144021519011135528) (lf 10537361557) (lf 10537361557)) (node (lf 11363716796102272647188) (lf 12013928496) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16980336797) (lf 999906875724660804) (lf 16980336797) (lf 16980336797)) (lf 9445881521099734106334))) (node (node (node (lf 9463472261) (lf 3408175) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454617) (lf 1135033563021803622) (lf 123708011454617) (lf 123708011454617)) (node (lf 864793395117523100) (lf 122054918258696) (lf 864793395117523100) (lf 864793395117523100)) (lf 1892455)) (node (node (lf 927837191354318991) (lf 3490145) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318121824421) (lf 1080981568782778396) (lf 97318121824421) (lf 97318121824421)) (node (lf 4765294601) (lf 9530114062) (lf 4765294601) (lf 4765294601)) (lf 141303419363505)) (node (node (lf 18143619751945) (lf 878300893584719896) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 12013633548) (lf 16040452263) (lf 16040452263)) (node (lf 16443416773) (lf 8191237162221244547104) (lf 16443416773) (lf 16443416773)) (lf 1153058410315284664)) (node (node (lf 52229017165851) (lf 954870335063883822) (lf 52229017165851) (lf 52229017165851)) (node (lf 1515687) (lf 5369282611) (lf 1515687) (lf 1515687)) (node (lf 52232909938719) (lf 1062971565098647622) (lf 52232909938719) (lf 52232909938719)) (lf 141304359002353))) (node (node (node (lf 4764852231) (lf 3506487) (lf 4764852231) (lf 4764852231)) (node (lf 55528088969251) (lf 1116978479159509020) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575611) (lf 7231844329804901122060) (lf 12953575611) (lf 12953575611)) (lf 15906726115)) (node (node (lf 792721505079361672) (lf 3482023) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550774947) (lf 1080987067146305576) (lf 12550774947) (lf 12550774947)) (node (lf 1925327) (lf 738671708118220820) (lf 1925327) (lf 1925327)) (lf 2056437)) (node (node (lf 10805780617) (lf 1026927927893983260) (lf 10805780617) (lf 10805780617)) (node (lf 132503030849709) (lf 81371847065620) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711868629) (lf 882795691616272420) (lf 16711868629) (lf 16711868629)) (lf 14020102025499227619436)) (node (node (lf 88521357582479) (lf 1135014320561684532) (lf 88521357582479) (lf 88521357582479)) (node (lf 3825639449) (lf 2023504) (lf 3825639449) (lf 3825639449)) (node (lf 9371950412022486253726) (lf 140752387571806) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506747171569856))) (node (node (node (lf 756683911430455428) (lf 3195205) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 125906229502117) (lf 131952939237420) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705568800) (lf 9395814412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 139104396091627)) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611185293) (lf 9150621006130030886998) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 1153002877057892372) (lf 6375989319) (lf 6375989319)) (lf 8121131061)) (node (node (lf 981871590655615122) (lf 131954482855966) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7084346957107568115856) (lf 98417028759584) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376087635) (lf 107763951239216) (lf 6376087635) (lf 6376087635)) (lf 2105597)) (node (node (lf 1318945) (lf 1116999922857476160) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 78074452492296) (lf 16711622825) (lf 16711622825)) (lf 2105569) (lf 3260685))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (node (lf 53328528793625) (lf 1026937276360065108) (lf 53328528793625) (lf 53328528793625)) (node (lf 11585104751532957909018) (lf 7231817306008113594376) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6778806307)) (node (node (lf 122891) (lf 3375433) (lf 122891) (lf 122891)) (node (lf 8412526037914533249156) (lf 1135009370343440442) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559295) (lf 1071933684510752780) (lf 17248559295) (lf 17248559295)) (lf 139104127590573)) (node (node (lf 83418980840616371656237060) (lf 3359103) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879686309) (lf 806225706286743560) (lf 11879686309) (lf 11879686309)) (node (lf 7449731087) (lf 738675005982015514) (lf 7449731087) (lf 7449731087)) (lf 7852564533)) (node (node (lf 18143888236565) (lf 878297596123529256) (lf 18143888236565) (lf 18143888236565)) (node (lf 483379) (lf 1071955128343183392) (lf 483379) (lf 483379)) (node (lf 12765696389844703002650) (lf 1153018270220599344) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 2089087))) (node (node (node (lf 873787397950718084) (lf 3490079) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677910161) (lf 131956429316192) (lf 106113677910161) (lf 106113677910161)) (node (lf 16980074653) (lf 9445615746041636225032) (lf 16980074653) (lf 16980074653)) (lf 125909316706469)) (node (node (lf 9961593097067773902854) (lf 3359063) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8486285992611741450374) (lf 1135039057694261272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6778691653) (lf 792711604440793102) (lf 6778691653) (lf 6778691653)) (lf 140203907735727)) (node (node (lf 5838675991) (lf 16107307019) (lf 5838675991) (lf 5838675991)) (node (lf 11142112670088899641358) (lf 1112473779751305228) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1531287650685304900) (lf 1062934181703188506) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 974935)) (node (node (lf 10805813397) (lf 963877534184423468) (lf 10805813397) (lf 10805813397)) (node (lf 16443154597) (lf 107757508788275) (lf 16443154597) (lf 16443154597)) (node (lf 1135030266031145164) (lf 122058944790596) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 2105473))) (node (node (node (lf 11074117765) (lf 3309873) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624741008) (lf 1135043458626453624) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1135012671294636188) (lf 9445795890026731372552) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 135255904018658)) (node (node (lf 88520417992841) (lf 3408231) (lf 88520417992841) (lf 88520417992841)) (node (lf 101716168319113) (lf 1135039057962696732) (lf 101716168319113) (lf 101716168319113)) (node (lf 876623) (lf 7231817312605183361044) (lf 876623) (lf 876623)) (lf 1153054011731837104)) (node (node (lf 10330428900450345598984) (lf 1035935126880305176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 131404458745999) (lf 12013649934) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443416725) (lf 999887084515360800) (lf 16443416725) (lf 16443416725)) (lf 8389615675)) (node (node (lf 17044242358287) (lf 1116999921649516590) (lf 17044242358287) (lf 17044242358287)) (node (lf 1466519) (lf 1466438) (lf 1466519) (lf 1466519)) (node (lf 140202833862871) (lf 17180917830) (lf 140202833862871) (lf 140202833862871)) (lf 141304358904033))) (node (node (node (lf 11208351879) (lf 3473723) (lf 11208351879) (lf 11208351879)) (node (lf 55528894308389) (lf 954849992085504030) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 738667310071709708) (lf 12819325087) (lf 12819325087)) (lf 1958123)) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (node (lf 128655344124066) (lf 1080969475228434476) (lf 128655344124066) (lf 128655344124066)) (node (lf 1679557) (lf 107762072190996) (lf 1679557) (lf 1679557)) (lf 2023635)) (node (node (lf 32437673631771) (lf 1144021518205829148) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607919) (lf 882803943590625306) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950549) (lf 90165322760228) (lf 16711950549) (lf 16711950549)) (lf 141304224768237)) (node (node (lf 87421577519247) (lf 1026927929907249210) (lf 87421577519247) (lf 87421577519247)) (node (lf 3825541145) (lf 16577708126) (lf 3825541145) (lf 3825541145)) (lf 70925010214945) (lf 3195139)))) (node (node (node (node (lf 286739) (lf 3178773) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 1135023667417153620) (lf 53330676293661) (lf 53330676293661)) (node (lf 16845856923) (lf 7231844327605877866504) (lf 16845856923) (lf 16845856923)) (lf 15504007331)) (node (node (lf 1206988890263601156) (lf 3162443) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3154452519) (lf 1144031962760986710) (lf 3154452519) (lf 3154452519)) (node (lf 17248559281) (lf 140746884644876) (lf 17248559281) (lf 17248559281)) (lf 9298240007368015970476)) (node (node (lf 99516071190661) (lf 107212988088350) (lf 99516071190661) (lf 99516071190661)) (node (lf 15906250925) (lf 74772159815688) (lf 15906250925) (lf 15906250925)) (node (lf 130856783569038) (lf 882790194058133530) (lf 130856783569038) (lf 130856783569038)) (lf 16712114389)) (node (node (lf 1279039888305635348) (lf 963877533915988008) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1532083) (lf 135800692457508) (lf 1532083) (lf 1532083)) (node (lf 1794203) (lf 130853695766576) (lf 1794203) (lf 1794203)) (lf 141304358985967))) (node (node (node (lf 2483101701) (lf 3326241) (lf 2483101701) (lf 2483101701)) (node (lf 106113677893785) (lf 1035953271707844708) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953428125) (lf 1062924286098456584) (lf 12953428125) (lf 12953428125)) (lf 134705543946405)) (node (node (lf 87420906365063) (lf 3490139) (lf 87420906365063) (lf 87420906365063)) (node (lf 26940786647049) (lf 9371657643955939688476) (lf 26940786647049) (lf 26940786647049)) (node (lf 954875284410613892) (lf 882783597659455502) (lf 954875284410613892) (lf 954875284410613892)) (lf 9372026984762366017710)) (node (node (lf 10671546515) (lf 138551552508028) (lf 10671546515) (lf 10671546515)) (node (lf 12819243183) (lf 882782497342382092) (lf 12819243183) (lf 12819243183)) (node (lf 14295916741) (lf 130852219371546) (lf 14295916741) (lf 14295916741)) (lf 2023639)) (node (node (lf 10537312397) (lf 131952938606636) (lf 10537312397) (lf 10537312397)) (node (lf 466983) (lf 999906881429028932) (lf 466983) (lf 466983)) (node (lf 1135026967093543068) (lf 9445804930211334963268) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 70927023808609))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (node (lf 11208532131) (lf 711654512695427100) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 6051198665889813790732) (lf 4362592287) (lf 4362592287)) (lf 1925227)) (node (node (lf 97316510998665) (lf 3244397) (lf 97316510998665) (lf 97316510998665)) (node (lf 792726454291169416) (lf 6641602572536254922782) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12175328519692063621130) (lf 7231844334202947633172) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 958563)) (node (node (lf 88520954929289) (lf 1144021517937393688) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416622125) (lf 806234503185203220) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672278) (lf 1153009474127659040) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980599003)) (node (node (lf 52228882882575) (lf 878307492533633076) (lf 52228882882575) (lf 52228882882575)) (node (lf 1368215) (lf 130853897093190) (lf 1368215) (lf 1368215)) (node (lf 140202699579551) (lf 1071978764487606352) (lf 140202699579551) (lf 140202699579551)) (lf 141304224751841))) (node (node (node (lf 9740061028098481635332) (lf 3375425) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88255274378863047984037892) (lf 131951999713310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 882782497476739084) (lf 17114325151) (lf 17114325151)) (lf 68726792478821)) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (node (lf 59926672416781) (lf 1144046258291195948) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679501) (lf 9932685332) (lf 1679501) (lf 1679501)) (lf 1859795)) (node (node (lf 85232590957988797898440714) (lf 878300893987373086) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106114751766673) (lf 1112511164086730778) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354475983060) (lf 999889283538616356) (lf 136354475983060) (lf 136354475983060)) (lf 16980599021)) (node (node (lf 122608365592719) (lf 1144021520219095098) (lf 122608365592719) (lf 122608365592719)) (node (lf 12416622761) (lf 1071986465699643500) (lf 12416622761) (lf 12416622761)) (lf 1585337444088807456) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516225564) (lf 131955758227542) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953542837) (lf 738665111048454152) (lf 12953542837) (lf 12953542837)) (lf 59930162520101)) (node (node (lf 95118293082253) (lf 3178833) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745435815) (lf 136355549151352) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933327044768) (lf 693632413309550606) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 69826438291503)) (node (node (lf 7822122132367603810436) (lf 107214464483380) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 130303739076749) (lf 12013600776) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586579) (lf 9445615755937240875034) (lf 6107586579) (lf 6107586579)) (lf 16980549813)) (node (node (lf 10805813403) (lf 131954482937896) (lf 10805813403) (lf 10805813403)) (node (lf 11363716797751741530148) (lf 135800692539428) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 13153910852) (lf 14698569883) (lf 14698569883)) (lf 141304358756543))) (node (node (node (lf 2483200005) (lf 3424553) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454621) (lf 1144039662764933220) (lf 123708011454621) (lf 123708011454621)) (node (lf 16980025517) (lf 1062924286098538504) (lf 16980025517) (lf 16980025517)) (lf 1099004218327990436)) (node (node (lf 783713206245908614) (lf 3318163) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 10920724715757726105608) (lf 1080966175619760156) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6912925767) (lf 78070694854670) (lf 6912925767) (lf 6912925767)) (lf 9372022478413690945710)) (node (node (lf 14429642887) (lf 878294296514854936) (lf 14429642887) (lf 14429642887)) (node (lf 105015240155279) (lf 98415686582284) (lf 105015240155279) (lf 105015240155279)) (node (lf 1745093) (lf 90170691190816) (lf 1745093) (lf 1745093)) (lf 1693423836756623416)) (node (node (lf 1302559) (lf 1144021519279570988) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123072213014) (lf 16577495108) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 130849266335814) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590849))) (node (node (node (lf 4764803079) (lf 3408183) (lf 4764803079) (lf 4764803079)) (node (lf 1859747) (lf 954848892573876252) (lf 1859747) (lf 1859747)) (node (lf 8523341883) (lf 7231817308207136849932) (lf 8523341883) (lf 8523341883)) (lf 7449960547)) (node (node (lf 792713258540826760) (lf 3285391) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11745468579) (lf 1080958479843557416) (lf 11745468579) (lf 11745468579)) (node (lf 1925325) (lf 6493992585651732906004) (lf 1925325) (lf 1925325)) (lf 1007667)) (node (node (lf 10805780629) (lf 878307490923020316) (lf 10805780629) (lf 10805780629)) (node (lf 1369129474381430828) (lf 135799618715668) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14967038103) (lf 7231916400593078714404) (lf 14967038103) (lf 14967038103)) (lf 9372081034554964132026)) (node (node (lf 88521357615247) (lf 1035935128759353396) (lf 88521357615247) (lf 88521357615247)) (node (lf 1515577) (lf 655411) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194654) (lf 1071986461069115472) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141303419248833))) (node (node (node (lf 92919001391241) (lf 3522881) (lf 92919001391241) (lf 92919001391241)) (node (lf 99517413531813) (lf 1026913083681701928) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862469153) (lf 8781532961585907662860) (lf 70922862469153) (lf 70922862469153)) (lf 1639370194860933164)) (node (node (lf 46732801122323) (lf 3539321) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686285) (lf 1144046258828066868) (lf 11879686285) (lf 11879686285)) (node (lf 6376005711) (lf 9932767252) (lf 6376005711) (lf 6376005711)) (lf 8389599349)) (node (node (lf 102815008776339) (lf 1008913529518686238) (lf 102815008776339) (lf 102815008776339)) (node (lf 132504104607913) (lf 1071955127940530202) (lf 132504104607913) (lf 132504104607913)) (node (lf 136354475983000) (lf 1153011673150914596) (lf 136354475983000) (lf 136354475983000)) (lf 17249050869)) (node (node (lf 8191210140627843104910) (lf 1026927930309902400) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526425) (lf 9445363544462503018504) (lf 12953526425) (lf 12953526425)) (lf 17248821471) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3195163) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 1026943873429831776) (lf 123705863954589) (lf 123705863954589)) (node (lf 12550840477) (lf 96766150443016) (lf 12550840477) (lf 12550840477)) (lf 64328208785445)) (node (node (lf 918828892453732493) (lf 3375445) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15503515811) (lf 1080950782188306456) (lf 15503515811) (lf 15503515811)) (node (lf 1614019) (lf 7231862345302922264590) (lf 1614019) (lf 1614019)) (lf 140203907735787)) (node (node (lf 7822230220957885309060) (lf 117660831580246) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 61026184060967) (lf 1071955126732570632) (lf 61026184060967) (lf 61026184060967)) (node (lf 8043744303020015894674) (lf 1071941381092065306) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9298276040562678857908)) (node (node (lf 10537361549) (lf 878297596391964716) (lf 10537361549) (lf 10537361549)) (node (lf 12416622757) (lf 107756837699635) (lf 12416622757) (lf 12416622757)) (node (lf 16980386005) (lf 13153992772) (lf 16980386005) (lf 16980386005)) (lf 9445881521099734106302))) (node (node (node (lf 10000343173) (lf 3440943) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454609) (lf 1144040762276560998) (lf 123708011454609) (lf 123708011454609)) (node (lf 1135012671697354924) (lf 8707863076682223829000) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 61029808136231)) (node (node (lf 927837191354310790) (lf 3514795) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 92919941079177) (lf 9371909845535072895004) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436399625) (lf 1062927584633421838) (lf 5436399625) (lf 5436399625)) (lf 141303419347121)) (node (node (lf 31338296188949) (lf 878307490654584856) (lf 31338296188949) (lf 31338296188949)) (node (lf 12819226767) (lf 16577036300) (lf 12819226767) (lf 12819226767)) (node (lf 14295802005) (lf 107762877497376) (lf 14295802005) (lf 14295802005)) (lf 2056315)) (node (node (lf 18144022421519) (lf 1008913530592428078) (lf 18144022421519) (lf 18144022421519)) (node (lf 1515671) (lf 12013142086) (lf 1515671) (lf 1515671)) (node (lf 69825364451359) (lf 1071978764487606342) (lf 69825364451359) (lf 69825364451359)) (lf 141304359002337))) (node (node (node (lf 9597689991) (lf 3522871) (lf 9597689991) (lf 9597689991)) (node (lf 55528357404707) (lf 1134992877669023772) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953575599) (lf 720652910891106316) (lf 12953575599) (lf 12953575599)) (lf 16846266603)) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (node (lf 102266259734690) (lf 1080989266169593896) (lf 102266259734690) (lf 102266259734690)) (node (lf 1794243) (lf 792714902975676436) (lf 1794243) (lf 1794243)) (lf 2007267)) (node (node (lf 12416458905) (lf 1035935127148740636) (lf 12416458905) (lf 12416458905)) (node (lf 106114751783081) (lf 135799618797588) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150809) (lf 882795692287361060) (lf 14430150809) (lf 14430150809)) (lf 1711438235534573684)) (node (node (lf 122606352326807) (lf 1144021519816441908) (lf 122606352326807) (lf 122606352326807)) (node (lf 8120639541) (lf 129754385449040) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 130857722298476) (lf 1843297) (lf 1843297)) (lf 9482770506746634698944))) (node (node (node (lf 756688309476966532) (lf 3227973) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 125906229436549) (lf 131953476108340) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806492703664705503264) (lf 1152998479011299340) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 139104396091621)) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 1080989269927690336) (lf 15906218149) (lf 15906218149)) (node (lf 7449731143) (lf 140747421515796) (lf 7449731143) (lf 7449731143)) (lf 8389566565)) (node (node (lf 981886983952629915) (lf 1116999920575774750) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8855234388183685070992) (lf 87968916832288) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8255168603) (lf 8707746005082144538672) (lf 8255168603) (lf 8255168603)) (lf 16980549869)) (node (node (lf 18144022470681) (lf 1135014321366990912) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711622809) (lf 666607516339306504) (lf 16711622809) (lf 16711622809)) (lf 1843361) (lf 3293453))))) (node (node (node (node (node (lf 286725) (lf 3260687) (lf 286725) (lf 286725)) (node (lf 53330676293663) (lf 1035944475614822484) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564859) (lf 693629114774667272) (lf 1564859) (lf 1564859)) (lf 15504023779)) (node (node (lf 221195) (lf 3408201) (lf 221195) (lf 221195)) (node (lf 8412526040113556504708) (lf 131954281414720) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 1152998479011381260) (lf 106115691323553) (lf 106115691323553)) (lf 9298240007368016167116)) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390243469) (lf 806234502379896840) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 738675006653104154) (lf 16040845519) (lf 16040845519)) (lf 7852433461)) (node (node (lf 18143888236557) (lf 878300894658461736) (lf 18143888236557) (lf 18143888236557)) (node (lf 417827) (lf 882803944261713956) (lf 417827) (lf 417827)) (node (lf 1827035) (lf 11811815472) (lf 1827035) (lf 1827035)) (lf 70927023726687))) (node (node (node (lf 1089541) (lf 3178785) (lf 1089541) (lf 1089541)) (node (lf 123705863954577) (lf 1117015865977405536) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953493677) (lf 74772159971336) (lf 12953493677) (lf 12953493677)) (lf 134706081079493)) (node (node (lf 9961593105863866925062) (lf 3424599) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1384489) (lf 7895918118056491204636) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 792711605111881742) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132507191861423)) (node (node (lf 5838725143) (lf 16107307075) (lf 5838725143) (lf 5838725143)) (node (lf 11142328850567662002214) (lf 806232303625043980) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1531287650685304852) (lf 1071941381092147226) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 2040055)) (node (node (lf 10805813389) (lf 1008913530458210348) (lf 10805813389) (lf 10805813389)) (node (lf 16443154581) (lf 107764152664132) (lf 16443154581) (lf 16443154581)) (node (lf 1008926177527169180) (lf 129755526299716) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 70927023841401))) (node (node (node (lf 13221601413) (lf 3375413) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671490523280) (lf 1144050657881211000) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1564735) (lf 7231763265011608305676) (lf 1564735) (lf 1564735)) (lf 1108016365720846502)) (node (node (lf 97316511015049) (lf 3457383) (lf 97316511015049) (lf 97316511015049)) (node (lf 101716705222793) (lf 1144046257217454108) (lf 101716705222793) (lf 101716705222793)) (node (lf 647179) (lf 693635711173345300) (lf 647179) (lf 647179)) (lf 140753663541424)) (node (node (lf 10330428900450345582600) (lf 131954482806808) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8781505959783715618958) (lf 16577052686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 10738073632) (lf 1761367) (lf 1761367)) (lf 8523833435)) (node (node (lf 34636696870927) (lf 1135014320159031342) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564839) (lf 974918) (lf 1564839) (lf 1564839)) (node (lf 123710025162911) (lf 1153051255569743942) (lf 123710025162911) (lf 123710025162911)) (lf 141304358904001))) (node (node (node (lf 747680011046158471) (lf 3506491) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 55528088969221) (lf 963857191340261406) (lf 55528088969221) (lf 55528088969221)) (node (lf 17114325179) (lf 9445471633052583362572) (lf 17114325179) (lf 17114325179)) (lf 1925347)) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 1080987067414741036) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 9445615752638705991700) (lf 15906480325) (lf 15906480325)) (lf 2023603)) (node (node (lf 85231410240267290920763402) (lf 878294296917508126) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 132503030849681) (lf 98416626024474) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101239449) (lf 999889283538534436) (lf 15101239449) (lf 15101239449)) (lf 17249050875)) (node (node (lf 105014032031887) (lf 131954483085370) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120639529) (lf 1153057309192093790) (lf 8120639529) (lf 8120639529)) (lf 1585337444088922192) (lf 3227907)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 1144030866671910996) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325083) (lf 720650712538939400) (lf 12819325083) (lf 12819325083)) (lf 8634112179769926238370)) (node (node (lf 1206988891270258698) (lf 3195211) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 6912548903) (lf 131956428898400) (lf 6912548903) (lf 6912548903)) (node (lf 17248559265) (lf 7231790287708884205582) (lf 17248559265) (lf 17248559265)) (lf 9298226494919463764140)) (node (node (lf 117110136316053) (lf 107213659177000) (lf 117110136316053) (lf 117110136316053)) (node (lf 130304007577741) (lf 98415418146824) (lf 130304007577741) (lf 130304007577741)) (node (lf 184724396580942) (lf 882790194729222170) (lf 184724396580942) (lf 184724396580942)) (lf 16712114357)) (node (node (lf 1279039888305635340) (lf 1008913530189774888) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1466531) (lf 90165322604580) (lf 1466531) (lf 1466531)) (node (lf 14967070931) (lf 140749300564016) (lf 14967070931) (lf 14967070931)) (lf 141304358985951))) (node (node (node (lf 1409392645) (lf 3227941) (lf 1409392645) (lf 1409392645)) (node (lf 123705863938201) (lf 131956697751652) (lf 123705863938201) (lf 123705863938201)) (node (lf 16980123821) (lf 1152996279988043784) (lf 16980123821) (lf 16980123821)) (lf 1099008066820260036)) (node (node (lf 96216999387271) (lf 3162463) (lf 96216999387271) (lf 96216999387271)) (node (lf 89462576903014139050622984) (lf 1080956280014962716) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1026932878448541828) (lf 8191237152325639897102) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8855513644349823500462)) (node (node (lf 14429642899) (lf 139651064135806) (lf 14429642899) (lf 14429642899)) (node (lf 11879702671) (lf 882803942651101196) (lf 11879702671) (lf 11879702671)) (node (lf 14295916693) (lf 140747824168986) (lf 14295916693) (lf 14295916693)) (lf 1693423836756623476)) (node (node (lf 10537312397) (lf 131954482970668) (lf 10537312397) (lf 10537312397)) (node (lf 466967) (lf 13153894451) (lf 466967) (lf 466967)) (node (lf 1135030265628426396) (lf 122052099571782) (lf 1135030265628426396) (lf 1135030265628426396)) (lf 70927023808577))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351843) (lf 756690508969213980) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 7231790286609372577804) (lf 8523358271) (lf 8523358271)) (lf 7449976939)) (node (node (lf 97317584773261) (lf 3309933) (lf 97317584773261) (lf 97317584773261)) (node (lf 828755251310133384) (lf 8412490003615593103390) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695949) (lf 720657308937617428) (lf 1695949) (lf 1695949)) (lf 1007735)) (node (node (lf 10805780631) (lf 878294296783290396) (lf 10805780631) (lf 10805780631)) (node (lf 35737416622121) (lf 882803943187972116) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104419007622332438) (lf 129753110380576) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816747)) (node (node (lf 86441664369572614550798358) (lf 954870335466537012) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2023591) (lf 122057803939920) (lf 2023591) (lf 2023591)) (node (lf 140202699514015) (lf 15838576720) (lf 140202699514015) (lf 140202699514015)) (lf 141304224751809))) (node (node (node (lf 84122371432583) (lf 3408193) (lf 84122371432583) (lf 84122371432583)) (node (lf 88255274414894044026257412) (lf 1116979578671136798) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 882782498147827724) (lf 1581121) (lf 1581121)) (lf 68726792478765)) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 59926403915789) (lf 9150422825756193669166) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 1062930883168223252) (lf 15906480269) (lf 15906480269)) (lf 1859763)) (node (node (lf 85232590957989897410068490) (lf 878304192522305566) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 132504104607917) (lf 12013748250) (lf 132504104607917) (lf 132504104607917)) (node (lf 123159665344664) (lf 11006509092) (lf 123159665344664) (lf 123159665344664)) (lf 2072827)) (node (node (lf 7010483411371519295630) (lf 954870336271843392) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416622745) (lf 630578719320277000) (lf 12416622745) (lf 12416622745)) (lf 1843423) (lf 3178761)))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 10625756967207516209176) (lf 1117010368419266646) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953542829) (lf 90169080578056) (lf 12953542829) (lf 12953542829)) (lf 64328745918533)) (node (node (lf 774704907479523460) (lf 3211601) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11342766215) (lf 138554572406908) (lf 11342766215) (lf 11342766215)) (node (lf 1597507) (lf 7231844330904412749838) (lf 1597507) (lf 1597507)) (lf 13503516619794991923246)) (node (node (lf 7822230220957885309074) (lf 107214867136570) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 15906218125) (lf 9127780360) (lf 15906218125) (lf 15906218125)) (node (lf 14430150867) (lf 84667764621338) (lf 14430150867) (lf 14430150867)) (lf 16443547861)) (node (node (lf 86322065875085) (lf 1116999921246863400) (lf 86322065875085) (lf 86322065875085)) (node (lf 11363716797751741530132) (lf 1062947929356861476) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16846119067) (lf 1071964470836248644) (lf 16846119067) (lf 16846119067)) (lf 140204578824415))) (node (node (node (lf 4630683653) (lf 3457321) (lf 4630683653) (lf 4630683653)) (node (lf 106113677861009) (lf 131956831969382) (lf 106113677861009) (lf 106113677861009)) (node (lf 16980025501) (lf 1071931485487497224) (lf 16980025501) (lf 16980025501)) (lf 9003074083391570215076)) (node (node (lf 927828394321764486) (lf 3408225) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 10920724719606218145800) (lf 1080969474154692636) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98531217821735768159698950) (lf 9530032142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 141303419363565)) (node (node (lf 7895918115861830975622) (lf 878296495538143256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131403519221903) (lf 135799081926668) (lf 131403519221903) (lf 131403519221903)) (node (lf 2007253) (lf 792721500716531744) (lf 2007253) (lf 2007253)) (lf 17249018101)) (node (node (lf 18144022454287) (lf 878300895061114926) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515699) (lf 1062957276212330564) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 140746078945350) (lf 53332690001951) (lf 53332690001951)) (lf 70926889394241))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1543626759) (lf 1543626759)) (node (lf 1351717) (lf 1008892088102420508) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 693631313797922828) (lf 4228243487) (lf 4228243487)) (lf 8255299691)) (node (node (lf 792721505079378060) (lf 3309935) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12550791341) (lf 7084360464600666636328) (lf 12550791341) (lf 12550791341)) (node (lf 1695939) (lf 7231862348601457147924) (lf 1695939) (lf 1695939)) (lf 111830139851395718072385586)) (node (node (lf 10268876937) (lf 954870333855924252) (lf 10268876937) (lf 10268876937)) (node (lf 1369129474381414440) (lf 81369229582356) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1108007568553951382) (lf 792723699068698660) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2072701)) (node (node (lf 105014166282395) (lf 131954483036212) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362543157) (lf 1466448) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161129118) (lf 1153051255569743952) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9482770506747171700960))) (node (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692598437) (lf 131952670801960) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208975238511067168) (lf 9445615748240659480588) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1639378441399517228)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 1144046260975550548) (lf 15906250925) (lf 15906250925)) (node (lf 7449747535) (lf 1062930883168305172) (lf 7449747535) (lf 7449747535)) (lf 8121131109)) (node (node (lf 120409073901723) (lf 1026927928028200990) (lf 120409073901723) (lf 120409073901723)) (node (lf 132503030800529) (lf 882803943993278496) (lf 132503030800529) (lf 132503030800529)) (node (lf 136354475966616) (lf 882802288686039088) (lf 136354475966616) (lf 136354475966616)) (lf 17249050861)) (node (node (lf 8191210140627843072142) (lf 1035935129564659776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711688377) (lf 7231763262812585050120) (lf 16711688377) (lf 16711688377)) (lf 15101321377) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (node (lf 88521357598865) (lf 1035951072684589152) (lf 88521357598865) (lf 88521357598865)) (node (lf 16980074677) (lf 882780298453483528) (lf 16980074677) (lf 16980074677)) (lf 13134604253569890156580)) (node (node (lf 918828892453707908) (lf 3391829) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745419399) (lf 1080958478769815576) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 738668408912248846) (lf 1728707) (lf 1728707)) (lf 140203907735783)) (node (node (lf 1237015) (lf 123158389719136) (lf 1237015) (lf 1237015)) (node (lf 34637904994319) (lf 806222408020246540) (lf 34637904994319) (lf 34637904994319)) (node (lf 1744981) (lf 1153006175592693786) (lf 1744981) (lf 1744981)) (lf 991351)) (node (node (lf 10537361549) (lf 878300894926897196) (lf 10537361549) (lf 10537361549)) (node (lf 12416622741) (lf 107764152582212) (lf 12416622741) (lf 12416622741)) (node (lf 15101239453) (lf 1062957271447371844) (lf 15101239453) (lf 15101239453)) (lf 9445881521099733975230))) (node (node (node (lf 11074084997) (lf 3457327) (lf 11074084997) (lf 11074084997)) (node (lf 8264866511433774596240) (lf 136355549569144) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1135012671697354908) (lf 129751499767816) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 13208400242012121219110)) (node (node (lf 79724190736521) (lf 3539297) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318121824393) (lf 1080987066340999196) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436383241) (lf 1152999578523009038) (lf 5436383241) (lf 5436383241)) (lf 140753663541484)) (node (node (lf 10330320810210796666888) (lf 954870333587488792) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16040583343) (lf 1071955127001006092) (lf 16040583343) (lf 16040583343)) (node (lf 16443416725) (lf 9445615759235775758368) (lf 16443416725) (lf 16443416725)) (lf 8523849851)) (node (node (lf 52229017165847) (lf 1026927929101942830) (lf 52229017165847) (lf 52229017165847)) (node (lf 2023609) (lf 7986610246) (lf 2023609) (lf 2023609)) (node (lf 69825364418591) (lf 1153043558988234822) (lf 69825364418591) (lf 69825364418591)) (lf 141304358969585))) (node (node (node (lf 10134560903) (lf 3359035) (lf 10134560903) (lf 10134560903)) (node (lf 55528894275619) (lf 756691608480841758) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575583) (lf 720652911562194956) (lf 12953575583) (lf 12953575583)) (lf 1941739)) (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (node (lf 128654538801314) (lf 1117024660258488360) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925315) (lf 792714903646765076) (lf 1925315) (lf 1925315)) (lf 2007219)) (node (node (lf 12416393353) (lf 131954482839580) (lf 12416393353) (lf 12416393353)) (node (lf 97318524493969) (lf 12013699092) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950551) (lf 107763145932836) (lf 16711950551) (lf 16711950551)) (lf 1711438235534573676)) (node (node (lf 105014166282383) (lf 878307492936286266) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543145) (lf 135805524607056) (lf 4362543145) (lf 4362543145)) (lf 70925010329681) (lf 9482770504547611443392))) (node (node (node (lf 756688309946753158) (lf 3293509) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 6641602578041397330052) (lf 1008908580776837178) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268019740704) (lf 999876089399083020) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 132507057823917)) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417357) (lf 1135039062526099552) (lf 1417357) (lf 1417357)) (node (lf 5302181903) (lf 720660607472500762) (lf 5302181903) (lf 5302181903)) (lf 8389566549)) (node (node (lf 981886983818403986) (lf 1135014319085289502) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8855301943827497320592) (lf 135800424103968) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087579) (lf 96762392526896) (lf 6376087579) (lf 6376087579)) (lf 16980549869)) (node (node (lf 35736342749213) (lf 1144021520621748288) (lf 35736342749213) (lf 35736342749213)) (node (lf 1531963) (lf 666607517010395144) (lf 1531963) (lf 1531963)) (lf 17248821409) (lf 3326221))))) (node (node (node (node (node (lf 155655) (lf 3293455) (lf 155655) (lf 155655)) (node (lf 35736342732825) (lf 131955624009812) (lf 35736342732825) (lf 35736342732825)) (node (lf 1532059) (lf 84671522357256) (lf 1532059) (lf 1532059)) (lf 15772459235)) (node (node (lf 1155085) (lf 3424585) (lf 1155085) (lf 1155085)) (node (lf 8412526040113757855876) (lf 1008923973939626070) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744801) (lf 129751768203276) (lf 141300197744801) (lf 141300197744801)) (lf 9298240007368016167084)) (node (node (lf 99516339658901) (lf 107212585435160) (lf 99516339658901) (lf 99516339658901)) (node (lf 130304007577765) (lf 882803942382665736) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972559) (lf 792718201510559770) (lf 14966972559) (lf 14966972559)) (lf 16980582645)) (node (node (lf 15944730714125) (lf 878307491728326696) (lf 15944730714125) (lf 15944730714125)) (node (lf 417811) (lf 1112496871106445348) (lf 417811) (lf 417811)) (node (lf 1794259) (lf 1062946276331094064) (lf 1794259) (lf 1794259)) (lf 70927023726655))) (node (node (node (lf 872488965) (lf 3211553) (lf 872488965) (lf 872488965)) (node (lf 123708011454623) (lf 1135030264486920288) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953493661) (lf 999873890375745544) (lf 12953493661) (lf 12953493661)) (lf 134706081079461)) (node (node (lf 9961593105864873598986) (lf 3490135) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26940786663461) (lf 8264852999531353325596) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 96766553096206) (lf 125908377247941) (lf 125908377247941)) (lf 140203773452463)) (node (node (lf 10671562903) (lf 16107724944) (lf 10671562903) (lf 10671562903)) (node (lf 91277957943850287122137102) (lf 1112477078286237708) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308434414017740820) (lf 1153006175592775706) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089207)) (node (node (lf 10805813389) (lf 1026927928967725100) (lf 10805813389) (lf 10805813389)) (node (lf 9002839869819446395028) (lf 107760126132292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135030266031145116) (lf 130855037943876) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 70927023841377))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 1335331) (lf 1144052856904466556) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 639588118269378572) (lf 4362592315) (lf 4362592315)) (lf 135255434215590)) (node (node (lf 97317584773263) (lf 3178861) (lf 97317584773263) (lf 97317584773263)) (node (lf 6789194545579406164104) (lf 6346436652957855711262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745539) (lf 693635711844433940) (lf 745539) (lf 745539)) (lf 140753663525040)) (node (node (lf 84122774184073) (lf 1116999920173121560) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450033) (lf 1112473780288176148) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 1062937480238071840) (lf 52232641470535) (lf 52232641470535)) (lf 17114833147)) (node (node (lf 52228882915343) (lf 1144021519413788718) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564823) (lf 2023494) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 14898937936) (lf 140202833862815) (lf 140202833862815)) (lf 141304358772929))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 1008893187614048286) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 7231916387398939181068) (lf 12819226783) (lf 12819226783)) (lf 2056427)) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 1080989266438029356) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 81369229738004) (lf 13758931085) (lf 13758931085)) (lf 2056419)) (node (node (lf 85232590831888008332066826) (lf 878296495940796446) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97318390276241) (lf 98416626106394) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711852185) (lf 11006427172) (lf 16711852185) (lf 16711852185)) (lf 17249050875)) (node (node (lf 122606218076303) (lf 1116999922454822970) (lf 122606218076303) (lf 122606218076303)) (node (lf 8120639513) (lf 15839158380) (lf 8120639513) (lf 8120639513)) (lf 1585320401457250336) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 1106053) (lf 1106053)) (node (lf 10625612834976808796184) (lf 1008923977362178134) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16845889723) (lf 87970057289736) (lf 16845889723) (lf 16845889723)) (lf 1876069)) (node (node (lf 9887652997285959254020) (lf 3260747) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6912598055) (lf 1144037460319125600) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695649) (lf 666610815545278478) (lf 141300197695649) (lf 141300197695649)) (lf 9298240007367613317292)) (node (node (lf 117110136283269) (lf 107213927612460) (lf 117110136283269) (lf 117110136283269)) (node (lf 11611185293) (lf 74774777298952) (lf 11611185293) (lf 11611185293)) (node (lf 5839167571) (lf 8191237158922709663770) (lf 5839167571) (lf 5839167571)) (lf 16980549861)) (node (node (lf 1279039888305586188) (lf 1026927928699289640) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1466515) (lf 98417297195044) (lf 1466515) (lf 1466515)) (node (lf 16846151899) (lf 107757508804676) (lf 16846151899) (lf 16846151899)) (lf 141304358985919))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 106113677893777) (lf 1117018065000661092) (lf 106113677893777) (lf 106113677893777)) (node (lf 16980123805) (lf 999873890375827464) (lf 16980123805) (lf 16980123805)) (lf 1099008066820260004)) (node (node (lf 96217938927759) (lf 3211615) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920724719606218145828) (lf 1080958479038251036) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1026937276495052932) (lf 107761669537806) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9372026984762365821102)) (node (node (lf 10671546503) (lf 878287699444989976) (lf 10671546503) (lf 10671546503)) (node (lf 16040468655) (lf 882782500765073420) (lf 16040468655) (lf 16040468655)) (node (lf 14295916741) (lf 7231862355198526914592) (lf 14295916741) (lf 14295916741)) (lf 13872528070710259515448)) (node (node (lf 1286293) (lf 1116999921515298860) (lf 1286293) (lf 1286293)) (node (lf 516135) (lf 13154803780) (lf 516135) (lf 516135)) (node (lf 1826911) (lf 655430) (lf 1826911) (lf 1826911)) (lf 70927023611969))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 15235063971) (lf 774704907478728732) (lf 15235063971) (lf 15235063971)) (node (lf 4228341807) (lf 666609716033650700) (lf 4228341807) (lf 4228341807)) (lf 7315742819)) (node (node (lf 97317584773257) (lf 3342701) (lf 97317584773257) (lf 97317584773257)) (node (lf 828759099802173576) (lf 1080958479172468766) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1679555) (lf 720657309608706068) (lf 1679555) (lf 1679555)) (lf 1007715)) (node (node (lf 10268893321) (lf 878296495806578716) (lf 10268893321) (lf 10268893321)) (node (lf 35737416605737) (lf 1112496870032703508) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248573974) (lf 130852622024736) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17114816731)) (node (node (lf 86441664369572614550765582) (lf 1008913530995081268) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2023575) (lf 122053777408080) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194702) (lf 15972810832) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224686273))) (node (node (node (lf 84122371432581) (lf 3440961) (lf 84122371432581) (lf 84122371432581)) (node (lf 88255274414894044227608580) (lf 1134993977180651550) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738356162593) (lf 107761535320076) (lf 35738356162593) (lf 35738356162593)) (lf 68726792429613)) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686309) (lf 1080989266974900276) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 1153002877057810452) (lf 1695823) (lf 1695823)) (lf 9224480056518695862450)) (node (node (lf 87421711769747) (lf 878307491057238046) (lf 87421711769747) (lf 87421711769747)) (node (lf 132503030833297) (lf 16577151002) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867253227672) (lf 1062939679261327396) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224719085)) (node (node (lf 8191075032088930599054) (lf 963877535526600768) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711622837) (lf 630578719991365640) (lf 16711622837) (lf 16711622837)) (lf 17248821471) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 1204359) (lf 1204359)) (node (lf 88521357631633) (lf 1135024766928781398) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953542813) (lf 792708305905909768) (lf 12953542813) (lf 12953542813)) (lf 64328745918501)) (node (node (lf 918820095555379332) (lf 3293521) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503532199) (lf 139654084034686) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 720654011073822734) (lf 565315) (lf 565315)) (lf 13503584176538449985582)) (node (node (lf 7822230218758660702340) (lf 107215269789760) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1433647) (lf 16577003528) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 10335338522) (lf 14295916691) (lf 14295916691)) (lf 16443547829)) (node (node (lf 10537361557) (lf 1135014319756378152) (lf 10537361557) (lf 10537361557)) (node (lf 93091568007182266614972436) (lf 98418102501424) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698586269) (lf 1153029265336877124) (lf 14698586269) (lf 14698586269)) (lf 140203773386943))) (node (node (node (lf 4630814725) (lf 3522857) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 1117019164512288870) (lf 123705863905425) (lf 123705863905425)) (node (lf 16979959965) (lf 1152996279988125704) (lf 16979959965) (lf 16979959965)) (lf 1099008066820014244)) (node (node (lf 927837190414786694) (lf 3440993) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 10920724719606218129416) (lf 8265105201110486532124) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5436399685) (lf 999877188910710798) (lf 5436399685) (lf 5436399685)) (lf 132507192107185)) (node (node (lf 1253401) (lf 878297595049787416) (lf 1253401) (lf 1253401)) (node (lf 11745419407) (lf 999897532962947084) (lf 11745419407) (lf 11745419407)) (node (lf 1745045) (lf 882793493264105504) (lf 1745045) (lf 1745045)) (lf 17249018041)) (node (node (lf 34636831121435) (lf 878307492130979886) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564857) (lf 1071964475467087940) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 14898937926) (lf 69825498701855) (lf 69825498701855)) (lf 70926620958785))) (node (node (node (lf 2617368583) (lf 3473719) (lf 2617368583) (lf 2617368583)) (node (lf 29139809902627) (lf 131951865495580) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523341855) (lf 9445426597056309575692) (lf 8523341855) (lf 8523341855)) (lf 16040960235)) (node (node (lf 792721505079378056) (lf 3342703) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 15772016813) (lf 1080969474959999016) (lf 15772016813) (lf 15772016813)) (node (lf 1794255) (lf 738671707447132180) (lf 1794255) (lf 1794255)) (lf 2023669)) (node (node (lf 101715631349897) (lf 1008913529384468508) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318524526737) (lf 98416223453204) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101255893) (lf 792723699739787300) (lf 15101255893) (lf 15101255893)) (lf 70926889607277)) (node (node (lf 122606352326811) (lf 1116999922052169780) (lf 122606352326811) (lf 122606352326811)) (node (lf 3825639465) (lf 974928) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918370892693662) (lf 1153052355081388112) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9482770506747171700928))) (node (node (node (lf 684626317392527492) (lf 3178821) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125906229469349) (lf 1026915282704957484) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806492703664705568816) (lf 76971183226892) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1639378441399468076)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417381) (lf 1080989269256601686) (lf 1417381) (lf 1417381)) (node (lf 5436465167) (lf 1071938082557263892) (lf 5436465167) (lf 5436465167)) (lf 8121131093)) (node (node (lf 837756402579759250) (lf 1035935127282958366) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 132504104607889) (lf 87966299349024) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 882802289357127728) (lf 1794139) (lf 1794139)) (lf 17249050861)) (node (node (lf 8191210140077751713934) (lf 131954483134528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416524441) (lf 639585919246123016) (lf 12416524441) (lf 12416524441)) (lf 141302345490593) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (node (lf 106113677910169) (lf 131956428505099) (lf 106113677910169) (lf 106113677910169)) (node (lf 12550774941) (lf 882780299124572168) (lf 12550774941) (lf 12550774941)) (lf 130307497681093)) (node (node (lf 1171471) (lf 3490133) (lf 1171471) (lf 1171471)) (node (lf 15503581351) (lf 1080980469002698776) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 738668409583337486) (lf 1859779) (lf 1859779)) (lf 132507192058031)) (node (node (lf 2080579607) (lf 125357412974692) (lf 2080579607) (lf 2080579607)) (node (lf 61026184060943) (lf 1112470481216372748) (lf 61026184060943) (lf 61026184060943)) (node (lf 46734814781461) (lf 999883785980477466) (lf 46734814781461) (lf 46734814781461)) (lf 1040503)) (node (node (lf 1286299) (lf 878307491996762156) (lf 1286299) (lf 1286299)) (node (lf 101716973625493) (lf 107760126050372) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980385949) (lf 1071964470836330564) (lf 16980385949) (lf 16980385949)) (lf 9445881518900173848766))) (node (node (node (lf 13221568645) (lf 3178801) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624773784) (lf 138554572824700) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1135012671697289372) (lf 130851011411976) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 13208400238163494748198)) (node (node (lf 88520417992845) (lf 3457381) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716705222821) (lf 9371954881531346681884) (lf 101716705222821) (lf 101716705222821)) (node (lf 180325276237832) (lf 129751902421006) (lf 180325276237832) (lf 180325276237832)) (lf 1153054011731837104)) (node (node (lf 10330428900450345598996) (lf 1008913529116033048) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040452239) (lf 1153019920293822476) (lf 16040452239) (lf 16040452239)) (node (lf 16443416773) (lf 87966299504672) (lf 16443416773) (lf 16443416773)) (lf 8389615723)) (node (node (lf 52229017165839) (lf 1035935128356700206) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564851) (lf 16576544838) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664121374) (lf 15838576710) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358969569))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 29140078370853) (lf 774706006990356510) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 87970325725196) (lf 17114341567) (lf 17114341567)) (lf 16040943843)) (node (node (lf 5570207763) (lf 3424627) (lf 5570207763) (lf 5570207763)) (node (lf 128655344124076) (lf 1144046258022760488) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925339) (lf 882786895523250196) (lf 1925339) (lf 1925339)) (lf 2056439)) (node (node (lf 6789122479188201341064) (lf 1116999920441557020) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849705) (lf 1112477079225761818) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255833) (lf 8707745998485074772004) (lf 15101255833) (lf 15101255833)) (lf 1711436586065756268)) (node (node (lf 122606352326799) (lf 954870335869190202) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362543129) (lf 130853897093200) (lf 4362543129) (lf 4362543129)) (lf 53332689952801) (lf 9482761497348356702400))) (node (node (node (lf 756688309946753156) (lf 3342661) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8412526040113757855906) (lf 131953878761530) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664302850080) (lf 9395896332) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 139104396091565)) (node (node (lf 83418980732527781374738436) (lf 3441021) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1941677) (lf 1135039062794535012) (lf 1941677) (lf 1941677)) (node (lf 7449862223) (lf 87971265249306) (lf 7449862223) (lf 7449862223)) (lf 8389566517)) (node (node (lf 981886983952621714) (lf 1144021518340046878) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8855301943827363070096) (lf 12013797408) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6107586587) (lf 999895880608301104) (lf 6107586587) (lf 6107586587)) (lf 2072821)) (node (node (lf 53328528793629) (lf 963886881576763476) (lf 53328528793629) (lf 53328528793629)) (node (lf 1414164371814629402) (lf 81372987424776) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 17248821409) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p27307 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fe18b82dc80fb01f4007807e9e5f126c2718533009612aa143c663065e0b7213fc287002609fa796c063068202da795c1e307a13ca62c386ee9e073c0c27c84fb1b95216e1d9887510b5206e47b881a9dfb199477e47ef8fde1fd647b87f49e4f27c44fe87ab13f13c963a7879c85af0b5c2704f2386760f42790c33f1bcd3c7e19f866305b93c761c881169033206407f88f510153c6e33386ee9e3309341704f178cc60b7a774c5ed1dd13c560498a6a9d7f0cfc3318ebe91bb237436a4f0580820654072811891930cfc3318f04904722ec411465f919223dc44a452f89c6126c2d1853f0a5e197a443c8ed110d2036472880c914b23b44524f138cce3c3a788c25300453c3e33286ee9e1b083c412c81911ea2092785c05b017a02da784c33f1dd53a762c28e9c9e0f02f4709482b80b600e405e80788cc321a4415465f89c2198432f86ee9e0b0b8c00c80ba9e0722746d984ff1b59227627a84f31b752046408889c9e03007c2704eff8b2205ea77ec25305c51dce2fb87728f2f1e5c2ea4efb8f221aba711c4e31c453bb60218eec9df3138477bc49f0ddd3bd612682da9d17093413e44c5898a13047454ef382a201da778c01102f91ff643487fc9ddf14cc2d24eed85f20272414c8d310513bae33186ae9dd314dc2d24ecf817e3b3c00780b49dcf198c2704ee58b0a1752771c0b901763b8602d80d89dbf161476ec7910bde175276dc33f1db3198c7134ed780b602f405a4ed581ca2b52769c05b018602d2768c66305c53b3e27580bf034e025a766c02701153b2e39587270b9d3b260d482449d8f031c762c335016d3b0e203817a9d83061475080dd1d0d207e469881e9d7f093417147738f2217523b3c7670ee61bba75ec4090ea53aee17b824d05013ae6758808a9d6f054c247c53b0225121e243848f07a13ad62678eb3871e0e340114eb1905a19d2207c40f0ea53abe09b820d00f63ab615283549d571d5433a4ea98fbe1a8c3ec4ea7867e02da421c8b310853a96276809c9d47012427185410955382e2748e0a9d4302040168189011139260ec81dd07a12336016808f105a19ca350c8b31199175e273809c8ba7175c26b85d28d371a8434d84e08fff1c9c2328e488f3b1c9c3ce44af807e12ba3f6c7ff11ea1fb274fc3bb076e07da74ec5f10b51224644884ca9d371ff443488988fe323943f84e9990023a5e47b88c88adb15cc2b687bd1d2b1c2c39c4e9388be1f1424944038706058c2014e918706100a481c90512051ce639283f90e713a3e2be81c702cd3a361e384929d1703740b34e899d06022a43cc8f710f13a1e0b38e859bde1fca741c7fd10d221fa6eec7211bb921ce439887512013a060aa8076909323b44244e7f81f20e5242ec90510b939f61ba80d49cf736146c084b71af10a5e14b86469cf321b423a4cc3999631340c28cc29cef03e46714e75824a143c2a64e739cae0e5246dc8db072939c639287389cdf056403b4e438e4a390a736c159047d39ae29486ee9cb31c741ed8e589cd31c941fc8e429cc71c7437b854b0e62228e73188a29ccf1c4c1d3484f851639723f4c7e9109d0e561c083949ccb1c9c3a3879898b7316c62c84b718b9181639486049cc724144734e5d87ca1c7472e483591b220d2730c86f11d723b44754e5f82861f9c4784e5d856a1cc4477c83511b223ba72dc3e50e3a0e0437c825f1cb31cc41c98e57908e23a22f3c8170bce1fa445e41f38a6e04620f7c1ef078e07ca72ac36f0d8d209e10887f511ee209a729c7e910e539167228142902723b440948c591b22312728c7250e1218141dc87389c9f1c9438683ef0e71236e725813e902323f440847eb8fd6236c36a4e4d9c66203a725c847102118163028646908f23f44234e498ea21e72428c7eb10a20eca419c8ed1065230648288c09c8f01a45ff4e45902623b44374e438e0e1ce2720c717074d38fe43584749c7b12dc5844815826a0f423f3c7e7102938ee1c587270ea21bba717c7210c0238ba1d3c389074d38e60aa807a9c6f113c71ac743080138ce48288a29c631d1c3cd4e2f896618fa716c65d1c4d38ae2fd81531c53068c1224e27849a0b72712c24b05452b562c581788c6f0f841ed8ad48c6318c436d86369c47068c2a085a49c4303940bc4e1f834e387602280969c371c543164e1987ee0b3a70bc31309da010c04c4e15919621ee472887a8a9f1c8c2a74e1389d601040d68096895b0114256483b864e0ecc41d88ed10a9384602284e7013120f6182809885a3236441e42cb85960ee41684645853e18143224e0f805e0b9c045884186a21fd447b88409c1b0cbc3564e0b8cba1382704c65709c1381e0a88110905f22cc4174e05863e0292701c3010d1538062c884e084d700bc135808b8102022a052c083014937fe19680b69bfb0fdc1644dfb87e6124a440c8f5110137e61d98845120a21426fbc2c100f137d602c80a49bd311ac3a38de89be71fcc6f8c8f50ffd052e0a583d09bdf23d440c4ded903623dc400482d919a22cc3fd426b84d61fdc472882c9bd71bf43ad48b9917622e2200c3830801152e287854a9bd31c9c2e387bb0f39379e28480ba895b139c25646a78e4e1a9c6f2c29f0c91378e2aa81290ae937861ea8ddf8702099c1c94af98e421c8c57c4aed888e11245764ddd8c0218f2396c71d0e59) (q (ReplayFast.packedGroup 6 0x3ba276bced708ce3c2a815c31f014d403601c900c9c0b140c702502989d6067404b502787b61cba812c5a90b4a1c443a486eea04703747fb50218ea211943cd501f83663c2280ec46302f9406e065830d013140662ca8593202f187c31286eea02b0bcc06b501380a21312808c1b51e11403e179809c81e703cc136500d8196402e17980989eff021424c8059036a00347bf50098c323f72803c5ed0b453ff602d8ffca00b05740a783d09df31fd475047698ed23ef477c50038b0a382a800c4a313e503f600e80db05060e4407e4fff86820d0c1e84fad849a3eb2791c3371e4537de01e805b018a37da7fec0c51bfd3fee0cc80e502f93fe613880229fef06e47fac57d02cd3fce2fc85a284af095c3f04ff186863b8a795c1e51e553fbe2bf85810a4a3fb644f888e904b20941084feb90a220c415a4fe982920f4271cc03b1c713a1e0cc8e869fcf14047f344c5836a13140514fe7837e028a7f2c0e51fc700ec29b8155022515462a8851a9fc3016427e81b5030a3f7e0518df301113f7632686729e9f09347a74e018cae38027edc2dd05c20a4c23083449faf13b47eb4fd985ba004c04e4fd7860202727eac2e701153f4e129860c84bb097408045458a8a14742b84fd1838e237a7e7cfbf1be93f3619482dc9f9714040e380a69f93044438c81129f8f077c2838ed29d47030c2848ea31c923b4a7e2c0c300b63a9e2848ea69f8714dc08a4fc18bf608f2763c5091d8d3efe40087f501153ef632d86590ddd3ec62748fb09f7703740c388ba9f73094c3194fb78d761dd43454fb5867e0b8a7d9c49b09ca13827d8c6890d1a1dd4362448f8092123a3f6c7ed00d53ebe2b382449f4314047d0411b9be23e346fa41158236004408a4fad85f60a027d5c65d05ea0b727d2c4e90c4e18847d24fa98b261bba7d3c33f15f13e9679485a90b4a1da47354fa3830e3e0275bc0491d6d3e860e380a29e93012c3148f489f3f13b401c80c9060202627cec30d1c213e6e3f9808e9f3337cc04747a188ca1d443d04f97899a13643444f95918a21527c9c0b500c20f427b5c5031ed5132e40f84ca9f23056403a4f8f865a2be229cc52b0a721bba0a5c157029521fe43f87fd01113e3618b8af89f171394312868d0e2212c203fc24700fd3e263c885ce9f0f0f447c2c12b025e008a7c1cdf101453e0606e81669eff20040514f7d8bf616a27bdc3c505913de600b80769eef11b411f4e018a0a38027bac7150c5d207616e82df048e0ff43f2881d02d53dce26680969ee3056403e4f6f909a1f9c0a14f6d9e7a01d270ec4e71c393dae0288e049ed3217c4364f678d66174c7b2c6391ec7151425a4f61809212c27afc01305b918ae311862b0ddd1dce2c887729ebb1e443ed4f5b81ba05aa36ac6d510ce10027acc02701113d5e27180490a8212c27aac57d11bd3c2602880a29e070bac766425d84ba1f8276fc05101493b0626c82dc9d1f21cc3ad4e8781ca044a73ac08b0002029272cc31f1be9378e0e388bb000e028a482c64d063e1a5a47ec2bd058a0f4247dc05111ef1fcc6f880a491eb138c7a648ed913e148a472c3fd1193142446448e3810a3b02466c081119923863958de291bf00b474348dd8df239623b9c5050ee51e5e282879691b31c8c73a48bb810a3a3a31fc7210c7d190639086408c7b1c8431e44a5892e12921ffc38307fd152e391854a8e671c74399472f8e3a1cba398c71d0e611536391854c8f131c7c3c444b5893212d20b6c08502d90596042816482d702140b54169810a05a20b3c08502cd029e04180a687330e041cc439387020e4a1cbc381072d02a604180a88147020c051408981020222046c0810119023e040808e911b2234781489d8a123c22446c4f1113921d62828ede90cf21d4433483790ea20da40bc875102d21a6476888c90a723b4429480990d2202242cc8f710b1003647b800c911722ec44548a79176229a44fc8bb113d208645d8820917f236445f48ad91fa2372455c8fd11f5217e47e885e8b0724142c147e591ca1f9242bc8f510ad1f8647a87e0915323d445646d591c61b52447c8e10da9223646f86d48b0722a42c1488b9156160a265c88f0995216644684ca90af222c26543b390b20eca42ac8570765214e42a83b28fc7214c1d9400d8fc600323f2c7e500191f863f0800c9beb13f40418df49e9b00fc7a344af893612ba14bc729052d38c63938e308c6f0f9431b46458e5219123ccc7270f311e8639387a08f371c9c3cd451b893a146a255c49b09551e7e393879e81df0e3c07746478e52191a6f2c7291bc9192639486488c871ca43214de18e063782306c49f0c1912a624d84a88963126c25845558e561552796c49b1e993a8e2848f2c9cd3126c7514e2d8f9239a257cc2fb1c59234e38e8af8895b126c25648b191a622c2743c081030e0374743808e9ea7007416c817c9ea30bbc7134f4f85de0a027a6c04b09c614fc31584b09e9717ec7774f298b123ca2777c4e31ddd235626684d70b4922ce45988d49e93138c7a3c49b0a6612c27a2c7850d2d095e12b80fc9d8b14247624f43807e138c24d853309553cf602e8f3c9e83033427581a71e7f0bcc04d4f3781923cda79ec05f07a13cee32686969c3f138c0668e1e9e7314142c285f10ba13cde27581a71e6b00e404b4f3389c6387a798c19315a9) (ReplayFast.packedGroup 6 0xb1415e8e4901653b262448ec8a23f13ac0ce8f3483a303a40e88178a23b0e8413e511b85ee389a88cc5911dbb141476e51178576092c13e437f8582033c1bf51158622197487f51138c4e1884377511189e61432887c48d09121b12886c3db072d442e1c1845110b5442614686010c7d441e27a850ca20b101c16f4f018b2a102c780503185f63c627afc65709d2417479284e09d8303041968f5f0132003c0098ec1016d3d7e19684cd09a63d7c8185103807243d2880cf0b1daf3b5c84f4331818e0ccc198814d1c92090a87fc24d080e0b8287ec7550ce143ee175808a8987130c176867290fb21f43508670a1f33a1404450678b0a413e274904e875b0f648334145824a152a09ec145075a04f287bc01d01d243340fa50f589ce12aa879c07307ee43c41e582cea1e301cc1fb815ea1df23cc39850ed9b9a43ae25b8dbea1d313ac77650e7808a12c2872c2af11de1cc2871c50f0a4943860c290129e033c040be50df89c612c286ec1b502c9436e02987e0a1af071c78450d38086432617c8098a18b138c254509589d6069c04d4fd3835e0452788c5c71c3311ac3cf4bdb89d606c404e4b8f8e3a0f9c08f88528ee318ac02584b082d70374016877102d52b260d4843e809b1de4026410f97b212dc5e3410d821a043a026d0bd1592013486284df091a1f7c3ec8ea90d6a1c9c34e85351e5202ac7e982dd05ee18c25b3ccb5038e345a026c04d159314cc85e404d8dba0e2c1c684df05c21bb484a804c812300c4045404d8dba0e2c048832f0782013456481591c312d0627b80a495930e3426f838b05c20bdc78885850786162c1df86dd0716024419f81f7065e01340ac8ac9161b2c4c25e8bae95932f6c5868ba516822f345b38b8f172e0aac0e386191591431602685672179430e19c833d07a142f60d490b18ef2169a854c389071606a424687790879425631682fb0c653c463ba90c29bc71864637481f9bde37c42808de28a7f1ad4831404d8352013216cc72b0e4a15ba169c05100b22fb2097c12d004502ae1c682531e51024616990b0809b024409785870b16136c246877905ee0bf4122823f0b4e030c05581d9103e1c642a1853f087a03bc02682d90045207e3bc85a705fa0bdc19f82d321620b642c3858b09b614cc29b80ef009a008a3b8c81f0ff2023a169c4df09ae1ca439386b2825f0cfc2c384df09ae0b7416f8019071a094c05b8de704461de422185a70e323ca471d87250fb1043e38c83a6812342a42c5858509b60244087812f08c60b647c281f6825f043c04890a90ee2162c2c284db219207dc1e7812f025642c41698022821f0244854858b0b0a136c2468779088610fc2d383890e32118c0fb83cf025e04ac7888f28812316142c590a91d3e004c84a8287091a1de422182450b4e043c38c8091074e00f4069509585e20bf417290a90366123412290950b1616142bb90c5217a434c86b90d998f212dc63f50d791be435667984b719d5434e69090d1896e345a867cf290ee31dc429a85a6a12b4254022803f01a5433623384631da1432e29a8f28a1930f2423390b0a18f13dc053409189a23bb404883a70885431601d804101a502a602c84fd0151430e26f84d10d6a1a12813c6f9204d43063a18758a17f1fa448050bd9a2232bc6378da31fa2338a85dc4df09ae1ca439386a8a173137c268809d00260b8285bc047022142d67e590b39bda22ea858ced11dfa0e3479450af9e7a01ea856c64d09ea215a7c1c0511f061fca855c2eb0ce942a6246823ea14f424c75050a58912033c71545ad896e359a2d3c5a709a216b2851c18505d602320bac4df02ea0b8a846c7f51be2423404450a1825e049c03b4dfd80ee01e41498dfca13f01dc03c82932009406e01c901aa13b1e142df4f3f83623cfa84dc3f705993ac6758808ea133197417050978bfe42562468244a1273a6c2865091873a0442847c7fb100e022c846c0010145422e26984d1080e42260be9087803a0b82809c0310111202e09c818301ba03fc4058df11bde404a842c07700f2049c47e4f7380723dcc785508381ca4206203817ca03713b480d507f8a123c2a83ece4f04f91a3e37a872c8d0f1a1c269868ea0f701a472e48bd85260b2240bc81711791d2e0118eb305320f420a1c11f0406050a3a4c7490e96138210ec21d015e07d283cc49b09c6138283bc6631ea141d637c8730a0e71bf41ef8e7e9c631ee423486a31c6141c63d4906f889a11e2836c69d0f3d41ae2258478a0d3047c833c0f9027d41963d983e10e5e398423c50638cae1a2a830c7470f3940d604181c70afa40d4051505f819a026a82ec5850a0a138282dc02f20b30bb4045504f8bf2413a82bc7550b45146e28d8fbca0ab16942d685770eaa215c4638674907b010c41e501d906a212a710d01d1c413e2626f85a48bdf17bc7c45053808206b404e415b8b1605f20a6c15b029a0f427c4c5051f1108f60e9823ca0a3202444c4f7f81ba3dfa827c7750b45413674d8088a097009c824c673208f20b40455045805a022a7e4cfc90ddd410e0fe8352a0830d44053883f9be220fa81fc501037e029a81ec8771be240b281dc01700f540e62c881f4a06f195c357503590122242819c6631f6940c606082f3065a026405b84d300320b72817c0370c321292816c05909fa028a774c585035a))) (q (q (ReplayFast.packedGroup 6 0x38c8a0460da0a648241728eaa849f093c306520b8c9a19d2904c4eb035a16aa61dd0231875481e46088e70e61481617e8098a40700e48a4520184960a0a8ffc431050547f635086769a67186469951fb81d2008a8fcc8ef0e5d47de05e84eb03623cd20a3c03b028e038c08951f585860aec1e851f3832e05f28f8c12707a1478612691e0a3db051c071813482e702dc26a84d90a0e008c17180b3025605ca8f0c2f722393b6e17b8edaa237192c88d51578b961f621cfc03d05860e7a8a6c3a11fa505be087816ea28b35b48048dce9f03060c7c050cb896e31e20b7c16f1fb32f5425b8bc28bb317642af85d49e0b13ac0d882fd1fb10656782819509d6162c8ab9052a11713ac8a2434386860d04802421388e617841094ff180263b42778c19f0bf242c26fec24d1bf93b5e2f684eb0b0a06c42d248d18c9a225446891070d2e1e0c8a64dfd880e0bdc16d415d82ba40147958ff0873f0e7c13e48198272408c0c180dd1031132e042857d0996408a544c2fd080e066c84590b91de2027244cc0e5032e42da415c5f92195198604291e08b731864174867282df47b426684d50a0e14242dc8c7f23be02f401c882b1dae016c03b809907ee0be46fe82c901660f2c1e2825103e205bc01145b98d82125c25e84b723d230a463c8dbf1b6e370402d80bd00723b5c2ef910700ee2a3449181811126226409b855f215a198410885b9151147be316871704f905ce231817303e147b68f68c7f2202477a8f6c4bd096e30a463c910180b602f401c9100a19716a486585a69ff7162c7fd4ff984f63fe28f5c4d109be1a2a199c1d302f50776063833303ba02ca8f4c4b71a81479e1859152a3cb13a434284df0b4546ce26691b2a3c72ff46029023185d47862be8856a3bf30c48eec4b91b5d476e2be81b902d1476632e832d05bd475e1c4838b088147561c7838b02f9474e2c59082a3a30b0c03a51cf81ca065c02391cd874204627d4c5951f513bce0618ef2a3971b1434551118bbe44428cec65d2339472600e8176a34b13a48d251c78cba1a328e2c4d109be1a328e1d0930111470628381df017146fe00a802104f946f628380baa3770f447c9806101c6135401151b98db21b9c3194f939c923e4a8dbc72b02620f421bdc37b06fa0fc416651b589d21e040d48e9c9e8b13fc7a25167978212dc5e951218186448281ac50120693dfe27e8f7e898b060c2624e7589ee39d2722c2011c8943de87b81ee9fa315f47e8416b830e05aa834c3d920d1395e1ed8e56a28f1bec6ef47938bee1e4a88bc6f50e61202e014880a809b17f4026421d88ce087246ec38111b93d8e17f8f62a21b0f6c8b34789807a445a226c44d0f1143fe37c910ca17b0bdc87f50758bfa42f279fc4eb1e7d16361ed90748aa316342a84ee989d63ba23b9c1d70ee5414e2759052a1cf13ac8a350318cba40c2273c4e721cd04361f6810ca367136434551b19bda05b28a9c4e922a53f960cc8fe4a35f049c0fa51ad8b16064c2d451ab83aa3b0a2e0c5e10f0a17028d4c47306a5469e22d8344a34b19743c0868ca34713a43c091a18cba1a2a8cfc59121054676203908702ed466e38b862ca3330564764511d808e447241ec4e71079175e02285d69dab066476a51978b12405a804c2e92011401e2c29006a32b162c0cf85aaa323075c8c8519385e2101419582daa32316440c881789ec7197420282de9de700ec77946398c723d8c2e84f73863e383a737c05b018639ba76bc05b0072025c7b984cd1dad463e4758860a31b02fc1809094a31737cc86b5189820a008a8c3c853116e17a28c2c0511fcd460e3f588f90eb53bde24e8ef6a047060c81151818b8e1e728bfc58b03263d2a8bec65d05b945ee17282dca1eb011429990f4a2f31404051517780b6031476246b185ce023a355c6b109b21aaa72bd1671cae409a8bac0e502ed45ce31984e50c5d129e25384e90c5941de1979076a2e31d0c3ad516f8e060e52860c6fb0cde4302835c13103ed391608f83df1c8a41aa8b6c28b055d45ae37f8392a2d31bfc1ca487388f221cc3ac51678df20e4a8b2c12703d9458e3a18e90a2c311a43cf47898f521cf43c4515f89ee3e0e7c18f58a2bb211c1c9512b8e5e1d6c45588e8a0b3140c8954e8380624164741902ea0cb1bcc832515b8be208fa8acc7790b5145561f5871704ee0e9a090d15502cd038609080e0a2af10cc2d540e1823e03848aac4c10145240e4818830a2a71e04345491d923a008a84fc467213d3a0601d8e808f271e4c0f085d4a2a31c2439c48bb838e22ec6f680a8a29f06c42d4507f867e41fa001c1b5030a029c40087f5103602240018164873700f41cd82c304f945362ed85d4a2970d441ee8352a2930bf45ed514783623bb28a2c19d01393f560178fd4a103162c84051438efe1bba761c58b033e3b0a8a0c3d11e46101416d513f85560b9c1aa40e181c2047c0b35083832e420a89ec5a90b4a13843bf876d0a623bda89dcf6b063e20fa86bc50121ad20fe41f8350a2730bf404d5137836213ac02082fd013944d626e86b2858f0f2c163512ba2560292899c0cf1ee144c626982e095ab2b542758011013944be26e80229d830bcc760512d80aa06ec051512b900e22cc34b5129807a3d3a893c2db003a05f2892c1b3026e176c121512382fe007416d512180b6) (ReplayFast.packedGroup 6 0x412e3aa8f9a9d9317ec0ac80cf1d91412658b8b1307a10ae615c832906f1411e32686709fe3068c1244fef8e4e1aaa7b8c3a11ee13e6e2fd92289f030bc41bc4f71a16e4472795c2ef05c13c6e30c85ad12053bfe06782c11ee13bce39287270fb93b8e71480cf0bfa466275fc9031ada373c1768ebb8c9a412a735c1d70322101c77f4e29a1d6477a5ebc031208d232e465824497a7061c69048cb824e090210ac317042922d67d4817e9133054471447e382963db231dc24705c518462d185bb8a6a39aa27cc1850372084a238c58b033e16a2226c3a111310d0e1718efd1e350d060c38088867719348244333830e432c7cd415780b6030c0ab8ea2863706bc2d342c3835e42c2081c34302063612124c5fb0a6e169a10ac24d05ee06a416e84d30b51083e0d185a683cb054c2fd81a30b4e08fc214811483c7064c2c583328383054c29b9218837b10b411f41038686040c8ef416f89f21982081d23302060d0c0b781bd03c62f645ea81c083c70d0c91981bd0d8205bc175810302b2016c01884a10c62240c5508ef31b9e3f7446588cf10f61ff4252808f01ee33ca0e0cfc7111a0bac0ac80c300b600c424b803d02ae01d415d8e491da602cc26a824d1e460cec01191bb01d2371c6e7864d19e6348433081871f3506f67e2810282bb061487c922e82070d0c6a2824902de00c491990fb0ff220a43fd88b30d421fcc1758343010e020424b81c102aa040c0d981b91a4236bc5ec8bd517ae2f4c67984f9031205746e7864d1fba48342bd86150c2215e445681bc82bb016c2848de706820572081d233049207040aa816f006243ec3fc88290fee21ec3f98def0686040c48181e48207055409b85af006243ec3fc88290fee20343fd86a10fe60bac040849704aa078c6e7888d1b5e2f5c5e98cf31fba48342bd81890c76185430885790fd6083c081884508e20e4a0f1c155006243ec3fc88290fee21ec3f98def03c60796252851d089a33ca0f1c509007a055409b803121f61fdc40687f31bde021c3078bd917aa33cc0c490230c763484081815d07220aec90041c18b5e05bc01890fb0ff220a43fd88b30d421fcc17583430102125c1618dcf228a22346d78bd917aa2f5c5e9864d1fba48342bd90ab0cc2185430885791a4222b43f588f903c63b546798189037a084c3ad41bd838206f42dd85b10d2e0c6c3f18471027608520f1c05b03c607948fa88b4858705bc02d83431d760b0c7904ebb82de00c487d87f31bde0bac02d8343120635b419f8ebf054a09ac0058247245e3aec7684ebf80f638e40098cf31da2408c75dc4071a41240e30c8d6c858700c487d87f31bde016c5ec8bd5116a0aec1618f2b1a4206148ed83fd1d7d22d601e807a8c77147401890fb0ff220a43f98def089b06248118d2104263bc46e8424982de48cc0338343010e09246d78dc70a0e3b8c18b844d067e373a226c03121f61fec45988430d420bac32684fb20121a5c855914b06a61a541a8844d0c76240c159424982de00c491990fb0ff220a43fb880d0fe637bc3fd86a1068606cc124813702aa371c67981e703123484108820f1f0203742c08473099203fc2f288b5215622ac6f5424982de48cc1a18249006243ec3fd86a105d6373c5ec8dc717aa45147ee81e903d600f430791f51d7509260d9816f006243ec3fb887b0fe637bc3fd882f05d60d0c7f882a5246e2f646e38bd517ae2f4c0f481e703d634848fa81851ada1864817826b04de002c12487051fde059a91bc2a5036600c487d87f31bde0bac0c48bd91b8e2f540f481e703d634848fa80dd1ada059430c83fd04d6091c8194ff182de016c1a18ff11c7233ca7f8c1b3006243ec3f98def00b606246e381e71a4203740b283fd00fa01ec0578ff0a46b237c68a5233868637322bdc6550af6215a918c58b02fd48be0c28ff6a45b1fd444a911086870d0c25b8d80a43f1c3c31a434382de12f425b83431852487c0618159245a01f2420c84121f548b615280c300b600c46df82eb21f61fec350884306a20c5c05b85091ace40246e04343868643ae25b84bd1851222e0aa888e898716042bf918281bf037c06e888a8687016c0b7803121d643ec3fa88950fee21ec3f98def0ff61a8417584b723d244446db83431ace18642dc9009205e19dc26184c91b8214743aa850d067e176c6f385a70366079c68b8f81035e33aa1a1c4b7006243ec3fa889523d244446db8507178e2f0c02d87f7101a1fec42182eb010e00f49168ee3062e48bc1a884f5054a37041a1807aa45f225425b850d0bc6370c2c2887511a23702916c03d178e2f0c02d8031036607a40f381eb1a2e47d40c28e3900f633ac09b80dd11be03fc26484a3119948ae4308400a45306a42d34d6985ce35a2913c66705b948961f483d0a39f14dc8e7521f807a39ba865c4ff0cc11e5e2f885850f2d05be865921f02dd488e85e84070322137c0bd50cb98fe05bc90f90caa44318c4548521f817e0bf484a521d8e561c9c2e9521b83a63b0a90cc1a30225485e20a841f048948560e98f30a3a3110c16a843c82af00f40ab91d0a42746dc908c7250ae5483e3aa85a69e1b06e478690229e0b0cfc78250b7803a42da906c64d09f6215a904c64d09f62162472c1b311c9453622f879e8a5b14b4904488f8a6e4532445c88b111d482607385509d57)) (q (ReplayFast.packedGroup 6 0x19346fb8b5316a2009c27185850a6617b48038eef0eaa06047588f5905da1fec66b86a10c4537de662864d1d421fec3508ce989c614cc6fb9006998b3ff40138ce92222421444a8cc50fea416c88e8cd69ffb3a843fa8895222236da6fbcdf721893fb62318dae9fd31c5c3774f7588c63dd40628c289eeb3dd42318d929eeb12f47ba4fb384c6097c7ee4f759b3603148ef4ef1865a1b5e178824288c7118c7348f75018a3bc436b47698a0e1da27bac4bb08c639a425c8d9a9e8f135c2d54f2d85e2412c16f801d00260944202811902260e747f447698b0a17b4765858509d214dc29690070ef61da2778c4b71841118e76084629757477c60f4463975603148ef8bab08c63cbc6cd4e9ba48e1fda5d5c4b717551a1e35d86868ce312ec5f8462389c63cb402590df0c1e188c3388f2920ad2eae23180c509763cbc610446388c6128436b84b708c513be27484ee88c7118c5d58d6c9bef183c87e4bab818a12ec60a446388c612ec5d54c438a6617e435d8775209e479461dc587232d1a1e3ba8686975735145d58c7e8b7f06e4811857d0b7d2eae5d5846319e614cc27180810056014c24c818918760c2c3c09195200e34846e380dd0afa0cb432e881c987730ec1768dcc9877062429990c50c1e44cc6e64c098cba3eca231c0c508c62fc25dacfed0a45118e5d58463176a03146048c0e9823141c8014c09805e139406287810a66401c8ca8c39210a301a5dac0c5176a2fc2600d0070aa233f25dac4e309f603142998bb51802304475087f30fea37bc44a925918863bc43bc8c09200e30ea5dac533005e020427184fb093219341768bb5030241542ed8e9a976b14cc01784e305da023c3fd86a11fba183c2544bab975612ec36b4bab818a308236bcd9b0972118e0628c3086f30bc488242438b16067c89340c59bee03120f1c2ef06f107767de91fc82e700b48e040c582e603140a5c03f1cdd0316062814b249e2f8a062c5af018a016c0a583c9079e0cb405981f11ffa13340b9814b03ba101c7a341dd8dc21b5c3178f4c82e7052c1218bb28297090c02d917703ba052c5ba8bb68297031402d8e8103c6052c0f180c500b600fc196817304a6118a0f1c1dd048645dc6d341dd8486016c0ee8b75173a016c5ba81e300763acc26a8ffc96eb126c01f8eb283c7090c02d80c5170a2d340f18b2d00723ad480541e384862e940f1924f1755078e24c8243176a2d8c1c58f7503c62dd25dac38b214e3d1c5da50a78066193417683329eeb48b47504f4785ea4762231cffd099a0cb47a384ab08c63dd2842c185245a02220eec1dd00b6031474041dda14e016c0628ffd065a136489090851f2107660d98f548297031401f849b00b607748bb832d016644840ec81d300ea052c1288023054603bc3758642a4b7185c3099182a14f3b0485352598bc61432853cf43214d3ede26c84cd1f6d429e1218d9b249e13d46378ce31a76429c6d15257933a098c4d34e9b81163a6c8835255a4a631340198c60a4a700bc0168cd48cbf197c7ee42439d82090a928c4b71b81493e2838ffc96472c8c59083d0a49b0cb47d5524b807a46ea2dfc81b115e16fa924c4c90b7d491e43d84a48487090c86c524584a20d0a7c0c32d1f013f8e0d78fe2a427390421d5143824e07c2842c013209513be3c0847088c7016c06280b305ea47648be846309dd090e19680c5021e3f6402d80b304860c2c8be8f6309df004c842424380b6031474082431bee45dc19680b709de141c8a18dcd19e635146b68dcf1e3606241769132a28712dc8f48ceb1b6e429e2ef90a6a26719344664cfd8eda450a198c331031206146624ccd84c62372198ccfd030e3332162d0930115090e02d81dd018a3f640ac9133058a0af42fd82430166484c890424386b6090c9098330a48714c40738112a48306843c08248a47f40e40be523d8862045a91dc537058548e620b817ea46f03b40be5127880e449a787c58b0352101c564817d0eda1dfc00e80ed1e1e0b82919c5e31b8548be0dc8c92a44b137c2d5521986d20d7c16e520184a20b8a7e4c253024e3f228d2c2e5234947f63c084e90d194276281857d038e42728eec1bf205947060c4808ea3770e241c6827ca33306cc8164e0d8cc63832840c19f210143e617890f88a27144c8c1514587124892894c32f1da144761968dfc9dd71e441978eeaa1f3420c26f9104a1cb0e2c1c682e2a0970bc416e4e7987ca43925ebc0c7065a47021bcc0c709120cb41bc4a91988212e46e14a77908e39e2481cbd70ced0dfe280885686770cec83b8a91054a29dc481833b06fe35b413582471dc52a46548913314ee30c2548ca7712060dfc6b68bd71d9a1fdc43d8a909dc70bc41434a7786fe19a425084b7097a18c478d8a7718512b9e30c8a91a05e14745734a77819e056453b807d06d22a42573d04b0ced0cee5738eff067630c48ee833b896e37041bf80310676183c27a84bd15ce0dfc771866900620bbc85886bd1882022c3fd87f50d422254905850d0f6a12245714ae785e22b9a75fd1fd0ff52b9e1bf8ee30cd23afc35e8669094218c45738619182a033c53c4ebf897a3afa865c01921f10dfe176837f219612dc83b8d66a1f3004c03b50cba0ee35b21bfc2e505da122477186690d7a16b41bf8e288b5b16b46b650b7883a0b82858c2c12251) (ReplayFast.packedGroup 6 0x6bc89e481d810a207212ec03304b9095e01982569ecf14147b340fd802203f2812c4df20493b763a684e083cf16440f38edca23b00c47f04825a046177c0c18139104943f624c920c9ddb13ac0d38eeca1570304081502b9fba3a6472c4f5d8c9a42aa756c46d1d59360e29584aa9ad3140c8154d1d85d635a2677cd1d19de360c6e28f5d1b793de60088f789e330bdc78c50ef805e022a853c42b082e0b8284cd1ff0501423635184690f35378e6f18c60a07b2d9c6db4ffd8022005c03c4fc38032004c03c4f5d85d63d52775ceeb1b493cce23082e09df7119c1a24ef988ce46da74dc0311d36023a775c2ed05d6354a43fc03110fe1292633cda518ce0ba4630483f907e029245ec35f11793b860d9903c9d0b3be44004e7585fa175a205c59508150d060168fa31d0a0d0271ec0bf1e65209e0c488271d4138ae05e911e9c1f393c2aa856e849338ac0d18b4b085209226f3c0391bcd381e29990749acf141435986ad0f221b1a6aec10301a52f266ae8bc91acd379e18a8bda9adb01047eb4cc59016147476b4c15836244e25e4c4bb17912fae2828eea97cf17dc7ae4bcb9ada359c2d684bb1aba2f267a18c14976f016c8de460b8536182c3234b95823e442c8774b89872a062c410884c970b1f447384b838f66395a5bfc393203a0aca1cbc3d901f20e5a5bac49b09c641725b9c4e90eea14fa096c519025a03ba5b8c5f922b12db6028917896c300945d24b1996862db427b83c1077e0ed41e1904900a22c643f98df116c2029258cc0251eb2060458c4b6d9dfe00925b2c31705e20b6a5b0c31716a70e341c582ef05b52d2e0d181531f85059e40d8166967b13dc76f4b2d8a0a3bea592c2ab1c1d2c860c98c26963b195c274905c963703140814b1987160e242448303087123de1c58389061223da584d045011a2d2c0c08e06960b415c5f348f7891210e233aca6917cd0096565802480e30e341c59032804b01c4012838d07162c1418b8675163a0c7c7688b3c8ceb2d0c582831714d200941c6838b063e2c241758ed121ca2e0c32584d309be19d404590a3000223dc5b9467589ee1fec3fa86a1112a19d428687550bb6168c2998bb7096e2f2a584c38d07163b445f54b0594d22c145f34b07912a224c3fa8df11ce92c165bf8025068e1b941728b05168613dc5838e75014e1fec3fa8843112a0d4c102850c960f20044038df10fea210c449808d06a6082c2864b0580e20efc1e18b25163a13dc58380a71be2224c2868b0516592c1e58e81b516412c1666281ec960714246f38ee101712b2e1e083bf076a0f0c7ec8bc3175e12ec5ba9048958f0b9441e4a6985fe20f61c6838b213101c60388025068e20f401c805b017a3ad4902483d85fa1b92038c2fd004a0d1c3728b53004a0d1c0388103160e12ec5ce40ad85f21b92038c025068e01c417e80ad00b61b961e083bf071a0e2c16d82e10cc60d12056c071071a0e2c70882db015a035a34bc62f09590c1637686dd071a0e241828043107a18b4142402597322c6c5bf90a7004901c624d80451d6500965a186970dca06d40c2915f00e200945348b051d42404c5818e69160d29a61728ffd14d12a6e6f9901294d32f241768b88804b1a5c37281b500e20b941df83c302c207b40438fe1096e00940178a691ffa3d0c5c24a6987820f0c06880651631028e44a908d112501c634b86e5030a023458284f7036a1fcc6f880a30002013c004902d0fee21ec847882f077e0f0c0b081ed161200fc5848a6900e2297c1b48a6a94d31bb436e8b09007a18d41c48a9b14c229a45b08a5c95371bb436e8b09007a18d41c48a9b159a2b2c5638b6184c62e2254dcb0900de00f401d836f15362e245e48baf16ba186481780f904d92c261c6838f16122c641b7897900452c664858eb29613259c7594b058dca06d434b81850fe637c4816915f16111b9634b8b650dca01645b688f789ee40e40c0808d0fe637c405181b322391b965b280590d2e13dc1c6838b05ca12ec3728b71163240e47fe8181172a0b6c017831711ee0222372c2e505da1b947fe90fd16c11b961e083bf076a0e3437283c307160e3c0328e3d160a2c1c16d804b09361d2a88ec38b071e48c25b2cb6521fb067c81c50df860a3ff279fc3090bad1a5e59c86971e7e40e45b64f3f83362db2674c4eb20191a5e34b8b3f871a0e2c1c48f3f03620c2421c836105b52cde449910696630e341c59128965b200474b85e30bbe2cfc59b8875167a2cc432684b719d22cb234bc3bf078605840f681b509ee0e341c582f1050e0b6c1708b3d062e136432584df014e201c6f888b311261a5c28691110f06176c2ea8b36a14f415c5cc4b2183660e2c1c78b1d164206fc0bf8591166d40e61df83c307160e3c0bb903923a9415e1c6838b05ea4262805c2ef1ff9400e18b8ed09ffb0b049254b1b97322c6c7f6c4bb17853dd63bc90069c7b12f471e4b1b96360e341c58f749637031458d846316113dd619a8ed09bef0f041df83b5078641225bac05b16e933160cf8c278b1647525a9c1b10f020c548eb462388c6188c7f68e6916a52fee176905b17db20b47ee4b53818a2d4c25e8d9296a743ac60e4b518bbe368a205c0e5081647ca311c64d08c603147ba8fed0c462fec5f68ea10ff61fd43508895222233a4613462388c63dd47f68c79198a)))) (q (q (ReplayFast.packedGroup 6 0x1a8428e920f0ced03be2e5846b02621e743748554812b115408f885080df463c398406d80da041421384290b4e14cc553406d82b2109c04a806d099e136c5b8406d80da1d2c1d0806f04f609c40828b450e2e10a4011810b0dc21b8c077817b094e11c20bdc72b0ad5042e3a5806f04e209ec0368023012a104c213842500de2d14082810b0e960e84036827b04e209dc38b838902f6181c170417b8a2e03b403c848b01aa1bbc2ca817b015e3bd2036c3ed0e960e84037827b04ee042c04a8483020a109c2098389002e017c036805b1e7a2aec8ff8aab0e5648741568aa4821701bc38b8425084e0fb459d8039013a01b426782951c82042c5c04295884a109c01c809d09a6104c78c4095852a02520bbc0311d12129204ac74b084a104c52883ed11fa109c212874b012a05dc1d0806f04f63f0c2098389055a3ff455542ad80f21b2402f851b163d05de1f6874b00de09ec7e18105084a109c209842907120ab42ad829511fa01e47fe91ff00be05dc55d85d314a612042db86c894a7124c528c45b1de90a561f682950e95293626785a8852b104c2128294855b0fb43a5842508260a54156415f84f609c438b83891ff244bc0af8a8e855b0fb421382ad228a295a156c74b04aa3f0c0338105168a10942138429055923f606288fd09250ab65288a4d14b6294c52c8a55149e0d2414587b105592a3e3a98ef68e970fb403781551c810af61e282bd092518261b98f7b0925146e28d8185030e2d2228dcb4703122d7a082c3ed047217e408291450aca10942138413085247ca14ad1731de90416209842707da04140378e410aca10a45478f188217182414a410580de10a421384250e2e15941d081050dc2489c3174105820a0e241f68429084a01bc38b85650742157c085851b0e960e842b2806f0e2e10942138413085248b258fcb23164e060c58f52318936133c3458634a45b489c77e862ea44f2a3c8a9520d91ce421a8b9c45b06c2124a8a2c45b06c6124a843c3e50e613f0e037815522a93d86227840097cb45cc3194b819f82175c31a4b6f88be1e723a5c45b241a1d2a28dc49b093e133c28d8634968b159c2b484270852169a3e0c45f0f82124a125c03d049502560218094967700e404a4a7d81b22c6c06a4a6f85da2f2a47ec45d08b63d82051c1b50145057e26d802280df109453785650852109c5478413210e10940af8329084e29bc2b284af082601bc59d84d102fa23f41f68a6f04720f2453e4b3b87da10a453782390aca057c212832900de0f24257919511fa29f62fc849291fb08e40628b8117662cec5b78bc7223a2d12037c42514de08e42b28429084e2a3c20983ed0bf201bc53e8492865300e45ed406f87da29bc21484270aca057c547842508260e2424091451e7a23f45f2806f06512f967e182e096d743646374a839a762a060c48ce294fb116c16f415f94de08e41f6815f1eae2a9a537c4270852169c08684270852104c53785a909a63c62537c4df1e31092e15d824a94db00e47524a6781aa01b405d4517825a03bc28b856a8b6f1c9439585b716d62f945368a6714de058c52a87b114b529be54187b114f9299e53387b114dd29b652c8a8102c629b2912c4cf09ba1a328fcc4e50961100e2288402a26b256401150ab89aa44d2529ca530dee29627b0c05b016523be2728f60856723bc1f2828b05653d1e1a491f8951700741714a87899a3d1a538d0ab01ad16de54385b714e216cc53245b78b6a16dc545520d88b60a748a251ff843e2ada194c32904a244bc171424b84960a028fcc28b1cf147ce16f8a8f89a648920a2c5bd02892a1e5478a870b7a299a8c4c7250e4e1f52553ce29154e364c25d8d9a8a371a2c8f5851a956f117455b4be389362afe33d862c95771c9c22f9144855b0f948fc82ac956f07b4555d23f02ed2a9e7148c20954b2f8c5528aa7156e16f455f4aa78b6e16d455d4aa5954e2a942d98aaa852b042c8c44291852a0a4277dc293015e3bea163c3f721e201cc163483990be20e22b6c56d0b9d45ce8b984aaa3db133435651e5833a3f5a1a0c1c70681477e6f98fe69f7f00c47df8fe6a3b300e405e8098a3af06fc6b44f17865e3c5a148c291004547563a68798a3830a4c1a2462b809609347a882ef244e134c332862b0ee21bbc38c82849c13142470451bd8eea169a5f6cbed01193e262698f8884df197416f4269805601aa002c26f000a09a2699cd331a99467609391978b8e07c2694c1bf036a34a2842c26317953f061809052835706ac73a41e183b607848fa4fbb8cc62dd20e9c1d31da5207e0c2881e9c1f00c48424b37a15a2cda40fc81f0fe643820a3cb4b0a6e068c2fd81472486383a6f6cfbb1bda435a32fc65f220d3be60ac8fc097f718645fd47618a6a401a3aec01d02fd1b2603e807900be4012079c00b01e511fe1498ef888f71d743648760875311fc1d4847aa2f310441a14e738df239cc8135177808a0c047eb8e11034e035a89ec2f320a544e67f3905122213cd605e8f34a2670aac5e5482583722092894c1f908c50ae617782b882df12640b741e58a6e079240cc0291031388617f919c920b140c4824b8587ea2e1247bc1a511ed385e0728e20860b385c18243978e0a0e5a893c03124a53cae1268f2a8f2f07843cb512180ba47b210ec12704392de60128b78a23f) (q (ReplayFast.packedGroup 6 0x37c4090481787763a322f4c5e9102e04f23aec65d080e0bfc3ae82e0a1bf008417050d1803e05e420f817ea113101c17f9088a13f18a45b5509d900221e42524121836a04821c7c38f01da444a849c7250ad52a2e545817c90830bac240831f0002210219ec33d0cc610141715071a3be3a822cac3f70b2941a6379873d0eb541961f883731d25415e39e8dea9ce70f9c07a8e72a093093417b839aa03b1c24316500b938a1ecc4e143b18de6419439783b11cbd017602e91faa007049c23585c703e21ffc7fd48118dee1cc2293c11f0896214228dc50f0a3620442934ffd88b60d6c2494fb78dfe097c1c9901d1f6d236e1ec80f50dfe236a3e6c7cd0da13fe685f83929fdb111c71a4feb812603527e1c44908ed3ede1a4916c970b1c245c24e9d8b0a16a234dc5330b4d1a5e2e4869b0f8a1a5c215842d09a23a727c3cf3f101e050a79ec70b0da13b6639183b3114e153a0c6c8210317062c5a0818c96ff0f9c88b41cd82c6073234dc3770f8a10ac21685c916fe1a6c76c479580d21e5276cc3770f8a1b12661c3d922d12dfe11d8a4c9607058c79e468181f603dc49c45c985fa17222e6c16303fe33fa2e4c3770f8a172406a8f7b0d462c0a2e4c5cd0446117c1bb87c509260eec216842b082a1a043ce85c90b8e3b642d4474d99862d043a68c588f2b1c0c1318b7e8e9b060c62946818d461d3c3ca86808b9b117c3e2842d085645343cd8f110b9a1724526468183e205f400e8ed08b9b1d343a783770f8a45342e686809ef70bfc3614f3f8e423cfa7a6c6d90da13cfe14780949bf708d46fd4f3d823e0732772c11f22151a0627086810d851a6e34d8ed98d021b1a5c4c0f50dfe2e2214fc6a9053e1aba75ac4e50c521a22752c4e509553a3e3058647093e008a744c44905160f747f54e4d84ea389a725c72b2421387e197904a8b2b0a4c2ca4d4d85fe1a2a61dc03121f5077618881dc8e9316243a485aa97d3077c11f42c589ee0b125b6c5331f352d065a0818716da301a5e9c5fd22b12db60c38b6d1a412e668498fd4972f13cc2ee8b81a12643ea5b6c18721a23d0c6884b4196822f4a5b2c31716bf0bdc76c4b5d8f0214cc9144b498cba0bfc8a94b47987647125a2c7551eb92d0e87d8df31c092d0625d81871a2d2cfe07d8394967748f40894b398eee0bfc29f4b3187d20fc41414b298ed61a2a593c41b05c12c8e3b5831124492c7e1ed8e7285f30be43184b198ec61dbc77b476b8ed61df477b433784a20cdc8be4b0d83363cfa584c5e1213904a60948554839b114474881cd1047208c43242af85160d341574b0588924192580c1911c412b2e20f91c6958f0c347524abb85d63f7446388cf1be21ff4702800121f506660cc858b1daa385c0fa4aa585ea3edc7054a6785d20aac89d4a5ba24a09a252cc743080529560e390d70afa46c2529d0b321ad059e86b81c70afa03740b3880088130b7416f8253081214e2528c12f224123f617588fd1a99199e33384091e3123f617391a511fa18a45e548fd9a7647a46a2429985320d1247dc4ed0602476247bc6570d6e479a47ac2ed1d991d2e84f80b486ff020c1bf448f81f6123a380c3e70de644aa0a2c6f7028a228c39746e387c21bdc10090691c9639fa368c3f51ce11a5e22f8f248c5f299c06c45d384163a3c83845b788ce3e1a2cac46723e10eb61068478872f0e5c72583ac82671c341f783a6825f04cc09745258e020e5c30e88bf1095146e09181408a2f048c28780f90a9a39340a0448f8dfa0e5442687e9113e240429286d10eb5120e0bd8baf07170e2c5828b9887db37c48c2438d8c9a140c448438b97aa2e64012833b02160e2c25e8b008717009447b8b9882172e641c6838b07da0bcc08543ed9732120c33a8b3906760fb2241cbaf02f73d0c0bd427f9be62db2138c185036a292a066c32d16a502b613f80ad019a0b9413886c084ff2b1c05640cd967e03345e580ad0cea0bb459c410ba2624032066d057015a0b9437686dd071a0e2c1c4810b0c5a033413f410b815a0b941c6838b021511c628385f103be3b92056c0ad15962f52085c04b02150c1647d8ecc821746ec066c35f05b502b65ea80ad02162c32056c0ad08e2120c33a8669004a1bb436e8b39019a0c1434b448396322f2a056c10b015a13d423883c1077e0ed41c683c30716120c87787f31be22d0c8248b651dbd120e01284711c3e2ce2085c0ad08e2120c247810b16722d0c017803f0cea0e341c5808b0ff61fcc3508df11fba183c7a684d31d6a013c5a084a7862e0b8a085c03f0cea129c58c810b0ff61a847ee860f11e9129e8058b28891f120c2388baf0cea009419d8b3889073cdc01240ad815a2fa2240c31f0a0620fa238c0ad0cea19a4360427b80b213f418f883e815b02b40bdcbd51fda2c4a056c0ad02f629a45e186ed0dba09ec25b8b99175e12b486f862e84f72cc45cb40ad82f609ec05680c907db00945ea40ad813e0d1c1e083b507da02b416443ed80fa2f540ac8024855b24b414ac7ad125109ee0388b4282f701c45a18bd502f62ce41c6838b071e0094768831717863f646fa8baf100205643fa808d208a06042478b5c82f72ce433a8bd500e209ec1c6838b16262d0c781805102f61fca13dcb31173109c603886e482f737c48018b40821700941c4838f20b62c22082c7fb02ee) (ReplayFast.packedGroup 6 0x1e943a6892d02220fcc7494eeb8b8e1ffa6bdc2b7124d31c624d8c710bf61d32638c015003e04442b281188da30fd47218c7108561b443858d5f899e136c2d54c718da21c241fa8e431c9e0adc04c815709ba126c0108015050a472c63882dd06c6319e7758c6698e3026451f8a2d0042005414284dd093619bc6388d5f04c20b9c1338d7b130a0d6c82551cb856e243a8c7c36d09ba00841b182dca23f127c9324e77932e28c484289d8950728b43378a3e86c3002c26e802105ba0b848b986a308320fd458142b782ae137426d84cf0936005426a801f1b4a2ecc5d782b7091208bc111823b1af205e46888361013a31bc175894f030e447c671436189b6133c21685a8856f126c0ab8da5056e0d8454182fd18dd2a0e0ab85431caa25721b0c4dd099e126c00a809d18de150c4a782eb05da35e45e583611ea1150e24d8d3b175e2ecc54181851a22102c8c785431ded0ade26e8021214d055e8fd8157054a0adc936845b1cee37ec8e59257082e379292bc01500363f5c03d80d8a397126c5d78bb30ed641f626d84cf045e08ec2d44e778016126c15b926d08b639dc5d78bb302ae0a948fd876b1256249c351892d0f4a24a41fa84930936005400d8f91154d39de24d8baf176647ec26e84cf0ed60bfc8e54de589ba008417f82e096072c0c6f28a290f4a289a6f2c7ab0f62291a581ca43148a1e9c512492f88260b8234fc97312ae2784581893e856f0bfc15b892f02ae0a948fd800b0936267c1a489b713ee02b45d9876b244a27ec83e89f90f4a39dc4fe43ab893e1a7c6f242b7a3f6126c6bc42b1856e0eac1584261a4ae097c13089d0925f47ec24d892f1af1486690c8a470f5e289a90cc7b50f5228a26a6c7b50f6e290a497c00b02ae0d34933846d23f63534497923f1cee47a27ffcfff14861edc513492f9a9a126c00584731a76055c1a7834d24ce393c92e92190f6a24ba92ec4dd099e127c24d868b0d0a0c44916492f9c9e47ec92e892f1cee26d292ec56907f626ec73886d9211924be7278157054a126c00a801b125e158c03d893f00d23082497d1fb0936005400f811719c624bc50080f9127d24be49789b91cef1a8c362492f81f203ec4838231125d3536005849b02ae0d3c9338015003e46ec6a691df1c9e48643da87a913b628a42b18569022e283473b894aa43326c44ec867d062242145184d4d8f5a35344d950b7886642da8efca450f52290a6a6c7b30f5a291c33f8a408a37002c7ff87b30f523c445224443801627ec4fc87a50f6227f478889f0877b106421682e082af055c1de9267088611b41fb4443801647a490c899287ef264c1f889f6877b126c5d78bb30ed6353417f9225077a0fae8a8907c877b002c8fd849b1af2055c8ef922507a60ee45d7849f093a48f41f583f71d46110c4fc89cb0de61e943d889fd13e210ec3ff8e3b0ea2170c38a83bd13de27b4033851a8887126c23987b31ffe34ec2219253846224a28efc49b132e27ec1fc83eb08e6290c69d892b0f6e477c2214fff8f661ed45124ea3928e1ecc49d4d4d82ae002c1fa83f1132a499c4cb87a51332353434b890c9a9b055c1f883f5132a002c93389970f4a26641f4849b00420054912827d23724234936415789362ebc5d9876b09ba133c6a6926109362ebc5d991fb24ba49ac6cd815724a649b435188bd05260b3c751926882af49ac0ab86a324d9055e24d925d24d6366c93091fb1af22ebc5d9800b0036007c85588bd05260b3c93481571ffe34ec23985e313fa27ec48b89f10f4a01cc05789f90aba04d2934c3170936364c2788d79175e2ecc26e84db093a32bc02c883f05ca489475ecebd22252c8e3a991131645497624d8baf1766002c4cb9269247a39c4384925ca4d349a4005926b24da1a8c4cc87a7131a08ec486526d89ba008417f82dca4d747ec3625269a3f6126c6bc800b1a7611cc4c38493228a3d8a930c49f052e264c933849b175e2ecc00592611ca24972933c49b175e2ecc3b552658d3a190a930c49f24c2190a931c49f14560a5c4c75261893e0a5c34e8995132e1e944cc521987f2486292fc7270e8e3bda8b5c3d522d5497626e84cf0ed60bfc346525389ba135483283f1228a1aca28dc0f90a35493e2099030a49741941178440a48f08ec7fe43bd85960b3c1de9112a47f402c4db523da422265a83ec49f0936008400a907d245b1c24319522989362eca913d15104f9486626e84cf1c8639c438486848dbb0ed436e8e70a3f7126c5d984dd004247ec90c9226a41f483c51c522789ba47ec24d8021002a006c553807906ca412a908c9870f662652907ca370f6627d28ffca170966364a8fdc34709062ca28f9ca41147a1eb44fb51f189b6133c2b385690b4547a651f8a3d0f6627da8e3d1c71445479e49591df8462289a8e3ca3f0f6228f28ddca410f5228fa8d8c0691291469601080150036007c48e518f899e127c24e8cfd2329434626d90d0a2db005400d84d5015e1d2a2ecc4db09aa17628acc20312e608344b74c01899e127c00f8c00a2773e5431e513180b23efa548ca911b2e12ec611512f803613541ac836f016d449680089eca1df0c245ed4203840608044f850df89ba437a04cc4cf002a026421580969d1b0da41434b2989ba133c1858b288243126c553400b893636a46e884b71b85002600580091bde))) (q (q (ReplayFast.packedGroup 6 0x62c0fd856512751c0e01782c48dbb136c00f817d1dd605e235ed1df0f661eb4523452582e6060400a801f03e6149230ec7270e8e02b477b4525856e0da44e5842380160adc0b98523084627f43d589f10b3627b4181c0fb0605148e05689f688471c9c24a43698016127c3db87ad06d2166c3018a230e4e1d1c05685ba86d305cc26d84cf0302169424f849b093a007c3bf830306d21c9c6f48e3b19fa05e40568b6312f2058c4f24369941a03ec4ed4303893e126c24e8b4f16990ac620e84dd004210cc17042af8302136c2678603144a1c9c3a386bd015a3bdc38885a482e7108c18182b104aa05cc15b81570016137424f849b06d218b436c870f23d2148c4eb8a4323be0f548b5908d1096402c41a82af1c9a48f2291c1570936002c18182b706d2127c316870f23d205cc3d992611caa24aa1b4c42306060ac48fd82b702ae002c010801505060a1421b91e906d21b1a287c49f0936466a21dc49f09364072181c30323f60ac40ab849f0936008400a901d21310c0e1588423086a0c0c0ab86c722a205cc00591fb094e0ac421185250f6a09544ea8a23145a1c0c8b5859d0aba21345038a13113e143c291443580420054913828485630ac4211d1fb09ba008459342b182e647ec15b81570016127c24d849d086a183c158861d23d23ffc6d2859d0e3610ec52189d723be19bc71d89af0846479c24d81a9035e067c0d892550dba48441318d591a5e34046308fe119351b7626e80210db910ee15884350c1e18748fd800b02e63ffc2ce871b056e127c24e87b30f5a291c71d8d4d08751b761b48d5305c51876158817323f6002c2cf861d14461af63db8a3c8c3b002c0b982b123f6167c3018727093e127492b46038c0628a43d68a248c071edc3d78a4485630ac4253c725093e127436e8cfc892b127c24e8cfc856310d430782b113b239dc381817307aa47ec24a859d1416157450b850f0a4622843f491f11cfe252224ac4db099e3a542d142b1886a05cc8fd81570016126c3da84a70d7a369433784950562273a24ac00b02ae126c6d284350cde05cc8fd82b1133a108c48942b18df6126c24a82631ab245ac0d481af033e06c44258d2f19aa340492a8c61117e20d4239808501ba023c30e82b10fe6180c86d46bd8df61ed44ea8a230aba098c2ce8a1322d6281c28788ed1099129e21a86fb02e6002c3da91fb094e2754511855d0b3a284c503850f0a4622843f490730ad22512253c4350df605cc00587b523f6055c24d8da50eae129c4c2898d070216742ae898913161c8c2878523113622843f587e90c2645aa253c15700421b1c74686bc886b05cc8fd81570016127c24d8015003e129c21a8e2d0ac228c44e8898f0f6a286c14b859d0aba28ac2b48a031422250408b91fe9c5b126c3188a310f6628ba253c49f0936167c253921f170f286c3db8a2e894f127c24e87250ac2495c516443582e647ec0ab800b086a28c44e887b30f6a1bfc5168a2f143616742ae8a031422143c48f85230846228413087e922d510d60ab849b0c61108e1188fb482e7055c24d84230c6247ec15b800b093e12744f9926b015a05cc4fd859f13e210d44c38e2d13f21eac4fe872719f910d615b89f302e627ec0ab849b24d63694056842323f6127c24e8437086a33f41308b8682e7055c24d926b1b4a108c8fd82b7001619bc4cf84a713f21e943d889fd13e244bc0b98986a25f47ec0ab84dd00420da40d4841f1f6a0b8c8f38d5388d21a8c8e044a7856e055c24d926b1b4a19bc4cf842323f605cc4c3841f240105ce24d8da524d2356424d8da50cde267c26e8021035206bc0cf81b1083e49a46978cd524aa340463081731fc21fec64d8843225e354c2538352884749ac8fd80210846005415b89f302ae126c6d28435050a0c0c3634435886a10c44fd866f133d49ae15b89f6884709548fd82b702ae127c24d8423086e10c413a89fb1396261c37f83d70726211c474862d0e12421c4fc4423a3f60adc26e842324d6106c78c526b93f6002c26e8021002a09f48a889f923d21e944fe925d1c99108e26e84231e3149a63378263133e10c44e54b2788622c9a933c4b31469480626e836907f20b2445e9200a4c3002c52187ad148e0adc8f484dd004249828f7d1ef05014996788897ca4c3497416e46358e2e18d292ec4dd004242343a882e0a3cf006c26a80b5016e1a8c7884fb589ba00847da4d4d80160adc8f4815709ba00846a6892b1f6b024c1b780d50d86107c7da4d4d9a9a479a8ffc0f90966337a2b0c49f09364972292c157093e126c80e8255004200547278283093e126c39c82970e1628e4292856123fd14965188601141627642928948a4bb1c2431a51fb856e254c005849f093a47ec92e895f0f5a258c4ae872724ad497615b895323f6127c24e872512ba495e0568cfca3f7002c26d84cf0b5225842d587b30ac6257a8e5ca3d14821e9451f50a78f5628f2526c4db14992d365a68cfc877b137401083bc9af7099c46e4c67899e005404b836b01391b4620a82e28833005400d8079046a01ea1cbc11f072d0ade0ab8d7b056e122436342b789ba00848538d7b09ba008415b836320950ade0ab849b1af61b4415b8099001613748fd890f18ce3c6485e84130832472a8fdc09909b6007c2128415085a05f48e5c49b002a007c494892b1212) (ReplayFast.packedGroup 6 0x38ec37e83dd0e420a3450989e502460e0c2238851108a39fc72789d482e7025c09f800b02ae05cc191856307d611d48dd82d106b111d60ab84dd09aa15747758f110ad211d472882d10d5911d6253869d0a36128c4de898f14562504508847513c5146e4dc8989140a24f44ff89df08eb0d343908069024611d21f5c15722a20d640c786d90e710d6651984a314190c8e00587b502ae0c8c0058369031505ce04b813f00161ed40b9818b06b20da61b48a1b05a30b441f5447587063a221b4c60f131a008400a8e4f050642144e7435980161ed40ab8323a2a21ce450d870b094628020b9c097027e055c24f832302e60b941f592250ac60d6472782970ad20da433790ec86d3280c4de8975145627444a084490e420a3c1c083d520e6047c6fc4359812e04fc0ab8015003615a4198c07b1c510c8e09f800b093e12748dd89c112f2158c2ae8449140e284c39182af145a454438489930ad238ec1ee828b069a25144f282010706149c71f42af8946055a0b9c097027e055c01080150036007c0b9894f05a244d4251856312a905ce04b813f0036135405d815702e6158c157915106460c9e48c83258946247a191ce7d06ea024c91286c685a319f421d42af802a006c2918120839f26f425189b8837725d4251897082e7005400d822d046201dc7148156827f002c3d9846d003613544af91e91ffe1af409f817313ce1d4484680bb037626bc929892906de3faa0ddc4dd004245ea0b9c13f001611b43d984dd00420ff43a181731d4606ec1ea89d708620b820ddc00b064a3ffc1fe846d0d7a0abc8f481bb039e26bc1ac8f7a839f137401082e505c106ee1928fff045a0e0c4bd844b08da47a424f84d5247e24a40e789af06963d84430886310be0b44436847503760a241478649241d06ee42981bb06450c967ff822d12f6112c35e846d23d21354348869d0d46483c91f828f1252073c4d7834b1ec220e419241cf86de024c31741738e860e0c236800b0f663ffc35e82af027e25ec22591e907be080408f817310a6073c34e86a3241e0a3c91f41cf8512002c8f4849f0c92483c147828d247e48f4234916106be16bc1a2809f039e208c20042af801647a424f87210e46483c50a869d0c92170c1e2879e82e7002c3d9813f12f6112c4308e34827f002c35e8fff08da47a43d9846b0436146c77585c701de41b434886a313ce285490788d3247e2bb41c18743051e05cc09f800b08da47a47ff86bd0b8e11ac836920f051e0c0c093816103ea3a4404f91e710c643c4168923d069a0c9a0b9c46b0b8e002c3d98eeb13ce146c3518aed01de41b44698a150436400c00587b3051e0e0c09fc94707be048c1984097812e060400a801f02e604fc72782ae827f05cc078800b0f6611b424f849d23d23ffc35e911f241e1c8429e85650aae38ec4a38a1513ce0f7c10381230706111c09f880f10ba214452c828f12f648fc351851a8663214c4308e36860711ac110919c831f11ac8c041738302005400f81130936055455340978302136c2678173060616ac0c0800b1ffe1af436e87b302ae063c4eb80970bf615941988947040e12dc667418f80163ffc236836907aa45a4426882100161ecc7ff81810d7a1b74103818f0bf617b42ab88db066233442a48a148a4b048c46d45238ad201ea253ca2d0946281a0b9c1731c9e060400587b31ffe1af436e8b41012f06040058fff0d7a1b740ab84db099e127c24d8015093a16ac38c8e3b13ce17ec2f68565128e081c67f8c5b02c6025c4bd81ef017a38a21b4c5651d4505ce0c0800b0f6a0da40b982b10ad2108e4e780fb14010da63d9846d1ffe275c07a80fb1d46159450442b18d02273407a893c82e7158c526415782ae0ac40b98303830207ca15bd21913fa27ec3d389f08563129c0ab42af8ace04420f9c4db099e16a42b185aa831728fc3da8a2282af05cc15b81570016126c181818b03e60abc8f48a431b4a1e6c158850f145e19bc4d78e5512510ac67ff801f0302136c0be8c70855f062c0b9830303e6279c211801f0302136c0be800b09360abc6f4897b02c62d8c38d41f38316108c15881f306d20e24389925e8563062c00587b3031605cc18189e900160adc8f48fff0f36007c0c084db02fa126c6888c6f02c6150c4be82251255062e211801f02e6060426d830302fa0adc0ab800b093e126c4fc89dd0e3a0e0c15891e913f6369488f86f30eae1ec490789f1031625bc221846b01de171c34886a313de1e7491f86d9051e18b44f986011bba364c6d188c30a8e22b2158c2b713f2108c291925f0e2614920f9c1730302005400f82b103e5108e15b87470f5a272c4fc800b13fa1e944fd860302e6060400a801f0b36108a3d6c00b056e1d1c4fc89fd0f4a0ac44fd479b82e606040ab84cf002a027472a80968e8f002c35e87470f5a2904056849f093612745d98cfc8e8f002c35e82b70c0628f4056871b82e6060424f849b002a127400f82b10b3633f44eb8119141203ec5a7430382e6060415b800b002a007c38d86030e8e1af420e859b02320da4504830313ad1d1e00582b70e36180c0b98181002a007c4fc89fd0f4a27ec20e859b1396108e08c84228c07180c793471b893a127c71d877f09ba00843a884650f36387c15b815700161b1c8f4418b93ba060426d84cf02c6100c43285ab1042)) (q (ReplayFast.packedGroup 6 0x44404b81cd13fa27c412f82898bea1ffa12fc00b027e1ec404b81cd13e2097c112891684bf025c0e6800b027e1ec44f8823983f2087c115c231122d087e00f84db02fe025c4b789dd0e8606344a941cd801604fc3d881f90222008400a801b003e08ac0c0811f1606471c48e845f044637ec4b9893f043e27841c1874308a2296434f88610b5e2e3c8a6906d0d46287414789ba823f002c3d8822b03f2089c11d8239124e242c4968907023e087c48a411f823e117c49383830e86114420181cd10c216bc5c7914d20da1a8c490828f122108ae115823304762422115c021002a006c00f8957045e247209fc09709ba00844fc813f084a24ba09fc09713f2275c12f813f0456251c66180f512be08bc494422b812e27e426d84cf045616a210fc4dd00420a2209fc00b012e27e40888a4504be471c26e8021108a217409f8947043e08ac4bd895f14b2279c144c751082a062e84682dc827f0444522813f023e048c4bd80ef142904fe04b89f913ae07e4494822f11b6257a088c09700161e0c09f8b032396062c3d289f90512044412fc23b1251044600587a5057a1cf4191845913ae1bfc2678021002a007c2498415082e0fc41f989af013a257c4ca827d128e0444167825f01ea1fa46698c4b12020bac3af432380161e944eb873d0e3e137426d8021003e279c22982bd21be10ac4af817d064626541f8914505c50c8e40b86ff07020f5c19889c305160c8c249845d12f6100c0b1886119fe212442981fb167e04944a38a090ab62852191c381076e0fcc4a380f522d2211404a832310a10cc61eb838108b60eac8a28a3707e60a344a380f522d2211442e885108060c8e091897b142a17140f842cf87a60fc41c9825f13290a2609f80970016062c3d289f90f06472c58184dd00420fa4144914508260b8a15ec37712510a2600587a509b6007c0fc8227046625ec0bc895f0512104c4f342898e7a06362018163031a21920c5c09713f6062c2138d5f027e025c4fd800b0f06472c144837712550a263c1800b027e472c056809713f6062c38c82b116060fa414484928563137426d83c908b22a3a144c23b1255062e09f8a4300161e0c8e5849f057a0a5c51c8b030316282c04b89fb06e60fc44ec86f907b60e0400a801b0aca0ac4144828f059e27149238076857b062c505813f00161e0c5818157002a006c2b2833085631c7c2b285570e62252450b88e7024612cc46088510f0e19020c5c9d9012e27ec005813f0f06472c581818b057a0c8a0c5c9d9027e290c00587832396126c4cb818b0562095412f86310cfa26c2158c9d907b61be439888e9108e2f2c87f82b1237d0c8e04b89fb001604fc3c191cb015a2c0c26e84db093a0fc41b982c904aa0c8c363849307921164591432383f2089c11c897d072e252215ec92b078a0ee41bb82b78476124a158c09713f603ec2158960827f1e0c15b813f02e70e24191413f801604fc0b98563140e055c4ea855d0ad2284c4a284a707b245447288993146a0abe03484b30a2d05ce51f87a7144504fe168813f05a202b415b878300161e9c0b98a1b064615a416889d10ac6005400f81170ac6280c4a080f90aba28441579263096633aa157c01500360a9403d8e4682e7002c3d382b7055e05cc79e8a0082e702b415b8783064615a42b189cd07ea005400d817304aa099c13189a113120db416482cb057a08ec03b41738ac615744ff8015003e045c168849f004205cc4c48297140a12cc5e58ceb050a0ac4215895482e727340108015054a05ca191c72509ba136c3868ef708261d4a15bc783012e055c00582b70ac627dc4f682d12001025e0ab800b08da025c3c187a9056e1af48dd856305a20a0e50584a31461025e04b8a4700160a0c7ff846d14860f841918a311486055c00584a31416445c47388f3118238cc1f58f1112fa40844f484750aae285a23ac71d024a442c234c00b093e0a24324920f051e12cc91f854f0b5e45821f5d1e90d221a8c34e923f241e0a3c6ee4323812e0a0c52183e100163ffc23691e9148e055c191923d06d2447c9078469247e0d3423a869107d60ad40338e2888eb127423a84b3142e170c2aa83c70f3d11d626e80211b0224ac16e8fab1ca911a6005846d0506025c52391e9223e483c7ff8a4307c20c8c91e836908d21a8c846879f1e221d442d785c312fa27a450b844b070612cc0928ed887d720dc4798831118218f4365873086d347a4146828b241e0eac91f4323801647a424f8297241e0c8c147923f0d4649741af867d0d7d0c8e521800b093e0a5c907836907d60c8c50543eb8dee1cc447388c11c66157c50b84b30c822364348926486d3290c38e89490646282c40888f30ae2170c07787ff12fa3b944f44323893e126c38a863304aa09dc46e89d88507025c14182d1147d0a0e04b813e831727645188021002a265c0b9c283210904fe7278a3102ae008400a84a314161c2c39c82831ced025e00587b5012e04fc0b983232432062c84686d90e720da2191c173012e04fc0ab856306460fac1d583590aba11a4351908d1e221e7c36c87510b5e15a439c81bb0896146c4c48a05127a27fc23a89de8a37128c4c78a2b128228444f1847587ba0a3409184b307063b621f5c323094e055a191c00b093e12748a887091ca215a416891bb140e264c4a28a350aba) (ReplayFast.packedGroup 6 0xd6438c89db07b62e54119406d86e60fc430486270d8d01a604c806f023e01a488f80ef132a264410d86f30e3a117c749881700da0f4c1f983e9130624cc4c2828f07021cc447388e9012a211c4b28cc30b8e03d40f8819f129903be88f845f0e4e02b40ab8021003608841f9855f228a3a4c151834706ee0f4409389290de61594077822b1c664832115ce5d0972246c48588d91231088688f8221128e0f8c15e84dd00423a4c03683e91386275c7db86d1135d088600a801b00f61bcc1f28221051608ac74983e9047241ec398834911d2211c12f869717b6036212fc913121e330c21580f5121108e61f489391f6e24d42e4890684570d1c1bb907b120d08863798221068e0d8c49b89bf051a41ea110c3e50de63a4c1f4806d136a24dc3988e5b11d2266c423842b198603d44a8406d9d260ee426e8021211a1a8c3a891a705c217248f3406980d20264037811f022229144cc86f307ca01b44ed8221138e45141f9894b0e62396c47489b3108e10ac66180f512c5088608880690132266403689db148a0f94379806f023e055c145822107e608ac249836d1f6e26ca115c3e50e3a117422c897f13d6157c50c9087024a442c479422193320a2c00a801b129601ec83d8347069224b44d980d90cfa29c2036c1110132291437980ad00de047c26e84db07d2104c38b91450ea60ac44e38ef709260a2c1e7834700da41ec4a54069815a0264037811f0222055c1108a4506b228cc4cc86f3045645144e3828b00d2276c38c85650562252c249834720f501a61318069046715944a5406996fe01a4159422b94662664010801507d22cc484289da844308ac00a801b00de047c04c822107e601ec0ab82330d2e03649128a70846708841f48929121a247c66689128457463c0374221802a006c7498377043f01e4090409980de047c088815707ea08842b1809905a20d647498377064d05ce130898f130a099c4c040998442158c037811102ae02640b98359141a276c8a88e510aba15a44cc8a3b1432252c1eb82ae813308842b1806f07ea1c9408f81570f820d1c1c58b29045608cc63380990126109c8b984350ac2087a119c11f00de08841fa87c10e4a055c1a3838b165208ac11c8563046610ec1934233823e01bc1fa8221003613548b980d101763d340c7421f8466128c10f4239802a006c291421f937a263c4d3821f13a108ce4c489b91342087c4e6422b8ac6055c8a88371064d08860378f3d09b6133c2d1421f87ae3eda10dc377121903be145828d137d01be088809702ae27f410f89cb00de27dc168911f043627cc4fa893b07b2128c4f6870b0e72261c146879480df025c10f89cb0dfe0e0408889fd001612748f489f90f620f6c4f8822100de27bc07785550abe25bc2ab83c7127627b43cf906d1cfe1a8c90788451e7e48fa037c00b012e04444fe821f13961bfc8f489f907b61ec44f882210ffe27743a1822b0466110c18186a302c248fc227806f1d2108ce115809713f2002c08889fd043e272c37f91e907b61ec44f8896f0aca27b488f920f0966236445187308457002c04b811113fa087c4fc87b113e208843ff8545045627b2116c1c719fd08ae2ce843c844b438c44f884c8443025c00589f90f6227c410f89cb0dfe04444fe85af0b86171c4f7896f044224ec04b89f907020f6c11289dd0456229c478858c8457025c4fc81250e3a002c8f4811113fa153c25989f5172a1a742344225824a025c4fc871d001647a408889fd093e12743a88e3b20424234348869d247e483c22a828f10aa0ecc46288a71bba152c4f9871513d9088604b811113fa002c4fc87b113e2170c4f785c712de04942d7821f13960f6c2b28e6313d9087e088809713fa1c9c005849f093a0e2472789f90de61ec44f8822112a6089477b8e3b0e76277411589ef045a16bc2e3896f043e100c09281fb10c224ec45285650a9627b2116c097093a127c08889fd044a38ec4ee8383023e393c4fc86f300161ec44f882210e4e0e2477b873b0dba1c748f48157045a25bc221846b060607bc34886a30d3a07c449d809f247e483c08e83e7089e0a3c42d883b12020d1c3af8669020508b624e849f0222025c4fe82251c76393c4fc86f300161ec44f8822112a6136c26781b3043e07ec49d85650b5508ae24e849f0222025c4fe82251c76393c4fc86f300161ec44f8822112a603bc2af896f043e07ec49d4225812e393c4fc86f300161ec44f8822109b6133c38c85aa8443025c2ce89ed13f2002c8f4811113fa055c24f8015094627cc38b8be504aa09e413b899f247a3d1c1b489b71cf21a8c1a386c4823f136c267811f0441086e16889f302ae159c25189ec823f025c10d822b023e158c6af421b823e136c267821b0ac608cc2d54221835216a210dc4dd09b6133c01081cd05c2105c2d441cd89b6133c09fc42b0b51047e00581cd0436088409f87b10222047c8d2422186ee08ec8e3421b839a002c09f87b10e3a044404b849f0936006c8f489fd13e2088449d83e7045a27741c182390886086c23585c7031e089434886a30d3a1adc76286dd03ee1b6491f920f0c5a0474227828f13e621544628ddc8473025c09f800b0f6227c411c822d8222025c14489fc8443002c09f87b1012e27c408889fd039a07e426e8021044208b410f8e1f20410736005813f0f62))))) (q (q (q (ReplayFast.packedGroup 6 0xb3e4f887b10de61d54393849f093a1cb4474884711560eac3a88e3b06e61c544e589ed07b6123c4a9910d08f60ba420f899e82e302b4393849b02e227e416783f7012e27ec3d186f30e5a23a442388ab07561d441b989cb221a0f5e23d82550cd218c21d5c9fb0de6025c3d183a8859f05c44fc80ad13e6128c4f683e5012e1e8c34788e911560eac05684a313da0f9404b87a30d1e23a44558847059d0eae05683e5012e1e8c4fd89f90dea127c24e87191c760ea68b889dc859f02b41f280970f4627ec15ac9cb221a186423d4171815a127c24e82b503f20d6400587b90752289451383e10de605c450d872f094623a44798a01108e394c16789e11c761c644e791471f86110c4d24171944a002c3dc8a270de60f84056872700ee0eac3978a0111d223cc4238e53059e27843a8846506e6273c8b4907308ee3f0c1eb893f089626ec4b980af02e245921d4c3a9056a081422c897a87530ad41068205015a0d6400587b907c21ccc4798e5307520ebc211845988d61c9c88f80ad00ee126c0108015003639ec714837506ca114603d82a32009108e1f0800b09b6126c26a85d1059e25b43d086b91cf50ebe1a4855b12610ea6056835907c21ccc4798e5311e222e447488ab11ce230415a820500161ee424e911f0ad60d24470897d12e225dc2d785e508ee37ac25b83af0d9e18fa1accfff24be0f943878b87094628043db8a08856b02b415a8a2507c20d641d58a010dee1cc44798e5307523ffc1fbc70f24bd0eae51283e1093e12741f287151ffe289c71d86f313c21cbc73082ce86b328941f080ad1436128c37a8a0107ca3ffc1ac872f075e112c22488e712e626ec46083490756283c7178a1c856b02b415a8fff0f6e497c388870f05290ad600587b9056a0f741f0836307aa2654521894713ae0fdc4f38743075221b44558deb141204341398277135e430451743f78e4e127c24e87511c760dcc38c8294856b0ea443788eb0e6621c445c8833223e28dc1fb8995051a0ad425e85ea87ef01dc24d83751cf50ef60b881ed083e02bc16e423580ee0dc426e84cf00e608d406b80d91c06040a193c6f305f31cb447488ab20d10b461c5834709250ab624d82f8852b0c945044077924e11441de82d1052a246449380ad00ee1c4492f842308a20ab400542d18ac60b42192c4a3145d0a5628e845102ae0ef41928569052a0c9a192c3bd08b2157414a8451064a055a14ac42308a2002c14a892700ee1c3c1fb44598a3a249c22882d10ae1114e251894088071c3c38989d0878f127c5f143bd877a245c01080150036007c48e845300ee100c3db83c688a7002c228c77900ed113e4d789b31342259c4d183e10289110e16a89ba886b12743b34423877a245a201c3bd122e01dc3d7892707ef187449643f3820631b21f5d0a714450f96388925e87af108c4ab43d3893e0ecc32143c78e0e24a21e2c70f157d0b460ab82d1064d0ef61de8076843f29043498a3480ef01dc00a801b043d0e0e25c83c484f309e41c143c5896e30621d9c4dd002a006c26a801f053e3a3c3544397933a395c4d74383893e126c31a4373893e12741c48fe886db1c9439387d686d3040c6ce4077924e01dc4954131893a04c42aa436387ce0f7c4fc40b58dfe1bcc4eb4077816a127c14b80ad00ed02de3a580b686bb118481840778f06137424d801500361354490812100ee0d741b185950d66244434980ef1b4d0d8e4908783093a242c2ec8129123612cc2de8db686bb1cac48d84b3178d08e614991a6816b01a41ae80b500d20da449687bd0f8608e41b1891703f201a43d18021002a006c00f8929123a24441f086f3040a082c224872f12162424473846b024e21740f6816102e2458c48a43638042005400d801f06c50da605a892d047201a43de8929122e2c1448840b5925a135400d80b5016e02b4393916d02410d8e48b891d041a241a1b0c9f91fda279a1aec7c512590d661f0847d10de23ac39786f30dea28c21a4c097093a04c42aa85f322ad0cce51889f3145e2e0c4e84097812e01a44fd411180d20444523433189ba133c24f849b057a1c2413a83238d1618b2181ca8313590b3e2238476857b127c24d922c8013061400442b38cba4222158c1a917a50abe3828b3e85170f6473f428989d63052133c3f50f8109861ae8efa84bf1c1c3e640698eaa01a211cc35f1aa508ce8728f2c845700b419940df870e037a110cb211e1d086e2699024839b13d492c416383f2188a08fc4ff0af503be9288dce8133060c786409589324822037c49f052d01a604a800b013201a48e38b0300de047c26e802101de0d8481082e081df002c04c80690042005400d801f12521ec448e409580de01a40e6407983f6058c67f406d8206035a034c09900d228f4037811100d2290408f809702ae005400d86f300da0d1c04a80ef13260f9439888e710ba086c4e0917300f238a210dc92706d626b47db8e3713aa104c4f240ef80de047c0888a41012e1bcc0368347012a13740108ffd2095025624f83f307ee251483d828b051a27043538a3480db01bc0888a4108be047c04b849307e60fa41fb894513aa396c2c689ad11d210ac423895d01ea330a034c09900de047c0888157093e02b403483f106e6419414b8ffd0926291451d89c708ba1164158871d0de60a3c4bf89eb00da) (q (ReplayFast.packedGroup 6 0x24dc3498942816b02d4083c10f1fb2125205ac079016a041c1c881230222136c2678b71022210ac2fc87d8824713742678021002a1a341428f1b21d9041e03c81070246276a083c079020e048c4eb410780f2041c4ec81238222136c26785f916e2109c3ec410780f204443d180b50dea0be205ac1110f4628cc51783271461027620b809c80f302d403c8107094d0426229893c820f048c03c80b5020e1374267868521da0c0c8e3800b0fbe04fc11a8109091a01dc53e8425061e024c78d895d145e250473989d0827f01e426e80b5099e041c34281090206471c00587df00ee136c00a801b003e38a4876807b08320c0c0a78a7d08561054187817d156e3c6c4ae8a1b12ea17344f14109816a041c8e3800b0fbe133c03c84dd0d0a01dc1b581088247041c03c80b500ee048c0348097148628c422f823b0dea04fc15b9173068e0dc44e089970aca46c4427413f812e01a4010801507e20fa45988e768247048c03c84dd016a133c083868500ee005400d8565024201ec1b38108824f049c25c84b71865049e61584bd1b61048e3e387a3016a01e408384dd099e1a1403b81270aca155c2ff810301ae019c0b8813f148627ec4b08a1712921a3c1f08123040e397a09fc95d147a27dc09f894482e328c44f98a2f1282256409fc3e1040e0ec2093c077046202d403c810709ba133c3428a7d0126042618190ec820f01e405a8fd907ca129a03cc0791fb20fda03cc0b5020e042403c89f7016a041c0848079147e47a424d8a3d204e23a442388ab07ae45aa092c27d0c6101e63e3806914861f1c03484dd099e01e4345812716de063c092897c824f127c24d86d90c5904961ed84dd093e16bc2e18a17024a2374731825514161c5491840798f8e01a403b823b08be0dac21584151bf6205c4b086dd13d2252403c919712f9042605a84db099e471c00587df027e471c00587df091a122c267807709ba00543458a7d013a105c8e3800b0fbe13740108a4d08560b82083c0b513aa02d439383730ea2041c6f28278820f1c5c26e84cf093e126c19140b58e4e01dc26e84cf09aa02b405a87c506ee01a408383f7148604244ec83e908260dcc74989e90e7607e4111822f1e0225f40c68960821301dc3e280ad07ee1a5c26e802102121d440c54109872201dc34b87c500d226c49258e5b132d041e05a87c500d201dc1bb845f1bf61a5c08389b11292290c51883e716fe1bd447488470212377c4ec410980ee1a5c26e8021125d041e03b80b50d2e13740108e3105b902d60568077016a1f0c04b8e3124be0f941fb8de90de21c4c0dd8295224a0f842258107139a280c4dc810912aa07f409389a106de19fc36186910d3a281414792071bb9049e1a58a771bc1042621b8d7b1341041e1f087130de201dc25184030e62237437188e904aa114c4238237055e0e541b080f1086e05cc1ba82c6816b0ad405a84db099e02b41ac800b0f7216a205ac20b020e02d405682b506b205c41a38727093e127414582cf144a275c1ea810913ce38ec2328715145e0b54093886f1092378420f89ae85ab28bc05682b506b2002c3dc817100ee133c010801508961124237897b1386085c16a8acb050a34ca093c07709ba008423c836303f208144a3897b024e0ef2084c447064a28bc084917107aa01dc47f89011092394c8b5847906c6095413181f9128e0b1c4ca410987aa03c4084916f128e211c4368362864b02b424f849b093a1c5437791b904aa45ac3f4890122e10b3e1058107016a02b415a835907c21cbc145820b020e02d405682b506b21c9c24f849d11d222ac16787150dde1cec3ad42cf91d20ad4145851d0416041c0b888ab108e02d4056835900161ee43ad847b22e21cfc167833322d619bc4e4841f072d0b3e8178e150b710a2e05682b506b2133c26d800b0f72168a083c20b015a0ad41ac810707520a2c1928a0907c21bcc1674325864a1bdc1f082cf8e5e239c42e8fed0836277c25189e285171c9c24f849d0e3238ec377873b051628bc37d875b059e23e21b1c36307590ea605682b506b2002c3dc8a4c86c325542518958820f02b415a835900161ee426d84cf020e16a2145c6f307c244aa083c0ad056a0d6439383730ea2082c0b8828b06c2041c8aa8431132a0d3c4d7436193ce111c512894706c6083423c886b059f21741b0428b8e4e0dcc39d80ad06b20f84379872f11d222ac3ac86690a1d082e05682b506b2002c3dc81710e4e290c51383e10e66239c47488f310ba211c72982cf051627a4223847903f2082c102820d12c225f44a4846b075627641b9873b0f1a0ea21d5c34700ee443458f825501e20b1c4cb834f136219f40498a7c85170f8400587b9068e1c9c03b849f093a1d4471d83730de21c544ec8a0b163e0abc14580f112c2252411490f3132e0d3c1a689b105aa2712167c0ad06b2002c3dc8a43144e0f8439988f31ca623a442388e710ba1c9c24f849d1462128c50582cf13b21c6471d86ef13d21cec3c6878f0753111c748847902c207e4102820d12fa450c4a442cf87c2002c3dc83471bc226c48868b1f04c603c44cb82cf08f2112422389c505aa27a2167c07703f208348798948856b02b415a89fb07ca0fdc89242b593e227e40b886f30f620b3c4f9868f11d2211c45583a913e6128c4f687b1093e127471d87190569) (ReplayFast.packedGroup 6 0x2c0ab809709b6041c08484951fe50426005849b175d041e3959092816b087c4e0409d8016126c6d3407980f2364a04bc00b0936364c24f80b50ab6025c04e864300f1025e04b800b093602d4553815916c203be24f85ba816b126c55380b5012e005400d807b01de14d424d800b175e055c24f849d1dee041c70d8da50ece127c14b82a50016055c03b849b013a0c0c5418da706ce39ec511807904f6156465787d501861e345a88d3a820f002c0ab84dd099e127c24d87630d161a1413a863281df002c24d8d9a813b002c04e8156816b002c2fc8156813b1e2c1d94097801648a203cd267142501be091894a8017041c00540698d16126c8df863102e1002e03c8069012e048400a801b001601dc04e822900f601bc11880cf0e4a137426d84cf093e127426a8fd90e6a1bbc05a80ef021247d413b82730f1e1a343ed87530d8211843594109834204ca077c077013a002c0348097024201e43928735093e12747ec86ef0e76005400d822900f60fe40378231042e033c03387a303f203bc15e85ad05920a4c0848111089611244b4411182220f7c722897d12ea1bec78d8872822325044a489391e36186c1ea8872821324ec4e589b713ea27c44b7838107b23e1a077c0b5001601dc0348097024201e43928735093e12747ec86ef002a006c04e822900f6137426d91f50f1e103a05ac0790e4a01a404b8735093e12747ec86ef0e76048400a801b001601dc04e822900f6085c03387a3003e04d42ac80b501de10ea05ac1bb224a39140844069801641f403b400b80f201dc0058069016a044404b826706ee28fa05ac0790e0e02d4005801500361ce403d8120816b002c03c8567024a02d409f86830cfe129a09fc0770222025c1b58266816b049403c84dd099e02d438387090d1904960058079024a04fc04b8707016904fe03c856700d21c9424f849d031e1bbc21d87070505049636c80b580f20fec738800b80f23f640058725093e127439a86ef0e7602d458c8125057a03bc188872509ba133c01080150036007c345827d0f7a106c0af40ef80f20af412a86691c52019c3d18077099e01bc13a827700e60cc429f87bd170a03bc09f8a47147227ec4a486931c8a2714130897c827f01dc09f814513b6274c49c86931c8a26d4130896a828b1bfc8b590bf0eb104fe4e5893b0dfe0f647fc8758824b01e47ec8725016a2c6424f849d0e6a1bbc00584dd09b6133c34686850f7a107c3a940b580f21c947ec849f093a1cd43778e29001601dc24d8021002a006c876862d016a04943de878b0f1e0c0c321809314fa0d9c1ab8450824b02d424f80790e6a126c31687251fb212743778737001601dc26e84db0042005426a8753024a051453e86c1012604fc03786b3117a106c142413f9c5201e40108015003604fa0a2ce2900f201dc010801500360dbc1ba813f850238e42d6813302e5049605a849f00f21cd424d862d21da38a40058077002a006c1d983d3060603bc049821f14fa0dac1b383570fb601ec2b281ce816b127c03c87251fb210d2005c0790e4a127c24e80b500163f643b3400b80160494056838b031e2de423989f6824b01e405a87070e4a127c24e876d0ddd02d603c872500ee02d40928111012e099c0c783771651049603c8725099e127c09f40b5816a01e439284cf093e049409fcfd91055049603c8077093e12740348111012e099c1b5843b08820a0c3858e3a816b01e43928389093e12741f7809d0ece390a04ec1f300f3127c24d80b5027e063404e83c500f1027603b849b06de0dd435d86310a1e46fa03cc207031a04fc3d180b500f201dc26e84cf093e126c0108015003608d4117809d024219f429f807b021e09f432186330e2a04943ec85f30abe051410e82dc828b126c0fe81450416113a092c015003601ec0a780ad00ee136c010849d09aa1f4c2b588e10baa117480282a3015e03548f281ec813b01e409f8235045e01dc267801514fa01b411b8125082a0272092c207002a006c03d813f0f4601e403b87d90aca0494049827913f627e44f689cb0476254a13cc13f0f46081c13c83dd0516275c5048a43091e257a145c13f0f46081c13c83dd00f21ccc47488ab0516276c4ec905713990a2e1ee813f0f461ccc47488470516282c157896085170f7409f87a30e6623a442380b5093645ac12a863084f326544cb89851312253411dc637091d04961038015016a126c0108124845f01dc2ff87d9045e293211bc13f016a01e486f82370bfe12343ec423780ee0ab453e4235816a1c5c09f807909b6133c24f849b0036007c087863302be106c5b8420b869e39ea103c18d016a04fc103810f00ee38a403980ad00f2137426d849d041615c42ba85f30aaa0eec1e58ebd0591082e26e84db099e127c24e87150dde20ac2fc8753082e1f62103c13f09b6133c05a849b093e386c7f941fd83fa26220a2c9f913da27bc4fe814512dd07f64ca898b133225940a2c6370289063609f8079031a17e43ea418d827e02d424f849b0e1e1ddc316413f816a01e403b849f0936002c088870f031a47cc09f823b031e07f41b883f1056e0f243b5862c83fb01e4005818d23e602d4088870f093e126c319862d0d06493c8df418f876a0efc168418d816a01e4088870f078d062e18f817d80623f3a0b8c173179504fe1f58a408247))) (q (q (ReplayFast.packedGroup 6 0x301a17ccbcb05260164278905b0fe637c4052831705f10c0e25d8c1a85f32f2c17685331e86138c25d86631cd212ac5ba8bff002609e47e88ed1080e301a149c29105250b5e3f982d58a0a01646f88881014a40b418b81b30d5a3d9479c42d1a2fe04c2167c5e305890ad601782e705890ab65808d1080bb01646f88881014a017481641cb9102016424c85b10b6a072c1bf82ad09690a4604382911e6e0ad2148c4b709760a42163ce6f195d0af602682b0856f06c479a42b5a1ce0212159c3170c750abe0d28e74855b193c89d417980b205e2151c58f029d0a8633190bc853700f412690491bfa002c79142998a1207ca14bc509045f138c117418f8a0e063a14ac781200d06562c58194810b12dc042829389760a3e63782779e862fc2132c60f04b3197417f91fc832b067c1594085810a04c425b8259013e01640ca826504ee066e7a1819a84ef44e46d14265826243d4694902d1be2224c2788da30bbe143212cc4b7097609cc87a907f184108be2c281f2832b13ac0a0c663039d02161178131096e021402c9139097605042998ed704f105060988085051e2f2c0a084bb09d6308480682768283193402c808309320ba418f8e59090240ac82c8801100e0994309861704b21c7c74b809510860034905874523520e1c2894085851e12ec04281411e86306c2318272828313ac0a08195201a32820cac46304ed050660d846317e9021687a8131051e2f2c25d82e9010a1934278849919c6065426582731842050413c419584e630847158d10810b14dc0ca8295010a0a4c7a18c06852b06b432684eb09e2126482a85db0a1a225474b80950aee1832149cc911e0e300a147c4bb04e908be11784bb240630f200dc4eb003508be11784bb096e0a3c80d8291a1ea3082147c09f06020ca48bb8c20845f0bf411784eb197e4764145c4bb18790a0e275827b8b0a141c0a7422f89d6009418084b7045e1dd425d827311f6308458b8533168e3fca117c4b7097609ec7a1822e84f709ec180865d0d8a454a13dcec117f109e661c8f431b4509de60d8f431af109d661f8f431b4d09ce5fc8f43195d099e3bd876084c30bc4203912284772a2468842378aa644820cdcb0d0336035c70e42358a0a42ec7654231802240ea117c8fb195d08a65448d2a843f093485090cd23ea1b2210ec03f043904c60988d40843b14ec0aa84af00fa3de413b811680bb06cc18b8f668017002c02e420d80161d22105c00b1f09082600585b6825f002c097420780160a42101c00b1c1108060058e0083fb002c60841fb80163d7a0f9c00b1dcd07b60058eb2839f002c82e41bb8016382a0a7c00b09c1008e00580228263053c0988f43181d063e4688317176d046e08d87f2831b002c58e417f8d7238320bcd0b31f4105ce35c8bea82e320ac86787650b7616920afcdf11f41055e0058af9049a0e7c19c90c30b6e29420a7c4b71a75051617084670531050600584eb23b2141c2c282d71e1504fe762813580323b8a098c4bb1a8104a63948fee824b16142f741239e922f2a090c0d1149d04761c283870fc104460058aa4821323f404840f9835a414c2c580f8820f0bf470840f98016039402081791c2e07d47a98f8481df0e0c6be84bd182d02f62198fd2816b42b43f9409da0a2475a04bd04d039901de005829b0542008a039c00b1e4a3b743ce406f987e3eec61c4069880e06448e482e280430b747138fb8802b12343ef400b824201cc03480150015007e07f8101041a3ecc1aa401b83622dc2005c00b02ae127c24d8da31b36177c00d8da50d6a190c2fc849b0016368c6c984db093a007c50e84b3141e04c40948973127e06e410181fb1a2248e44ab401b8016126c6c980772222225444987f51be2477465780c5017a35e463790a31d4234447f28ce2802b002c24d807300d202b40ab84dd09b6127c0108015003613542f9809700f60a5c2b6809d0baa02d43e787d107e211fc8558da700de03bc104810701f2256a083c00b02ae1e8c08389c3138a271c39e8700820f1374010869312c603e621582dc81df28a450e8693137502d626d84d50016055c2f98073012e01a400a801b00f615b404e85d50936127c5d980ad093a02d42ac8767069102d6005849b176601a40568c00813b002c0ab85f300d21f143de87b90b9615d48ac83af127e081449d4097812e002c24d81570be62ecc03480ad09b613542e7855b1801025e00581570be601a426d84cf0f72168c24d800b176601a405681570f1a03ba039c0730016055c26d84cf056101a624d806900f3019c5534069820e01a42af8945012e002c0ab810700d212742f98555023a01e43d183e70e6623c43f38141140e002c0ab81070bfe01a42f98073026203dc07c897912ba2754100842713ed01e604e8a3c80e7002c24d8d3a80d3002c0ab810700f21eec3c1809d012e15c42ff85f30bb601dc24d8aa71b3634ec6c98da300e605542788ce30b7e344405a84db003e05e40bf84dd099e434420d8068816b002c24d809d012e15c4553815519c6053c0ab81070bfe34ec03c8727026e04242f985db09aa06cc23581f5104e44045b540798016126c1e98078813b0424083800b02ae01dc26e84db0936005400d801f0e4a1cd439b85690aba1efc3e58ef7154e0f4c1d9875300f6027405a829304c2118440a4107899e) (ReplayFast.packedGroup 6 0xa4425d801e80f7196c2dd407789120934196919303c60ae482582bf09b23e4a00fc4b718423d0c03d801f016e0254098801f80ee3bfc00f4095812a016412e84b709e2338c0168fdf1fc206cc7618d10812b0c0c03bc07700f7222c00f40779e8612dc6bc811b04ba01ec04a84b700ee007c1878b410542369a03dc07b00ee02de25b825d150204c203dc01f007a099a03bc11b04ba007c03b84b71cf6338c04a82eb1b4e0be482240778236007c01e825d09e212dc1338baf176635e46718caf02620bac0168ea100b62e043fd87f70fea177c2f186a1108620346d18da91d5e161428380b700ee369c7ee818f0c1e07a40f5824d23ea03f4011407780b600f40f38875024a07a405781eb025a47d403b807b1c4a4012133c4b7058d06ee2698d8282373d0c08d84b71b49046e00f888b0546007c13382ad04ea007c34880c5058200f412e811b03122d04098858b019e3e4400b91910a1606ea156c01f096e3d246714267803e3d2412e8267055a0c3a191c5fb09dd099e12e830f005a097404487f5112a1fcc6f882a3096e13a433a801f007a2ecc6bc8e59195e0b1c0988097222236a46d190670b0a099c28385291f7a053a08dc01f04ba0c0c187802d02360222187c4b719c50c0e06284b7195d0a8e7a182a285f31fcc6f88b651be90a8e25b8da5096e19d400f8da70cae0a8c0988bb309d21e040d482790c4e18847948f7c8547007c7d38caf00b22ecc12e818d1b4641c40ab8ce28527427c85842919e5e007a147c5f915190a2e3528af8850f444c13cc31123f9055e01e82fb02ad09d631490b084e7196c151424f8cb2093a12ec4bb052212dc147407780ee3a3a100c65d05fe44120e6c0cf0399074e2fc91bc839b1adc19782f5050e3c5c1be860b090a124470686ab0a0a1d443ce417f8c0a1aca09ac5850be206a47774085826a3b1a00fc4bb003d01be19682f50cba207200fc06f05222fc400f806f1d920212037c4b700de2f2a088c6390d59037e0d985910eb901be00f806f026205fc25d80df005e3f847a18c070222065461e41118a663d0c27184f105da416c3fd87f30fea1a846f888950952477481692590c1e09e40d98c411fba21d413a40df805e3f84688858b0976308402c84f109323f9467181891d4241c47ef87f51b4606cc44a80df1b4a13a41008da7039a04446d440df9d421fd444a87f7101a1fec3508da30fe606245d88bad01020bb492c80df1b5221d46d3417f80de007c0bf81d309763d0c2718025026213c41398b1708c609d428483350d6e0634101903704f2162c2c485870f06177c60390170b7e3d5c5ff417f803e074c7a1828b09e201bc098905b0fea225492c801f03a63d0c25d82731882118c1788275050e1424305817e83a732bc08ec0c5154d01be08e82a900dd047600f8ec9154d01be00f84bb03a601bc1768ec9187901be017849901161fcc6f8825d00b240b473484e31e8617ec8bf8b15187a2ffc603811d1fa201ba12ece6909c609cc7a1853322fe30f45ff84ab09522d04007860f17da3b1c61f41d39d92308208ec02f01161fd444a87f7101a02043f9811d0ff61a843fe838d2416441c2bb87550b6216a40c080de829703740bc401f896e052c00f830282973d0c00f8d7881bf42b47ee920b0e82184c30b831901be097200fc29317963f5417c830f0fe637c472c8caf06461fd444a910705ce12ec0a5801f1b4a13a40fe8279222217740988da903a605be26b82b0803f3f543f98df11cb232bc02d8bb1175a0b9c3fa8895220e1fec42186a10976020424c86690c9a42b47ee920b0d821d043098617063205bc13c8fc70262007c671853702aa00ec7578a9e82df32bc888816f02623444163801124290c8e18784bb1841007e1738fd50ff61a847ee86170c26482c3a087f5112a444488387f7101a210c017818901be007a18cc51117690c3e1498bcb1faa1fd444a87f31be21fec35082e709760be472c91071e862fe45898b170a6643143078fdd187a07f4312861f04f23ca42ee904f18810be625d814b04e90ab60ca8b40842f45fc5a040958c9a0bac04084f100b2396418f902b1002201c82c8b070fea3a5c04a88430a1a0234905874506a6452c3d386fb0ba5072e2be816b11ca3d520a5c1cb09e2052c10b8bcb1af232bc01784bb1faa0b9c28487f5112a074c09891111b4617b40c68da51702178c6d481e710ea06cc156923b19c50ab66888da51af23f543f98def0ff61a84173802f17622eb47d184c90b0215fc75c925b0ce5074e61081d31f8e3b4c0618d1104f206cc1248f5519c5085e0a581cb17963d0c1818f430a66138c14884f1097609cc58b8b13042e30f410185890b0e405c86242179faa1fec35082e71e8614cc271802f1702176c86284ab0c1e003c33b87551d4e3c8434d821701b1052e0e58291010a3124637814b0ce10aa62fd8b5c83972f2c02c829305f235e425d8fd50fe637c481681b3039636940c6827923ba3e841568130839735e425d8fd50fe637c4331902d036613c402c80a5062e22043fd884318420b9c01786910cd22e042ed81cb04f2161428286391acd072e2ed8df1205a06cc2788059014a0c6422a8bb1175a072c8ee8fa1055204c4688835502b2064c7bb42f985262f2c7a182f906063d0c25d8fd5187a1fcc6f8902d031a09e40e391dd05a2)) (q (ReplayFast.packedGroup 6 0xb621acc1a11d6d0d5e2fe81a9091a00547d79074858737341618e071ba10d3e3d0843c802b17f43bc8014858743d4161434da11609740f78ace858731fc2998daf1e8637446a28c310bf2009c78180530fee1fc41a682c319e50d3609c806b1e5e046a133c01d04cd0d2e17482eb18c50d2653c82f706833c6c91043359b8e0cce00f8db686530b94194428d8bf248ea02ac2eb0c9a0c7c2818abb108238144828e591ad2452c34a828d2212015422b8f94864b0bac192433190120a42193c03105d63afc87d432585ee29e2191c2cb05fa2b4a12fc7ab15ae097c56e431b8062025a189d1d50f321d3c0a742b9916a007415c427f84fe3b32187c30b23410be60c8923685b3007c6e142d195f20b261ae91c0858f06840a88f7085731ba415c42678022099a11cc35b0471093e310824e857f14dc18d42b98dbe45e2156c0371f610a8e1ec8b888523020c1c6428b96a618aa105c20b03ed09b62fd826c8503035454640378cd219d43c0803684eb04c469f4039a00a1cdc8574037806e0bec01c426d82b215ca01cc4e90cae1a3401c84e90cae09d40a74039806e189c310803904d909d601b84e90516418a136cbc71e51099e28c812f825e155212ec123245e325a0dcc1b9195a34e40da8d0e8373048c64a81b9192108de62b8b41199108b65498a970f4a2a52109cda101223212103cab5155a0d34558407388d601ca101c53d022907ee6d185dd1b5107ce8db906b0b960a7a0f5c46b08ce1aba01fc7910bee1f7201bc03f006e0c545ed8045154d079e5448d0a837b36dc68b882519d506362359060807f063401f408f8fde023a0c6c037007230a40de84e90cd219d401b8039154e39a45e38ceb0a6606348628db70c4a187c7948203196a01446f6907105a2345a0e6c2ff09ca10248be8013095505fe7aa8cfa806f05fc01b41298bc6177c6de4037806e00fe01c8dae806f480c01f81cd0072035465a8bcb0262360417f8657025200dc63c82e703ce0b3c18b8dc305ba1ad459c860b23d904a60988d8105fe3d0c0c6819518f236440f782e7037e297a01fc6690cea1adc19782f51e2e04a47d5860b04a63834355850523663e5c3a887ff0ede18cc01f901683cf00bc7ea82cf0fe6370c6f890c7036606d40df8d17223236da0f1c02f1d3609b428e8f1c839b3e7c01c81cd1e8631e46c98bcb007217ec27491b503521e0492084ef0b5215dc0f182e71946336c6bf83411a0d078e86a8db71a2e2d9c46f41bd807231e201fc03f0a563a920abc159212d043e0ed82368133081c164403991ee00e404c831300862f6a07ec6270ddd0266087801f0072026431480bfa1b231b204cc65704f100e6087801f09d2055c04c858b0406311c0f184e90b16080c01c8c468133055c087801f013231a40f38ca48133195c274810f02ae06f407e81cf003e0c045b9905303ce32dc05f809883cf195c782409997ee325c6498cbd191e04e42398098817f043c0ab80fd0602007c84a80bf197106f60ab810f1bce007c623817f8a1213a432b833f05fe2ce412c8f63066e07ec0bf4157813e043c0ab81bd01fa078e0ce832301ae387455341bd81fa00e601c91e482af13a432b81cf003e06f408d82cb013e055c0f780d714ba048c6e34157803e371c0de92410bf6007c087815701fa2a9c2eb869b0d0612b20dec4e90cae073c087801f037a379c63e41bd803e043c0de82e5065231fa0dec01f021e059c091809f03de379c04f80d505fe297a0b3cf3718fd057618091a282af06040d38bef18aa059c6274123837e08b2087c15d003e32e402c84fd03ce048c0ab85fb1e8600f40ae81e3003e195c0f581bd015a06a413c8fa5021e2ea20f5c4e9049a0bec57c86e523460c5c35280a5107e07cc40082a50b0e16243fa828101222ea488941e7831a05740ab81e30246007c7a181e71b35052e5a0814a83cf02dc0f381e985ce16b20f3c0910bf613bc02c87f31be2007c6e38fa11a4106f6172915282bb048c7e281578246078c0ae81bd03d2095400f8f431a6e32ac0c68d9900b206fc7f38801100a206c41481571a1a3f94670818903ce084c1728b731b41055e5d486690cea408c0ab8ce083d306f40ae81e3024613a400f86571e86356c65582e700b22ce47a18d371b42073c6cc81e903ce201467088291fca13e468641bd9f4e048c0ae81e3003e13a4101858b0aee195c0e78f431a6e356c6cc8d0d005e0b9c0c281b9011e237c3f98ce11bde3fdc06d8fe282bb057401881e3003e2f2c0de81eb11fa325c7c68fce83d707ac0de812302ba2f2c44581950062007c05b80591fc241c466341eb803e35140de801f032a00c40c68cb71fc2347a0dec1bd02bb07ac0f18fd50fe637bc1738031024613a400f8d45226232e4101858b1a42057481180db1fc633ca0f5c01f031a371a091c01f1b0a007c61881eb02460b9c2748657039e2a9c2998e6900a613a400f90c517b22f546a28cf31b8e187c3128f2903ce09720f5c01f03d612e461841eb8bf62d740f5425d840632e2091c01f0246304c7a48baa824712e409181eb803e366a0f4cd371fce36620abc1571ab5079e01681891f323f9a0f1c01f1b0906f67d38bca831f10dc0de412da032053a08dcc312266361207ec01f18fd02de00f8cb8812b068c0a9804b09c6150492185fb05b223541068770803f) (ReplayFast.packedGroup 6 0x40368129066a06ac04e80d9015e31d41478c58815f0cd4094806d000206ac04e801f09e604c460e85df06d502760d5800100da04a404e921b15220e043bc85fd091a1f6c8c4801520ea1c2c85481a9016a1e84564843d05ee043409983ef047e09142988e49015e491205ac01f1db60cfc165820716820a0204ec1ab000201b4094833501a6027405a8c2318ea344c658918b1e0502d60d485fd0ef2123412088cb0fb611ac0fb409d81a613cc1ab8c2318ea32c478187f31be2407c7614039908622cc6f88054800302d487380b503560cd4279806d0252007c01c802502c2143444a881b00022e8404e81ed18a6316481181b9189907b600f8ba109e6143444a87f5004a0bac046874d03730e8402d803d049a0bdc82480230f123aaa04ec01f1742009414d400181aa06e40bf8001188a316404e80f718e50006175800082ff067c2c581ec82c3177c0984039816a06ac03681290072007c63582eb03520bdc5578b4101d3222c66f4039816a06ac0368129007102ee17590448073007c01c400189e614344498df1112a1fd45c090450002332c7f38c8c80732c845d080391b2d02d607491f701d206ac0368129066a13cc05a80bb0262177c88888950fea31bc5cc90a31a0102ee05a826d09e6162c0b089a9135604c42ef9111112a225c4498e97108602ec0fd8b2f1656318463983770cbe482c08f817e83f72e0484191268177067c1368aaf14f2016c28480bb015e090a0b0c0b5033e162c13684f321063d4c20392550262177c5c0903318e6378c32f40bb81762b3c18b9042816b030c49189251f8a486c0b08d6118ea344c6d58fd50afa02d20b0c1a90bfa1de4246801511321f6c099834e81d3480c0d5806d02520cd413681fb004a035453c81b902c2162c0cf8f531d86101c8408a7f01da03a40fa83c9088a119c1ff8efd0686219c67e86f1120245c454a41b983de06e453540f781ee3b0a0fdc26d003e13cc12e81fb0bfa31ac1408ca91fa2342a140c779057e337a136c2e905d6318212ec4f304ba07ee63a8d6103f62e6212ec58b03521de42468015046f420c144417f8af2496a01cc15902fe0aec01c807c835701b41bf40f7a1ee4202036c06d06e204a455381030356330407b90e7035601b407b8335020604a411b85df0c623c6c2fc8afa846f3cdc64c41ab83560b6403641ab866a040c03680f70bf23cdc27581ab0bbe06fc56881ef03ab162c0ce8b7083573cdc09840f780da03dc00f8335035631ec279803106cd06ae036810301ee29f419a812903560bac1a441ab8bf20d8c14040f780da03dc081812f803e32d207bc06d01ee04bc6ae81ab064a12f45f941ab873e04be07b806d066a0b64246877906da17f43ed90a9002a06a401e81591cda1cdc0d9846b215e0a9415d835b003e13cc24b82eb0062022c8208d170fe60c5c88d866080bf064c798823f1d5a08c201ccf3103aa05642fd8b21007a088c779824d0576008c02f8039025d05fe0ac85fb1642392c15d823081ef01b419a810302520d0407b82c3054606a4033815904ba0d3453c8aaf153a2b3c74f822315c606ac11b826d1cce2b840bf80f518a106ae1ef81f901e23fc409e818d0fce06ac575434d84ba056400f80bd19de31ea136c5fb035239b474f85a70a6a0e9c21e840520d639c41364329957a2ae42d98ac4817b3fc429b80bc858700543bc9075035207e40ac85370ab218c478d813315422bdc57f8ac10a4a2bba12ec1c71a5903de12e80f705470ba41758c6481ef3b0c12e8fe502b2064c0b081f9080e2f2c07b8a5704460a8a07bc6190c62322c67d8aa101ee05da151cab515322acc1ef844708f23da41ff428982660df212ec0150ef2064c0b081f902b23f943188f1b02662bfc5508ac105462bba0f6c34d1da901b66e6838b072a07b4036833504ba352c61b918510021fd47818289190909761ca81ed00da04a4161825d09d6434a12ec335072a07b4081806d065207bc12e8a6a865304a41ca81ed0586040c19482e52102101c6fe8779033e3b0c074843f08b607d2194c335072a07b46a281bf06510d3670b91af08990ca663f827f186107b619a8129072a0e2c1ba81ed065200f408190e9033a09740f78f15069907b61c18d4503da31fa1c1c2eb18fd0dd6081838306e907b68988dae80cb0f0c1e0806503d90e561ca81291ba20ea41d58eed18fd0eae165863102363c6c56d43a9810e0e7e6ae8356872b0e546e842bb857617f40c9858b03a247d424381d51cd90e56081839519710e5e5b2817c872b17f479b8c7f006243ec3f98df10352123473691991b5d02de05b8cb2813b0274883438d803e364a097c575025e15ca161c06d02360b2c31882c28717040c65c4331892e0cc47b54387830642d21c2c4970662475a1c1c6311e362f2c6a282fd15120ba40df81ef159904be28a812e8703007c635437f8252366a1bec40708790dde4d589a9166d0d066ae834086eb29f41a042c39e3629ca094c12905860dc600f8dbe835721c483741299e860b0c094801f06e230a409881ab15120dce00f81bc86e30abc094cf4302510d6e00f8c7882530b0c19a835b0252322c06c85f9151a0d8e2ef8c5e82530b0c1ad801f01b20cd42798363026230b4094836b804e2e021b3cb810bbe35421b1c131051f177c1474361859629d21adc2c31c0e)))) (q (q (ReplayFast.packedGroup 6 0x1fcc7ef805d1b9103262fd81591e6e0324006405d8366017434b915a819306a402a8f1b20ea1234036851d047e311c63b8c631dc240ba05fc5fb03520034761822300aa162c331840715161de411b8ea8817b17ec15f8fe3169602ee00e90b680ff125c3318037190232ec6918cf51b620204018809101ba05f402c87f700fe1f9205bc64f0ca21bf428f918281530bac01c808a813b37cc6b4405f8d82003202ac6c7006e1b1201cc7fb00721fca026c34b05ce35ba006cb490019005605b8d9b1b5e2f2c0b08dce801b3d0c79b800d015e00341b88015071a003200ac01506b6003200ac00d05d602443fb887b0ff61a8400f8bc3178e06a457385ad05ee00544458aaf168233aa006cd851e6e003200ac2f70352162c911840705f242f41108665044e086a006c00d002a0da465d4015801a015400a87a305d606a402f8cb90bf6056408180c31f8e01346708d0d1b32076477c405f835217ec0ac8ff11696223c21480c917d232ac64f861900d901561f98c46809b030c11e400d801a01346408d9d1b6213f402a8cf51cd62d0480987f31be239646e9866305a901560268c8117ba19d4006809f02b203c4087852d034206ac789805505ce07546b784051e3101560268c811b3a36c4006852d0cea2f740ac81a103563c4c27e809103161fcc16a8dd2809b31fc0548015001a17d40ac806705d606a402687551d3a134c735805f1682015452b405f813e338467381cf012213f416b404d85d6017c05d802d009a1fcc75c823f1be213240d981d7205a48d202fc2eb013e3384673805f013902a600685f50b5e05640fc806701e2223c05e834b153a2b942f3813c801b0564082800d190236746e48db119ea02a40a58d22815336c45ee86750b16064c0e891ab1d8642040d98011003a40b440087f501223f541728d6f04420e6c8fa82231ed90036082809f02b2005400680bf024a050c62a8c6d18fa31dc06e85fb0352071c77c82451d3e11748358147009a1d547cd851d0a6a14a40a88035166a2ccc78980a9153a03d457084131e320e9a054c059092e020c90b82f718c640bc43b8df10fc20acc054415182b2091463e87a311762abc1948317242e45348658ed0828f0d2c01e824d0415050e5a081a914ad04966788c4f19c2339c663812505d617ec0d48497028e01b205fc00d020a05640c88143017e06441758a4914f2295c07a8a7b084a17ec1224143813e313c67082eb039e162c3318142809b01342168429153a2abc07a8ae0809b2a8c5748ac301ea1094578400d820a056400a80670bf60134006875503523e6c28e815100aa31546368c7d18ee125c01a81c700b240d4816866b213901563ab82eb01762d043fd8a99157a2abc42187b5156a0d4c1aa8223082a0c741f18aa915660154200415199e2313c6708ce7198e0bac24b8177028f01643359034801b17ec04181a9024a051c62a8c6d18fa31dc06e81c70afa125c01a8059205a40d4400864b1d2e206c43c800d02da091c1fe82e11e320b945738c62828f1e8c1758b41157a2b0c557842d031e2ad40c687af1589049604f8c4f19c2339c04e82eb00bf0e5c0e7404d820a04943aa804d18da051c670404d8bf6064c2c585a909a6050c63f81930b1607442fd85a70a5215542d484d302b20bac05d87fb108615cc02f82230099050e6278ce705d605f42038317151504960828125028631b40a3cd8f01761fcc6f891991d85050e092803518fe064c2fd82eb00da3ae432590bd1e35049604f8c4f013a0bac15081ce820b00543d180c9807605640a3409d989e338466c8619064d005600a82d90371005600a80c9013900560b891b503b63d0c00a405590c2204c0a1403f803e33aa00ac1b906e206e416c81b9003e31e40dc801f02e205447e3801519be2e745cd8b9f195202ec3fd87f3108622cc6f880551b2a14143c887730f2e21d40928663007d00560b885f502b2123477985852152005408281a90586456c39b8793007a0784857403f853e00fa0a8c15103b702bc0dc4151837205c400f828d1b8a007c0a880f10b5e07e403385f518f60bac05e8ae50bd22a720dccf37037246d40b841b99b0a31fc0dc81710bea3f1c0ed8dd51bae36d465e82eb1e86062c6d041db9b9e37342468cb91b5e0c7c32680591cb2416440087831d2e2d143ed41d585ca0bac17386e519ea35bc8fa82c6839f33dc6738c8f031633820dcc1710cc607540dc8875039e08642d08be683ab05c47e38d8d1baa36d46428cbd05d63d0c27e82d7042500fe0ed85f5046a14140f984870e6e00fa0dcc6630bea08d42828791165a1234354829f1cda00fc32381db0e6e1bb486141ab874a080a0d2c02f0d6105c65a4800082df0b447d6416185ce062a099c4eb03a904a60578d84813b06940ab4001813a0004057410d85da1c0a082c4cd02dd02be00f8d80813b00046c2406d820a0242000c12900da00046d2404da17a08da000c06d02520cd4000809d009a02bc0868d3d1846452454480411a262094672410d821a444444a85df09e60bf43bc801b0bf215dc50f8a2115fa2b943368858821b302c8738d2f05560ba419140b58bf205c2057c12900da02740268d37151234348738d5b05d206c48a482fd008233840c18aae809b027403681291b5217f43bc848d0fb613ac15881a705fa01343d090b8813b) (q (ReplayFast.packedGroup 6 0xad47ea82e70ff61fcc4218df1007d03860ca8d2a818303040708031004a007c27b80f52386061400f8003032a345a07ac00309d2041491940e9832a340a060c0c10005038601280e11792000c274802f003e13dc08280972386061407440978256025a074c0030256065468540e1801e000c80d8150804b009409840b7803e017600180371b810096007812b1d920032001c00306e100860da8fde8007007c0ab800f163632d40ac84f700060bac01080b7006230ec5c087fb0fe6210c6f880e1059e00fc2ef800f013e021c1a3801501aa009400f9251007a2f1c6db805d1b8503860078347002a04c205bc02102b2000c007812b003e03a41a382eb09ee003c00a8131003e04ac5cf8b9b174200f404f808701aa00940168ea117020b3c01c85df1b2e36546c8805d843e21d2010c02102b2055c018800305d6003c1a3801502620b3c00f828d1b8500fe18f8d69040a0d4a010c15902ae00c400182eb001e0d1c00a8131059e30ec3fd86a1003e3c6c5e28bc1024a33ac02e80b70295000e057800f01c2042c00782c1007a056400f84f702560bbc8588e8b007e1c5c33280211e560c5c1fe80f50262000c85e8d1681eb003c85882ef007a0b047458717025600fc3328021065609347e686e1019e41243f140e1825639ec0ac80e102c204c400f80f5006216b40a38db681eb007c0958d5901ea36420a3c2ed028d03860b0813102ce007c07080310b5a4944176817324660b12070c01f025635646ca802f05da05cc0704167803e04ac6c98bfb0b59058600f812b0676364a0acc35b2406003a0abc12b071905460958380829719cc27b88cf0d421ff444b908f011a07fc28641478bbe0b12095cf43001d030600f800f203631e2015c785025d003e06090eb003e364c0a590eb001e055c78187f70fe21fcc6f887fb10860bac0a3834702a2034c00f8cb5167a0c7c6e086631e5e2dd45e5812b005604c20abc14706b505460a390eb001e007c0a58c7905d6009c78187f5112a14cc0a88db7172e44446e190750261054629984e30a0e16142f690071dde41e43aa81810c963ac20a3d0f5028d00ae155913f08da00ac27b80511e12296c162414b803e30a41b8814b21d6003c1a38147008a007c32e830122ee0a0c829908b1c7a06f4098414ba1d6003c00f8675028e3d2432e8bc7179631e459283170399051e875838c82870d1c8998360813b43840da809c8283062418d413d862e1b5a097c6c1000101ee35d87750d0e17e434591eb2312168c303807a824b3c6c33b410f89d6069c82f410d8cba2be432282ac801f02bc00780c080ef031c03b40ab81563b8a07ac5df0219028e0c280a2801f003c760800f011603d400f8ca881eb007c0288f41026244e46c881e71dd2331466f408b808a43ba007c01f1b26003c045808509c60a5c734810f06e604c2045c01f1b260d6c00f800f01ea04c465a801f006e36fc092808b0257007c76687f307da36da092c4f7003e16142f68eef03023d648af87f50366225443a92591b85022e176808a81eb04bc00f803702560b94092917f1a320cbc33182dd16ea00740098db9038203d2092c53309c60504176832f0cc641dc0928b8b034608ca095c4f71d9a1fcc6f88f0922fe138c00f81412079049617682e5065e41dc66b8d65048637b4681410f8b160a62007c00f071904163ba86bb061d038616280978bc6365a01fcf4f23363a2a007c0e106b6007c00781051b8204c400f8027090639a401f8189012e2f1c6218dc2820b04c400f8dc1003e058c6df400f8a66031c19684e30956003c0098dff09b2412a070c0e1020a007c2718533200e1e046df4105803e0d6c6e08f2f0c9a009c2718533200e1d545378eb881c30d6c00f80e1196a0ccc0288105227204c2082cf2f22fe007c68b90d710021fd482d8bca81c3007c65a835b003e014419980e1026241c47348cea81eb37b467640e1803e36fc8bf801f2482345c6f68cea81933b0c840832b025607d2061c1eb0415030600f8c28817f0bd432e804b0c522be475a835f1e9d02f60608f9c811741dc5e5406984c2137c034407f85ea09ba036c68d0eee015202fca6905fe1974100840705c200741288253068a469c1e483b708ce1d7445a84d10efa484c346404da0123a646b4400b849a40c401e841100160e3c8fa8fac802b3d0c006c00d015e3614006c015001a015402f804d0d81017e01b805e809b093401e80ad16be4124351804c80bf13a43ba85fd015a0c448da910f05622b243d085890b0e47143ec87252225013619c81a90bfa1de424687d90e4a08247364015802a030c0364015802a0e3400a804d1e6e0d6a026c05f002a0134006916709d201543d185fd0eea46b40f481f90b5a3fc4018808b0fe637c43fd8843003e32d45e28dc11a2e33ac1628d69063e3dcc7e881c3038a452c153918680bf013402f4015809a00540b3404d809a0e346cd804d809a01b600681a902ae015202ec2eb02ed0136026803706e202fc33180bd0bf606a4026801f1e6e00dc0fc806718f2007c0188d1d21f601b43f987f70c3218546f88def101a327466b8d0316820374251810101fe0f640708f6f0725013679b8037009a02fc02e404d86960134640405d8cc602f42fd8159035200dc79b800d0192320465d8d2319ea36c403f8031012213f402c81871fa2) (ReplayFast.packedGroup 6 0x17b40cf8eee805300a4282822f022100a60be8335005203dc04380370222027c0df80b501a205240f7815b0302061419c81c3230a200408c87f520b606e20adc1af1495052629d8049013e052207bc17d005202d407b832902b607ec11981a7005a0624028832c82b714040ad81c503ea06147c1415b83123a847c187f31bde0c42090c26f010e138c2998f2f0956042c00882ed033e46540ad8421024103de04f80f6816b3d0c08840298222027c7a1802906460172014c11109c63d0c04f8029008a066c0f78329016a035c8648356816b022c088407b82b204c40c8823302f207d2014cf43013e07cc15382d3055a08dc0148139230a200440187f11e5e01ac05a82ab069601ea1adcfa11002223c3fa905b021906665a58ff1083a3fea088c20b02a200dc1ad8111064a0054553411186b604441128fe5154d0526743814903310d7e7f28225806205f40bfcfe103a1046629b804704aa03c404f83a102fe06bc0f783290232298c53082670e0a29941128398824f0cec093435b80ba44dc08843578596000c52e4111806e01e4088435389d6481209ec275031e03740c18a528223061c105829f069a04f400a817d02a23a843f98df1006201647f0902d20e207440d983350b1614142f688750cc60154088413d869a43b419d817d02a23a843f98df100623f846fa813d03a1044602c84fd1be222048168df503660c5c088434f81ba060c86e434da40601720bcc0dd030605e21a5c2a7046e206c81180c905450ca66948328811f0b9c047826882df027c0b743499e36082a1a1c1a121210d0647e81d4829f162c0a7433984e2301a199d0e702190cbe19786632096182c706432d91c613047ef432b82c23f840e242b583aa0ac415a825d041200e408441458cba0bfc2038201028a3882092c2ad0062049218ec151179639640178f98860b396418e8d6882df012c314816e85c30c7c47e8304832f0bc42039083032e137c81c82e100260caa064c0c90dad0cae17880e5210643e42058197080e137c2c9832b155645d417083cf1f910c6e7f081cc85df3d44177831a864f2a240c84143864e0ab2066c0670285017e88a805e80ef033403b425184a23f32096c4e5025907fe73287990e9e168a0f3c24f03c2079c0ff80a8861f2d04044426186f2137c13041258256049418780a905050ca6091823482bf014447a833503a2057c3f9432785060cec11340cf819e0302192c20b06760a22191ce13202a414a18ec1b5031d0c6e332824d23dd046e15587ec801740c4206800a8007000c08d43118006478a187c00316150c1e0018dd28607000c6e742fd80062c4217cc00316d10b660018bdc85af000c64142d580062f32168c003179d0b3e0018bbc8593000c5dd42c780063522162c00316ad0b0e0018bde857f000c5dc42bb80062e3215ac00316ed0ace0018b908563000c5bd42ad80062fba153c00318b90a8e0018c548543000c642429f800633ca14dc00317c10a5e0018bd08527000c5be428f80061792144c0031b990a0e0018c328503000c6b7427d800636c2137c0031b9109b60018dd484bb000c6a3424f800633d2122c0031b0d090600184be847f000c6bb423d8006362211bc00318f908d60018d428467000c61742278006307a111c003174508860018ba6843f000c6ce421b8006363a10cc0031b31084e0018da08417000c6cd4209800634da103c00319c108160018ba48407000c5d441ff80062d620fdc00319e107de0018cf683eb000c5fe41f38006313a0f6c00319f107ae0018b5a83d3000c66741e780062d520f0c00319b9076e0018d9e83b3000c6e541d7800630d20eac0031a6907460018d20839f000c6a541cd800634320e2c003198d070e0018d22837b000c69241b9800634120d3c0031a3d064e0018d268323000c602418f800634520c6c0031a11061e0018c3082fb000c6a24173800637420b8c00317b105b60018db282cf000c6d641618006339a0acc0031849055e0018d6282a3000c6d7414b800635f20a3c003177d05060018db48263000c606412b80063062092c003161d04360018d5a8217000c6b541058006355a07ac0031ae503a60018c128183000c69840b78006336205ac00318c502be0018d708147000c5c94097800631b203dc00318d101760018c7e807f000c59a401f800632e2007c3fd062e01fa006c003002a34d2001c0b702b2055c018803f003e003c1a3801509ea04c40018db70bbe383c8e18d1703123f94675400382b200fc00f8bc7001e0d1c00a8131000613a400681570cd219d428385850ed209cc0a780a30cb216ec833400d803e003465a403f801e00fc06280ae807f0034653800d001e04ac1818cb4801b007c006805c804b413c02a400d801a000c274800f004a00f404f86690cea00dc8188af905f6093408682c906ba09f412783451692106c1e680b500a90036012800f1116025c01f80030cd219d42748025060e01ec006801f014733ac0a08dc2812f003400f80030cd219d42748025060e01ec04b803f001e13dc095850d112a028c3fa8ea101823f9468540c1803e04ac66f403f801e000c80d829300490036098812b001e003477f8025816e0304012815901d200fc05740e982b203d40608025003e000c082809d01d1041600f8d5481eb05640608025003e04ac5e48d75007f))) (q (q (ReplayFast.packedGroup 6 0x11c0bc804b0146001c05b83470906435c40288b100a20a3407a8b09018249040a9828100160cec1ad404b866a007402f90d710021fd40e3817911ea0d1c24185031f063b340c0818505ca012c29984e300b21e0415485ab05262d1a02cc3470906001c16c824f00160972025c8f5000e012c12e8127043d012e14f924102f9011e003829f013e011c0258065010e02540688118808f0cd402b801d02f21a4404f80590a6e017c86b88011036011c1fe83a105ee47840d7843904723bd202fc05703a1011e02381c70afa29540b480db0302473202cc503000e020c0e281eb058a081c86b81c70afa125c40f827f10120a447c1889103d20b9412781810c9617ec7d291fc80af474c02b801d004e05e4003809f032a03240f34057800e066414f4021800e0a7a00ec01d0262021c04f80d1004204ac00381f5032e07bc0d78338803b00840958df7000e07d417e8057044e002e29d815306b20bc40d081ab003a039c07181151e26464c1ce800a80af0084095800703ea021c2509241028500860108087013e0d1c0698007049207d2010c347000e07d41198179010e04c48eb88010fea00840928283044e428c0a48190804305e411991d710021fd4348809f000e07d428580210322207c7348226804319746fb800703ea0bf401082270a7604b44774021868e1a4404f9013001f06040a2400b84a20f42003c0690042001c0bc800b001e0b9c02b81890639015e104818b04e9003e0058179000e0d1c010800300d200b4078809f021a030415982bb013a02a40dc805f0501002e03480070042002c40087f5001e0424104400f9d0a002e126800702f201ac0168e051cb2013c00782c9057e05640a382cf007a02a4011800b0169003e0bc80071cb201a41828274800f000c181800700d205f2003c129000e3a843f98def1be2140c02b8059031e06d41a7800f014d0166016817e80af3a843f98df10a06080418b903f014e37d406f8166800f0084105806b1d421fec35087f7014a016405f807f000e20340c4802d00ae1854251824101fe0404442813b22b9015e0358ea10ff61a840528059017e125c3fe82910fee21ec01684a50a3e001c28187f31be244b44548def03120904441885d1c66153402b90470e8203840508e3702ca17042c1405780d63a843fb887b014a01641208887116e220c46088890ff61a8405f84970ffa0a4401684a50a3e01fc32687f910521fcc6f888b303120084047805900ae140c6f8912d01061b3c36686d30e8a047c31f828f0d320c84050885b02760842047c503011e0386053903f036a160a05fc0a500b209f2052d0ed0a063a843f98df1014a1fec350806b004201fc047c317030e04a45e5803d05820bba03fc64d05da1864339406b80d604a4028807f0fe637c400181e480ff01ac0348ecd1d420d02035c06b0042082a035c06902fa014475087f31be237bc262806b000601fc28180e1060d01fe76f8f09062e06cc13081d080d7125c0288069005a020c03f82ed11ea3a0c30c87fb0fe61fdc41787f1101a05f40c4813900d603cc12b407f80d205f4001830300a23a843f98df11bde131425c85031dbe0c5c5e58dfd031d00860108059011e3d0c0ac402180d205f405f8503011e01fc0108f43032a0642010c189005a008205fc08f00063d0c0eb408f800601a40168051017e04840af8189027205bc057823d0556023a0b7c0bf025201a405f815f02720484028802d1c0a200c3f8913300d5057e00182c703aa140c1704121817e01fc001816e817f01a40be8e8500060c0c0348087013e019c068807f0a063b7c18b85031e120d1c24180670cba0bd405f8fab04a20074009825306f63e2c0be91850242139429990070cf647e2090c1b30006027c14b81a7065102d60018307063e37d46df407f80d205f47a18187013e01a47a18ea10fe637bc6f8818900a2461426281d1016a0482034c003060608bc0fd8317063e05c409480691796012c7a881bb051501a6281815b045e085c3f98df11e1206cc0fd831f02520c5c034807f0512056c117813502bd01fe0fd831f025205c42418503045e0c5c001815b00a200b4041809f0cba0bd403f8fab02f60ff400e82470026094c3f98f8b1be237bc78481b3034e2d040e880dd1eb6131c3f041a7834e3ea429c86ef18121544285422f841607ec1178179063e0c5c0ad8051005a020c24b817b02521fcc17a8fab0cba091c3f080dd220a0742117c15b00a200b40018289064a0c0c5a1812883f7056c028802d03f605e4117823716860c94094423783f60a22117c15b02f2140c76f88010fea085e01682170111083e08881da83f700dc181815b0a063b7c40087f502f700b42fd817a83cb381418141a78db21b9c20882b882f713bc187417980060c0a0adc1871d92005207bca9b1cb1030e00a81d681570c1c231827c813308d40ec912902cd00a61858489018e03147c7924d066e3e0400e801321360d0c166400382223eec0888533005217ec04c809f000601240a98e23041e2d2c0e084d709be0074133856f03ca393c3e480c28007026407b81111e86056c0bd853309c6021c014809f16da06a43bf876d0ef23d2c2c387710156034c02a800306c102ae055815b85fa0be414b8ded03d503de02e8029055e044204cc11122fe00a203ec11700fa0e7404c40b58b22) (ReplayFast.packedGroup 6 0x88411180810c2600ac131835106aa0c5c2398bb70366130c7d1402b83b608841118101043643f43a0831880430bfc19b865d00b600f412690490cce008c8a0803104f203ac07e401f9e86082c0018b1b018a2d240e98054803b43ec0fe821e8037000c0628128801f003c1538b4103d1003e00782a3030607ca007cb41030a0712006c78509fe17842df40038006007a005c1bd08c6063a004c24f02c200dc23181f6800f058c181400585d6001a001c00b000a05e400185850bda002401781b121ce3bbc0868a672406089a002c003005e00240bc864d0a0617b427590e717960ba40d8801c8007001400192030465000e002800303b2439c0048005005e299c08540098012001419a40098252002c873802f02a2003400d802100163ba430c829f001e089c01585ed0b0a00240bc8033118e482a019c00b02f2140c6f88f4105e608247849011036607340ce8ad4805700cc017861900160b9412d810f04122a247bf81cc80430034007802102a1006e006800f02a2006c010c0e90972043200dc00d001e17b40058ee909d605e401781b11dae3d0474e851d0eaa008400d829f044e202c11d401b805e193400d40218c9a082400dc87d205d003e674800a801b022c005400989d61d548a740058042003c0068005005e19340048785068e16bc0274005800a0174094913d0035003601a801b00160104006853b220606b401c400d8036002c02080350a0216bc01780030106027c0d68e13005603e401c80cb001a08f40c6823f0c9a15f424b8859115e2c241468d8c807313ac807812a806b006c0028035226e09da01ac021068e006c0178003000a0b5c15680971fca00541518047054d008689b801a803b00bc30c84970106415428e86731c2a40ba00dc00b240600bc01c84970016007414f8501000600d400d81d702621934265832680370a7c005801d0006006c16391851002206c81182288037006c00e817c803700bc326829f0072125c00e800b0a02020c8c284b90996200442c85770612006c0108a89032500868c28807116600bc0108317048604f201ac00b003a027c06b8353003a00e4005802f0006010c01a81d7026204ac07481bf009900d60058043003a0a7c01c803500060144025823d058e02bc09c811b2309012e028800b008600bc01c84970c9a40d402b818d14ce06e201cc01d001600bc04f80590072019c06b8129020e083c02f8a67039a043402190288073016400e800b053e16bc032820f041208fc18f80390096084c09981cc80b3007400585af00b20194674822680cb027c7a1819b00f5016614f800b003a01648c2880121ea206c811823a80b3022c104401d801600747a0812880573cdc7a0812a803b0d1c01786690b5e000c02b80590056007202fc02f14ce002c2be8331066500760178347120a235c404801c80b300bc001834700ae002c06181bd21ae200474b887921ce02bc1748ae721ea076a02bca890015013e0018669025d012e06e8386808f15f41c2403b89be196432d86790c2100e68eb831f007100be005802f051213b40018255013e00ec0d883010cba3f5c04d8a6d0026035c16e8f33068a0ee432e83011fae004c16e8d6d02ba1e0412c8e41221e474201dc1b1061a13b4563809b00263eac1b291a2805f2f2c8738005005e321a01cc8051162201c45985030f0a17840df92491e8900c637586db0c420772017c005213e0962010c64d1e89007618f8f6b1ad23f2c0c880150245005e13a84b90411003e00280031911002e002805c8013014418f9058800b0024002800b0042082c2f68585035e3bba004c0051c51001e046882d1eb90016010888b000a00848528f43000e08240048274800f0084003815100130014852835e800f3d0c0108fe5000e0024017831b0435002600280cf021a055c88e81b8800f00840aa8f791fc500160048005008e1284088800703ee078405b82e703160582004c015008e3f9411284a1022205b40a58275013a345a002c015000a011c01884a10222001c04f800903ee07a40f0816101ee003c195400982aa00540028087013e035417d803d000a011c2508111013e197400e824d002e3f6c03a4005802a0014025804709420ad4004812901221fcc6f8818b016a0afc1678038801300c400482e705d602740e191cf050100260a582451fc20bb40c691cf0209001602384a10222019c0618047000a0024250811105d60c1a004c047094204446c54005808e12840888d4f008e00140258031094204446e08bcb1fc2473c6954005808e128408880050c32376a002c04b02aa00ec02384a10222013c02b809102ee09ac3fd87f30a3a002441780050722045c0728d2a80af011c2508111058d013e02384a102220a946a7804b02aa00ec02384a1022202440bb87fb0fe614744178df11c7208c400c804f0226045c7df818103c6002402b8df5062e2cec20d82da80af36ec8cf8d1a8097011c25081110062001c0f381f6808f001c0238f43040d011e04f8087002a0354105815500760874740853b002e01f200ecaf9049a0d74011829d0689002e00e8007010e027c19a805f21ae20043fa800b01a6012c02382491faa0782023c05f066a021c04f800b01a6071c023805703de0d5a025c087013e002c069805f008e015c00380b7049207bc06081af04e1002e19a801d00be)) (q (ReplayFast.packedGroup 6 0x3b425880210c1e0b6414d802d007d001e0038017001a17ec0118533000600043d1800b000a167c0d88037152e2a5411687a90e4a2a14255842b07ea010c0148013082e002416d4007802e00342fd80230a66001c00180010f4600148ea83130f4238647329161150e0b7c1718019006a024c01b400d800e000c00087a3002e00340ff85330045003600b8023002a05c400b800300021e8c0058eef0036161c0138001000a14cc34d88d5041a1dc4006913315be2b643d7825e8037000400b80030082001c1c482c3009e0b5410287850a662bd457980fb1589005600b800300021e8c0058005036206a401b8025152e2a3454a87af085e2a12003c0170046005c00180010f46002c00a8005009a009a001c0170082082c271803300021e8c33180450056006a000c0170006009c00e801f000e073c150805504da00548bf82eb000237640c980470015001e00b802f002a001c00e84e3057a00be001817c803f000c00e82af02f9007600b80228007000c002801d03f2082c87a8036800700740fc820b0a66138c00b81731eea000c003401d802e010200dc03d00e61ffc01c40179692005c2fc802a802f05c400b8027003e017402485870b122d24056803b0f020a1c2d3869b0a3a007402b805105ce006a00ec0170f02169c28e869b0092082c2c5801f00ba2d0400e4017803e017400280490b1600c40c085990b2e012c10590130fe637bc7cd8017005e12e40b39023031d012e02485870b122d24056901704b10126024800582b60012024c0490a6601e2024cb49209e00aa017c04b00a5000e001802e80530ed41df8028806f019c01b400d80ce0032010c19f004100ee269803a8007135c001400f8092003a02bc049040d015602481ec80a701240b04051809202da027c0490589013603390f51e5e00dc0664005800a05f2024c151009205f40258e690415012e25c8004809301241059241008101260d180490a8217ec5a58ff103823e2405d40238082082a001c023000500860108002808f072c001404584f6000a003c007025d000600380008087001c40b40418006001c081403d913a000a01cc8c9000500de00380d8806b02cc00140338a12000a015c00700a900a60038492804f001c094400d800e0b2a005c0070d7d00267918002800f000c00380850012000c062818702a212640298003001600e40e88007002a0cd42be80c5030e00ac013800d053e0374037400d800600a4003400b800600e400380c700562d040054009800600240038015018e00ac01c83030512074419a81510c9a0bb424c822b0017092414f40099796000c003817100ed001e0be800700720742003c007006e00241814007800e000c0158185018a061c01380890fe637bc00591db07fa000c284813f065e0dbc78b400b807a0cd2004c04100061a44015808702c600cc005803508c60d1c2418533188605040218099001a39a4004404389d20a52020c11d000500f600185ed0a0e161476583470906031401e87550a5e2a9a01ec02b006e0a2483b866317962dd4176820b0692240a015c02b00b9002e001800b00733bc40014035806a000a003c02b0512001c0014035828e118c14d40338156000a018c1fd000500be14c8002805b0bac75d402b9d82000a012ca8d0f4e2a5a00ac003026a00540ef85071d9e025c5eb8024802b00547e38bd701de08fa00acfc7002a061a012c1fd0205005601282e7068e17c40fe81030436014c00a4025804a043425c8156804b17c42c28027068e11c43c1802503fa040c10d81db043e13ec32682eb1e063ae43fd87551166085479d402583be17d490e8f21119201c400c80631e3e0cf420a841f029a2fa200acecd0ff61fdc42187f1055644fc134846d026e0052011c33f1d4e02e400c8061219a05d40f8401f800613b401180bd008a0c548c68fc111f6479401284e7003e196c32c8171107a14e2012c18702fa074441e8d830056009428e84aa804b009414f8819066900ae0b89016804b141c1394023800613b415b8aa6803f01b43444005830e000c8fb8005030e000c7a18022800b061c00281f90a6e003c02e818700063d0c00f40238416065458d4021984e162c2038ec31e262a2c058814e803f001428e820b16360076132887e803709940bb401583522fa2002cf43000a000c01b8b1b0415001600f818100363d0c001834d035e067c0028b1b20261fcc6f7801500460074173819f000629a40fe802520460be401081b8804b29a400182970042042a011c1af053d007600f819f03a2000c0628f430036007c1a6800503022c6c12c860f1d36148428f81fd169206bc0cf801520261fcc6f79167092e020481181d905a2007401188570aee0092011c1fd1119007626486550ca6238c0b58869036e48aa00ac003018a005480987f31bde2c6c8b3849701020ac416388fd03d233fc0fe825901ba08d4307857d04563fd408f8e9b02d6194c0e4851f0a421b52002c1af0302000c1028203040e00b400287f321f6069410f8021021900160d78207005a067c0e681db0406000c0628015041208140c0805b1bde408c10c81fd003a087c3fd87f70c9a0bac4668843101a183c002810d007a0bdc126904904960a1401191410746106c0758f131e31001600180c503b6193417588cd002a082400286fb1bde408c10c80dd005a) (ReplayFast.packedGroup 1 0x2e000427180228003005c01180071cea001c00b800d0bf6008c299800300021e8c0058005006e295c007858b0b56009c840877f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27307 : (runProg 6 (evenMask 217) (s27307,get4 s27307 0) p27307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h36 h38 h46 h52 h56 h85 h94 h99 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z783,Z4596,Z783,Z783⟩,⟨(R (R Z1469 u21 21) u30 30),Z6761,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u57 Z2490 57)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3642,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z932,(R Z4846 u8 8),Z932,Z932⟩,⟨(R u94 Z1634 94),(R Z7013 u104 104),(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2795⟩,⟨⟨Z484,Z3879,Z484,Z484⟩,⟨(R u85 Z1131 85),Z5954,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1973 37),Z7310,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z671,Z4256,Z671,Z671⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6336 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2296 37),(R (R (R Z7656 u52 52) u99 99) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u110 (R u94 Z3204 94) 110)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3456,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z810,(R Z4659 u56 56),Z810,Z810⟩,⟨(R u94 Z1535 94),(R (R Z6844 u52 52) u116 116),(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2574⟩,⟨⟨Z317,Z3715,Z317,Z317⟩,⟨(R u91 Z982 91),(R Z5043 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,Z7108,Z1712,Z1712⟩,Z2840⟩,⟨⟨(R u27 Z520 27),(R Z4032 u8 8),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1168,Z6038,Z1168,Z1168⟩,⟨Z2137,(R (R (R Z7373 u52 52) u104 104) u116 116),Z2137,Z2137⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u94 Z709 94),Z4336,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1350 94),(R Z6536 u99 99),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u110 Z2375 110),(R Z7747 u104 104),(R u110 Z2375 110),(R u110 Z2375 110)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z827,(R Z4720 u56 56),Z827,Z827⟩,⟨(R u94 Z1551 94),(R (R Z6880 u52 52) u116 116),(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R Z2619 u52 52)⟩,⟨⟨Z382,Z3784,Z382,Z382⟩,⟨Z1027,(R Z5179 u56 56),Z1027,Z1027⟩,⟨(R u37 Z1879 37),(R (R Z7169 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R Z589 u44 44),Z4100,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1193,(R Z6138 u104 104),Z1193,Z1193⟩,⟨(R u110 Z2161 110),(R (R (R Z7457 u52 52) u99 99) u116 116),(R u110 Z2161 110),(R u110 Z2161 110)⟩,(R u57 Z3111 57)⟩,⟨⟨Z734,(R Z4408 u56 56),Z734,Z734⟩,⟨(R u91 Z1384 91),(R (R (R Z6585 u52 52) u99 99) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2407,(R (R (R Z7792 u52 52) u99 99) u116 116),Z2407,Z2407⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z896,(R Z4771 u8 8),Z896,Z896⟩,⟨(R u91 Z1590 91),Z6949,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u1 Z417 1),Z3840,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5439 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7249 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z618,Z4184,Z618,Z618⟩,⟨Z1235,Z6238,Z1235,Z1235⟩,⟨(R u108 Z2259 108),Z7530,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R (R Z3184 u30 30) u46 46)⟩,⟨⟨Z760,Z4488,Z760,Z760⟩,⟨(R u27 Z1401 27),(R Z6624 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2445,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z790,Z4612,Z790,Z790⟩,⟨(R u94 (R u85 Z1482 85) 94),Z6776,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,(R u121 Z2523 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3660,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z936,(R (R Z4879 u8 8) u56 56),Z936,Z936⟩,⟨(R u94 Z1646 94),(R (R Z7032 u52 52) u116 116),(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2802⟩,⟨⟨Z498,(R Z3980 u8 8),Z498,Z498⟩,⟨(R u94 Z1135 94),(R Z5994 u99 99),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u101 Z2000 101),(R Z7335 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z682,Z4280,Z682,Z682⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6366 u99 99),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z7665 u104 104),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3234⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3472,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z814,Z4672,Z814,Z814⟩,⟨(R u94 Z1539 94),(R (R (R Z6852 u52 52) u99 99) u116 116),(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2586⟩,⟨⟨Z326,Z3733,Z326,Z326⟩,⟨Z1000,(R Z5069 u56 56),Z1000,Z1000⟩,⟨(R Z1759 u100 100),(R Z7128 u99 99),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2853⟩,⟨⟨(R u91 Z548 91),(R Z4040 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1175 85),Z6046,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u110 (R u108 Z2144 108) 110),(R (R Z7388 u52 52) u116 116),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u110 (R u94 Z713 94) 110),(R Z4353 u56 56),(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨(R u27 Z1363 27),(R Z6540 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u110 Z2379 110),(R (R Z7765 u52 52) u116 116),(R u110 Z2379 110),(R u110 Z2379 110)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z840 1),(R (R Z4747 u8 8) u56 56),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1558 27),(R (R Z6897 u52 52) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2646 u99 99)⟩,⟨⟨Z390,Z3811,Z390,Z390⟩,⟨(R Z1037 u116 116),Z5202,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1885 37),Z7187,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u108 Z595 108),Z4116,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1202,Z6176,Z1202,Z1202⟩,⟨Z2188,(R Z7466 u104 104),Z2188,Z2188⟩,(R u121 Z3136 121)⟩,⟨⟨Z740,Z4424,Z740,Z740⟩,⟨(R u91 Z1389 91),(R Z6590 u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2424,(R Z7809 u104 104),Z2424,Z2424⟩,Z3301⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3613,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z905,(R Z4778 u8 8),Z905,Z905⟩,⟨(R u91 Z1597 91),(R Z6974 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2753⟩,⟨⟨(R u65 Z443 65),Z3859,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1108,(R Z5504 u56 56),Z1108,Z1108⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z7260 u99 99),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u121 Z2940 121)⟩,⟨⟨Z642,Z4200,Z642,Z642⟩,⟨Z1240,(R Z6264 u104 104),Z1240,Z1240⟩,⟨(R u108 Z2268 108),(R Z7536 u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u110 Z3192 110)⟩,⟨⟨Z768,Z4508,Z768,Z768⟩,⟨(R u91 Z1421 91),(R (R Z6694 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2458 u44 44) u46 46),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z799 u8 8),Z4628,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1493 85),Z6790,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2547⟩,⟨⟨Z285,Z3670,Z285,Z285⟩,⟨(R u91 Z964 91),(R (R Z4890 u8 8) u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1652,Z7058,Z1652,Z1652⟩,Z2806⟩,⟨⟨Z506,(R Z3996 u8 8),Z506,Z506⟩,⟨(R u94 Z1139 94),(R Z6000 u104 104),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u57 Z2070 57),(R (R Z7358 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u94 Z700 94),Z4296,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1307,(R Z6371 u104 104),Z1307,Z1307⟩,⟨(R u101 Z2317 101),(R Z7736 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3245⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3508,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z818,Z4688,Z818,Z818⟩,⟨(R u94 Z1543 94),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u94 Z1543 94),(R u94 Z1543 94)⟩,(R Z2590 u116 116)⟩,⟨⟨Z346,Z3754,Z346,Z346⟩,⟨(R Z1012 u52 52),(R Z5111 u56 56),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1763,Z7136,Z1763,Z1763⟩,Z2857⟩,⟨⟨(R u91 Z557 91),Z4056,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1180,(R Z6066 u99 99),Z1180,Z1180⟩,⟨(R u110 Z2150 110),(R Z7403 u104 104),(R u110 Z2150 110),(R u110 Z2150 110)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u110 (R u94 Z717 94) 110),Z4364,(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨(R u27 Z1372 27),(R (R Z6555 u52 52) u116 116),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2386,(R (R Z7773 u99 99) u104 104),Z2386,Z2386⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4754 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1565 27),Z6916,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u37 Z2708 37)⟩,⟨⟨(R Z401 u104 104),Z3820,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1041 u116 116),(R Z5294 u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1891 101),Z7197,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2924 57)⟩,⟨⟨Z602,Z4136,Z602,Z602⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6198 u99 99),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2197 108),(R (R Z7485 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z751,Z4448,Z751,Z751⟩,⟨(R u91 Z1393 91),(R Z6612 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2430,(R (R (R Z7814 u52 52) u104 104) u116 116),Z2430,Z2430⟩,Z3308⟩⟩,⟨⟨⟨Z179,Z3618,Z179,Z179⟩,⟨Z918,(R Z4783 u8 8),Z918,Z918⟩,⟨Z1623,Z6998,Z1623,Z1623⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z5648 u56 56),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u37 Z1959 37),(R Z7267 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2946⟩,⟨⟨Z647,Z4220,Z647,Z647⟩,⟨Z1244,Z6282,Z1244,Z1244⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z7544 u104 104),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,(R u110 Z3196 110)⟩,⟨⟨Z773,Z4528,Z773,Z773⟩,⟨(R u91 Z1425 91),(R (R Z6727 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u110 Z2465 110),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3441,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z806,Z4648,Z806,Z806⟩,⟨(R u94 Z1530 94),(R Z6821 u104 104),(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2560⟩,⟨⟨(R Z296 u69 69),Z3696,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z973 91),(R Z4917 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7078 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2832⟩,⟨⟨Z510,(R Z4016 u8 8),Z510,Z510⟩,⟨Z1154,Z6018,Z1154,Z1154⟩,⟨(R u121 Z2106 121),(R Z7367 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u110 Z704 110),Z4312,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1332 u30 30),(R (R Z6478 u52 52) u116 116),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u110 Z2365 110),(R Z7743 u104 104),(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z822,Z4704,Z822,Z822⟩,⟨(R u94 Z1547 94),(R (R Z6874 u52 52) u116 116),(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2594⟩,⟨⟨(R Z350 u69 69),Z3762,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1016,(R Z5168 u56 56),Z1016,Z1016⟩,⟨(R u36 Z1822 36),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2894⟩,⟨⟨Z576,Z4072,Z576,Z576⟩,⟨(R u85 Z1187 85),(R (R Z6086 u52 52) u116 116),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2157 108),Z7448,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z728,Z4388,Z728,Z728⟩,⟨(R u91 Z1380 91),(R (R Z6569 u99 99) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2395,(R Z7788 u99 99),Z2395,Z2395⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z887,(R Z4765 u8 8),Z887,Z887⟩,⟨(R u91 Z1580 91),Z6936,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2732 101)⟩,⟨⟨(R Z405 u104 104),Z3830,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1073 85),(R Z5399 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1896 101),(R Z7207 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u108 Z609 108),Z4168,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1231,(R Z6203 u104 104),Z1231,Z1231⟩,⟨(R u108 Z2252 108),(R Z7522 u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3180 u30 30)⟩,⟨⟨Z755,Z4464,Z755,Z755⟩,⟨(R u27 Z1397 27),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2434,(R (R Z7845 u52 52) u116 116),Z2434,Z2434⟩,Z3313⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3633,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z927,(R (R Z4809 u8 8) u56 56),Z927,Z927⟩,⟨(R Z1629 u30 30),(R (R (R Z7005 u52 52) u99 99) u116 116),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2781⟩,⟨⟨Z475,Z3873,Z475,Z475⟩,⟨(R u85 Z1127 85),Z5829,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1969 37),(R Z7271 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z666 u69 69),(R Z4240 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1248,(R Z6318 u104 104),Z1248,Z1248⟩,⟨(R u37 Z2287 37),(R (R Z7648 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u110 (R u94 Z3200 94) 110)⟩,⟨⟨Z777,Z4544,Z777,Z777⟩,⟨(R u91 Z1429 91),(R (R Z6744 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u110 (R u108 Z2473 108) 110),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z784,Z4600,Z784,Z784⟩,⟨(R Z1470 u30 30),Z6769,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u57 Z2497 57)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3652,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z933,(R Z4847 u8 8),Z933,Z933⟩,⟨(R u94 Z1636 94),(R Z7014 u104 104),(R u94 Z1636 94),(R u94 Z1636 94)⟩,Z2797⟩,⟨⟨Z485,Z3880,Z485,Z485⟩,⟨(R u94 Z1132 94),Z5962,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1974 37),(R Z7311 u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2955 57)⟩,⟨⟨Z672,Z4260,Z672,Z672⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6342,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2299 u46 46),(R Z7659 u99 99),(R Z2299 u46 46),(R Z2299 u46 46)⟩,Z3211⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3465,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z811,(R Z4660 u56 56),Z811,Z811⟩,⟨(R u94 Z1536 94),Z6847,(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2577⟩,⟨⟨(R Z322 u8 8),Z3716,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z985,(R Z5052 u56 56),Z985,Z985⟩,⟨(R u36 Z1726 36),(R Z7109 u99 99),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2841⟩,⟨⟨(R u27 Z522 27),(R (R Z4033 u8 8) u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1169 u21 21),Z6040,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z7374 u104 104),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u110 Z710 110),Z4340,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u94 Z1351 94),(R Z6537 u104 104),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u110 Z2376 110),(R (R Z7759 u52 52) u116 116),(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z828,Z4724,Z828,Z828⟩,⟨(R u94 Z1552 94),Z6882,(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R (R Z2641 u99 99) u116 116)⟩,⟨⟨Z384,Z3786,Z384,Z384⟩,⟨Z1029,(R Z5188 u56 56),Z1029,Z1029⟩,⟨(R u37 Z1880 37),Z7178,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2909 u104 104)⟩,⟨⟨(R Z590 u44 44),Z4104,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1194,(R (R Z6154 u52 52) u116 116),Z1194,Z1194⟩,⟨(R u110 Z2162 110),(R Z7463 u104 104),(R u110 Z2162 110),(R u110 Z2162 110)⟩,(R u57 Z3112 57)⟩,⟨⟨Z735,Z4412,Z735,Z735⟩,⟨(R u91 Z1385 91),(R (R (R Z6586 u52 52) u99 99) u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2414,(R (R (R Z7793 u52 52) u99 99) u116 116),Z2414,Z2414⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z898,(R Z4775 u8 8),Z898,Z898⟩,⟨(R u91 Z1591 91),(R Z6951 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3841,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5460 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R Z7253 u52 52) u116 116),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R u121 Z2937 121)⟩,⟨⟨Z621,Z4188,Z621,Z621⟩,⟨Z1236,Z6254,Z1236,Z1236⟩,⟨(R u108 Z2261 108),(R (R Z7531 u99 99) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3186⟩,⟨⟨Z761,Z4492,Z761,Z761⟩,⟨(R u27 Z1402 27),(R (R Z6676 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2455,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z793,Z4616,Z793,Z793⟩,⟨(R u94 Z1483 94),Z6783,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u121 Z2529 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3661,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z941 27),(R Z4882 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u94 Z1647 94),(R (R Z7033 u52 52) u116 116),(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2803⟩,⟨⟨Z499,(R Z3984 u8 8),Z499,Z499⟩,⟨(R u94 Z1136 94),(R Z5997 u104 104),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z7353 u99 99),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4284,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6368 u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z7683 u52 52) u116 116),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3475,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z815,Z4676,Z815,Z815⟩,⟨(R u94 Z1540 94),(R Z6853 u99 99),(R u94 Z1540 94),(R u94 Z1540 94)⟩,Z2587⟩,⟨⟨Z331,Z3739,Z331,Z331⟩,⟨Z1001,Z5072,Z1001,Z1001⟩,⟨(R Z1760 u100 100),(R Z7129 u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2854⟩,⟨⟨(R u91 Z550 91),(R Z4044 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1176 85),Z6061,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2145 108),(R (R Z7393 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u94 Z714 94),(R Z4355 u56 56),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u27 Z1364 27),Z6550,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u110 Z2380 110),Z7768,(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z859 65),(R Z4751 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),Z6903,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2700⟩,⟨⟨Z391,Z3813,Z391,Z391⟩,⟨(R Z1038 u116 116),Z5209,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7192,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2916 57)⟩,⟨⟨Z596,Z4120,Z596,Z596⟩,⟨Z1203,Z6178,Z1203,Z1203⟩,⟨(R Z2193 u44 44),(R Z7467 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z742,Z4428,Z742,Z742⟩,⟨(R u91 Z1390 91),(R Z6594 u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2427,(R Z7810 u104 104),Z2427,Z2427⟩,Z3302⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3614,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z906,(R (R Z4780 u8 8) u56 56),Z906,Z906⟩,⟨(R u91 Z1598 91),(R Z6992 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2758⟩,⟨⟨(R u65 Z447 65),Z3860,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1111,(R Z5505 u56 56),Z1111,Z1111⟩,⟨(R u110 (R u101 Z1940 101) 110),(R (R (R Z7261 u52 52) u99 99) u116 116),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u121 Z2942 121)⟩,⟨⟨Z643,Z4204,Z643,Z643⟩,⟨Z1241,Z6276,Z1241,Z1241⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z7541 u104 104),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,(R u94 Z3193 94)⟩,⟨⟨Z770,Z4512,Z770,Z770⟩,⟨(R u91 Z1422 91),Z6702,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2461 u44 44) u46 46),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z801 u8 8),(R Z4636 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1527 94),(R Z6798 u104 104),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2548⟩,⟨⟨Z287,Z3689,Z287,Z287⟩,⟨(R u91 Z967 91),(R (R Z4898 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1657,(R Z7060 u104 104),Z1657,Z1657⟩,Z2824⟩,⟨⟨Z507,(R Z4000 u8 8),Z507,Z507⟩,⟨Z1140,(R (R Z6014 u52 52) u116 116),Z1140,Z1140⟩,⟨(R u57 Z2083 57),Z7361,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u110 Z701 110),(R Z4300 u56 56),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R Z1329 u30 30),(R Z6372 u104 104),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2320 101),(R (R (R Z7737 u52 52) u99 99) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3247⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z819,Z4692,Z819,Z819⟩,⟨(R u94 Z1544 94),(R Z6860 u104 104),(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R Z2591 u116 116)⟩,⟨⟨(R Z347 u69 69),Z3756,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1013 u52 52),(R Z5134 u56 56),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u36 Z1773 36),(R (R Z7137 u99 99) u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2858⟩,⟨⟨(R u91 Z558 91),Z4060,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1182,(R Z6070 u104 104),Z1182,Z1182⟩,⟨(R u110 (R u108 Z2154 108) 110),(R (R Z7407 u52 52) u116 116),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z724,Z4368,Z724,Z724⟩,⟨(R u27 Z1377 27),(R (R Z6556 u52 52) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,(R (R Z7774 u99 99) u104 104),Z2388,Z2388⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4759 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1566 27),Z6922,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 Z2712 37)⟩,⟨⟨(R Z402 u104 104),Z3823,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1069 85),(R Z5323 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1892 101),Z7203,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u108 Z604 108),Z4148,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6200 u99 99),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2203 108),Z7502,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3155⟩,⟨⟨Z752,Z4452,Z752,Z752⟩,⟨Z1394,(R (R (R Z6613 u52 52) u104 104) u116 116),Z1394,Z1394⟩,⟨Z2431,(R Z7815 u104 104),Z2431,Z2431⟩,Z3310⟩⟩,⟨⟨⟨Z184,Z3619,Z184,Z184⟩,⟨Z920,(R Z4793 u8 8),Z920,Z920⟩,⟨Z1626,Z6999,Z1626,Z1626⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨Z469,Z3864,Z469,Z469⟩,⟨(R u85 Z1124 85),(R Z5649 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1960 37),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z656,Z4228,Z656,Z656⟩,⟨Z1245,Z6286,Z1245,Z1245⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z7545 u104 104),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,(R u94 Z3197 94)⟩,⟨⟨Z774,Z4532,Z774,Z774⟩,⟨(R u91 Z1426 91),Z6730,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u108 Z2467 108),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3443,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z807,Z4652,Z807,Z807⟩,⟨(R u94 Z1532 94),(R (R Z6825 u52 52) u116 116),(R u94 Z1532 94),(R u94 Z1532 94)⟩,Z2561⟩,⟨⟨(R Z297 u69 69),Z3707,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z977 91),(R Z4933 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7085,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2834⟩,⟨⟨Z511,(R Z4020 u8 8),Z511,Z511⟩,⟨Z1155,Z6022,Z1155,Z1155⟩,⟨Z2112,(R Z7368 u99 99),Z2112,Z2112⟩,Z2998⟩,⟨⟨(R u94 Z705 94),Z4316,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1344 94),(R Z6533 u99 99),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u110 Z2367 110),(R (R (R Z7744 u52 52) u104 104) u116 116),(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3539,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z823,Z4708,Z823,Z823⟩,⟨(R u94 Z1548 94),Z6875,(R u94 Z1548 94),(R u94 Z1548 94)⟩,Z2613⟩,⟨⟨(R Z352 u69 69),Z3763,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1018,Z5171,Z1018,Z1018⟩,⟨(R u36 Z1825 36),(R Z7149 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2900⟩,⟨⟨Z577,Z4080,Z577,Z577⟩,⟨(R u85 Z1188 85),(R (R Z6088 u52 52) u116 116),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2158 108),(R (R Z7449 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3105⟩,⟨⟨Z729,Z4396,Z729,Z729⟩,⟨(R u91 Z1381 91),(R (R Z6570 u99 99) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2398,(R Z7789 u99 99),Z2398,Z2398⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z890,(R Z4766 u8 8),Z890,Z890⟩,⟨(R u91 Z1584 91),(R Z6937 u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2734 101)⟩,⟨⟨Z406,Z3833,Z406,Z406⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5404 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R Z7229 u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u108 Z610 108),Z4172,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1232,(R Z6204 u104 104),Z1232,Z1232⟩,⟨(R u108 Z2253 108),(R Z7523 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R (R Z3181 u30 30) u46 46)⟩,⟨⟨Z757,Z4468,Z757,Z757⟩,⟨(R u27 Z1398 27),(R Z6618 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2435,(R (R Z7849 u52 52) u116 116),Z2435,Z2435⟩,Z3314⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3635,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z929,(R (R Z4834 u8 8) u56 56),Z929,Z929⟩,⟨(R Z1630 u30 30),(R Z7008 u99 99),(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2790⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨(R u85 Z1128 85),(R Z5839 u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1970 37),(R (R Z7289 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z668 u69 69),Z4244,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1250,(R Z6319 u104 104),Z1250,Z1250⟩,⟨(R u37 Z2290 37),Z7649,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u110 Z3201 110)⟩,⟨⟨Z778,Z4548,Z778,Z778⟩,⟨(R u91 Z1430 91),(R Z6755 u99 99),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u110 (R u108 Z2474 108) 110),Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3386,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,Z4604,Z787,Z787⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z6771 u104 104),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,(R u121 Z2516 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3653,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z934,(R (R Z4855 u8 8) u56 56),Z934,Z934⟩,⟨Z1640,(R Z7015 u104 104),Z1640,Z1640⟩,Z2800⟩,⟨⟨Z488,Z3881,Z488,Z488⟩,⟨Z1133,Z5974,Z1133,Z1133⟩,⟨(R u101 Z1998 101),(R Z7312 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z673,Z4264,Z673,Z673⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6362,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3219⟩⟩,⟨⟨⟨Z35,Z3469,Z35,Z35⟩,⟨Z812,Z4664,Z812,Z812⟩,⟨(R u94 Z1537 94),(R (R Z6848 u99 99) u104 104),(R u94 Z1537 94),(R u94 Z1537 94)⟩,Z2584⟩,⟨⟨(R Z323 u8 8),Z3719,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z989,Z5065,Z989,Z989⟩,⟨(R Z1737 u38 38),(R Z7110 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2842⟩,⟨⟨(R u27 Z531 27),(R (R Z4035 u8 8) u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1170 u21 21),Z6042,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z7375 u104 104),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u94 Z711 94),Z4344,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1352 94),(R Z6538 u104 104),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u110 Z2377 110),(R (R Z7763 u52 52) u116 116),(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z829,Z4728,Z829,Z829⟩,⟨Z1553,Z6891,Z1553,Z1553⟩,(R Z2642 u116 116)⟩,⟨⟨Z385,Z3789,Z385,Z385⟩,⟨Z1032,(R Z5189 u56 56),Z1032,Z1032⟩,⟨(R u37 Z1881 37),(R Z7179 u99 99),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R Z591 u44 44),(R Z4108 u56 56),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1199,(R (R Z6156 u52 52) u116 116),Z1199,Z1199⟩,⟨Z2170,(R (R (R Z7464 u52 52) u104 104) u116 116),Z2170,Z2170⟩,(R u57 Z3117 57)⟩,⟨⟨Z738,Z4416,Z738,Z738⟩,⟨(R u91 Z1387 91),(R (R (R Z6587 u52 52) u99 99) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2415,(R Z7795 u99 99),Z2415,Z2415⟩,Z3299⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3595,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z899,(R Z4776 u8 8),Z899,Z899⟩,⟨(R u91 Z1592 91),Z6958,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3854,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1095,(R Z5490 u56 56),Z1095,Z1095⟩,⟨(R u101 Z1937 101),Z7256,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2938 121)⟩,⟨⟨Z639,Z4192,Z639,Z639⟩,⟨Z1237,(R Z6258 u99 99),Z1237,Z1237⟩,⟨(R u108 Z2262 108),(R Z7534 u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u110 Z3187 110)⟩,⟨⟨Z764,(R Z4500 u56 56),Z764,Z764⟩,⟨(R u27 Z1403 27),Z6688,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R (R Z2456 u44 44) u46 46),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z796,Z4620,Z796,Z796⟩,⟨(R u85 Z1487 85),(R Z6785 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2537⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3663,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z945 27),(R (R Z4885 u8 8) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u94 Z1648 94),Z7043,(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2804⟩,⟨⟨Z501,(R Z3988 u8 8),Z501,Z501⟩,⟨Z1137,(R Z5998 u104 104),Z1137,Z1137⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z7354 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4288,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6369 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2313 101),(R (R Z7684 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3240⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z816,(R Z4680 u56 56),Z816,Z816⟩,⟨(R u94 Z1541 94),(R Z6855 u99 99),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R Z2588 u116 116)⟩,⟨⟨Z332,Z3750,Z332,Z332⟩,⟨Z1010,(R Z5084 u56 56),Z1010,Z1010⟩,⟨(R Z1761 u100 100),Z7132,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2855⟩,⟨⟨(R u91 Z554 91),(R Z4048 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1177 85),Z6062,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2147 108),(R (R Z7394 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u110 Z715 110),(R Z4356 u56 56),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u27 Z1365 27),(R (R Z6553 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u110 Z2381 110),(R (R Z7771 u99 99) u104 104),(R u110 Z2381 110),(R u110 Z2381 110)⟩,Z3271⟩⟩,⟨⟨⟨Z87,Z3569,Z87,Z87⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4752 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1560 27),Z6907,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u37 Z2703 37)⟩,⟨⟨Z393,Z3816,Z393,Z393⟩,⟨(R Z1039 u116 116),Z5216,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1889 101),(R Z7193 u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2919 57)⟩,⟨⟨(R u108 Z598 108),Z4128,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1206,Z6194,Z1206,Z1206⟩,⟨(R Z2194 u44 44),(R (R Z7483 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z747,Z4436,Z747,Z747⟩,⟨(R u91 Z1391 91),(R Z6610 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2428,(R (R (R Z7812 u52 52) u104 104) u116 116),Z2428,Z2428⟩,Z3303⟩⟩,⟨⟨⟨Z172,Z3615,Z172,Z172⟩,⟨Z908,(R Z4781 u8 8),Z908,Z908⟩,⟨Z1606,(R Z6993 u104 104),Z1606,Z1606⟩,Z2762⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1114,Z5529,Z1114,Z1114⟩,⟨(R u101 Z1941 101),(R Z7262 u99 99),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z644,Z4208,Z644,Z644⟩,⟨Z1242,(R (R Z6278 u52 52) u116 116),Z1242,Z1242⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,(R u110 (R u94 Z3194 94) 110)⟩,⟨⟨Z771,Z4520,Z771,Z771⟩,⟨(R u91 Z1423 91),(R Z6722 u99 99),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u110 (R u108 Z2462 108) 110),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z803 u8 8),Z4640,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1528 94),(R (R Z6802 u52 52) u116 116),(R u94 Z1528 94),(R u94 Z1528 94)⟩,Z2558⟩,⟨⟨(R Z294 u69 69),Z3690,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z970 91),(R (R Z4899 u8 8) u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1659,Z7072,Z1659,Z1659⟩,(R Z2829 u56 56)⟩,⟨⟨Z508,(R Z4004 u8 8),Z508,Z508⟩,⟨(R u94 Z1141 94),(R (R Z6015 u52 52) u116 116),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u121 Z2093 121),(R (R Z7362 u99 99) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2980 121)⟩,⟨⟨Z702,Z4304,Z702,Z702⟩,⟨(R Z1330 u30 30),Z6390,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2322 101),(R Z7739 u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3251⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z820,(R Z4696 u56 56),Z820,Z820⟩,⟨(R u94 Z1545 94),(R Z6861 u104 104),(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2592⟩,⟨⟨(R Z348 u69 69),Z3759,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1014 u52 52),(R Z5144 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1791,(R (R (R Z7141 u52 52) u99 99) u116 116),Z1791,Z1791⟩,Z2887⟩,⟨⟨Z560,Z4064,Z560,Z560⟩,⟨Z1184,(R Z6072 u104 104),Z1184,Z1184⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z7426 u104 104),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,(R u108 Z3090 108)⟩,⟨⟨Z726,Z4372,Z726,Z726⟩,⟨(R u91 Z1378 91),Z6558,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,(R (R Z7775 u99 99) u104 104),Z2389,Z2389⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z883,(R Z4761 u8 8),Z883,Z883⟩,⟨(R u27 Z1570 27),(R Z6924 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 Z2714 37)⟩,⟨⟨(R Z403 u104 104),Z3824,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1070 85),Z5341,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1894 101),Z7205,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u108 Z606 108),Z4156,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6201 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2222 u99 99),(R Z7503 u99 99),(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3158⟩,⟨⟨Z753,(R Z4456 u56 56),Z753,Z753⟩,⟨(R u27 Z1395 27),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2432,(R Z7816 u104 104),Z2432,Z2432⟩,Z3311⟩⟩,⟨⟨⟨Z188,Z3620,Z188,Z188⟩,⟨Z922,(R (R Z4795 u8 8) u56 56),Z922,Z922⟩,⟨(R Z1627 u30 30),Z7000,(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨(R u85 Z1125 85),(R Z5813 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1961 37),(R Z7269 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z660,Z4232,Z660,Z660⟩,⟨Z1246,Z6310,Z1246,Z1246⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z7643 u99 99),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,(R u110 Z3198 110)⟩,⟨⟨Z775,Z4536,Z775,Z775⟩,⟨(R u91 Z1427 91),Z6738,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u108 Z2468 108),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,Z4656,Z808,Z808⟩,⟨(R u94 Z1533 94),(R Z6839 u99 99),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R Z2565 u52 52)⟩,⟨⟨(R Z298 u69 69),Z3708,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z979 91),(R Z4962 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7086 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2837⟩,⟨⟨Z512,(R Z4024 u8 8),Z512,Z512⟩,⟨Z1156,Z6030,Z1156,Z1156⟩,⟨Z2117,(R Z7369 u99 99),Z2117,Z2117⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u110 Z706 110),Z4320,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u94 Z1345 94),(R Z6534 u99 99),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u110 Z2368 110),(R Z7745 u104 104),(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z825,(R Z4712 u56 56),Z825,Z825⟩,⟨(R u94 Z1549 94),(R (R Z6878 u52 52) u116 116),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R Z2616 u52 52)⟩,⟨⟨Z380,Z3764,Z380,Z380⟩,⟨Z1021,(R Z5174 u56 56),Z1021,Z1021⟩,⟨(R u36 Z1831 36),(R Z7151 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R Z587 u44 44),Z4088,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u85 Z1189 85),Z6094,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2159 108),Z7452,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z731,Z4400,Z731,Z731⟩,⟨(R u91 Z1382 91),(R (R Z6571 u99 99) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2401,(R Z7790 u99 99),Z2401,Z2401⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z892,(R Z4768 u8 8),Z892,Z892⟩,⟨(R u91 Z1585 91),(R Z6938 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z411 1),Z3835,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5412 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1899 101),(R Z7230 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u108 Z611 108),(R Z4176 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1233,(R (R Z6218 u52 52) u116 116),Z1233,Z1233⟩,⟨(R u108 Z2255 108),(R (R Z7527 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R (R Z3182 u30 30) u46 46)⟩,⟨⟨Z758,Z4472,Z758,Z758⟩,⟨(R u27 Z1399 27),(R Z6620 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2443,Z3315⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3639,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z930,(R Z4842 u8 8),Z930,Z930⟩,⟨Z1631,(R Z7011 u104 104),Z1631,Z1631⟩,Z2792⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z5848 u56 56),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u37 Z1971 37),(R Z7298 u99 99),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z669 u69 69),Z4248,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1251,(R Z6320 u104 104),Z1251,Z1251⟩,⟨(R u37 Z2291 37),(R (R Z7652 u99 99) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u94 Z3202 94)⟩,⟨⟨Z780,Z4552,Z780,Z780⟩,⟨Z1447,(R Z6756 u104 104),Z1447,Z1447⟩,(R u110 Z2477 110),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z789,(R Z4608 u56 56),Z789,Z789⟩,⟨(R u94 (R u85 Z1481 85) 94),(R (R Z6775 u52 52) u116 116),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,(R u121 Z2519 121)⟩,⟨⟨Z247,Z3654,Z247,Z247⟩,⟨Z935,(R Z4876 u8 8),Z935,Z935⟩,⟨Z1642,(R (R Z7031 u52 52) u116 116),Z1642,Z1642⟩,Z2801⟩,⟨⟨Z497,(R Z3976 u8 8),Z497,Z497⟩,⟨Z1134,Z5990,Z1134,Z1134⟩,⟨(R u101 Z1999 101),(R Z7334 u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z676,Z4272,Z676,Z676⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6364,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z7664 u104 104),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3220⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3470,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z813,Z4668,Z813,Z813⟩,⟨(R u94 Z1538 94),(R Z6851 u99 99),(R u94 Z1538 94),(R u94 Z1538 94)⟩,Z2585⟩,⟨⟨(R Z324 u8 8),Z3722,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z990,Z5066,Z990,Z990⟩,⟨Z1755,(R (R Z7114 u52 52) u116 116),Z1755,Z1755⟩,Z2850⟩,⟨⟨(R u91 Z544 91),(R (R Z4036 u8 8) u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1173,Z6044,Z1173,Z1173⟩,⟨(R Z2141 u44 44),(R Z7376 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u110 Z712 110),Z4348,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1357,(R Z6539 u104 104),Z1357,Z1357⟩,⟨(R u110 Z2378 110),(R (R Z7764 u52 52) u116 116),(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z830,Z4732,Z830,Z830⟩,⟨(R u27 Z1554 27),(R Z6893 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2644 u99 99) u116 116)⟩,⟨⟨Z387,Z3810,Z387,Z387⟩,⟨Z1036,Z5193,Z1036,Z1036⟩,⟨(R u37 Z1882 37),(R Z7180 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨Z593,Z4112,Z593,Z593⟩,⟨Z1201,Z6172,Z1201,Z1201⟩,⟨Z2181,(R Z7465 u104 104),Z2181,Z2181⟩,(R u121 Z3132 121)⟩,⟨⟨Z739,Z4420,Z739,Z739⟩,⟨(R u91 Z1388 91),(R (R (R Z6588 u52 52) u99 99) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,(R (R (R Z7808 u52 52) u104 104) u116 116),Z2418,Z2418⟩,Z3300⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨Z901,(R Z4777 u8 8),Z901,Z901⟩,⟨(R u91 Z1596 91),Z6972,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1107,(R Z5495 u56 56),Z1107,Z1107⟩,⟨(R u101 Z1938 101),(R (R Z7257 u99 99) u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z640,Z4196,Z640,Z640⟩,⟨Z1239,(R Z6262 u104 104),Z1239,Z1239⟩,⟨(R u108 Z2265 108),(R (R (R Z7535 u52 52) u99 99) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u94 Z3188 94)⟩,⟨⟨Z765,Z4504,Z765,Z765⟩,⟨(R u27 Z1404 27),(R (R Z6690 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R Z2457 u44 44) u46 46),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z798 u8 8),Z4624,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u85 Z1488 85),(R (R Z6789 u52 52) u116 116),(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2541⟩,⟨⟨(R Z272 u38 38),Z3666,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z954 27),(R Z4888 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1651,(R Z7045 u104 104),Z1651,Z1651⟩,Z2805⟩,⟨⟨Z505,(R Z3992 u8 8),Z505,Z505⟩,⟨(R u94 Z1138 94),(R Z5999 u104 104),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u57 Z2067 57),Z7357,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4292,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6370 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2316 101),(R (R Z7733 u99 99) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z817,Z4684,Z817,Z817⟩,⟨(R u94 Z1542 94),(R Z6858 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R Z2589 u116 116)⟩,⟨⟨Z334,Z3752,Z334,Z334⟩,⟨(R Z1011 u52 52),(R Z5098 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1762 u100 100),(R (R Z7133 u52 52) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2856⟩,⟨⟨(R u91 Z555 91),Z4052,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1178 85),Z6063,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u110 Z2148 110),Z7401,(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u110 (R u94 Z716 94) 110),Z4360,(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨(R u27 Z1371 27),(R (R Z6554 u52 52) u116 116),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2382,(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),Z2382,Z2382⟩,Z3274⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨(R u65 Z866 65),(R Z4753 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1564 27),(R Z6909 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u37 Z2706 37)⟩,⟨⟨Z396,Z3817,Z396,Z396⟩,⟨(R Z1040 u116 116),(R Z5218 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1890 101),(R Z7194 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u108 Z600 108),Z4132,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1212,Z6196,Z1212,Z1212⟩,⟨(R Z2195 u44 44),(R (R Z7484 u52 52) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z749,Z4444,Z749,Z749⟩,⟨(R u91 Z1392 91),(R Z6611 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2429,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2429,Z2429⟩,Z3305⟩⟩,⟨⟨⟨Z178,Z3616,Z178,Z178⟩,⟨Z909,(R Z4782 u8 8),Z909,Z909⟩,⟨Z1614,(R (R Z6997 u52 52) u116 116),Z1614,Z1614⟩,Z2771⟩,⟨⟨Z455,Z3862,Z455,Z455⟩,⟨(R u85 Z1122 85),(R Z5639 u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1958,(R Z7264 u99 99),Z1958,Z1958⟩,(R u121 Z2945 121)⟩,⟨⟨Z645,Z4212,Z645,Z645⟩,⟨Z1243,(R (R Z6280 u52 52) u116 116),Z1243,Z1243⟩,⟨(R u108 Z2272 108),(R Z7543 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3195⟩,⟨⟨Z772,Z4524,Z772,Z772⟩,⟨(R u91 Z1424 91),(R Z6723 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u110 Z2464 110),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z805,Z4644,Z805,Z805⟩,⟨(R u94 Z1529 94),(R Z6820 u99 99),(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2559⟩,⟨⟨(R Z295 u69 69),Z3694,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z971 91),(R (R Z4900 u8 8) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7074 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2830 u56 56)⟩,⟨⟨Z509,(R Z4008 u8 8),Z509,Z509⟩,⟨Z1148,(R (R Z6016 u52 52) u116 116),Z1148,Z1148⟩,⟨(R u121 Z2100 121),(R (R (R Z7366 u52 52) u99 99) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u94 Z703 94),Z4308,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1331,(R Z6462 u104 104),Z1331,Z1331⟩,⟨(R u110 Z2362 110),(R Z7740 u99 99),(R u110 Z2362 110),(R u110 Z2362 110)⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3515,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z821,Z4700,Z821,Z821⟩,⟨(R u94 Z1546 94),(R Z6862 u104 104),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R Z2593 u116 116)⟩,⟨⟨(R Z349 u69 69),Z3760,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1015 u52 52),Z5165,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u36 Z1819 36),(R Z7147 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2889⟩,⟨⟨Z565,Z4068,Z565,Z565⟩,⟨(R u85 Z1186 85),Z6082,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z7445 u104 104),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,(R u108 Z3097 108)⟩,⟨⟨Z727,Z4380,Z727,Z727⟩,⟨(R u91 Z1379 91),Z6562,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,(R (R (R Z7787 u52 52) u99 99) u116 116),Z2392,Z2392⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3577,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z885,(R (R Z4764 u8 8) u56 56),Z885,Z885⟩,⟨(R u27 Z1572 27),Z6931,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 Z2729 101)⟩,⟨⟨(R Z404 u104 104),Z3825,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1072 85),(R Z5369 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1895 101),(R Z7206 u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z608,Z4164,Z608,Z608⟩,⟨Z1230,(R Z6202 u104 104),Z1230,Z1230⟩,⟨(R u108 Z2250 108),(R Z7504 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3160⟩,⟨⟨Z754,Z4460,Z754,Z754⟩,⟨(R u27 Z1396 27),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2433,(R Z7817 u104 104),Z2433,Z2433⟩,Z3312⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3632,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z924,(R Z4807 u8 8),Z924,Z924⟩,⟨(R Z1628 u30 30),(R (R Z7001 u99 99) u104 104),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z5824 u56 56),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u37 Z1962 37),(R Z7270 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z665 u69 69),Z4236,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1247,(R Z6317 u104 104),Z1247,Z1247⟩,⟨Z2276,(R Z7644 u104 104),Z2276,Z2276⟩,(R u94 Z3199 94)⟩,⟨⟨Z776,(R Z4540 u56 56),Z776,Z776⟩,⟨(R u91 Z1428 91),(R Z6740 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2471,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z809,(R Z4657 u56 56),Z809,Z809⟩,⟨(R u94 Z1534 94),(R Z6840 u104 104),(R u94 Z1534 94),(R u94 Z1534 94)⟩,Z2573⟩,⟨⟨Z300,Z3713,Z300,Z300⟩,⟨(R u91 Z980 91),(R Z5025 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7087 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2839⟩,⟨⟨(R u27 Z518 27),(R Z4028 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1158,Z6036,Z1158,Z1158⟩,⟨Z2126,(R Z7372 u104 104),Z2126,Z2126⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u110 (R u94 Z707 94) 110),Z4328,(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨Z1347,(R Z6535 u99 99),Z1347,Z1347⟩,⟨(R u110 Z2371 110),(R Z7746 u104 104),(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z826,(R Z4716 u56 56),Z826,Z826⟩,⟨(R u94 Z1550 94),(R (R Z6879 u52 52) u116 116),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R Z2618 u52 52)⟩,⟨⟨Z381,Z3780,Z381,Z381⟩,⟨Z1026,Z5177,Z1026,Z1026⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z7167 u52 52) u116 116),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R Z2907 u116 116)⟩,⟨⟨(R Z588 u44 44),Z4096,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u85 Z1190 85),Z6098,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u110 Z2160 110),(R (R Z7453 u99 99) u104 104),(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u57 Z3110 57)⟩,⟨⟨Z733,Z4404,Z733,Z733⟩,⟨(R u91 Z1383 91),(R (R Z6572 u99 99) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2406,(R (R (R Z7791 u52 52) u99 99) u116 116),Z2406,Z2406⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z894,(R Z4769 u8 8),Z894,Z894⟩,⟨(R u91 Z1586 91),(R (R Z6942 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u1 Z415 1),Z3837,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5414 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R Z7248 u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z612,Z4180,Z612,Z612⟩,⟨Z1234,Z6236,Z1234,Z1234⟩,⟨(R u108 Z2256 108),Z7528,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨Z759,Z4480,Z759,Z759⟩,⟨(R u27 Z1400 27),(R Z6622 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2444,Z3316⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3641,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z931,(R (R Z4845 u8 8) u56 56),Z931,Z931⟩,⟨(R Z1632 u30 30),(R (R (R Z7012 u52 52) u104 104) u116 116),(R Z1632 u30 30),(R Z1632 u30 30)⟩,Z2794⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z5858 u56 56),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u37 Z1972 37),(R (R Z7303 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z670 u69 69),Z4252,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1253,(R (R Z6334 u52 52) u116 116),Z1253,Z1253⟩,⟨(R u37 Z2294 37),(R Z7655 u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u110 (R u94 Z3203 94) 110)⟩,⟨⟨Z781,Z4592,Z781,Z781⟩,⟨(R (R Z1468 u21 21) u30 30),(R (R Z6760 u52 52) u116 116),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,(R u108 Z2480 108),Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27307 ok27307)
