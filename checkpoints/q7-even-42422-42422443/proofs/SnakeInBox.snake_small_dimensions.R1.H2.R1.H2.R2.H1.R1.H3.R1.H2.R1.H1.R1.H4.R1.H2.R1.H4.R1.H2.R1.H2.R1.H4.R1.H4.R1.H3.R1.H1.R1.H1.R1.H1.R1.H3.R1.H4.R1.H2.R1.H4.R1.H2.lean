import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s18600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150621013826612281444) (lf 57349) (lf 57349)) (node (lf 59927477755949) (lf 891800692518862880) (lf 59927477755949) (lf 59927477755949)) (lf 12839492374438441861148) (lf 3309873)) (node (node (lf 1728659) (lf 135801498075184) (lf 1728659) (lf 1728659)) (node (lf 2023609) (lf 999895881548021808) (lf 2023609) (lf 2023609)) (lf 9076870067985174806694) (lf 3449251)) (node (node (lf 12684861595) (lf 8781388844198808289288) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 2056371) (lf 7896161310237346398232)) (node (node (lf 99517413531813) (lf 108858899480588) (lf 99517413531813) (lf 99517413531813)) (lf 127008023060679) (lf 9445881521099734106302) (lf 9297996777246626889772))) (node (node (node (lf 2483101701) (lf 135798813720584) (lf 2483101701) (lf 2483101701)) (node (lf 16040468655) (lf 8781650066171335786528) (lf 16040468655) (lf 16040468655)) (lf 139652943757470) (lf 3440961)) (node (node (lf 116560313417874) (lf 16576643152) (lf 116560313417874) (lf 116560313417874)) (node (lf 4362543145) (lf 999902478617788476) (lf 4362543145) (lf 4362543145)) (lf 8389501035) (lf 1008892084880957468)) (node (node (lf 14966595743) (lf 74773770665992) (lf 14966595743) (lf 14966595743)) (lf 8523358271) (lf 16980549845) (lf 6862963500321660567580)) (node (node (lf 15503532199) (lf 130849266565132) (lf 15503532199) (lf 15503532199)) (lf 7449747535) (lf 141304224555201) (lf 9150611975841031946284))) (node (node (node (lf 9740061028098481635332) (lf 16576741388) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751733905) (lf 8781541981979301953572) (lf 106114751733905) (lf 106114751733905)) (lf 53332555735073) (lf 3244369)) (node (node (lf 31338296188937) (lf 16576774248) (lf 31338296188937) (lf 31338296188937)) (node (lf 4228358203) (lf 8781650087062056714310) (lf 4228358203) (lf 4228358203)) (lf 7449976937) (lf 1116987275252531244)) (node (node (lf 10625756967207516209176) (lf 846761396367736844) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 96718788228421268288176160) (lf 140754200477880) (lf 8412670146501176623132)) (node (node (lf 92919941079177) (lf 846761399589240858) (lf 92919941079177) (lf 92919941079177)) (lf 1761367) (lf 3326217) (lf 1008916280176803898))) (node (node (node (lf 10671497351) (lf 1112519960582537248) (lf 10671497351) (lf 10671497351)) (node (lf 11363716799950966136882) (lf 846773492338098224) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1876069) (lf 3514795)) (node (node (lf 86871888846994) (lf 693629115579973640) (lf 86871888846994) (lf 86871888846994)) (node (lf 33539064504365) (lf 130849266532432) (lf 33539064504365) (lf 33539064504365)) (lf 8657903665) (lf 1135030261064368224)) (node (node (lf 1335331) (lf 90166127788044) (lf 1335331) (lf 1335331)) (lf 141300197630113) (lf 141304224768189) (lf 1117002670025932840)) (node (node (lf 1342130966965354530) (lf 84669643948058) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 8120967253) (lf 3277089) (lf 1117018065336205412)))) (node (node (node (node (lf 155655) (lf 806232303356608520) (lf 155655) (lf 155655)) (node (lf 103915728511141) (lf 87967104892960) (lf 103915728511141) (lf 103915728511141)) (lf 69825364451415) (lf 3506485)) (node (node (lf 12147957907) (lf 135802303152188) (lf 12147957907) (lf 12147957907)) (node (lf 1564839) (lf 1071953475720282160) (lf 1564839) (lf 1564839)) (lf 66527500754985) (lf 3219847)) (node (node (lf 18144022454295) (lf 792708308456046600) (lf 18144022454295) (lf 18144022454295)) (lf 103915996946589) (lf 9224480056518695862450) (lf 9150548914451132366872)) (node (node (lf 810742502202319010) (lf 6979977228) (lf 810742502202319010) (lf 810742502202319010)) (lf 1035945575462789254) (lf 8658083961) (lf 1008916279237279788))) (node (node (node (lf 2617319431) (lf 135800021008396) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622121) (lf 1153009474127855648) (lf 35737416622121) (lf 35737416622121)) (lf 70925010329693) (lf 3211591)) (node (node (lf 10671562903) (lf 12013338704) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 1153024867290677308) (lf 12953526453) (lf 12953526453)) (lf 8389500973) (lf 837755302262030364)) (node (node (lf 14966579355) (lf 74773770764296) (lf 14966579355) (lf 14966579355)) (lf 12819325103) (lf 991351) (lf 8264916049926136627228)) (node (node (lf 15503581351) (lf 720660608948895770) (lf 15503581351) (lf 15503581351)) (lf 184724396580942) (lf 1157564758855778496) (lf 8412724199592309817390))) (node (node (node (lf 1188972293469052932) (lf 891811142845382682) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 864788446912512144) (lf 90167201890340) (lf 864788446912512144) (lf 864788446912512144)) (lf 8657838113) (lf 3539287)) (node (node (lf 10805780617) (lf 135805658841192) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 1071965570348187718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8657952873) (lf 1008905282241953844)) (node (node (lf 123705863954585) (lf 84669643309068) (lf 123705863954585) (lf 123705863954585)) (lf 106115691323553) (lf 17114833147) (lf 9150611967044938924060)) (node (node (lf 101716168319113) (lf 891797395863027738) (lf 101716168319113) (lf 101716168319113)) (lf 122609976631447) (lf 3260685) (lf 1117002671636545600))) (node (node (node (lf 11678122118) (lf 98417297391652) (lf 11678122118) (lf 11678122118)) (node (lf 12416622757) (lf 891809490222497840) (lf 12416622757) (lf 12416622757)) (lf 16443547813) (lf 3195245)) (node (node (lf 18143888236557) (lf 8781343808202534502408) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860077) (lf 1153052355081388112) (lf 68723570860077) (lf 68723570860077)) (lf 1007733) (lf 6862963498122637312024)) (node (node (lf 11208532131) (lf 96763197653004) (lf 11208532131) (lf 11208532131)) (lf 9445602263833815416992) (lf 139105000128700) (lf 9150539916047970631720)) (node (node (lf 4094042157) (lf 738678306798600224) (lf 4094042157) (lf 4094042157)) (lf 1549304248956272664) (lf 3309861) (lf 1144050658216755320)))) (node (node (node (node (lf 548883) (lf 74774777298952) (lf 548883) (lf 548883)) (node (lf 12617883812) (lf 1071944679627030560) (lf 12617883812) (lf 12617883812)) (lf 105785658228184424664121374) (lf 3424567)) (node (node (lf 14295670931) (lf 108859637760070) (lf 14295670931) (lf 14295670931)) (node (lf 2023591) (lf 8781541995173441486908) (lf 2023591) (lf 2023591)) (lf 8121032745) (lf 3359103)) (node (node (lf 52231030431771) (lf 846751503716155400) (lf 52231030431771) (lf 52231030431771)) (lf 9298023808194401697964) (lf 8121131093) (lf 6346436651858344083484)) (node (node (lf 1026919682631049378) (lf 6980075532) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 745551) (lf 70926889590849) (lf 8265096202707324796972))) (node (node (node (lf 11208302727) (lf 5369126924) (lf 11208302727) (lf 11208302727)) (node (lf 4362477609) (lf 8191147092427720228900) (lf 4362477609) (lf 4362477609)) (lf 6510338081) (lf 3162443)) (node (node (lf 14429642899) (lf 12013371472) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 108858899562566) (lf 12953526441) (lf 12953526441)) (lf 7449927727) (lf 109962438246440)) (node (node (lf 1318945) (lf 999873891315466248) (lf 1318945) (lf 1318945)) (lf 17114325167) (lf 2040055) (lf 7084333436405832597532)) (node (node (lf 22542605918217) (lf 738675008263716890) (lf 22542605918217) (lf 22542605918217)) (lf 14430134419) (lf 3326211) (lf 8265006135112823734324))) (node (node (node (lf 756688309946753158) (lf 1071955127940530202) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 417827) (lf 90167201988644) (lf 417827) (lf 417827)) (lf 15101313184) (lf 3277149)) (node (node (lf 828750302635278472) (lf 135805658841196) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855787295844221082) (lf 7248511056) (lf 855787295844221082) (lf 855787295844221082)) (lf 7449747505) (lf 1008911879311720512)) (node (node (lf 106113677861009) (lf 846764694902669324) (lf 106113677861009) (lf 106113677861009)) (lf 106115557171361) (lf 2072701) (lf 7084324430306089467934)) (node (node (lf 792726454291169416) (lf 84669375315994) (lf 792726454291169416) (lf 792726454291169416)) (lf 1108003719927611542) (lf 3195163) (lf 9371954901322555981888))) (node (node (node (lf 11879456905) (lf 96762392371248) (lf 11879456905) (lf 11879456905)) (node (lf 16443154597) (lf 96764003221552) (lf 16443154597) (lf 16443154597)) (lf 61029808136231) (lf 3482023)) (node (node (lf 51129237069837) (lf 8191075019440519381000) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311925) (lf 7248609372) (lf 68723839311925) (lf 68723839311925)) (lf 2007267) (lf 8264916047727113371672)) (node (node (lf 1351717) (lf 1071953475719790604) (lf 1351717) (lf 1351717)) (lf 15369674953) (lf 115457138711704186634747966) (lf 8486529186987256873000)) (node (node (lf 3020201997) (lf 792721501521838112) (lf 3020201997) (lf 3020201997)) (lf 6241869851) (lf 3162411) (lf 8412724220483030745172)))) (node (node (node (node (lf 1335431) (lf 999897532694511624) (lf 1335431) (lf 1335431)) (node (lf 7449600047) (lf 87968178733088) (lf 7449600047) (lf 7449600047)) (lf 139653010940118) (lf 3309885)) (node (node (lf 14295670941) (lf 1071965570347876403) (lf 14295670941) (lf 14295670941)) (node (lf 4362543157) (lf 103361341423676) (lf 4362543157) (lf 4362543157)) (lf 893035) (lf 3506559)) (node (node (lf 105014166282395) (lf 891787499989942280) (lf 105014166282395) (lf 105014166282395)) (lf 9298023808193998979228) (lf 16712114405) (lf 8486258964412544385052)) (node (node (lf 6912598055) (lf 122053039210508) (lf 6912598055) (lf 6912598055)) (lf 876635) (lf 8658034753) (lf 9150593961442522431532))) (node (node (node (lf 1630343) (lf 12013240332) (lf 1630343) (lf 1630343)) (node (lf 97318524493969) (lf 846766896878944292) (lf 97318524493969) (lf 97318524493969)) (lf 6510321745) (lf 3293515)) (node (node (lf 7895918115861830975622) (lf 135805658841168) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 108858631225414) (lf 16711622825) (lf 16711622825)) (lf 16040902830) (lf 109962706681900)) (node (node (lf 10625612834976808796184) (lf 1071931485487726600) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 70922862567473) (lf 113643749955258445950943288) (lf 7822257242551085383708)) (node (node (lf 57727112224777) (lf 792718203792261146) (lf 57727112224777) (lf 57727112224777)) (lf 7852499029) (lf 3211529) (lf 9150593965840568942644))) (node (node (node (lf 147336437276676) (lf 98417028759584) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466531) (lf 8781650068370359042084) (lf 1466531) (lf 1466531)) (lf 15504023779) (lf 3211615)) (node (node (lf 10404368998033204142098) (lf 74773770108936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026805) (lf 122053039210576) (lf 35738222026805) (lf 35738222026805)) (lf 8657936465) (lf 139651399680126)) (node (node (lf 8265006124671624773784) (lf 87968178241548) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 141300197728417) (lf 68727329366109) (lf 8412490009113151242280)) (node (node (lf 7181131821) (lf 84669375414298) (lf 7181131821) (lf 7181131821)) (lf 5839167513) (lf 3490079) (lf 1117010368754810966))) (node (node (node (lf 1204243) (lf 98418102599728) (lf 1204243) (lf 1204243)) (node (lf 1515699) (lf 999895880608481328) (lf 1515699) (lf 1515699)) (lf 131407143297191) (lf 3252619)) (node (node (lf 51131384602653) (lf 738665111853760520) (lf 51131384602653) (lf 51131384602653)) (node (lf 33538661785629) (lf 1071978764487688286) (lf 33538661785629) (lf 33538661785629)) (lf 2023651) (lf 1008916277895102488)) (node (node (lf 99517145063587) (lf 103361341259788) (lf 99517145063587) (lf 99517145063587)) (lf 12027736550504854511682) (lf 141304358887647) (lf 7084360466799689891884)) (node (node (lf 7315234829) (lf 846764696245076000) (lf 7315234829) (lf 7315234829)) (lf 53332555767837) (lf 3309867) (lf 9150593984532266614870))))) (node (node (node (node (node (lf 155653) (lf 9372081032898448162936) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 891800693324169248) (lf 59926672416781) (lf 59926672416781)) (lf 12839492372788973043740) (lf 3375413)) (node (node (lf 10403111059) (lf 103359462211635) (lf 10403111059) (lf 10403111059)) (node (lf 1564851) (lf 96764271853616) (lf 1564851) (lf 1564851)) (lf 7047274597) (lf 3473785)) (node (node (lf 12684894365) (lf 792708306576998408) (lf 12684894365) (lf 12684894365)) (lf 103916399665309) (lf 1859795) (lf 8265096191712208519192)) (node (node (lf 125905692598437) (lf 1071965570347876364) (lf 125905692598437) (lf 125905692598437)) (lf 127008023044231) (lf 9445881521099733975230) (lf 8265006130714777223212))) (node (node (node (lf 2483134469) (lf 1071955126732570632) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 9445732852826087604256) (lf 16040452263) (lf 16040452263)) (lf 1843297) (lf 3522881)) (node (node (lf 116560313417880) (lf 122057803939920) (lf 116560313417880) (lf 116560313417880)) (node (lf 8120705081) (lf 103361341620284) (lf 8120705081) (lf 8120705081)) (lf 7315742765) (lf 774702708455473176)) (node (node (lf 122608365609119) (lf 74774039101448) (lf 122608365609119) (lf 122608365609119)) (lf 4228341807) (lf 16980549813) (lf 7084324429206577840156)) (node (node (lf 11745419427) (lf 140746079174668) (lf 11745419427) (lf 11745419427)) (lf 6375989319) (lf 141303956119745) (lf 9372062976718496792620))) (node (node (node (lf 1188963496369373188) (lf 12013371404) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7084346957107568115856) (lf 90166128148516) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 70925010313249) (lf 3260753)) (node (node (lf 2214797321) (lf 130849266532403) (lf 2214797321) (lf 2214797321)) (node (lf 4094124059) (lf 108858899759174) (lf 4094124059) (lf 4094124059)) (lf 8657952877) (lf 1135001673762045996)) (node (node (lf 88521357631641) (lf 84667764260876) (lf 88521357631641) (lf 88521357631641)) (lf 96718788228421268019740704) (lf 2056315) (lf 9298113862040845713436)) (node (node (lf 97318121824393) (lf 891797393983979546) (lf 97318121824393) (lf 97318121824393)) (lf 6376054855) (lf 3178765) (lf 1144024268998164538))) (node (node (node (lf 11745353873) (lf 90165322604580) (lf 11745353873) (lf 11745353873)) (node (lf 11363716797751741530148) (lf 846773493948710960) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 59930430971941) (lf 3375461)) (node (node (lf 102265051635858) (lf 8191047997842755108872) (lf 102265051635858) (lf 102265051635858)) (node (lf 33539064504349) (lf 140746079141968) (lf 33539064504349) (lf 33539064504349)) (lf 7047094321) (lf 1144037460319125600)) (node (node (lf 303139) (lf 90166933094412) (lf 303139) (lf 303139)) (lf 7121298999747529801888) (lf 141304224719037) (lf 1144024267790204968)) (node (node (lf 1342130966965370914) (lf 1071941381092343834) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 6510256153) (lf 3326241) (lf 1144039663100477540)))) (node (node (node (node (lf 286727) (lf 806241099449761800) (lf 286727) (lf 286727)) (node (lf 103365905588388) (lf 999887084515360800) (lf 103365905588388) (lf 103365905588388)) (lf 105785658228184424664186958) (lf 3522869)) (node (node (lf 14295441555) (lf 103366106251324) (lf 14295441555) (lf 14295441555)) (node (lf 1564823) (lf 1153018270220910640) (lf 1564823) (lf 1564823)) (lf 8121032805) (lf 3391869)) (node (node (lf 52229017165851) (lf 846751502105542664) (lf 52229017165851) (lf 52229017165851)) (lf 139100905971885) (lf 2007157) (lf 9150593950447406153752)) (node (node (lf 8412526040113757855906) (lf 7248412684) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 126458200121478) (lf 8658083937) (lf 1135017068803883052))) (node (node (node (lf 4764803079) (lf 98417028366348) (lf 4764803079) (lf 4764803079)) (node (lf 3288719401) (lf 1071944679627259936) (lf 3288719401) (lf 3288719401)) (lf 53332690051105) (lf 3227975)) (node (node (lf 10268893319) (lf 7986806864) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 108857825820742) (lf 12416622761) (lf 12416622761)) (lf 13429788191944845590572) (lf 864776900026302492)) (node (node (lf 14966579351) (lf 74774039199752) (lf 14966579351) (lf 14966579351)) (lf 12819325087) (lf 1040503) (lf 9150359765465805717532)) (node (node (lf 15503515783) (lf 720660609754202138) (lf 15503515783) (lf 15503515783)) (lf 1728595) (lf 1157563659344150720) (lf 7084387492795500675124))) (node (node (node (lf 92919001391241) (lf 98416626106394) (lf 92919001391241) (lf 92919001391241)) (node (lf 864788446778294416) (lf 1071946878650286116) (lf 864788446778294416) (lf 864788446778294416)) (lf 70925010214945) (lf 3227993)) (node (node (lf 12416458905) (lf 140749501890664) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 1153030364848816198) (lf 105016045559963) (lf 105016045559963)) (lf 7449944145) (lf 1135006071808557108)) (node (node (lf 123705863954577) (lf 1071941381091704844) (lf 123705863954577) (lf 123705863954577)) (lf 141300197744817) (lf 16980598971) (lf 9298185919634883772444)) (node (node (lf 101716705222793) (lf 8781541976481743814682) (lf 101716705222793) (lf 101716705222793)) (lf 122609976533143) (lf 3293453) (lf 1144024269400817728))) (node (node (node (lf 11678236816) (lf 135800692736036) (lf 11678236816) (lf 11678236816)) (node (lf 134702591025317) (lf 891809490490933296) (lf 134702591025317) (lf 134702591025317)) (lf 134155788370084) (lf 3309933)) (node (node (lf 33537319477275) (lf 6493974564656153624584) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860061) (lf 122052770775132) (lf 68723570860061) (lf 68723570860061)) (lf 111830139851395718072385586) (lf 7084324427007554584600)) (node (node (lf 15235063971) (lf 999895880608120844) (lf 15235063971) (lf 15235063971)) (lf 581699) (lf 140754468896956) (lf 8265105207707556298792)) (node (node (lf 3288702989) (lf 738678307067035680) (lf 3288702989) (lf 3288702989)) (lf 6376104027) (lf 3375401) (lf 1144052857240010876)))) (node (node (node (node (lf 548899) (lf 135798813491208) (lf 548899) (lf 548899)) (node (lf 103365905588388) (lf 1153009474127659040) (lf 103365905588388) (lf 103365905588388)) (lf 123710025162911) (lf 3473719)) (node (node (lf 12147990681) (lf 135802974240838) (lf 12147990681) (lf 12147990681)) (node (lf 2023575) (lf 103360267681852) (lf 2023575) (lf 2023575)) (lf 7449976939) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 846751503984590856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 9298023808194401697948) (lf 8121131061) (lf 6420223628153316507676)) (node (node (lf 1026919682631073957) (lf 7248510988) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 876623) (lf 8658067553) (lf 9150539918246993887276))) (node (node (node (lf 13355786375) (lf 12013142028) (lf 13355786375) (lf 13355786375)) (node (lf 11215908654132681343016) (lf 792723701350400036) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 70925010329681) (lf 3195211)) (node (node (lf 10671546503) (lf 7986839632) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 1071965570347958342) (lf 12953526425) (lf 12953526425)) (lf 69826438291503) (lf 810742500590780460)) (node (node (lf 35736342749213) (lf 74774039298056) (lf 35736342749213) (lf 35736342749213)) (lf 17114325151) (lf 2089207) (lf 6862999529118679597084)) (node (node (lf 57727112241161) (lf 8781388854094412939290) (lf 57727112241161) (lf 57727112241161)) (lf 117661972979858) (lf 3547567) (lf 9298023803242437673012))) (node (node (node (lf 900803498022609030) (lf 1112519960179884058) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 417811) (lf 1071946878650384420) (lf 417811) (lf 417811)) (lf 140752589668512) (lf 3293533)) (node (node (lf 1269787) (lf 140749501890668) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261234) (lf 130849266434128) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 8657936489) (lf 1135012668878323776)) (node (node (lf 123705863905425) (lf 87966299193356) (lf 123705863905425) (lf 123705863905425)) (lf 141300197728441) (lf 70926889492573) (lf 1144024267119116318)) (node (node (lf 828755251310133384) (lf 84669643751450) (lf 828755251310133384) (lf 828755251310133384)) (lf 1108007568553853078) (lf 3277083) (lf 9372062987713613070400))) (node (node (node (lf 11879587985) (lf 98418102501424) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 96764271657008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 108203214782563847118798886) (lf 3359091)) (node (node (lf 51131384569883) (lf 720650714149552136) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221912093) (lf 130849266532444) (lf 35738221912093) (lf 35738221912093)) (lf 2007251) (lf 9150359763266782461976)) (node (node (lf 55528894308389) (lf 103359462211596) (lf 55528894308389) (lf 55528894308389)) (lf 1876181) (lf 115457138711704186634616894) (lf 9150611973642008690728)) (node (node (lf 7315234853) (lf 8191147090228696973344) (lf 7315234853) (lf 7315234853)) (lf 6376087579) (lf 3195179) (lf 9150593983432754987092)))) (node (node (node (node (lf 1335443) (lf 98415418343432) (lf 1335443) (lf 1335443)) (node (lf 11142328850567662002214) (lf 1153009474127757344) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 123160269340830) (lf 3350935)) (node (node (lf 98966516727954) (lf 1071965570952183878) (lf 98966516727954) (lf 98966516727954)) (node (lf 3825639465) (lf 1071960072789819452) (lf 3825639465) (lf 3825639465)) (lf 909419) (lf 94567664214060)) (node (node (lf 122606352326811) (lf 891787500258377736) (lf 122606352326811) (lf 122606352326811)) (lf 4362592315) (lf 16712114389) (lf 9150341751067296202780)) (node (node (lf 11342766243) (lf 1071978764487606284) (lf 11342766243) (lf 11342766243)) (lf 1486246157188972610) (lf 70926620958785) (lf 9298167914032467279916))) (node (node (node (lf 13355901063) (lf 122057803939852) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783057) (lf 891802891542118436) (lf 106114751783057) (lf 106114751783057)) (lf 8657838173) (lf 3342667)) (node (node (lf 1253401) (lf 140754065293392) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 108858899660870) (lf 16711622809) (lf 16711622809)) (lf 17047609518) (lf 963864887921655852)) (node (node (lf 10625756950164884652056) (lf 1152996279988355080) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 70922862567457) (lf 140754200477940) (lf 9150422815860589019164)) (node (node (lf 57727649128457) (lf 792718204060696602) (lf 57727649128457) (lf 57727649128457)) (lf 1531287651155091538) (lf 3227913) (lf 9298167918430513791028))) (node (node (node (lf 147337511018500) (lf 87968916832288) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466515) (lf 90167202086948) (lf 1466515) (lf 1466515)) (lf 15369789603) (lf 3244383)) (node (node (lf 10404369013426501156891) (lf 74774038544392) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026797) (lf 1071978764487606352) (lf 35738222026797) (lf 35738222026797)) (lf 8657936433) (lf 1008923973939626070)) (node (node (lf 8265006124671624773776) (lf 1071944679626637324) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115288670369) (lf 68726792364093) (lf 1008916278968844328)) (node (node (lf 1342104577880981538) (lf 84669643849754) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 8120967255) (lf 3522847) (lf 1144031966519083094))) (node (node (node (lf 1812127763) (lf 98418102698032) (lf 1812127763) (lf 1812127763)) (node (lf 1564857) (lf 96764003319856) (lf 1564857) (lf 1564857)) (lf 1108016365720846502) (lf 3375481)) (node (node (lf 51131384569869) (lf 8191093033839028895752) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 1071978764487721054) (lf 68723570810925) (lf 68723570810925)) (lf 2023603) (lf 1035937875659374616)) (node (node (lf 125905424130211) (lf 108857020432396) (lf 125905424130211) (lf 125905424130211)) (lf 12027664488512300269574) (lf 141304358887615) (lf 8264952087519248678956)) (node (node (lf 26941055082509) (lf 846764697050382368) (lf 26941055082509) (lf 26941055082509)) (lf 68725987057693) (lf 3326251) (lf 9298185957018279116896))))) (node (node (node (node (node (lf 286725) (lf 98415417589768) (lf 286725) (lf 286725)) (node (lf 59926403915789) (lf 891800694129475616) (lf 59926403915789) (lf 59926403915789)) (lf 12839492374438441811996) (lf 3391797)) (node (node (lf 14161207443) (lf 103366106153020) (lf 14161207443) (lf 14161207443)) (node (lf 1466535) (lf 1071953475720249392) (lf 1466535) (lf 1466535)) (lf 8121032807) (lf 3539321)) (node (node (lf 103364831715482) (lf 792708307382304776) (lf 103364831715482) (lf 103364831715482)) (lf 103916399599773) (lf 1859763) (lf 9150539907251877609496)) (node (node (lf 125906229469349) (lf 6174670860) (lf 125906229469349) (lf 125906229469349)) (lf 117661167575174) (lf 9408965512754617893054) (lf 9298023798844391161900))) (node (node (node (lf 1105927) (lf 1112519958971924488) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 87968178831392) (lf 16040583343) (lf 16040583343)) (lf 6510338141) (lf 3547567)) (node (node (lf 1237015) (lf 135804584968272) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 1153024867290644540) (lf 3825541145) (lf 3825541145)) (lf 68726792478765) (lf 109961364504600)) (node (node (lf 10671579287) (lf 1071931485487497224) (lf 10671579287) (lf 10671579287)) (lf 8523341855) (lf 16443547829) (lf 900814493943431196)) (node (node (lf 15503515811) (lf 6936696432321592819738) (lf 15503515811) (lf 15503515811)) (lf 7449731143) (lf 1157564759124410560) (lf 1008916279371497518))) (node (node (node (lf 1188972292462395396) (lf 16576774156) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 864788446912544936) (lf 999889283538616356) (lf 864788446912544936) (lf 864788446912544936)) (lf 8657838161) (lf 3342673)) (node (node (lf 10805780631) (lf 130853897093224) (lf 10805780631) (lf 10805780631)) (node (lf 4228341787) (lf 1071965570348154950) (lf 4228341787) (lf 4228341787)) (lf 7449976913) (lf 837768496401563700)) (node (node (lf 88521357631633) (lf 84668569567244) (lf 88521357631633) (lf 88521357631633)) (lf 96718788228420168508112928) (lf 8523849851) (lf 8265105201110486532124)) (node (node (lf 101716705222821) (lf 891797394789285914) (lf 101716705222821) (lf 101716705222821)) (lf 103367511432038389123694614) (lf 3195149) (lf 9298167921729048674362))) (node (node (node (lf 95668115996806) (lf 90167940087844) (lf 95668115996806) (lf 95668115996806)) (node (lf 103916265447589) (lf 846773494217146416) (lf 103916265447589) (lf 103916265447589)) (lf 13134604255219359170596) (lf 3359079)) (node (node (lf 102265185853586) (lf 693629116385280008) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570860085) (lf 130849266565200) (lf 68723570860085) (lf 68723570860085)) (lf 8657707057) (lf 1144050654458658936)) (node (node (lf 319523) (lf 90167201529868) (lf 319523) (lf 319523)) (lf 9445602264933595480224) (lf 140754468946164) (lf 7896161319033439420456)) (node (node (lf 1417261) (lf 1071941381092376602) (lf 1417261) (lf 1417261)) (lf 8120868889) (lf 3195173) (lf 1117019164847833190)))) (node (node (node (node (lf 548871) (lf 891811141637423112) (lf 548871) (lf 548871)) (node (lf 11812577444) (lf 87967910199328) (lf 11812577444) (lf 11812577444)) (lf 105784551419033653416149022) (lf 3359031)) (node (node (lf 12147990675) (lf 108857020432435) (lf 12147990675) (lf 12147990675)) (node (lf 2023615) (lf 891816085681651772) (lf 2023615) (lf 2023615)) (lf 7047258153) (lf 3416479)) (node (node (lf 52231030448159) (lf 846751502910849032) (lf 52231030448159) (lf 52231030448159)) (lf 139100905906333) (lf 8389599349) (lf 6346391615862070296604)) (node (node (lf 1026915284316102818) (lf 130849266335756) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 13490512009) (lf 8658083905) (lf 1144024268058640428))) (node (node (node (lf 1122439) (lf 98418102239244) (lf 1122439) (lf 1122439)) (node (lf 4362477615) (lf 792723699739787300) (lf 4362477615) (lf 4362477615)) (lf 6510338129) (lf 3260743)) (node (node (lf 14429659287) (lf 16576741456) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 999907975236288582) (lf 12416622745) (lf 12416622745)) (lf 1957999) (lf 963856091828633628)) (node (node (lf 14966841503) (lf 1071931485487595528) (lf 14966841503) (lf 14966841503)) (lf 17114325179) (lf 974951) (lf 9297933718055750565916)) (node (node (lf 8486285992611741450374) (lf 720660610022637594) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5839167571) (lf 3162371) (lf 8264979113515059462196))) (node (node (node (lf 110511187435657) (lf 135800021450778) (lf 110511187435657) (lf 110511187435657)) (node (lf 434227) (lf 1153011673150914596) (lf 434227) (lf 434227)) (lf 141302345490593) (lf 3178845)) (node (node (lf 12416393353) (lf 140754065293416) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 122052099670096) (lf 138001394393243) (lf 138001394393243)) (lf 7449944113) (lf 864793392700719162)) (node (node (lf 106113677893777) (lf 738678302235164684) (lf 106113677893777) (lf 106113677893777)) (lf 141300197744801) (lf 17114816699) (lf 9150620974244193681436)) (node (node (lf 6789194545579406164104) (lf 84668570009626) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1108007568553951430) (lf 3326221) (lf 9150593972437638709312))) (node (node (node (lf 11678236806) (lf 98417297424420) (lf 11678236806) (lf 11678236806)) (node (lf 12685058213) (lf 96763197915184) (lf 12685058213) (lf 12685058213)) (lf 1892455) (lf 3285391)) (node (node (lf 51129505521691) (lf 6936696422425988169736) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221977645) (lf 122053039210588) (lf 35738221977645) (lf 35738221977645)) (lf 2023669) (lf 7822194189957278826520)) (node (node (lf 15235080355) (lf 96764002959372) (lf 15235080355) (lf 15235080355)) (lf 1745097) (lf 2089087) (lf 9150548923247225389096)) (node (node (lf 7315267629) (lf 8781388857392947822624) (lf 7315267629) (lf 7315267629)) (lf 6241869907) (lf 3457321) (lf 8265105231896812109908)))) (node (node (node (node (lf 9518817198302440767492) (lf 98415418245128) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1433647) (lf 999887084515459104) (lf 1433647) (lf 1433647)) (lf 140202833862815) (lf 3522871)) (node (node (lf 14295474329) (lf 999907980940656710) (lf 14295474329) (lf 14295474329)) (node (lf 9076653869361316282518) (lf 999902477678149692) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 7315742819) (lf 3408255)) (node (node (lf 88521357615255) (lf 8781496930589865377800) (lf 88521357615255) (lf 88521357615255)) (lf 9298023808194401632412) (lf 7852564565) (lf 7084306414808068325404)) (node (node (lf 3154452519) (lf 130849266434060) (lf 3154452519) (lf 3154452519)) (lf 745539) (lf 8658067521) (lf 8265105209906579554348))) (node (node (node (lf 1237127) (lf 7986610188) (lf 1237127) (lf 1237127)) (node (lf 97318524526737) (lf 792723701618835492) (lf 97318524526737) (lf 97318524526737)) (lf 53332689952801) (lf 3244363)) (node (node (lf 14429708439) (lf 16576774224) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 1153030364848586822) (lf 16711688377) (lf 16711688377)) (lf 140203773452463) (lf 837764098355052588)) (node (node (lf 35736342732825) (lf 1071931485487693832) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 2023655) (lf 7084360458003596869660)) (node (node (lf 26940786647049) (lf 792718202181648410) (lf 26940786647049) (lf 26940786647049)) (lf 1744981) (lf 3383707) (lf 1008916279774150708))) (node (node (node (lf 900812294115631238) (lf 806241101060374560) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1482931) (lf 999889284209819684) (lf 1482931) (lf 1482931)) (lf 17181712544) (lf 3342685)) (node (node (lf 50031738724379) (lf 74772159496200) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 140746079043664) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7315726417) (lf 123158725263456)) (node (node (lf 123708011454609) (lf 87967104499724) (lf 123708011454609) (lf 123708011454609)) (lf 106115557105825) (lf 70926889492541) (lf 7822194198753371848744)) (node (node (lf 828759099802173576) (lf 1071941381092147226) (lf 828759099802173576) (lf 828759099802173576)) (lf 6510272597) (lf 3293467) (lf 1144030867007455316))) (node (node (node (lf 97317584773257) (lf 96765009854512) (lf 97317584773257) (lf 97317584773257)) (node (lf 516153) (lf 1071953475720052784) (lf 516153) (lf 516153)) (lf 131407143526599) (lf 3391859)) (node (node (lf 33537319477261) (lf 720650714417987592) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311917) (lf 130849266565212) (lf 68723839311917) (lf 68723839311917)) (lf 2007219) (lf 9297933715856727310360)) (node (node (lf 88253503491431971867082756) (lf 103360267517964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15302557896) (lf 115457138711701987074490430) (lf 9150620980841263448104)) (node (node (lf 4094009357) (lf 792721502327144480) (lf 4094009357) (lf 4094009357)) (lf 53332555816989) (lf 3244331) (lf 9298185950421209350228)))) (node (node (node (node (lf 10872832134) (lf 135798813687816) (lf 10872832134) (lf 10872832134)) (node (lf 11879702695) (lf 999887085186564128) (lf 11879702695) (lf 11879702695)) (lf 139653010940062) (lf 3375425)) (node (node (lf 116558702772370) (lf 1112519963132674118) (lf 116558702772370) (lf 116558702772370)) (node (lf 3825639449) (lf 103361341521980) (lf 3825639449) (lf 3825639449)) (lf 876643) (lf 774704902311346204)) (node (node (lf 10805829783) (lf 74772965359624) (lf 10805829783) (lf 10805829783)) (lf 4362592303) (lf 16712114357) (lf 6420241642551826022428)) (node (node (lf 11745435815) (lf 7248609292) (lf 11745435815) (lf 11745435815)) (lf 5436465223) (lf 8657838145) (lf 9371954890327439704108))) (node (node (node (lf 13356032135) (lf 12013338636) (lf 13356032135) (lf 13356032135)) (node (lf 97318390276241) (lf 891802893152731172) (lf 97318390276241) (lf 97318390276241)) (lf 6510321697) (lf 3178833)) (node (node (lf 18143619768329) (lf 16576774236) (lf 18143619768329) (lf 18143619768329)) (node (lf 9150449853405299277976) (lf 999907975907491910) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 139654017630382) (lf 1008900884195442732)) (node (node (lf 10625756967207516225564) (lf 720660604922314764) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 96718788228421268288241712) (lf 1153058410315284664) (lf 1008916278163537948)) (node (node (lf 89464347826477860678582308) (lf 846761397710192666) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1745107) (lf 3260681) (lf 8265006138411358617658))) (node (node (node (lf 147337511141389) (lf 135800424103968) (lf 147337511141389) (lf 147337511141389)) (node (lf 1482805) (lf 1071946878650482724) (lf 1482805) (lf 1482805)) (lf 15504007331) (lf 3277151)) (node (node (lf 10404369013426366930962) (lf 1071931485486940168) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026781) (lf 1153043558988234832) (lf 35738222026781) (lf 35738222026781)) (lf 7315529777) (lf 1035945571703898198)) (node (node (lf 8265006124671624741008) (lf 792723697592205324) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 141300197695665) (lf 114852675792889672658419772) (lf 1026930677478359080)) (node (node (lf 1342130966160048162) (lf 999883786651680794) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 6510272537) (lf 3211553) (lf 1117015866312949856))) (node (node (node (lf 1237139) (lf 135801498042416) (lf 1237139) (lf 1237139)) (node (lf 1515687) (lf 96764271755312) (lf 1515687) (lf 1515687)) (lf 1108012517094375590) (lf 3408249)) (node (node (lf 10805813403) (lf 738665112659066888) (lf 10805813403) (lf 10805813403)) (node (lf 95509714830349899919622172) (lf 130849266565224) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 2056419) (lf 1117002668952191000)) (node (node (lf 125905692565667) (lf 108857825738764) (lf 125905692565667) (lf 125905692565667)) (lf 12027736546106338197510) (lf 140204578824415) (lf 9297969755648862617644)) (node (node (lf 59926672416805) (lf 846764697855688736) (lf 59926672416805) (lf 59926672416805)) (lf 68725718556701) (lf 3359023) (lf 9298276029010826690656))))) (node (node (node (node (node (lf 548869) (lf 806229004821676040) (lf 548869) (lf 548869)) (node (lf 59927477723149) (lf 891800694397911072) (lf 59927477723149) (lf 59927477723149)) (lf 1826911) (lf 3424565)) (node (node (lf 10537345171) (lf 103362079621180) (lf 10537345171) (lf 10537345171)) (node (lf 1466519) (lf 1153018270220877872) (lf 1466519) (lf 1466519)) (lf 7047274537) (lf 3187075)) (node (node (lf 1302559) (lf 792708308187611144) (lf 1302559) (lf 1302559)) (lf 139100906021037) (lf 1728691) (lf 8265105198911463276568)) (node (node (lf 125906229502117) (lf 122052099571724) (lf 125906229502117) (lf 125906229502117)) (lf 126457260597382) (lf 2105473) (lf 9371810775139363586092))) (node (node (node (lf 1543577607) (lf 98416625664012) (lf 1543577607) (lf 1543577607)) (node (lf 1450033) (lf 1071944679627227168) (lf 1450033) (lf 1450033)) (lf 53332690051153) (lf 3162439)) (node (node (lf 10268893331) (lf 6979977267) (lf 10268893331) (lf 10268893331)) (node (lf 8120639529) (lf 1071960072790048828) (lf 8120639529) (lf 8120639529)) (lf 8389501029) (lf 774704907478728732)) (node (node (lf 12819095707) (lf 1152996279988125704) (lf 12819095707) (lf 12819095707)) (lf 12953575583) (lf 16443416757) (lf 7822194192156302082076)) (node (node (lf 11745419399) (lf 720660608143589402) (lf 11745419399) (lf 11745419399)) (lf 7449862223) (lf 1157564759124213952) (lf 1144024268192858158))) (node (node (node (lf 1188972293469052934) (lf 135805658841100) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 864788446912544912) (lf 90166933454884) (lf 864788446912544912) (lf 864788446912544912)) (lf 6510223393) (lf 3490133)) (node (node (lf 10268893321) (lf 130849870561384) (lf 10268893321) (lf 10268893321)) (node (lf 8254873627) (lf 1153030364848783430) (lf 8254873627) (lf 8254873627)) (lf 7449976881) (lf 864790094165835828)) (node (node (lf 88521357598865) (lf 84669374873612) (lf 88521357598865) (lf 88521357598865)) (lf 106115691421857) (lf 8389615675) (lf 8412724189696705167388)) (node (node (lf 97318121808009) (lf 891797395594592282) (lf 97318121808009) (lf 97318121808009)) (lf 122609976631495) (lf 3244301) (lf 1008916280579457088))) (node (node (node (lf 10604380294) (lf 135800692539428) (lf 10604380294) (lf 10604380294)) (node (lf 12685090997) (lf 891809488611885104) (lf 12685090997) (lf 12685090997)) (lf 15369789605) (lf 3408231)) (node (node (lf 1286173) (lf 693629116653715464) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 140746079174736) (lf 33539064438813) (lf 33539064438813)) (lf 13577380159482921549872) (lf 6346436649659320827928)) (node (node (lf 811043) (lf 96762392346636) (lf 811043) (lf 811043)) (lf 9445602264933327044768) (lf 140754468946108) (lf 8265096200508301541416)) (node (node (lf 3288703013) (lf 738678305187987488) (lf 3288703013) (lf 3288703013)) (lf 8120967193) (lf 3227941) (lf 1144040762612105318)))) (node (node (node (node (lf 286739) (lf 98415418146824) (lf 286739) (lf 286739)) (node (lf 12617908397) (lf 87968178634784) (lf 12617908397) (lf 12617908397)) (lf 105785658228184424664186910) (lf 3408183)) (node (node (lf 14295474323) (lf 108863664291910) (lf 14295474323) (lf 14295474323)) (node (lf 1368215) (lf 891816087560699964) (lf 1368215) (lf 1368215)) (lf 66527500738601) (lf 3539325)) (node (node (lf 52228882915351) (lf 8191201120230085984264) (lf 52228882915351) (lf 52228882915351)) (lf 7084401006900703232156) (lf 8121131109) (lf 8264852999531353325596)) (node (node (lf 1026919682362613922) (lf 140746078945292) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 13490503816) (lf 8658067577) (lf 7896161321232462676012))) (node (node (node (lf 10134560903) (lf 108863664209932) (lf 10134560903) (lf 10134560903)) (node (lf 3288703017) (lf 792723700545093668) (lf 3288703017) (lf 3288703017)) (lf 8657838175) (lf 3342663)) (node (node (lf 10671546515) (lf 7248412723) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 108858631127110) (lf 16711622837) (lf 16711622837)) (lf 8523735147) (lf 774711504548495400)) (node (node (lf 8191210140627843104918) (lf 999873891047030792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819226783) (lf 974935) (lf 9371720694350722990108)) (node (node (lf 1384489) (lf 6493992588950267789338) (lf 1384489) (lf 1384489)) (lf 14430150867) (lf 3318163) (lf 9297996781644673400884))) (node (node (node (lf 110512261177481) (lf 135800021680154) (lf 110512261177481) (lf 110512261177481)) (node (lf 483379) (lf 90166933553188) (lf 483379) (lf 483379)) (lf 17181712606) (lf 3195229)) (node (node (lf 101715631349897) (lf 130853897093228) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001528610971) (lf 6980075600) (lf 138001528610971) (lf 138001528610971)) (lf 8657952817) (lf 1135009370343440442)) (node (node (lf 123705863938193) (lf 792721498568917004) (lf 123705863938193) (lf 123705863938193)) (lf 106115557171377) (lf 139654890217658) (lf 9298275991627431346204)) (node (node (lf 828759099802173604) (lf 999883785980477466) (lf 828759099802173604) (lf 828759099802173604)) (lf 1108007568553951382) (lf 3162395) (lf 9298167925027583557696))) (node (node (node (lf 10805715081) (lf 891811144321777712) (lf 10805715081) (lf 10805715081)) (node (lf 134702859460773) (lf 999895880608383024) (lf 134702859460773) (lf 134702859460773)) (lf 61029942616135) (lf 3457393)) (node (node (lf 33537051025421) (lf 720650712538939400) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977629) (lf 1153043558988234844) (lf 35738221977629) (lf 35738221977629)) (lf 2056437) (lf 7895981166252251250712)) (node (node (lf 1017911383462019235) (lf 96764271394828) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1876169) (lf 115457138711704186634747998) (lf 9150593959243499175976)) (node (node (lf 4094009381) (lf 792721500716531744) (lf 4094009381) (lf 4094009381)) (lf 8255152219) (lf 3522857) (lf 9150548947436481200212)))) (node (node (node (node (lf 1204359) (lf 135798813589512) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 87967910297632) (lf 7449485359) (lf 7449485359)) (lf 140202699579551) (lf 3359035)) (node (node (lf 14295670937) (lf 108863664521286) (lf 14295670937) (lf 14295670937)) (node (lf 1515577) (lf 103361072988220) (lf 1515577) (lf 1515577)) (lf 8255283307) (lf 3441023)) (node (node (lf 10805829787) (lf 891787498379329544) (lf 10805829787) (lf 10805829787)) (lf 9298010295745849426076) (lf 16980582645) (lf 8412471988117571960860)) (node (node (lf 6912548903) (lf 122052770775052) (lf 6912548903) (lf 6912548903)) (lf 876611) (lf 8658034785) (lf 9150548925446248644652))) (node (node (node (lf 1368199) (lf 16576544780) (lf 1368199) (lf 1368199)) (node (lf 106114751783081) (lf 846766895268331556) (lf 106114751783081) (lf 106114751783081)) (lf 70925010329633) (lf 3260747)) (node (node (lf 14429642887) (lf 130853897093200) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 999907975236386886) (lf 12416524441) (lf 12416524441)) (lf 17047609574) (lf 864785696119324716)) (node (node (lf 53330676293661) (lf 1152996279988322312) (lf 53330676293661) (lf 53330676293661)) (lf 35738221944865) (lf 2023639) (lf 7084387479601361141788)) (node (node (lf 57727649128485) (lf 792718202986954778) (lf 57727649128485) (lf 57727649128485)) (lf 6241820755) (lf 3178761) (lf 1144024268595511348))) (node (node (node (lf 900812294652502150) (lf 891811143248035872) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1532083) (lf 999889284478255140) (lf 1532083) (lf 1532083)) (lf 6913040483) (lf 3162463)) (node (node (lf 10404224882845128286226) (lf 74772964802568) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1548349) (lf 122052770775120) (lf 1548349) (lf 1548349)) (lf 7315726385) (lf 136352864796792)) (node (node (lf 7084274890716363292816) (lf 87967909806092) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197728433) (lf 70926889361469) (lf 8264916056523206393896)) (node (node (lf 828759099802157192) (lf 1153006175592775706) (lf 828759099802157192) (lf 828759099802157192)) (lf 8120885333) (lf 3326235) (lf 1008923977697722454))) (node (node (node (lf 96767761850504) (lf 135801497845808) (lf 96767761850504) (lf 96767761850504)) (node (lf 93696104730989123072213014) (lf 1153018270220681264) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 131407143526567) (lf 3424627)) (node (node (lf 51129505521677) (lf 738665111048454152) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311901) (lf 122053039292510) (lf 68723839311901) (lf 68723839311901)) (lf 2056439) (lf 963880281621315608)) (node (node (lf 88255274378863047984037892) (lf 103361072824332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1630279) (lf 141304358985967) (lf 6862999537914772619308)) (node (node (lf 7315365933) (lf 792721502595579936) (lf 7315365933) (lf 7315365933)) (lf 68725987057749) (lf 3260715) (lf 8486511197877514797142)))) (node (node (node (node (lf 872488965) (lf 98415418376200) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 999887085454999584) (lf 12819243183) (lf 12819243183)) (lf 1144037465621446814) (lf 3408193)) (node (node (lf 116560313385106) (lf 12013240400) (lf 116560313385106) (lf 116560313385106)) (node (lf 8120639541) (lf 999902478349353020) (lf 8120639541) (lf 8120639541)) (lf 1007723) (lf 864776894858919964)) (node (node (lf 12819112095) (lf 999873890375827464) (lf 12819112095) (lf 12819112095)) (lf 4362592287) (lf 16980549861) (lf 6641602571436743295004)) (node (node (lf 11342766215) (lf 130849266532364) (lf 11342766215) (lf 11342766215)) (lf 6376005711) (lf 141304359002361) (lf 8486529189186280128556))) (node (node (node (lf 1122313) (lf 7986806796) (lf 1122313) (lf 1122313)) (node (lf 106114751766673) (lf 891802893421166628) (lf 106114751766673) (lf 106114751766673)) (lf 70925010313297) (lf 3211601)) (node (node (lf 1677910025) (lf 12013371496) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 999907976175927366) (lf 1531963) (lf 1531963)) (lf 139654017630382) (lf 1026915282704957484)) (node (node (lf 10625756967207516225560) (lf 792718200033984524) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 96718788228421268288241696) (lf 136905708437688) (lf 1144024266984898588)) (node (node (lf 97318121824421) (lf 846761398515499034) (lf 97318121824421) (lf 97318121824421)) (lf 2007253) (lf 3293449) (lf 9298023806540972556346))) (node (node (node (lf 1206988891270258692) (lf 98417028988960) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 93091568025198314593337380) (lf 1153011673151111204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 126459139874978) (lf 3318163)) (node (node (lf 837756402579759250) (lf 693629114774667272) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311931) (lf 7248609360) (lf 68723839311931) (lf 68723839311931)) (lf 8657903697) (lf 1117015862554853472)) (node (node (lf 8265006124671490523280) (lf 90165322481676) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 141300197695649) (lf 114852675792889672658288700) (lf 1035937876733116456)) (node (node (lf 1342130966965370924) (lf 8781650062872800903194) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 8120885273) (lf 3244321) (lf 1144037464077221984))) (node (node (node (lf 1269907) (lf 98418102730800) (lf 1269907) (lf 1269907)) (node (lf 1515671) (lf 999895881279586352) (lf 1515671) (lf 1515671)) (lf 1108016365720617126) (lf 3424633)) (node (node (lf 103914654638235) (lf 738665112927502344) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899516968988) (lf 140746079174760) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 2056403) (lf 1144024266716463128)) (node (node (lf 125906229436579) (lf 108858631045132) (lf 125906229436579) (lf 125906229436579)) (lf 98531217821735768159698950) (lf 140203773386943) (lf 7084387488397454164012)) (node (node (lf 33538393350157) (lf 846764698124124192) (lf 33538393350157) (lf 33538393350157)) (lf 12839366271999406669852) (lf 3440943) (lf 9372063005305799114848))))))
set_option maxRecDepth 524288 in
private def p18600 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158e56884db15a90b4e1b2807705a604a45b642d3805a0d945bc8225041e1c8c082807f003a039412c82d30afa115420e43d196ee0e742b185d902520f422e8c6890ba116f603f80e48aeb16f42f0456383d2089c03b85630252018c082820f0e3a08ac388804f0e49158e2b1842316ee0e744df81e90af20e942c38407044e2de4112820f0aea168c19b80a50e5a168439145a38722282458e89528aeb089c1078587080e2cdc19b80a50e1a1cbc391852b064a15d42d183630d221cac14b82b10d261434388867b092214e259bca0f0ab628222b1c9bf0af227ec2b145d98bb203cc07c89a68bb3282407589cc8ac7158c4df43d18bb20f4450449bf937e2dda327cb370c9d2dde5e08ba11556280407c8b77072225ec02e8b8d8b9a186c32a8b8c978313745dfc4e31585133e2678ae89773283c26d8a1295972ee455884e515952ee626d84dd156927ee03184ba937f0e744d2c3a515ca135c570497592ea2ac41d08ac892eb131c26e8ab292a304a45dc4941934a25444a080ed12e926964d280e901ee26fa4d2c9fb01e226925dec5b917771a242e24751803e1d424aac95500b12ee60708bb7802e019a2e7c01f0b9d26a601680508af715ec11284ba92ab171434485b9128b030c021493d927a03d407580f9128924f64aa80fb01e624f24aac95501de26a25dac4fd08fa12fa5cec44308012db60828b9c8f0f2db456885570f0d2db62aa855b17462b523c3cba315cd150e0738543130a03cc3b589428a87039c07780fb0a851d460dd8b148ceb19d42754699976a03722ecc0e701d603e42a1c76b13990f4607380f30ed6269a052c10501a601fc5b6842101ca095c16984ff0a860f44052827f06c61d443c383250a5615bc08986990cc217625dac00f03c12ece00281e096e30e941ce8a1116e226322dec66d0b792ec60618046975f042c5d6c4311757030c09d4ba987fe2dfc31f45bb82521daa024c6790b76011e0248001008d2e9e2e48b8102812e9612b82d28bc7186c2f14b0f8a6e2c3a5d1c121172d2e86558855b15552dee19b813c8bef2dec16185f70ba6036a5cfc18f04d20a525cec20f0e452e6e5cc8ab3074e2ab25ccc3a1073e2b025cbc44d0ac52e5627884fd0ad12e4e2bc84ba9723145c2b44b8f8a960b4a5c6c43d08012e2e214840096f70e4c5bd4b89819a0a525c3c0c900a52e1630d85cc970715dc25d4b818cda17825bfc6890c9d2df629b83d096f70b0c0ef4b7980d601b4016807696ef07a40f68a8e96eb03e42004b73805a01bc0334b7181ea01725b7c01f00b52db629b85330841106629b853308312dae142850508f52da60e480568b9f01642e185c50d0e1a242e785b901b200240224b67803e01122e9c66d0ba5158e2bc841c8ac315842b1850896a300cc1c6838686bf040c5a8434d869a0d7c14a4b6584b6096400e4b638872111c50a46018cbe1802222c6450caa0ea41c883fe885f10bc222842d08722bba222c42f15aa109456e442f885e111421d8acc96c3047408f829496bf197c3354b5d856e03425adc0b1079d160e299858296b301fc00e4b5782c6179a5aac94f01e227c25a9c5cd0932186c31dc63b07352d461368312969f016c5a6c3a91697173430d86449693016c2e38b47808a2d1633c85ba8a8314c42a046698d1219a2588cb1104c126de07b89b68593093c1644b438d261a425a0cb090b852c3e1d783d08c0f1a0430346178d26185a338c1a108f9182e59d8260899f139426d84cf15c90cc619884b88bd706f413b8b0f0bd516ce2d9860a84c3093413045ed8ce217b259fc2570a9a0b5259ec6210cff1a0433f4b3b8c0a19f259cc13b0b8a2cde34485dc8c4716cc311467393b226440748a168a7b14c428e82af0a790a6e162829a8b6b16d433984ea966b116423e4b118c3e1816346860485370a6c12681b903662c44131460d8b6a183413b46658d261992337c6710cdd2cce280829484e709541394b3184da063a597c1f103e625ba4aeca3503f22572596c6f307c21bb22b5c1690359159e2b584ef0acd2cae29885190e050b4612b82d08a3714c428d4b298a4215a2593c31d06862c9613b8b0f0c391d96298876486d314d40d2845d08f50d961b4827b06c92c2e1cd805f161618c228dc2b90a3614fa591c2b701a20a3c0e9476d84f60a240e9476b80fe03823b4c2b703a9048e068812305291c2e1ae834b0529184615a85408bff086c13b85ff0d021842384c53105721502382c0ad01a1075e0d0847e83a3074413e81d68e070ae429f43d58e061c1438483d50e151d9e15d85408ecb0aec29f47078e0e1db43b783d50ed11c1e383876b07ae1d9a383c3db07c21d92381c7010e0e0f5c381470187b60f843804b218352116423d4b1f8a3214ea583c06700d2015402980b5065e0adc58345f18d0e17c258ec05d08022c6e2e486518cda194258cc021037201122d7c5af0bf117a632f85e88be71a242f945e78046179c02d4b17836a2c560158044842f126c10b81dc86cf0acc1b34b138d1a19d2313c6870c4d17962f286890b712c4613b8603161f1a4c3064b0d8be22c2e34385c296131a1c2e745e782ee171c33c85e6810f021c00e4b078a6a068414a417b82f60072582c2b302a20342240c533096a06a42404775890612343ba4b03815a0f3a580c29905b20cf222bc45708e5) (ReplayFast.packedGroup 6 0xfcc06c4c05842a088454d8c0389360772600c035006e0a52581c3a51605100e093840297ff19e42104bfd88aa1b825fdc019031d2fe615f8bf7893207e40f08b0d00b92fd6210841b17e715e422a4b15977a158a2d1c03d05290b1e0dc8b14858b0b1416385a297e307ec02d4bef87862f9a5f6c2b1039d2d5e0fd81b716ad2fae0908b7297d301bc2a18b6116e52f9e1d2846f06f12f965dd805a8a4f026c04e852704e52f8e1e1837a97c3171c5a285e097bf18c432c4bdd893618c25edc503079d2f6612f84870bc12f5e00d818c978b07ec0da8bc50bc12f560f5805a97a707c402d4bd18016179a5e7c11700d92f365de805a97970d6c1244bc9822e2db25e3c3290c351d463a88bc5977a2dba0a1c06f005a050c08f811d178719d40284bb981921c425dac5c300bd2e862d585a90a9216125cdc069028a01b25ccc32d0a9a16125c8c45908f52e3e033803505292e361d783ce96ef0fc406e4b7187d60ffa2dbc3eb0b6d2dae5c2805896b71034316c65d0c591c461c6803300a5197e2d781dc806300c44b945c582c607722dbc42507fd092e2db862706f5005631d85fb002a0774012821500c904560ee85fb0c7500c654c8031022a092c54d8121152a0e8c54680390e021712125c3a702422a5208aca99006204545b88a9a822b131c32f8a6080632a6454981f916d62d6c442888916de017448580e701e226f408c811500fe1714064867500ea014401885eb0e220d6c108824a96d72d6c08385c3022e2dac4de4b5b95322d6c5b8c6890b89199e325866696db03f43b54b5b95322a4c0fc8a9b0926131c530807316da2d6c02f80e701e21dac4de4b6d8b96170c2d7806b00ce085400b8039151a077c1b582bf0b620fc407289bc96d72a4c0788a9909322c1a5adc073003e008c4858a37005a2c0259bc16900392cd61de850896430d841244b1f87321002340c0fd0d0111a623384690a112c7622c846a960f2c241f88b0701b12c4e58483f101ba2c1e00885b0960711bc12f4b0181922b2e0e38050937f0afc0f049a5803e0162380c0730d270884034468d893216c2345c20316dd17162e28a60818b031406582948d1301cc337c22100d509de33782768d0f00e4036468180fe027233cc54d065a2e9233bc01b013519d60e181cb0529198601c80668cbf01cc0358067044200e454d83a515190a9600f82a4824702a40914657805a2c1a2b9c4f7176915c60f38b2e8a730f9c38044578a5a115a239c52d08e50f1629783c48a5314a429c452b8a5615ca2b7c52b0add0dfe295857086fb0dac1bf437986d60de212fc36b06f90936126825e84c70934131437b86d60dea312c31b1601186e12b8b8e840308041ce8b988bdf18942f745db8c4a176a275c68109d5005630d80148bf7186c2fd45d78c36175a318c6890c61191e33086468c971a3433a46398d1a1a2a2fec6930bf9186632f86188c6f19e4325462b8cf218aa2d8c6870b6116b634385ac8c6b1a1c32b44eb8cee13aa1cdc637073518ce31a839a8c6318cc1cd46138c720e6a2d8c631073509de3098276802b16c400a45ad8b5a0052338c5350ce125d61d88b5a8f0f14d459a47678a621d9a396c531163d184629886108e0714c4381471d8a6a2c820ebc53503ad0b5612b82d48b0b14cc2c245818a66160229fc5310a7d14ee298853a88fb14d423e447b8a6a11ea23fc53508fd05be12c816e8cdb14dc58143cd8a6e0f321e7c537079d0f4e29b83d289f713ec5b5465d8cda1972388c295019609a404d423780e603244d481cb03862d8411b81568e1b0f0c1cd837b0c661a24314456b843a15aa348c21d052919ae11084b8846f2d840398349046e0a5401a80648bd700bc2f5461583f2016a2f5c03105290a965b38043054a17aa307c1f900bd170630d85c08bf30e442fbc55b080117860158b668bb3030c21e81408ac700ac4a240418082158c2e6ca990b8b135c54b45a384ee13ac589860e8ac70e7426e8a8e814b0e442fb40418082029419c83a31562135c5574543806e088c03444cf8a3e15a2201c12505290f4600780dc86732b6426b8ad684032e6c1d183a515b502961ce839f09ba2afa020c041014a0804565839d074a133c2b3878703d2089c10786c2840302941008ba3134a25d2100c691014b0294565839d17720cdc1138365008208042b386d284030294565839d0bc2158a052c0410672029407389510bb102960f48041044e083c0528129020a1a9a052c2010af207a425685870082089c1e8833701490f461008579067207a459b85a308461072100c33912ea0e945728ad30ab6080450880f907222e345b84339873a2f02052c407041e1a9c082812900d6089405242d3842a08ca0c5c2770c4a1852020c22705a60484037818b0ace2b2c1ce85630a8617840f48041041e1cb40a6878480830e742f0839104620ce44c7892700ba007c01585cd0b8a186c34486550b72100420183e30081062e169806f02421c342a183d1172e062a17fc5a7172216a20c5c3a5044e0e4c5698ae5131a2494100855b00ba007c2e585c50cbe1a2433585f90c3216e42558461162a06bc1158231036a0bfc525825d0726083c0ee816103150f4609083d08e1b0b4c348c121073a0f465cb897485a7089c1e88acb073a0e945dc84cf066e07a42b180f905a517862ab855b15cd)) (q (ReplayFast.packedGroup 6 0x1f743c2877d05b21e023eec7dd0efe0b943bc47dd85be0bc43bb40a78156029c00e47d98162007237bc47507150f76057801c87b71bdc1ee86f907b61bf21eec3df07ba1f7237bc7d70dee0f9c3ec47e584520654593454d8a2615323f0c491090e1f9229cc5350a6612da1eac3d50a721f841ee83d90fe51f863f783e30ff114e61f2853907be1fb23aec0a3013a095454a45eb8bd6015a251c4a3091a12443f044a38ec2122c3ae4349949e291c1a489e9088230ec6188a5514b613646334349948e128c51c810306922eec31f8869147a0ea2434ca4f0872291a251c4a3149e2f244d883f11876258c52d8a47040e156c02e85c90ca2100421f842714be29545cb8c488947293c5e489b107e230ec4b18a5b148e041c2518c45020628e4103855b00ba170c2e48b070ca2124c2008a5d087e109c52f8ba314a9128e1cf812114a90d2661d84a314b6258c435886900b2017400f820311fa28cc064834918a9311661d8a5b148e311403984dd146530ee4b18a4f01ce31840788c3b13d1128e2518a5b148e3164633ca5f098a137452e8c571465316662c858708a931662518a5b148e113462c44a38846296c4b18a4f148e29541cf83eb18d2128c2008b4d18cd31a62288a5b12c6293c07380fb01e228e44d88b6d00fe07e40a581490136038c04e830106da1ae2618ca4f07d6291c4b18a5b073e128c2008c3118cf12a402e44a38c9a19545c2805900ba001c25185b098cb03c41f880d898c72c6c1ff4a3d873a28f401c83a114ba0e7c52a8ba30e02297c2728a32987730ec4d84c6181ee258a62fc63f18a53176019838498b70fac1cf863098b3136452f4c578af2088425d4c5580ea057a629c43907513146074820300b902ce05980a900a5313e2ea85af03bd074e15b81d2978715bc51e452787460f0c609434981920d241aa835b0a4e17ac03e8bc2989b099c04d4bc380ea2f0a625c49903c1311e015837a988b311c62282211893131452e4c4592c631140f2805d0b8e2d14623886b10d2131426c8a5d14be150c0348025006a00b438588fd049206bc5b34c4792c60834622c1f90d4d11ee0d4847a834700745b281a30529310e00c81909657089408f806a8a372cac28d83748e0716a42d385170e05151601c806886ff15141bf4c41863e0cfa2a4c5490b052e2e1f58b8a987f008c102805a987b081423185e698370dac60d4bdd8af212f2333c0f717ba3072239c66708e530ee08b876a987300d43854c378a522cf419e4b35877e2cd261ac447184e2512619cc2f18632d2c60e4c2f803e30b607b80589843007c6104c2b873a30a62238563184f30641d449bf8be62eec24c81f900b600144df80e2984b03c45d9c3f107fd03562f98bbb093207e4318805d00b603545d9411b81fa046c3b54c238242019a0adc12102b5308602d8c1f9776307c31f83a8983f00ac2e185c70c4e2d1402183dd06f5307622083a898372c0c2498656983317043224b69873a2da20bbc5cb0b8617a4313825f090e120c0bb4be582c605da5ecc39d003e2f945ec4c058c5619025eecb4b00b12f6601585b90c522f625b4c02b00b2170c2e38627168a2f62592c3f10c612a6e09086889533048420e424380e61a241108b6106b607141214a97819a2da20c3c525030d17960dc85e4952b01f414a4a9380122512546cbdf081913261f880c3027617742ef85d1168a036400184c894c302ec04f45e58042118c16385e502ed27e6010824a937b0f0c206456f871a15ba4b9c3230bfd22261d28bdc910f1a44441c12b00cd1cbe0d1816e8caf18ac3194187830e09ca2e6c4990c61160624c81ed03b915d624c81dc8adf00cc1c386570709153614f852889930024021432d8a9a0cb42c04213964a0cf2020c575027500c601889f912e615bc2e68041099205c4016838d070e084c387c07f0d2b0074325c1a508ba05ba109c4c900820e344b985cd0062222453081fb02e204141098724808325cc01889f9008215be07b8a92841700b403886910cea2a52020c4c912e62224530820b0b9a008c02c802d00fe00740b08a930b862a341b58a9900822a5a10bc3c30f29082e4de8a8d15260fc4018810512e6173401189f91112298402c85c90ca2172c2d785c303f60dac0b88883110e082c0b1821715361c3c21e840707fe100439483b7077211542c385790e5e15142b786950c96127402085b096e30a5454ac0cd13511c3e0188451151a2a541e189f9086226f4082810b0e8a1c3c51bc0b507a522262e6816312e6173401184c9005a01c403481f100be2c3460248858a3e11aa2e6c889110a132451b8b710b9a298260bc3a70b612dc6016807116e22b2a60ac07f003a05a414a8127043e0192609c0e907e6042c20686590cb6174431580d900120dea348c0670d2201a2608c3291749303e111822505292b2e016807115952fe6095812d05292dc60338069019a031c348c32f0d212a5e5fc84990b620fac072812915290ec61d88b7c921710ac5b844c9806227e44b9890b003e2a4c07b80590b8e2d142b18a8d018610f42e48b810276041c3308077007201b41108a9b044e050418f8883110e25140238a97004e00a4150860d0c3a132419e4c0d8792158a125c56300560e8c1e1824a879316e45dd89a487670f241d94c0b810230261e383b282ff05fc00e4c078216) (ReplayFast.packedGroup 6 0x3c44e84d2f960e170a18cc2090631186e30d86790b4d2c2e1f88b0a9a5b0b0c07781db17692e762a98b9c99af09b466b4d2b817209ce1e684f3075e33cc62c810304e501260da804917e12aa62158aa897d30b0c0ed40cf805a01bc0678be89a1f03bc07489fe980f01f46874a5b81d2296c6034d2982d60072132c20f04ca0a52603c0e9180d349e27284e315fd3496090806c9a470f043158cb48553019c00b809b0552055a690c2690145347e5be842094ff135453f4c05980a157a68ec4d514f5107e29b8533083d346e31f8c8a994b156c0798400819f033c6524d198c4e320a68bcb8d0e0934561d7866d01351b5e06882bb0dad344e62d8659192127d626a89f49a2311e41c54d0f80fe04ba382c9750142027415687049a1b05ac22f47f3804a1fca478c42711e1342e15f82fc8a9f15f42a74ae180f22982263c4d7098e2b82684c3eb19192f7e1f98bdf0819341e26b89889a0b0c240c74d0385e20932680c1610ae933f621a8cfd0f0133fe041801c99fb0f0c31e8635081933ee12a8259031d33e612d8255013d33de54184cb151133d6136809e99e7031c03e809c99e3338c4b741c98392070414a4cef842a33a2676c2bf03c5038e08080e28173031c03e80b899d709b462c4ce9893207cc2e2461387e203cc3094a8589aa131454240eb87e203aa543c4d509b22a1a673c4d115fb138c57e4971898a25c2672c4d512d9338e271899c825b04b45dbc2250d0d03960948bb701c933864ba801c99bb0fc466e4cdf84da0c4266ec0ed07fd336e112812d00d9336604180e4881b042c1f9840c81d703ac3094cd780fe040404d4a8d87d610ac5464cd5952e0a52669c02d16c933460e28ccf84d2064a637c02d18dd333607a80fb1411332e2de810499932c6c02f4883806a220a663c3f101e21002662c129198701b400b80e4998314cc29b812108410c66136810306aa0c6265fc0370d2132f603980390cc204743484cbb8a6a14dc01c838a997301cc10f811f00c9238e1f883eb11c532de06489a89447109c21f8a2287bb0f740388545043e0874330802d193226a45b280cd0416327429a838a87bb072c0388545043e08743308b37005a2d9464e838b0a6a0da41ee4c0382c6300a485c0f7121532d61d28c46996707c44f44cb1873e0fcc2d84c1787d6126c60b4b0380562c0a64fc1c5193d32be1f883eb139d221e0168071110d32b61f9810b01b52bbe21a844b15dd32ae03381250d2132a608b8066994f04a4033823500d932960e48050994701fc080826d01413286090806a993f09940c94b8f96c22e3a64ec537016a0a5264dc103018a055a1eec02d07ba19d264cc0c7135131be0388068982703cc63747e585421f925adc3a318252d060788b4085f30e8c5ad42e385f20b8a5b4c39d18390a7e00f8b68849b0a7c1264c6787e2319a5a5c58f16950e56009839497f7007c5fd419989060662622c513188925d629b8974992f09b40c94c9582022502649c24f04a207d40f04c9187d61032647c0f104a6093c5bb4331866212da49ec26d127a031404d4c558b5e315208cc39d172d037e07f82cb0232037a646c43107860e8c206408981120072645c39f084e0ea23c0c39f0f012aa61f58400954b00c45528aa8991307e4610c39d18412a9626a8aa4967706e459d4c8786d60fac1d185b0990b2d143208c52990700ac2af4c81911218a263fc02b0b86189c2af4c5f80e6297261ec0f1134a2eec62f4be3875e0f325e3c3eb182d2cee0b18c3c966f00b40388692860f0c1c5e3424d849a2cec2a6494180fe037a49ec03d166d157e1d18be28963151c2af4457927a25020ccc1990962115a63ec50f091e0a9c2944c558b96016a5a5c50d092214a2126c5130499148e29182728be307cc4ac43d18a2e14ea164c54705910ca619482d483b717c458481df03b60e641e84b4187e231545a0805c8a3b2d2c02e42af8a3a0abc29f4c7b804631e60f88b4e81670cbc0298055016603340ce829498ef0adc14a49bd87d626f263ac0f700b92fc60118bf098e700e400e4c719776174402c8003180d31be161849b1625050605d814098db10d41e186da98d708842a242438a86090a634c01906d20e1a163c021058d2f4e0198386872f18fc5dd8bd2872b0e54008839718ce0b0c2ea85af03c1319e16180f301b9318e136818898c304042dd4c5980fa031c04f4c5581e20362624cb1b00b9311614f8262987700e423a838684df06340c9816b04de1422309c49903ee0b0c1cd86130ba616bc06e800f18952d6e01583c316b60dea618c3f101da0362613c0f908560fac2fb4bfb81ea017a5cbc02b04bd2dae00f80f718190d36033815d006a00dc1a64b2782c615d254ac40116d6195252fcc6300bd2976090866094b72d0402c4a4f8cc2104c36a4a3d81ee25ce631805c8b4725cc0f0403b8076168a51cc12901c928ce00d809e93631e641f2879092c72d3402c48fd80720e12434c28b04f603423fccc2700851fce083806c8fdf0e743f6c44707511f8604f87dd8036063a3c0c43507511de65fd80508ec30b6c36340498092171a391c38716f9022e045801c8e430f3c1ea42f985e60be417387aa8e3f1c84171871f05b21c8a171c72105ba0b8c3bc475f8fc21d84242875e8eff0e7c21683a88eef0f3c1c547218e421ddc177877e8efb))) (q (q (ReplayFast.packedGroup 6 0x19a42f98889080a12ac62583ed07de1454260816708c9077e24d802b074a007c0fa8bfb0b96170c2e385af0c4e2d146498b03172e010c2968471017a0a9410c82c103bd16d6094806c8b0b16bc2ba441b8252106a232c5b50cc611922b7c4c5099624ca293c01f185112ce60f805a847301b411c8066895f2c545fd447f82c633a46258215057e330a237cccb0b75102609485bc87bb07c4601439b87e203b45ce439780560e9460d42fd86d60fac11bc6571905082e1b58c8307d632020e5c55505f9070e2ad840480e3305c3268aa8802300b40088b0100e2070c59b88b9108e32ec44e839d06d6218422383a911a218fc0fc8bbb01aa01740e58852838701c40e18d631169070e03884c51ac901c60388011005a2c02038c071002200b45b281c28397039c0e3c07f137d070e0e38acb0416031c204801115960334063802d16ca305200ac4b303b9004659b8011002a050e46488b909aa234200ac015002201c465d8beb0286132c0388011197600545f58143098a23020a1c5350a6e224c45686dd1149005600880150286132c4204143802a00440a180150996008c0088c6f1ab208545f34143899621aa00ac011106e004442e8867005a01c40118015114a34f46378143109900560088cbb1126101c1d2836b00e200b400884f905220a34433802302de007424d816303e201e4603807f002a0fcc4264143842a03a40f88b0c802300b45b2801100e22cdc0a181c30ade260a0e1c1c3028600440388b370ade29040e5820b1581072e01183970efd070e0a1801100e22cdc2b78ab28287004459b820b0386266c59b80110416050c0e1898d06ee0804636895b19fa2cdc4a541c38286082c0088b370386072c5108a5900460e5c3f741cb8386050c0088b3718da072c4f685271365072e0e18b3706ee082c100842d18f5070e0a1820b00222cdc5088adb18da350c4ea4011805a2d940084115982618f2008c143022a082c1ee8011157a132c5564011828604541ee8071002225fc2658d6a8023050c08a83dd18da072c0e1807107ba00440ebc4cb138d004621a80110046132c5e141cb8286045463683a707ba28044e1810b00e2050c08a8c8d00460f7450089c301d2126c0f88aab160e2ed2008c3f3021603a41d38a5b00b200442e18635196212bc20841c3899628120a1c20b07ba00b40388cb9196e08dc33a81cb028634aa08ac1150416075c1d28c6d0386082c265898683af082c1d28c6d022a070c3fb820b074a31b408a81c30996082c6368115139e03a408a820b148a008c63689cf074a0dac6ae849b16162b320e1c997143a2b5c52a89dd088e008c0748962822b31b408a83a50386132c4a18953021618b20e1c9571312251c21a83c30216103432c865b0ba218ac2af80091862264208acc6d022a070c26583a506d628245f7849b07d6195a0e1cc6d022a101c1ee802d166e11441cd81c303ae11fc03e801d02de140c1e6846e88ff0e6c20383dd005a01c459b867507a6087c23f80648737101c1ee802d00e22cdc4d48c991ad20e6c23fc40708a204bc237828908fd10263cf839b80ca087410f8b70822b0e941b5840913d232cc50689ab07e610b41e1849b02c618cc1cd81150c5619746b34409880e01c4016836b07ba2cdc3d084350f0218fc34881c308a22a34145807d003a05bc28184fd079a161436d86e308122222546c407005a01c433a83d3043e01940838a8c8d2301c401686908f430e941b589d109361e82636c071005a32ac348c9a91932033434847f78996282a237c46f08621fda546c3a506d62a345068a17085a0f0c24d8d12951b114463683a506d62a345674cab839600b40388caa8f4310c43d04527886a149a3fbc3c30fed1b7623783c30db92f6e1b4816f17b60e2a6b5c56f12f532362b78a3a8c5b0fcc3164c558fda016a5f3c49b18aa1712316c3c3191a18b45f3475988c61d626b4c0ad07a51fb65dd87ec9acf0de4259840a982b01c460a4d65898222b26b1c4cb11811e7e3cf812e9ac313044c44bdf89962672414c829104e0a52546c49b07862a323d0c3c317bd1e7e0168071043e019419382488eb31e7c3ac84890f41350e21885268a0f03dc6a140ff822e03fa27dc50709f61dda5b8cc9916e1357e07480f7139935760f88a449ab702a40974d5983e221aa6abc413079d2c3602f8b0d180528fe0fc8a3e95df11045774b3388862b321ccc4f716650786081826d061d035e06b80db001e0e640f04d559aaa03bc07d89da9aab27040788a9c9a1f343c4e080f513590bf619d82fc9aa70c2404f436186c2091a6a8c1c5037e0a526a7cd4f01ea03ec50c4d4f93fe03dc54e4d4d99ae274a0d3c1a3034e0a526a5c39107261a626a4c10306aa057a60fc39d183d1fb631f87ec9a8f155c2024d4581d225526a1c0e913b5350603f80fd013534fe50c80f1135929460f88a50947f07c451f488783e227aa1fac3f50b61082e443827f04f6082a3b5c1010ed534f6094806697cb06e45f24d3b82c2318a5cfccfb003200d45cf456b807206fc23c856a919b0d5c12240ff81fe055a465c36106b6232c4668b609a7303ec07789cc993f082464f485190a2214c14a481d8412091240dc81d10360a52580c075160112f629984bc9a6f099c14a4d3584aa095c187490f87d6243a64bc209192d34ce0fc8b6e9a63) (ReplayFast.packedGroup 6 0x20b606180409057008458b4829871a00cc02b4827836a06ec1a4479f83ea1e7a263c4dd098d208e26e8ce6903f1374542481989ba2a1a40ac4411445203665d8cbc90170dac44440b9805e02e2404c2a716951afe05a86be876302c41d847f780e221623e8c18911611e86081893c858b093c162426f99f609ba293c43d12e501d6018807512261fdc3e8407592f21e8403a89ff0186111c293878107521cdc1d08aa71546138c53282210d0e041c0948d0f0fff2ce44d247a1953a01d44ff863f177630bc4bc407592f201d44898a9d0f421cdc1cf87ff187a27023ffc5270ffe2994403c11700e619823ffc22700ea244c54e87a10e6e0e7c629863f17761e7c5b7407580ea149a3d0c5270f42244c03ac033071a2e1c03a87fe8f4325e454e85270f4226945dd863f18a60e8455380390e021ffe53287f789c62a8a293c979151e0e743fb880713fe1ffc29389128fff27fc1ce8447075218fc5dd87ff00b9201e3fb8a8f073a0dac54e8803122610e41d4863f0ff22eec2e889c1100b016402e83f1000618c40ec80dc9007007c60f89a48fef353c6aa87f70ff2244a3ffc0110f3d1fe6016806f19511fde547839d082227fc6aa8a9d18a6046c31e8d190e6d1fbe1d1802b0d8f10b436347d38a862cac5c747d1802229923d0cd4f023635523cfc1f903d6299239bcaa10062135454f47358d26150c61c4733873a1fe238fc50308d51afe2098b8c894f1b0c25386be82af032408181568cb70fac32d46dd9a0a063236dc5990b2a200a369cb8518591b1e60283a88d3701cc1108b208d3301cc07546918bae18ea33bc129083916c634d85b08ceb03c44d246698742314a331c02d00d919760d2845d08f912ae02e85cb0b922d7c3288b1f095509ce13983d28b3b164468142e38e3e0b8c2ce873305b61cd22cec2ed05c21cda055c0ab0b3a1f342c687fe8b3b162c2ce87d2815716642cb85890fa102a605480ab00cd195e034832f00cd193607880588c670e74619462583d631d22ebc5d70bf61a6206acbbb0c2a001c06a45b980720e1a126c59904990d86039824683130d8412c825b003a0094669881f10fe06244368021036a01142dc8bbb17e2210a0c4c25904b6007401c889719a6207c0c481e51842210a0c4c28504f2096412a818886c301c412c825b002201cc00e8039103e225c421801f0966079445f84cb09be233c469822106c101c65b2862519a6207c42f80710072104444b418983aa0622275c3b709d501c603884e3107918ae36386cd05ca1b4a312c4dd00e105de0f8816302ee016a038c62500e20044404882b003e2d9401c8857183e185442f40718c4a096412d807118e6004412b862b103220144068409073a201c0748279050e111c06883a919f218fc1da8b7f17662052315c011050a0a0c13c828704ae095412d862b073a104441d84091052034467c809b088e0ed40738839183a0fc45d4462b96ca009412b882f112a007c2048d45109110461ce8526827f111c31540718c4a04fc1418287080e04bc1cf801104b2096c038864d100a10446398632882303a41f9810b086a0e7c00882210d0e20341b584bb0ada104432c8bbb0ba218c402e81d9195919361f9810b086a193432b82f9105d196e2e686288caf101c14380390d0e088427d464d803e296c074800912a901c60088807104e007c142828304f20a1c038885104421a1c614884880e3096412d807118e62122321c39f186518ce008882300e2203209fc625027e322c31f839f002218cc40f8bbb07d600442e680070c2a2012319c13f191618fc1f5839f186617d4421882f06d61732316c6430f0118ae5a689a4827f189441c8011102a10d41cf825704aa096c00f83a90c7e19145dd85e300b2016c07380f503ca250444581071a6a0cd409f80bb0135189642a887919a6202c2fa886f073a30cc41645f580722d922e2c29905b22c4431245bd813a0ab405042cd898a0b32296c0e913890fbe01c83ee8a2b030c0dc8046895f243c48643ef91fa31a467042cd81d60b342608aae859b0b341f74471887a070a1f7c01109822482166c3ef1ac101060208046837f00e465d81bf038a1452071c07f059a038a0e1c0f903850fbe23884af07dd14565fc823887df007c6af80590b9219445c085cb0b5e00e424984c1159e0fbc4e880c3198e04ec2ad84a9020e00c433086870472085411a85c50aea34ec52344af807201fc09485bb0b7a007407382bf02c22fda23fc2350d0d11c600f8615003e124c26085c7168a170c5678ad7178e00344a244658412337a1f7c43d159d0fb656a842b15b90b060838bac854b2c6c20240eb80e203ac26584c5144903ae0388a0d0982283a038c071002215bc0388011124213044914071874a01c42938071074a03ac31e862716060866262899c81d73074262899280e301c4075821915a230bc56f85c30c4e2c0a10cc01f162a18520efc01f04da00ac2f08043035e02ec33b8c6281d7262c4c28989072e0fac1f8898718c2250a038c03100e2007c0fa84ae80e3077c4c5895f006207dc1d2836b130a03e42ad807101d6261c4a181290b7a11fc33c85f51a4610820efc031044e05c40ef817100620e941b58831106a262c4c281f701d6156c07c894300e2261c09485bd057e19e420e842108460f0410c86291969086624d836b16fe)) (q (ReplayFast.packedGroup 6 0xc6c28982a3026a18142d9861f0d1e0cf426b855c826b1f2c28982a304c104ce04c87cb0fd205cc31d4097812a0a9c3f4409581321fa43e582a30e7e025c3f5850d0b2202543db863b06021f0c18d81330a5219ec33e86850c2e18e431182c905d603b419f41338922122c24287630fc61f9c0c28525163902563f4809501321cfc04b87eb0f96164428682a3026a1d4c5888132826b143415181350faa0ff41308609026e191c1d583ba826b164428682a30d7e1f6c1a088090a1e15343b187e3090a0f7c0c187e70dfe068422c847d0292317459140978e7e026404a87e90f960a8c2cc817303321f5409a8097106a1eda04bc1310b320a8c0c0830b012e1d8c55286ff0462113413a86210cfe0f7c28787db0fc62e3413f8186833305cc2cc82a30a2214a433e86850c0a188c13087b703020c2c3b18231037a09344354173891605cc28f87e2826b1f2c3f4859901320a8c29081350f6e20d40b9c491091612143b187e30fce060c58e41358fd2060418580970ec61bfc248813513f904de1f283d70dfe1f6c209866c81331f2c3f480990e7e0ab43f582dd0f860c1c3d382ef0f6e06043b18229063a152c16b82a30b32133c3f1850f06861a0c09a85ed026e1bfa04cc7e90f960ab43f582d70546166404c80930f6e0b643e183070a961e9c26787e302e61d8c287867b0cca06643f381a1056e0a8c287867d0c0a1b64622804b047a05c40e640998fd21f2c37f82f70f860b6404c87b685ef0ab43f5854b055a1fac16b83e516521f52156c2f705e21cfc3db82a78126026437f4137855a0b5c0c387e30546024c0c085230e7e1d8c0b882dd091e21ba04ac7e9012a04dc3db424d8f4e08d436c41378fbe09343ef83e1012e1f5204ac7e90fbe02541f087d4812b1fa43e587df07ce1bfc153851305460984302861f0b3604dc04a873e8b371f2c153859b0546310419f8753063a1e9c03186d886830a8c30542a785de1cfc1f383e10dfe02543ea409981320f943ea418186160602126c3e70dfd06f618e833c82e71edc0b987e9091e09341a087eb02e6123c15382d905da1f0c3c683070f4e06f42f786850b3231f21a1c2a306862cf4287486f837a1f0c18387a690970f3405c4367980201b20a8c15106cd1cae25b81a9097519ce32e801c8887110c6a345718e5619cc2b88964907b20f446f41598242056241ec8e709aa23921b0c22106c120ce6a9809c9063002c5b341bd832a08a40de481b804230aa243c02b008a121c08c45f19aa2092223cc3f90be10e1e32b812e807b00f423c83868ff710e45a747f79356269c26a89ac8feb008c5e682c68c632d4c30a40b38166019a252c3f101e210e41b583a90c7e2eec5bf863100ba129466347f18ab62a523ecc4d5144d1f4626a8a1c8e9f06e44f5474b871e1b523a3c3bd01391bf60f58b4e8df727d44fb46db89c61374512459f8b3e1522099c2a30266310231dc3350b4a1b6c55240b7816e1f62282c3af0e4513ee002805e850f027404f826d02090a0e24982fc84f3126c1d2863a84af1b3c00882570d9e0a141418279050e22a440d8741003e01c40398189050a2d9401281f9098a2d2446281af09b2088434488cb049113d608b8688872f0fac2138a9484af1b3c282828504ae088427a80730a8a0e5a27ac22100e213ec44784f50a8913ee1108505050a0ddc1cbc47d0971095e367825700e222dc075874684af1b3c03984fb0fa2135444f839704ae0fac4514397901e223c1cb88b689eb13d413c853f0a0a0a14143807300e21fdc068880f018617d423e838f0dfa121437d47478bea223a3a0c8330312135441e473b990e170a367c87b10fe135443944fb850e00e452e84fa84b710ac648425784ae096c1f88a3910951b2e36582d90d9d079e0f3873983d607c4517452d940614b44be472b83da20c2283c5071a7d0fe60fc888687ef0fe41fb45f18be22532339c1eb106107060e087388b4319cc2d0894701ee26aa2d0c5a10ce50a461488cbe8b4303b4078895683cf25a40f38960896300dc03343f78e961d041fb874685d70bac25843658b420d92174c73b0e9e0ba439543fb885a2d8a1fcc7f107f20fec3fa47f18fe20ff43fd486d91c2235c077890c900321ac07d80f3127d1dd600f877383ea34b23a6c327025d1d0e01e8d108e7305a40c647278e4e1ce417487428e331d3424884850e311d3638d84870e991dc63b887750ee62002255c4c515e5067e103855b0955019601b821d00c9066e0cf819a8da70ae40e746558da61952435c03114c6135403a45538876154c66348618aa62e2a42fc1290d0d0aae0fc8b4e80ab30bc07b8ba680a700b42a1805300aa195c0548c7683030604155419b83360072287c50f091614a242cc4d51221116e22d816e90af1eec16c87ce90ab104c51b485380422f92428c49905fb0e8c17e4773890e1dca3b8c491090a122c3b8438392ea00741c180b707a521262eb86549087210c5454847897612dc0d4847c9087206453b48419776346a41dc0ed175d00360068c348e2303240378710907321a46ad4733901618fa125c01f04951b862b386e08b3b00ac3994345844a01b21a0c48f02e61672155c2ab0a45095612a82ab052909d61a2827506811eae17d82e90f5520d6289860b0a9920c6597895c8f5f0b6c17a82ed0f5d20be13e828f01a1) (ReplayFast.packedGroup 6 0x2f4010837706862a2444080cf04a6065c07b8a7c832f0ddc01081891102033c1298a7d017a0e741b58c1d0cce18fc31e800100062eec2e8862706f601741e0855f1502065c4dd8b2503b22dda1a1c823031202f4010834300ea121c03a8d4f01f61042243c0bd03fe0624010839d06ee01745dd863f09c62bc446080cf183a094a1a1c0bd00420ddc1a184870913138c5784487831203dc07882530192335c42780ce882322f40674343817a0e742718af1087207ac28e83a8858f038c59a8ca283ab03ec286418589c60612060c50f15e102f605e81d506ee04c406081e789aa264a0eac377017a04c406081d50996079c26a89a083cf02f41ce8c1d0c7a189c5cb83bb017a0ddc09880c1073a307431e8627172e00fc1c78641168a110403b81e708a2220c06180470d4a122436b41e7871e01dc36a41d5817a0ddc09880c103ce00440ea41e786ee02f409880c109aa104205ec343058e079c05e837704a6135454d8996868702f40f3837704a612cc28f42c783ce089c12b8021017a0ddc129884500e6088438086890a862cac01a8b611aa22f2a0f3ccf119ca137467840bd817a079c4d0837704a626541ce8439075218f4313863f06d60d0c641899b0932046c592894a817b079c05e89a085530fc4652421989aa267a0f3c4cb0431075626a88da8323132c15441778322075412a4021804205dc0f384d512c9079e01081e7058e2d14320839d18a613540bb89928823138c4b74343802223720f3c17703ce0d0c00888da8687135401041e782ee00840f384d512dd05de0bb83430042132c14f80e7082203c425e83770c66094c00f84e3183e121c54d8590897b26cc3f785bb14b110461a1859d090e0ddc1a1802102ee132c52984111536094a243c343004205dc5ec87ef03f2295a1a1c1770686168c2ae85ad073a10e41d4863f17760ddc28984bd090e2a6c2d9c59b04a5168e1a181770b4515761a181770efe147c31f800117761854289c01111fd12f62658020890f0044480434382ee008428981e789c600820bbc021068612f401081e7090e07c401183770aba05dc12944b3804a1c02243c4cb0231079e01084e3120a008c1bb848704a6079c2ae44878042138c0118beb14f21ce4243430d802224520bbc701004a05da010c39d06ee0c3425980210b662644629811b128e0fc43998a9b133d16ce2d984b30fde265a0adc07302b516ce18684b3002223622d6c01111f5168e00888f889670d240f8830d004612cc6108520897b008c25e457f8c7e04040e3455d873a3152186c55d0afe0d24011839d061a29ea2cec5711841166e0fc8c748b230ddc20887ef0cea094c518811b135d15fe2ae834903f62f14011839d06ee15fc2438b4f0872111c1298beb15d515fe1ce8b4f087224a2243c39d090d15764b6837700420d244c8839d08720ea431e86410c6a2d1441588d917d62dcc4cb81071379153600f86fc828306bc118814100ad151e15f8c4a8a5718fc3208bbb168a2dbc1178b668a5315fc25d409983560262291c44104a5148600889288a3f0e74363451389aa28d2287c4e314f9134627184d514f90eae690875c861703cc1d540c1818200444b684dd1339065e630840902522ffa060c99101820e741b5825311b22da431f863d0c4e311c1e0899d09ba25b4110849918b62c944cb89470252065c66240b9816e02e2128c4d11505065e6308bfe830f05846764119802224b2060c99f09a203ac4b640bd89ba25c2010c253133a061c1a4802111b2004426e896c804320fc220836b00562da428780210c7e18f4320896d0b3a17cc3138b4501d6030405e8119008a065c1284187933a094c18588d70022061a185c81b12c102ce01680b284a30944185451184420d8a273c55b16e909de13b84e6888703e4221450f96d23064415430d887231e2129c30d0022094a286c1f500b913a610488cc897b07c4259c39d0ff5094e129848f91e6135447a417780460e740bb4487885a2d3a242c4bb00c61072236c0f10fed104e2bc845087fb205450d43e787d6109c20043e1872a184a1ddc46d0cd50eae24d83f10586175c13c43638a6a12f21a1c1f117b1094e1a1825309aa32244ab434384a60e7451289591432007c62983418c7a19043138b45090d0cfe5f98420867b13544ab41838af2060a18dcbf906cd0c3636d86fa8617058c0f984990b4633a2183c01f03d612ca129c25314090c0607d85f684a7135450340fd81fa2502128c25104a616b20d0c1a10f0d0bde53f8a80835706940d5801c85df0dac1f5870c85d70bac07489b685d72d543fb42cd871a23f2164c0f5040e017215bca5113250a36140828d06c50ab61548a71098e2b7a154c823103e2a0a0eac27f051e0752059c0b300d109e61b58278854f0bd43d542a381960aa214cc037173d09d652788fc84c304c4166424d865601b2114ccc90801073658a805a837b0b0c06b419997c22fea0c3c4dd12d1061626f884283071cac3c384b6830306043ce85890f3106062c585970f4505ce1b48b91031d05262c68299067a188430e860716860984274852a826f2cb41f183e70f2504d64f8843913dd04ce0fc8a0e805f00bc67f4099871a11f204bc0b51aad02563f487cb0546026404b87b7012a166441a40958fd2025c3db8095013204cc3e5830d0fd6164418287c30a8e)))) (q (q (q (ReplayFast.packedGroup 6 0x10941f585b7152a0ed42a8868113a6319c06e8075057e0d641af417f867205fc0fe822b09ae0b1c57140a5814a0f82163c4d71242262434585c30c4e0b1c6418aae858f135c49084c709ae262456783eb0d16172432882c7060200c2163c039159e1a2c2e48651115a22a41ac826d0206028421287430dee0b1c4e880f1198e16dc2a883b50626028c1ce80c48603109418040a192ea3454050422b83fa05fc19c84d715c6135c49089890d161724328834903a22b3c1f584bd084a0c0401883590206135c49089890d16172c2d78cef131208cc698822a897b135c49089890d16170c25e8aae83fb05fc19c81fd09ae131c45680ce853303ec28941fd898e07f4019838d007a0a641c241fd89ae0d244c4802303fa2abc56784d7084a147c3fc89d08a3f03c402f85c30b92321c32884a1198d14761c28b5112ea06ac14cc299075e143c1ba42998cda0a62289cc490601143e279871e82ff0ce4287817f1a0e01dc10184d7141a248400f868b0b9616bc01c8069042a15d4007816114b62d644e8417f9a0e143c1c680330672080c26b84c7115222b45068acf007a0e1427580f7085631d45a883b50b920dd45c0846102820bec4ba838302c20e1c2f3817f0691143e19c85131a0e080c26b8a0d155e143c63a451389ae2b3a287c4990e750b6e18782da8a1b0e8c32d8c8289d70fac0cb44bd8932321a252c9f90496257a139c3d304fe09ca19cc339094a0bda255c64b0705129619c84a509c62bda245c38d059a122c2dc44a589ba0ce2245cc690705121e2f485bf008d0ce619c8a6e88ff0a145c74181889e06020dec1f50379112e23f8660885332ec44e43f58aae10a209bc13707e910de22780aa87db089429442e785ce1b8c2c486de8643207c67b42918e5a0fb2142c2850521033e66980ce82930c840a44433888e20b2148c28f05210ece2798720810b02141d9442981f62a52209c0910fb910461298a0087fb1f7404d43f593621bc21a1c34307ea0ff45998a0a87db14f4384819286870d0c1f68a1287fb10dc2148a0887eb112c40a843314290e761958bb685e71b442c686e285cf165c2c586e485c3023400e42db85c600c214ec5ab08261692118c231053a0bcc17386cc853b1ad416e86b684631aa435382db0d5508b6170829c807700f401d422b846208b4115871484631c4c118873087270e4c3fe85990f9d0e4e2ca85930b1e1f32176c12706890b8617682e10ec10bb636282ed0d990bc617888570f890bc61c982f105ca1ef21c9c7ad05be1ec21b0c48d09161dba197c62b0d960b7c17886c485f70bec5db40f381e600c217dc333065e12ea079cd3901e626120e3c1c7092212343a442a786c21df415387b305c21efa17ac39305ea1eec17687ce85eb0bec17a87b087271dec3cd82f10f050e1e5198c5917110d8619a87af0ef900ee64e803b07090d0e57783fc86831104478429d8d661ad416c86b6846700e42a28bcf00ed04460fd8b6f0b8e2d142e5860106322d9c02481070222043c014829d0d0e183410a861d04661384620433180721c0218cc0f107e2173a186c02302c607c45b78b4f0b960e4c32f43079866094a164c38700cd0a7e0a08232853320a40e7827f079d090e1dc84ea8337066c0e741df87e203c452f40f381e6250a0ecc64d185a1fda0eac1f518e9065e07b8526831306240cb8920811305ac14c8d29031e022404680910755071e38b848b0e35065e0c48903036e23da0c4c82714e206e4516411985121e1c19840bd89aa12aa010c0bd0232322401080bd0232007c1bb818915e2094c14f83410f02353c2838c6115d906260cb818900420464578824314f9065e05e83070231008608c839d017a007c1b581d9017a065c07d80f101ce07541bb8119073a30cc129802100ea208c0e3820903bd07561b5839d017a046400f81d503b307640fc84990c2a2d3c1fa85c283ab0ddc08c839d017a30cc129802103aa076407d807504120d541b041e191020b1c4dd41d586ee04641ce80bd1866094c015819701e2071c2958c52838f2f244dd419783b204660ea811909aa0e741d484110872148208cc48703aa10440cb84c50231065e243863f177607542088197017a071c0f081f9068601720f0c0bd06ee094c07582c90619071e252841106aa008410480bd03aa040c18c81e10a9612f40e382d4897b01cc10f8246894b02f41ce81d50822065c01080eb104a12cc25288e8890f104431f8bbb03aa065c05e8377097a121c48681f9059201741a18252890f2eec24344bd8042104431f81d5032e02f41ce84bd102e035425988e0897b104431f8bbb03aa121e0cb80bd073a0dac1bb85b315361a2408b88e30b9907562088197073a075431f83a9087224aa0eac021032e02f41ce836b12562eec410848711ce12cc0ea8074896701fc1138257041209b41638d2908ce310a243c5d1177603c44024411832e104426a84dd120d10460cb890906f7138c4994343979220f4078886c84a303c441e424380e622f405e802109962f6457a81e50485077e64281de834f069c1b341d9900602f20cbc011032e076412886cf0042135443e80cf103d09460ec837704a60d0c128886a8687065c05e839d0fda0b22128c37704a607640cb80bd073a135453d84a5183a15fc4dc41d989ba065e0088197099609420cbc0110312) (ReplayFast.packedGroup 6 0x2604160c221003e0ab661780f703e3171c2e48b45170206ae06189450fe604ea0bfc257035605fc10c81f083fb0dac0fe41f1934205fe039801f004210a40f882ad058200e452e85450cc2201c65c8215020e0b1c4ef877303f205fc39b42c7803e0e7c26a89e3093218540788d2e85830084214801f00e60b0456081211942087c23f843903f22d3c1518391020608bc54842c18042007c039839f084e0fac1178a9104120b044e580f10cea0e5c2e184a9094216c2160c42909650ab603982c114ba2bec4038c8b0c7e2eec33a89e483e301cc15682c714ba1514403821503e2172c5dd85af0c7e322c6748a58858f00840398a41187e172c5dd85af0c7e33bc650877f15810ab603982ad058229743308807020e07c45dd863f191629644ef81b906310b060108ac8855b00840398ac5069229742a28af9042a109c1864299873e109c64841f18cea2dbc0f889b28357095c14c82ad09aa095c14c8689022e041c0398a9b18d625fc4a381ab132d0ab63448117020e01cc54d8c6b130225240d58998853301cc349803515362cac635822105320ab4160869b06c63542160c4d50042136456342ad804228fc5b78bbb0c7e13543bf8abc853300843448117153601cc6358abf1392210433a427389d201d212ec4b300e908de1cf82aa845f081c14c41e183c2139a115c29907222d3a0fec499019d07861618848836b07dc1f041ab87e2109c17c417d968a14520abc6450bc618fc2e88b7f01da3374618813b076a2b82086c68d0b86183a07fc01d01a7140c0b7407f80fe034c07f8a730b0e061454140ff80fe1394069807f09c22b7a06ac4d901a9037e3b3853d0e121cb43bc40d380fe1364069807f01ab134c53840d389b601fa050c351068e0a5203fcbeb001901be26682ac801b01140378a7312de00344fb8339073e29f403f8c33121101fe037804512de00344fb8a7d01ee29cc0108a6b067210d41cf825708a20b341e0807f13761034638865880ff0084535838d0b7200cc0698b5900fe11740f0864a80ff25bc0108a6b071a1e7c1078788801b01bc0228a7304ae0ce453e800d084e25bc1cf88810e22242400f83a90c7e2d3c5dd89a50c9a03ec4dd807500fe037c3d08570801b29cc0108a6a800f001c006406f808a0284672806f067202841cf804501aa03fc26a8907186629ea07fc42d073e03fc47540d5867201140be80a100de03744fa82cd078210b41cf810d09aa29ec0fc84eb01aa0ed465189b881ab035432c840c80df02840228ce500de028419c8045073e06ac0ab89048357109c1cf80ff02e713544834157885a03fe00f82aa80df0114050806f1772037601080c989aa29a2050c0a106720114421817d019201dc48189ef12ce29b41f580f7185e170c2e48b8101ba0dac1d1868c819327bc4b38a6d08a203241668975071a2f4c0d5838310ee095c245810d04da07e427583b50af60e1a064c42b01ee299c1e180c916b626d2064c10100fe1d146b48be301390286022817d067203245368967020603fc13680a112ce03fc136810307d6240c00f887704ae055c533803911fa0e2c24c81f90c2a172c2e385af168a06d410a817303ba06bc41841b592ce21dc12b86870466041c08f89b502ff2d0403c87a082af240c00f836b074618c207fca2d040a05fa064c04502fa210c19c8a6d0e22259c1ac8a6707860324081806f02ae03fc51b89b501e21ab20bec04502fa0ce20d4c5350711037606e8a6682ff29c44818b6f0b8e2d14516818908c62f4458c417d82fe3394435817d1a3905fe4b381f910d629b41f58425053105f60fc811187d6109c14c40cf874608da023c3b5106501160678047008a138c0108ac2819f011c0228ce3008a011c244804502fa04441c680330672109c36d838501ee2d4422889750706033c086417d8e2204460888045008e0ce41cf84e3133a15344994173835205cc11280c507560dc41fe4111808a10b419c410d871a00cc28e404789ba01160bf8339008a011c08681111562262c5078a4915be2b440db83a3004630b42e1862702fa0f0c241837882fb008c0fd85e7001e058452d89d3005a2d62088c10d1562283c2528922821b262c5078a4903f62b4427583b5021a0e341ba846116ae2b7a086ca0f1316008c61685c9170203dc491807701bb0b04330404782fe0ce40228ad11316011c06e8ab1078609cc037898b149207ec10686ba81bb2ac452481fb1246012663f8b6e808f1c444c58a4912462b7c21281fb16de172432885c7168a170c58485cb0bd206d41f58131004622cc4578049163202ec005800902ea09746a089d301e2044466382e501b901160bf8adf099a0ce44c58045141e2b440238ab1074610ac07b83eb116622bc0f5862509d6170c2e48635190e194424f849d15520f0c68482430816043434b837e808f262c5688a0f085603dc0238033071a0e145a8845112ea0e0c067c1eb0c4a13ac2e483b517020dd40a0817b02fa1d5a023ca0f0856262c07b892300ee30bc2e48b810ca2242c1da80390cc2195c0838b7b027601d405d8c0719e9011619c817f15ce262c0228ab1008e248c45a8adf099a033c5724047990618a43178bbb0b822dbc11785e0808b2b4456f8711124606ec4c5801f17aa170c2e385c916122d143288045008e002405d81fd01f603c46a6807483fb)) (q (ReplayFast.packedGroup 6 0x303a0bfc10306da027209ac3210446089401c8cbb04ae19843e9811d02fe0e2c25a800d0b0e10fc22781238b0e0b9c30882f2822b0c8401c8cbb04ae08cc2a28687173604740a380ab0e862d8405d80b50c7e044664582f68177099c1b680a2816b20044358bbb16fe26944b5893f12de109c15440ab92ea1d1c1e74027888204d2003c4d90019000e00380030042246c26a8918801303c41f880aa8007001c05a82210006002426a84d9172624da004c2211266137c5c9893a8007009c11083310012123c00180bb09aa24ba05dc8410b35000e01c806d020e24c44738841185a000c63285d30c59009e01c822100da04a4092833119762d640048027020212cc046c64b1a2e0e2a013c08d095e0fac0138930811b0d0405d8111045e0232088c93100ea21040ea40bb91da08bc47a40b5800e15bc49c84d5126902ae24d81f505860e54348408d90b201d2013c20709aa0444497400991b6135446c40078012009c12b808d098a009c0558c6104ae071c1d080b518660e8405a894918a618fc24d8007164902d63fb8c3d12b102ae2628257004e071c1d084ad017611441fd8039197602ac08a8107016a0e2c1d483690c7e00745dd85d100f20b944ac8c31129102d605a8975025e0f3c00e828910d2140c1d7828702dd04561fd8451015600e465d8687043a087c11d8235022a0e2c23d83a906d213f431f801d05aa2eec5bf807d052a099c187831101ce15444d283e713310456343821f043a00e465d8975003a0fbc08a8bdb052a05ac0eb4115815a09fc01c8975003a1a1c10e823907f60fbc1b483a90c7e2eec08a816f08b60db427887050a7e039c3b889a5133904561438371192d02ae01c8cbb096604045ac812312820454343823917320b2c13f828f0c9608ec397845b09e214fc5d0877101562bfa05dc257004e071c25680390cae1984603801d02460b2405a80ba8247040409141c798be203401c8cb9038d075e13e836f003a327c0b741c784fa09fc01c8cbb0206099c062817f01460db447e417f818a25d41e7801d0a060ef40b7826914650236262808c8247049408ac0390b762d6468b80bb86d20e2a046c08d0176115c0828039095a05fc0e381070246007403c8075022a25643fb81f5168104561d08c33183a04544a441239976006c634836d013a16f44178122838f00e433086870472085410f823b046a0b4403a82e3055e075c38c871d038d075e4ce877513c105fe22b83a102fd02ee04684ad0176039c2dd803916b20da4634838b06da1c1205dc03916b212b41b48c690716075c09480bb194e10241e5868709fa0b3c10e872f07320dbc66841d7874202340bfc3fb075218fc5dd89a517bd0236256880d00ea032c403803919720b441ad827d04fe01cc2a28c5f011a071413482bd065e145c5ca856908f613fc3bb408d807205fc0468bdb003902360468211045905fe108823082270ef46054027898a009c5ef4043818a0d32014c121194212c410f8c9a804f13141d08307004e19a431f8bbb134a03ec03a40278cd218fc5dd8675004e00840eb4027822e1daa004c17f0012010c089821902fe044c00f87d9088230bc07b85c70b9213645a28b8109aa231c46180c3176225142ec818b02760a840148027063e084a115cc2f09aa17245c085c70c6e2d1400f80f709b22e1422080c3176217640c5844507d204ec150831f077230da0c5c2070455044e4d08377003e28ac2208c2f01ee170c2e385c917762e145848b450c6e2e0431f8643018625145d885d918a6111409d8029004e0c7c1508391076e2a542ca825b09220fa429783c50c92176c0c58c8f0225096e46388c304ed02ee094840918c230443434043801200844c1800902fe094c01088991136148c00f8c2f01ee171c2e48bbb168a2e04328863f159213640618bb1128a1764629813b0052009c18f82a10bf2084a004c17f044200240218687020e02ec19e825b04ba135422089470b42132212ec12909aa265a12dc33d04421a1c083803919760e7c60e863d0c8a18d42f1825b07820e2c12e84d50b422eb212ec39f183a18fc5bf8c270e1e135425989768177088412b801f0176110415640bb803e08843438107007232ec05d825d03b21fdc2e185c907e203c4584865109b2319406d8079057e1f44096812b04e615ac14a8439045e2a541ff8551076a153c6048469193e2e4c552427389b2088426a8a290d2a2f7212ec1290fa102ee00f88410c29010e0048043017506ae061813b02fb17742ef85d1168a2a4c06c40bb804213544bf404382fe094c29182c0801308840bf8257058e1a1c083800912b22674220804312ca02ec4cc81bf0252252406183f101da04ec2ee85d109be036c4d182c304e502ee110899d00862594343810719761e0432285e3175a20ec07c825d1291010e34381070372010c4cc8129129203b421940438f0205f43204009844205fc163868719760b942e385c910822d145c081ab060210e4283822119760b942e48b810b8e2d142e18b09170a007c34381070626111463283b500f2002402180bb050d0c0611082e50b922e042e38b45003e0c020d5c687020e0c3421c8507003e0c4c18c81ab0e9e2892189c1ab0fed0c3600f8687060304a450f844101ee06aa172c01f134a076417284b31a9d0b965b78c2f08f10b1e12985230042) (ReplayFast.packedGroup 6 0x1be256806e879f03b407b834880ab030c21e8054854b112421e82c883ef03ec2ad82a50c1d03462598cd705260a0406841c3838607dc2c2865287931304115417f8a6a05fa067c36b019d0e1e1d189bc837b03bc0de428584fa0a12177c3a305dd096612c8386811313e404443c78ee600c21e2c4c104250b7e103805e85b71bd437582df0dd1000e00182da81e7000c0794189800606221e0c003195d04ce0018132875f000c66643a98006203a1d0c00315c90e7e00188a8873b000c45543998006204a1cbc00310990e5600188b48727000c4504031800600c21c8c00313190e2e001898a8713000c448437b8006223a1bcc00314210dc6001888c86d3000c431435f800621921acc00310b50d4600188d4869b000c4a943498006250a1a3c003131d0d0600188ba867f000c452433d8006217219cc00315bd0cbe00189228643000c524431f80062ac2189c00315b10c360018ae6860f000c5074301800629ca17bc00314e90bce0018a6c85cf000c43a42e5800621c2171c00310ed0b5e001898485a7000c56842cf80062b3a164c00315a90b1e0018acc8583000c4c342b780062b72156c00314150aae001891e8533000c56d42898006249213bc00315a509d60018ae884e7000c537425d800627ba12dc0031425094e0018a088487000c4e9423b8006275211bc003139d08d600189cc8467000c4eb42318006270a116c003136908ae0018a70843b000c490421980062b5a109c003141907ee0018ae283e3000c45341e7800622b20f0c003156507660018aac83af000c48b41d5800628ea0d5c003155d06a6001897a833b000c55541918006299a0c5c003112506160018ab482e7000c48e41598006249a0abc00311dd052600189028283000c408411580062912089c003145904460018a4c81bb000c4f340c18006290a05ac00312bd01d60018a4a80e3000c43340458006259a019c003131100860018836800f000c03f89ee8007000c0228113000e2a0c001811309be0032001c075000600841c68033022601fc03880dd022101d60b98159029203040ab80f70882000c0108111022601fc0388033071a0e141e580b5007a336c14a811516a211d4003834917e207ec2e585c909ca18045c08aff0af205fc03a833716f6041c0a082d30d0d05fe1e3856106a616920b9c4e302b30524060815701ee110400180210222044c03f807100660e341c283cb016a00f466d8295022a001c51a8a830046199c1c88a95019a137c2a8882910862fb414e41578006044c003807f0db627da0a4c007022633c206ec03d070a02d41e58cdb19a903060898007018100860898021000e2efc535400782260374003413f96a200cc1c684ab0709037600180dd0222044c03f807100660e341c283cb016a00f466d8295152e04fc089811109aa20641a48b93040a30fc10a85cb0b5e2c9a08ac38d0a36045209fc4dd0226339209ac2430d2d037626e811301b9048e094833f0835029e2f5845b014d045615d882882230444089811515fa2a2208ac1910227004400141118006004440f40bd8b0e0032001c0bd09ba000a05ec00300422f0405e837b000503660068587089e10dc2a48392817b000c02280030072089c06c807700ce041c05e84e30db626742d0813481b303640018ba31a4d03664118002808b089c2728044819306741b340bd8252198204bc2c303ee352a013c0731941009624c80968007000c01284d114f500960128003125613544944025817a032401080030222009c55d82210042009406c839f156d036600f83fb05550096129801f01b204a40368017004a03844a280e7079103661298021003e14b422381f11349009e00180bd01920444110868702260454013839f15d9009e1108687022a009c65d801f169e0ea431f8bbb134a141c50c80f501b201d208ac1070252048c1c88115143104d606184470ffd045600f8507022a276a091ca190a0e04fa089c0bd00060324088811309aa0fec00f823715d5044e11086870252041c00f81130722135450b85a113b2045622381aa8227135450b85a1027d0446010833115760cc401084d51571032600181e7132102f600180bd0191036625982b681932bd42658af0816b14dc0d44027885a111c50f4003804e000c0b98908804f000c0138021019229aa04bc0ed07e207dc0f04027800602d40138321007232ec12b80770a8a19842a18215020e044469e827517f204d4089826702ae04541d4801f05d60e440ec8a950b862e142a88097161211141c583b5096a036442184550245036613380391a7a198408383530b4a0aec15c836f013e1f8403c8571041a036425389ba812f0b5c2038097082e1b24371814902461b441a9884282af18fc5dd815705d626920abc94f02ae24fa088c02708a2044431e863502b20f041c584b5024600320acc29913e625ac1158a80816b0c8405a80391a4a088c10a8121025a32ec12b811b018a04d4081817f079602840ac844d030a2064541417f871612d4210413590d6200408a801f134a1e7c2e181350872062a09acbe913750456672896e816b0c8465d8257022a16e447e838312ea02ac11281350c96018c3d081110c7e2db405a40ab807215143438b9b023a051c0554115864232ec12b8115044a088c062813500c62db4088863f016a040c0bf807d0176))) (q (q (ReplayFast.packedGroup 6 0x12e29c8294805f004413f828f005e073c041802f02560a3c025845b0171012e0178009009620a40708083002204ac1068571052609fc669828b051e0c6c10a807f005a2fd405880b70ce6058404280a500ba172c3b885af0aea0ce2052c0e719e50216019838b0eb202d2041c01100fe1144017813f014a012c07083d4809702a4041804b0109029614780b701a60f32042c293051e0a2c13f8cd3014e0dd2017c009002201fc017812b17ea00bc669812b11060214008807f005a02c41e58d29015a013c1b7810919e60a4c0868ccb014a09ba086c29305162e94182826e821315f442340ad815a02c4149828b04fe0dd40bd85ea81c30abc62c4083809a02a2017c109024a00bc0418cd901c23164145830302f22e94049882909fe212a084c01100fe33ac0828cf2817719740c640a586123162050c16904b1025e008800c80d3011c19c84db0455011e27084d30601004e61785c91702004a007c351065e07e40b9800f0012025c19782ab084a0fac0348107008e055c22880f7053e01744b983d90b86172431a8b810ca2103c09e840110c215b419a85510b4e0562023c10700720cbc1cc83a9023a047c08b883d04a2011c2a287d30a86085405080a5006102860658103014202740af86bf01760e12023c107029605140a3822f168225cc3948047006101a61978687044201a204bc32f055610941f581d706d60e8c2e6868d0cb2170c1c3810706a207e404b868918ea055a04bc32f00d310340a4405f80be010e1d183c3084a0fac2e185c90c6a321c32883870816125424b85b710c21004192813506fd003e0048399075205cc0868097021e010c62b8157087a150c4418c61107a0fc41a88251065e0e640a083a90292080c62881970b96170c1da83b7077216bc0348215181e0a5c0ed8581001e05940b38b4102120b12034c06b00d2041c5fc8017053e099c530410f98ae2e8c03b409786a215e4197803101f6081c087805d0b96170c2d78b09012e20f408d84bb044201da087c32f06a200c4103855b07320ea40218157087a0094087883d029204a4337410f8062089c107833706c9010e2a18121089a2cac021410d82b20cbc269821c81fb17542e985af0b9213ec62540f186220b8418a409d813a028c03e8d3680df07e41804029892a125c2394027854a096a004c06f001209dc014819d01d62f2411a819d0d3203ac008817305ae007c1c9822704ae0b4c2498055058e009c0908c2311060a1410a821f002e069c06281f3078d01561f980ce805309dc014880700a900a613b802900ab094c13082d2805308d416b8277044e095c0398c5f038e19842a282c7006203cc083821507e60b0c24d81f5189e036a004c06f001201d402a80150052007c61785c7168a158c0f08261063d01d61a6838b04c20e4202ac06f007203f421e80f7021a30bc02a80c30b96172419a85af170204ec083844b0d0e08e410a807501e20e840fc8d0116b103c65ac849b02c207740f181f5057e32540184075821a30bc2e486510b9616bc078803102b60e8411d8cc7093233a42a8810f00e9056e1308243198e126c2a8810f07ba0c82087cc63030e1192078c10d003e03dc087826101e208ea087c77304850436008832f04c20a2207ec00906f20f1418340f185be2c6c1544065872203ac0d4402980220a2407581d6802b0de40758410802710f45d5400980e6089c12b801100120d540098807022e046c07e82cb00ca326c0a1839507320cfc141818a802700241aa8073044e095c00881c700260e2c1c8802106a2124c014842c8027040c1aa80730262089c12b80110026009c090888302b60a14151821f089a0a541a0814309860e52009c20100260a241d0829910a20782009c3c100260cbc12882ab03ae124c0fc842507860dac4058279021a18a432c85fb000a00041be80150815004e0ae8493002603c411882fd046d004e0ae8493003e0f0408782fd002608c2087c1d906d60432009c15d0926007c113842505fa0dc41c481f9021a183c0ef80130d3e1a8434e85cb0b860ee422782090bd216bc5898b070b0e07540ee85c5021e1f940ba415d8626082c18f4009979200c4039801101e60024013812118be220c1428215043e05741c58391069206a41d281b482bb00c40ae801f065e0a2441e81f90616075a0aec433044e095c3b98243072e0a5406284c306b605742268232801300c4004838b07220d2416083a703690026018807300220bdc144883d05560e9c00442f7803e0bdc100843508560e840da823a886b0c4c0da82368857126c00482fd04610bde1e08545042a10ac17b84338ee608ea215c773046d0bde1d3842500121fc412141ef83ea07bc05a406f80de0bda1e4c4cd07210bde17b83c9060101be037842a885b06a417e82c08857131c1d0400b80162d1a0e5c0f50395035606a800c885303dc2364427863e10340c84097812e06d206ac40d01a9025604a858d0b121f2220dc5550ab60b22206c4db00191026269803283e7040c626416382c607cc2f243ff89ae09721fec0f7053d06de0db86ae86cb1adc35e83650d850fee26b82ce80a3033415c805087df10c421e82c687d3118c0f9885287cf134c1a343e18f3608fc3e7407989221ee2023c079008d0a7e59c805c83ef10f40fb41ff81ee0cdc0ff8c750b9617243008b81053d) (ReplayFast.packedGroup 6 0x88c66d8bc9013a159c168854e8037308c2be8a99029e05540a9842302422fac28084f709de003c2108ba309fa2a6c0028d250446336c1da837306da2f2429d84b7108e0f2c607804d01360af400d81d10096013c04a8346809f007c02d85c90ca201a41648c250465013613480910d290016002804c809705dc0c6403b830a0d1c0888bc5108500be072832d0ced00b6008807e80430ca412682d4803b3374327883a800f19544854001801e0044000804f008900060078011000200160f5806e80030004007843d005a0b4a000c009001e00041da8011000a00c40288c61003a001c010804b05e500b600883fb05e5008600083bf005a2d941de83b5003a336c07b8c75147a172c2e483f10b5e1944121840506e61544010807d0392104a00ec393072e0fc451e400780a2003c0008131077a00b45b280050062001c59a857d06da02cc00e80cd00ae146c4fd827f0842347c20e850502fe115200ec02d16ca00041b680b3003a088c0318c0f02de02e200ec001005a2d9459a836d0afa336c0088b79097e0c6c01d8671034a022c02b4007801e00041df802d16ca0014018805118c213f4003801d0122023c03e8053005e2fe4607847716a2117c04181ac805f0014018800f005a00041df805118c213f4003801d0122023c66d8011041a0b5401740538022198c1948c0f041a00be187831706a61592003c00f026200b40288cdb003611740b68b51000e198c02981a3018e00040168011033600ba029c00104fe2c3c5fa400796a200441068001005a2d9466d812b17f22c3c06684b900c61aec00386a307be1b02028c00f002201a404b4005800a003a012ccbb031500160028025009f00cc021c4d707150096008800500860024012804b80a60b3a012c001076a31d42e486510886025c238802d00020c3421e8b93042a0db40ff400580020ed4016801105e60114180843d03ee0094002822d038608542da80d4808707d40f48044805f0db402b402381ea03e416b40219a52007428481610a8e153a001c2210d2601ac39a8035024e17c2000c00100420044115833909b607ec0048003009500060108001059e004403f8213067200cc11584db03f603dc101805d03e20e740f38009095a00bc669802d06ea0e340d580430432336c2bc80508043008c2308375071a0024000802f19a6017c010804f0102019a027c011041e013c042405f804611841ba838d001200040178cd3002201fc02f80710062083c3cf804f010a13b427b8395067a0b8c14685690ab60cdc3c2404f805a0d141128657066612fc02780ba810b07040e48ccf052901c60008009004611841ba8081002201c41ca84d705c502061c6802d068a089432b8333009e12fc32e8b3080e3008c2308001005e334c033c1c904da02840c7405f85a6004426b82f28047004401182f300a7135c169402380060024000802f19a6004401680230b0e003466d85790a72012c028c8470e560724044404d808a07b41c540238022008c023800c8047004403f802308aa002420c800119a600bc0168cdb03920dbc026816b1a1a11dc0c782650319013666980010012008c1b7801100fe115420c802f005a336c0e48003108e15f402684f316fa2fd4028809909721dc403180de80a309c43ee404d8a7615943b883f70132197436e820f17ad012e2c381830019008e1ba800300120004017801100fe00b4011846719a614e4423811903921d7c240867300da0204603857d08d1000e0048001005e334c016838d197600f417d8cd48003000c0258cd30012000425d80630a72014a011c51b0a321d9402b4001809600bc1c6802302520002011c011005e012c0048571041a0e340118063009a014413e800100be04dc42a802680bf2e4c2a04051804601340258063002201fc01780090ae208341c6800319a600b40338573004e0abc51980a3020a0144298853f052a145c193832b062101460048011041a0e34016827b00020b5415a80f117260f42011c011005e00242b8820d071a334c01685430cae019c0038023052a0334013c0270dde1e5c1f2878e804f009c37683df0f25009e1ec83d70de5008e008828105c6079c03881cf036d001e29880510529000e025802f0012000c1c68001082a105c2bc801100fe08342b88007004e0a9421d8252800f1e543c883d907ae1bc43b3879880030024256801100fe11441e9820d0ae20214008807f00020da406e835f022603040ea8115016a03dc021862480031264008800100be135c17982e5000e0b9c0c882730046011202fc01100fe0b3c1ce81f1042606ac0198219004703dc02f40018002008c16b81a905de0b02042c307063e0c4c1f782168007004410685710006004403f8451017a10bc3c44003809600242998cd300a6018c008820d06ea0ccc0168129082e15e459f82cd0106015c0a8802d0972116432e846b0a4a021c0014083834212e2025c009005e004403f802d00da088c0258375071a019c5fa80a480cf0ec407f8b7c80970dbc016804b005e334c02b802d00da019c1a2801100fe14e460782b3057602140418bf4810b004403f800d01b2161c1a1404b805a01b41118067068a00bc6698011009e1b4c02582b1010a0296034800c810b00b4033806d002201fc5fa8375005e020e287801100fe00b439184b508b21214442829d08a9)) (q (ReplayFast.packedGroup 6 0x22005c01b0016008200dc003080e006a013c0e91819008601080088047001c0748011001e007c1f98baf021605f2010c0030486008401c80070022003c110833100da0c1c08380e900260b4a010c011001e001c010831f062600641838b6b05a5008601083f3000e004400782270012095c1ca831f1906092c31483070ba217cc0398b2b0d12150c08382f9037a108c01880c51a9100860018242803b03bc16180fd01b5006e1e082c707e608d2005c01103fa003a003c0030022003c1a4838b000e06a4005806509320b5c1f880cf058200cc62b83e68017001c0d48011001e00641608c830c520e8c001834907e60dac2e6838a800f0084005807300ea08840038b930581001e0058073080e1144008800b00e601d411086870006101c41c834d0862003c06181070692006c05782d7009603b400e8041076a0a1c003401b84421a1c001812f0e9a09ec19985a7009a16a2005cc6b0011001e0dc80b4800700a40058003000e108c0138342800f002c01880030022003c003802b04c2006c16481fb04ea0d1c117806304420fac0c2885f056d006e001800b005e001c2b38409001600c4008800f000600ac19d841b0046007c10382df0b96172430c8b81039604f415f810708de114c1f04007801600c401180030022003c1c58307061a0b4c00f800700b20fac2e583130c32006a017c00b0006159c018802f006e0c34169855717f900be0018423005e0d0a01bc00308aa000c005803108361b82015c25b09a6084a011c3af00460d32010c3470066134c1c5400b801213d4005800300223184229834300421dac030874a8043000c63080e300120bb42c1800b04422d6432e84be80170024080822704ae088465d800b007216d400880d1011a2d6200dc021025200c4237833b03ea155c6854007803e03ec3f883f50619000e00482211706000c003803100a600a4033822704ae0d8c00584510022003c01b8b5d0eda013c11e824100d209f4015801a80d3002c034825505720bd459483b30ad1013e01480090006014c03540378012000c003802900a6019c018821104420d8c11382570022003c122834b06ba0d9c015c107009607bc0154003800e00c4029802900ce089c12b800904420d8c00584510022003c00180390d0e15ac176810708061c2c6a8861b009600dc15782f10b3e12ea01bc221052e05c42568011001e089c2d585a90aee2ca426785690ee2128c285826b07021c1c0d9807904c6180c2fe803704360c8c18e87bc806f0d843d44003801208841b1822704ae000c00380530052019c005845107a600c41108363095a089c12b80110af60e3c6a887a50eb61f5c297803706ba2c1411f83db055e14fc28c8192806f0654008800f044e186c3e387c1063a0a8412782dd05b217fc39e87b5017e024c37c4007844e095c004822106c6002c1ab8007103a15ec6a8400780120884027806d006e1a1c0148053000d013e008800f0052041c02581270012014c033822704ae08841b1800b00de23340d78d510056013c1fc81f90186010407b82d280df004400781e5041200aa035cc6b0a86001a025c2cf0066012c109402b8056013a033c3ef04a61094156404f87160d3405a83e90186013a015c01f00b6172c2e385e9168a00ac06e83e9060d00ae0618bb107fa06e40604029822e1a24004400b84fe0a2c0928366800f15ec1108067044e095c008800f00d20d7403581e500e201bc2568011001e002c5b785c30b92189c3288007022a075401583a30776097a003c627003e06e40d88213059e07c41ce8219035603dc0038aa9190e00ac1d1825f188e15641d6802880e30e2c19c831f0fea0c82035c2210022003c12281af00e2002c0d4802b00d5002e008800f03f22dbc2e38b450bc206ac00581d480e30e2c1698307063e2f84617406b80d601be0d4803302c602d2035cb67177a34ca034c40306cd019e01280eb0a22050a017c12900d60884017406381f2081c0cc848d033d017e12482471aa2084202ec42507d6007c11440578032048c029812916f20894002805700ee220c072866112a22df41c784ff0d720c145d24057807e000418383ff0425014e029803500720064004812316fa140c01b847d0cd60022029c5b504420022028c49900a9013e0dc84868017118c102801f187e179c00585c6809b145c29f404b81ee004a01dc1d303e5009e09486770cf211ba010c0e70b760f3a00dc0c9052900660048a9b000a2fac0078cc11746006c01a80370072006400b83ed004e008414a80c504d207cc04f820f06e6012a013c2570e820dec3a8839e804301a401d401b80362a6c61180051a4a088c66d811b00422d945d1804f009a054c0aa814f014614f4028820d004e027401880f30ace0b6c17483e50e4d009e29b802680a3028c00283ab04da14dc1078026809b013c5d18b650242006c08d80211536308c0028d250446336c5f5841f018a01341d5814d020600c41078567026e14f4153404d800a0834026404f97462d940908beb001e006c54d80051a4a0efc1de856506da0dcc6608b3518760144106804f0f121e2c2c9803a80a334a4686807d096a347a027cc23029e05541b68ba300360efc2b2811b00422a6c002820d062a03cc392404d83a206243aa875707c61b9a00dc01b184615f454c814f02a62e8c28084f71a4a) (q (ReplayFast.packedGroup 5 0x600680010069000e0178003067100360048017004a00742fa8011001a040c00c8225044603140074019801a040c008801d0bea002400c8017004a02ac2a286870e86047c0a3800f86da0272006c031000a00640038bc901e6003c001c0030019003e016800f00320b3c19c82190ab60172008c01d0bea00240028019002e00942dc88fd187600f41c180ab12ea05bc11284b50f42003400885870522060200ec019002e00aa003c0330086001a005c1ab0016135c18f4017803a001c00e80330792005c01a8001003a00cc0dd803f00420ddc2a1838f0d62030c01186a4803b005c01a8001003e00140e64017803200b40078037000a005c02482c6802f00b400780190052005c428801c80532dbc2e1862719060c4c26d8029056d00de016800f00320dac16b82c10a1a0e2a01ac213060e135c00a40038006011a002c003000900be00180d48057000c2134029800602f2006c0030019009e00182ea8047000c3b44021800601da00ec0030601006e00182f2802f000c139401580060972008c003041d002e0018190800f0114001c0210016000c00c80070532130410c40078006089c12b80730016006419f87d306b61c0401a80170a862cac11080110492017c0e2803a8007002c1138257000e0084008800f003e000c00a802500361fdc20882ad0072008c110812d00da084c083812b005203742b581bf052a18542e585c30b5e2c240de801d0061008e00d8379078a008200dc01b001100761a7881c8037006c00a801d033a002c0ec8221000e0084008800f003e03a402c85c90ca20e6c5c98184803b004400780c3000e0084110801f003603a402c85c917021a1c0838013027604e4211833507de0a940258b830af200a438182ff09d2030200dc02104c20054001823b046208843438107005610f411a4015800e000c008800f002a1fdc5b58234802b0ddc00d8015000e0084008800f003e185401080070036002c1568c5704b61724328855304a5006e008800f000e007c013400b8022003c00d800b00a2008200dc01d0036002c0118410803b0024039800b07e6089c12b80070042004400787010d12005c083849903f200740188055004a1f4c06581f28037006c010802f0016008c1e28378805f001c0088021044200e4036810700160fcc203800f003e000c0118359042600a406e8133003a185401885cb0b8609b410485af1612094c0338451085201745a083190ef6035c2ac807b053500a600380111676003a005c0210006002c118803900521fdc13084310476088403681070057000c3fb8011001e001c061802103f20ff411a40298006002c118801b8662) (ReplayFast.packedGroup 1 0x5c003800d0006002c000800900ae00fc00f80210cc2041c002805b0b8e2d1400780110095003e00780148023135c0dd8bb1060d003e00d80270025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18600 : (runProg 6 (evenMask 217) (s18600,get4 s18600 0) p18600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h71 h74 h85 h98 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1110,(R Z7453 u104 104),Z1110,Z1110⟩,(R Z2353 u38 38),Z3550⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6484 u118 118),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1382 91),(R Z7679 u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2646,Z3861⟩,⟨⟨(R u74 Z703 74),Z6804,(R u74 Z703 74),(R u74 Z703 74)⟩,Z1531,(R u121 Z2941 121),Z5021⟩,⟨⟨Z920,(R (R Z7006 u70 70) u118 118),Z920,Z920⟩,Z1799,Z3259,Z5452⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6020 u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1184 71),Z7481,(R u71 Z1184 71),(R u71 Z1184 71)⟩,(R (R Z2434 u103 103) u109 109),Z3616⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z6608 u104 104) u110 110),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1399 27),(R Z7724 u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u56 Z2755 56),Z4163⟩,⟨⟨(R u71 Z759 71),(R (R Z6859 u104 104) u116 116),(R u71 Z759 71),(R u71 Z759 71)⟩,(R u27 Z1560 27),(R u121 Z2978 121),Z5090⟩,⟨⟨(R u91 Z971 91),(R (R Z7034 u70 70) u118 118),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1961 37),Z3306,Z5496⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6088 u70 70) u116 116),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1244,Z7537,Z1244,Z1244⟩,Z2450,Z3691⟩,⟨⟨Z582,(R (R Z6692 u116 116) u118 118),Z582,Z582⟩,⟨(R u21 Z1449 21),Z7789,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u56 Z2860 56),(R Z4810 u8 8)⟩,⟨⟨(R Z803 u8 8),(R Z6921 u70 70),(R Z803 u8 8),(R Z803 u8 8)⟩,Z1630,(R (R Z3103 u108 108) u116 116),Z5159⟩,⟨⟨Z1018,(R Z7350 u118 118),Z1018,Z1018⟩,Z2170,Z3359,(R Z5665 u36 36)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6344,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1330 u10 10),(R Z7635 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2541,Z3763⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6773 u110 110),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1505,(R (R Z7813 u104 104) u116 116),Z1505,Z1505⟩,(R u56 Z2877 56),(R Z4887 u8 8)⟩,⟨⟨Z830,(R (R Z6953 u70 70) u110 110),Z830,Z830⟩,Z1652,Z3188,(R Z5379 u36 36)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7392 u116 116) u118 118),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u44 Z2235 44),Z3472,(R Z5776 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5970,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1132,(R (R Z7462 u104 104) u110 110),Z1132,Z1132⟩,Z2394,Z3569⟩,⟨⟨(R u74 Z488 74),(R Z6504 u104 104),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1387 91),(R Z7685 u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2656,Z3868⟩,⟨⟨Z725,(R Z6826 u118 118),Z725,Z725⟩,Z1543,(R u121 Z2945 121),Z5033⟩,⟨⟨(R Z930 u66 66),(R (R (R Z7012 u70 70) u104 104) u116 116),(R Z930 u66 66),(R Z930 u66 66)⟩,(R Z1815 u97 97),(R u56 Z3269 56),(R Z5466 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6040 u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1206,(R Z7485 u116 116),Z1206,Z1206⟩,Z2438,Z3644⟩,⟨⟨(R u91 Z544 91),(R (R Z6614 u104 104) u116 116),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),(R Z7731 u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u56 Z2768 56),(R Z4756 u8 8)⟩,⟨⟨(R u71 Z765 71),(R (R Z6870 u110 110) u116 116),(R u71 Z765 71),(R u71 Z765 71)⟩,(R u91 Z1590 91),(R u57 (R u27 Z3003 27) 57),Z5095⟩,⟨⟨(R u91 Z980 91),(R Z7301 u110 110),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z3315 u120 120),Z5566⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z6258,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1252 u120 120),(R (R Z7543 u104 104) u118 118),(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u44 Z2454 44),Z3724⟩,⟨⟨(R u74 Z602 74),(R Z6696 u116 116),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1470,(R Z7794 u118 118),Z1470,Z1470⟩,(R u56 Z2864 56),(R Z4831 u8 8)⟩,⟨⟨Z810,(R (R Z6929 u70 70) u118 118),Z810,Z810⟩,Z1640,(R u121 Z3132 121),Z5180⟩,⟨⟨Z1029,(R Z7367 u118 118),Z1029,Z1029⟩,Z2209,Z3376,(R Z5714 u36 36)⟩⟩,⟨⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),(R Z6386 u116 116),(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R u74 Z1347 74),(R Z7656 u116 116),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u98 Z2587 98),Z3811⟩,⟨⟨Z673,Z6777,Z673,Z673⟩,⟨Z1509,(R Z7817 u104 104),Z1509,Z1509⟩,(R u57 Z2915 57),Z4954⟩,⟨⟨(R u65 Z859 65),(R (R Z6976 u70 70) u110 110),(R u65 Z859 65),(R u65 Z859 65)⟩,Z1658,(R (R Z3209 u110 110) u118 118),Z5387⟩,⟨⟨(R u21 Z1097 21),(R Z7407 u116 116),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u44 (R Z2248 u36 36) 44),Z3495,(R Z5787 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5999 u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R Z7466 u104 104),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,Z2406,Z3575⟩,⟨⟨(R u74 Z495 74),(R Z6571 u104 104),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1391 91),Z7703,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u56 Z2665 56),Z3880⟩,⟨⟨Z740,(R Z6835 u116 116),Z740,Z740⟩,Z1548,(R u57 Z2949 57),Z5073⟩,⟨⟨(R Z934 u66 66),(R (R (R Z7023 u70 70) u110 110) u116 116),(R Z934 u66 66),(R Z934 u66 66)⟩,(R u37 Z1879 37),Z3277,Z5474⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6069 u70 70) u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1219 56),Z7507,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u44 Z2442 44),Z3661⟩,⟨⟨(R u91 Z554 91),(R (R Z6618 u104 104) u118 118),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),(R (R Z7773 u104 104) u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u56 Z2813 56),(R (R Z4789 u8 8) u36 36)⟩,⟨⟨Z777,(R Z6875 u118 118),Z777,Z777⟩,(R u91 Z1597 91),(R u121 (R u91 Z3029 91) 121),Z5104⟩,⟨⟨Z992,(R Z7316 u116 116),Z992,Z992⟩,(R u121 Z2106 121),Z3327,Z5601⟩⟩,⟨⟨⟨(R Z188 u66 66),Z6286,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7554 u110 110) u118 118),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R (R (R Z2483 u104 104) u108 108) u110 110),Z3746⟩,⟨⟨(R Z616 u108 108),(R Z6704 u118 118),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1494 u85 85),(R (R (R Z7805 u104 104) u110 110) u118 118),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u56 Z2869 56),(R Z4852 u8 8)⟩,⟨⟨Z820,(R Z6935 u70 70),Z820,Z820⟩,Z1644,Z3158,Z5211⟩,⟨⟨(R Z1038 u116 116),(R (R Z7373 u104 104) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z2220 u108 108),Z3443,Z5737⟩⟩,⟨⟨⟨(R u71 Z385 71),(R Z6461 u104 104),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u74 Z1353 74),(R (R Z7663 u104 104) u116 116),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2613,Z3830⟩,⟨⟨Z680,Z6788,Z680,Z680⟩,⟨Z1513,(R (R (R Z7837 u110 110) u116 116) u118 118),Z1513,Z1513⟩,(R u121 Z2932 121),Z4959⟩,⟨⟨Z883,(R Z6980 u70 70),Z883,Z883⟩,(R u98 Z1752 98),Z3233,Z5403⟩,⟨⟨(R u21 Z1101 21),(R Z7428 u110 110),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u37 Z2285 37),Z3517,Z5796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6010,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1163 21),(R (R Z7476 u110 110) u118 118),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R (R Z2429 u103 103) u109 109),Z3603⟩,⟨⟨(R u74 Z504 74),Z6593,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1395 27),(R (R Z7709 u104 104) u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3885⟩,⟨⟨Z753,(R Z6852 u116 116),Z753,Z753⟩,Z1552,(R u121 Z2974 121),Z5083⟩,⟨⟨(R u27 Z954 27),(R (R Z7028 u70 70) u118 118),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1885 37),(R u56 Z3282 56),Z5491⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z6078 u70 70) u110 110),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1233,(R Z7518 u116 116),Z1233,Z1233⟩,(R u44 Z2446 44),Z3668⟩,⟨⟨Z560,(R Z6624 u104 104),Z560,Z560⟩,⟨(R u91 Z1429 91),(R (R Z7783 u110 110) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R Z4803 u8 8) u36 36)⟩,⟨⟨(R Z798 u8 8),(R Z6881 u118 118),(R Z798 u8 8),(R Z798 u8 8)⟩,Z1621,Z3074,Z5129⟩,⟨⟨Z1005,(R Z7339 u116 116),Z1005,Z1005⟩,(R u44 Z2129 44),Z3352,Z5635⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z6318 u104 104),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7559,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u121 Z2516 121),Z3752⟩,⟨⟨(R Z640 u5 5),(R (R Z6727 u70 70) u116 116),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1501,(R (R Z7809 u104 104) u118 118),Z1501,Z1501⟩,(R u56 Z2873 56),(R (R Z4867 u8 8) u36 36)⟩,⟨⟨Z826,(R (R Z6943 u70 70) u118 118),Z826,Z826⟩,Z1648,Z3175,Z5321⟩,⟨⟨(R u21 Z1051 21),(R (R Z7384 u110 110) u116 116),(R u21 Z1051 21),(R u21 Z1051 21)⟩,(R u44 Z2227 44),Z3465,(R Z5765 u36 36)⟩⟩,⟨⟨⟨Z406,(R Z6470 u110 110),Z406,Z406⟩,⟨(R u91 Z1378 91),(R Z7673 u110 110),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2639,Z3854⟩,⟨⟨Z687,(R Z6800 u110 110),Z687,Z687⟩,⟨Z1517,(R Z7844 u116 116),Z1517,Z1517⟩,(R u121 Z2936 121),(R Z5014 u36 36)⟩,⟨⟨Z911,(R (R Z6989 u70 70) u118 118),Z911,Z911⟩,(R Z1786 u36 36),Z3245,Z5432⟩,⟨⟨(R u21 Z1105 21),(R Z7436 u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2342,Z3524,Z5820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5872,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1111,(R Z7455 u110 110),Z1111,Z1111⟩,(R Z2354 u38 38),Z3563⟩,⟨⟨(R u65 Z443 65),(R Z6501 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1383 91),(R (R Z7682 u116 116) u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u56 Z2648 56),Z3862⟩,⟨⟨(R u74 Z709 74),(R Z6821 u104 104),(R u74 Z709 74),(R u74 Z709 74)⟩,Z1532,(R u121 Z2942 121),Z5022⟩,⟨⟨Z922,(R Z7007 u70 70),Z922,Z922⟩,Z1811,Z3260,Z5457⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6022,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1193 71),Z7482,(R u71 Z1193 71),(R u71 Z1193 71)⟩,Z2435,Z3619⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6610 u104 104),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1401 27),(R (R Z7727 u116 116) u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u56 Z2757 56),(R Z4736 u8 8)⟩,⟨⟨Z760,(R (R Z6860 u104 104) u118 118),Z760,Z760⟩,(R u27 Z1564 27),(R u121 Z2979 121),Z5091⟩,⟨⟨(R u91 Z973 91),(R (R Z7035 u70 70) u118 118),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1969 37),Z3309,Z5507⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z6090 u70 70) u118 118),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1248,(R (R Z7540 u104 104) u110 110),Z1248,Z1248⟩,Z2451,Z3692⟩,⟨⟨(R u44 Z583 44),(R Z6693 u116 116),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u21 Z1455 21),(R (R Z7791 u116 116) u118 118),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u56 Z2861 56),(R Z4811 u8 8)⟩,⟨⟨Z804,(R (R Z6924 u70 70) u104 104),Z804,Z804⟩,Z1631,Z3105,Z5163⟩,⟨⟨Z1021,(R Z7362 u104 104),Z1021,Z1021⟩,(R u44 Z2175 44),Z3372,(R Z5671 u36 36)⟩⟩,⟨⟨⟨(R u71 Z334 71),(R Z6369 u104 104),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R Z1331 u10 10),(R Z7639 u116 116),(R Z1331 u10 10),(R Z1331 u10 10)⟩,Z2554,Z3775⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6774,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1506,(R (R Z7814 u104 104) u116 116),Z1506,Z1506⟩,(R u56 Z2878 56),(R Z4888 u8 8)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z6955 u70 70) u116 116),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1653,Z3197,(R Z5381 u36 36)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z7393 u116 116),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u44 Z2236 44),Z3475,(R Z5778 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5982,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z7463 u104 104),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,Z2403,Z3570⟩,⟨⟨(R u74 Z489 74),(R Z6510 u110 110),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1388 91),(R Z7686 u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u56 Z2658 56),Z3874⟩,⟨⟨Z728,(R Z6831 u104 104),Z728,Z728⟩,Z1544,Z2946,Z5039⟩,⟨⟨Z931,(R (R (R Z7013 u70 70) u104 104) u118 118),Z931,Z931⟩,(R (R Z1817 u97 97) u103 103),(R u56 Z3272 56),(R Z5471 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6042 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u56 Z1208 56),(R Z7486 u118 118),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2439,Z3645⟩,⟨⟨(R u91 Z546 91),(R (R Z6615 u104 104) u116 116),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),(R (R Z7770 u104 104) u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2778 u38 38),(R Z4757 u8 8)⟩,⟨⟨(R u71 Z768 71),(R (R Z6871 u110 110) u118 118),(R u71 Z768 71),(R u71 Z768 71)⟩,(R u91 Z1591 91),(R u57 (R u27 Z3012 27) 57),Z5099⟩,⟨⟨(R u91 Z982 91),(R Z7303 u116 116),(R u91 Z982 91),(R u91 Z982 91)⟩,Z2064,(R Z3316 u120 120),Z5587⟩⟩,⟨⟨⟨Z184,(R Z6262 u104 104),Z184,Z184⟩,⟨(R Z1253 u120 120),(R Z7544 u104 104),(R Z1253 u120 120),(R Z1253 u120 120)⟩,Z2455,Z3727⟩,⟨⟨(R u74 Z603 74),(R Z6698 u116 116),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1476,(R Z7795 u118 118),Z1476,Z1476⟩,(R u56 Z2865 56),(R Z4836 u8 8)⟩,⟨⟨Z812,(R Z6930 u70 70),Z812,Z812⟩,Z1641,(R u121 Z3138 121),Z5181⟩,⟨⟨Z1032,Z7368,Z1032,Z1032⟩,Z2214,Z3378,(R Z5716 u36 36)⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),(R Z6388 u116 116),(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨Z1348,(R Z7657 u118 118),Z1348,Z1348⟩,(R (R Z2589 u116 116) u118 118),Z3816⟩,⟨⟨Z674,Z6781,Z674,Z674⟩,⟨Z1510,(R (R Z7833 u110 110) u116 116),Z1510,Z1510⟩,(R u57 Z2929 57),Z4955⟩,⟨⟨(R u65 Z866 65),(R Z6977 u70 70),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z3210 u110 110) u118 118),Z5390⟩,⟨⟨(R u21 Z1098 21),(R Z7408 u118 118),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u37 Z2278 37),Z3508,(R Z5788 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6000 u104 104),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1147 u70 70) u118 118),(R Z7467 u104 104),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,Z2415,Z3577⟩,⟨⟨(R u74 Z497 74),(R Z6572 u104 104),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1392 91),(R (R Z7706 u104 104) u110 110),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u37 Z2703 37),Z3881⟩,⟨⟨(R Z750 u7 7),(R Z6836 u118 118),(R Z750 u7 7),(R Z750 u7 7)⟩,Z1549,(R u57 Z2950 57),Z5074⟩,⟨⟨(R Z935 u66 66),(R (R (R Z7024 u70 70) u110 110) u118 118),(R Z935 u66 66),(R Z935 u66 66)⟩,(R u37 Z1880 37),(R u56 Z3278 56),Z5478⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6070 u70 70) u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1222 u8 8),(R Z7508 u116 116),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2443,Z3663⟩,⟨⟨(R u91 Z555 91),(R (R Z6619 u104 104) u118 118),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),(R Z7774 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2824,(R Z4800 u8 8)⟩,⟨⟨Z780,(R (R Z6878 u116 116) u118 118),Z780,Z780⟩,(R u91 Z1598 91),(R u121 (R u91 Z3038 91) 121),Z5115⟩,⟨⟨Z999,Z7318,Z999,Z999⟩,(R (R Z2112 u97 97) u109 109),Z3339,Z5606⟩⟩,⟨⟨⟨(R Z189 u66 66),Z6288,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7555 u110 110),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R Z2485 u104 104) u110 110),Z3747⟩,⟨⟨Z618,(R Z6706 u118 118),Z618,Z618⟩,⟨(R Z1495 u85 85),(R (R Z7806 u104 104) u110 110),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u56 Z2870 56),(R Z4857 u8 8)⟩,⟨⟨Z821,(R (R Z6938 u70 70) u104 104),Z821,Z821⟩,Z1645,Z3172,(R Z5276 u36 36)⟩,⟨⟨(R Z1039 u116 116),(R (R Z7374 u104 104) u118 118),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z2221 u108 108),Z3446,Z5751⟩⟩,⟨⟨⟨(R u71 Z387 71),(R Z6462 u104 104),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1355,(R (R Z7664 u104 104) u118 118),Z1355,Z1355⟩,Z2616,Z3833⟩,⟨⟨Z681,(R Z6789 u116 116),Z681,Z681⟩,⟨Z1514,(R (R Z7838 u110 110) u116 116),Z1514,Z1514⟩,(R u121 Z2933 121),Z4963⟩,⟨⟨Z898,(R (R Z6984 u70 70) u104 104),Z898,Z898⟩,(R u102 (R u98 Z1755 98) 102),Z3234,Z5405⟩,⟨⟨(R u21 Z1102 21),Z7429,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u37 Z2291 37),Z3519,Z5799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6014 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1173 u7 7),(R Z7478 u110 110),(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R (R Z2430 u103 103) u109 109),Z3613⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z6595,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1396 27),(R Z7710 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u37 (R u21 Z2716 21) 37),(R Z3991 u8 8)⟩,⟨⟨Z754,(R Z6853 u118 118),Z754,Z754⟩,(R u27 Z1554 27),(R u121 Z2975 121),Z5085⟩,⟨⟨(R u91 Z964 91),(R Z7029 u70 70),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3283,Z5492⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6082 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,(R Z7531 u104 104),Z1235,Z1235⟩,(R u44 Z2447 44),Z3670⟩,⟨⟨Z565,(R Z6628 u104 104),Z565,Z565⟩,⟨(R u91 Z1430 91),(R (R Z7784 u110 110) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z4805 u8 8)⟩,⟨⟨(R Z799 u8 8),(R Z6882 u118 118),(R Z799 u8 8),(R Z799 u8 8)⟩,Z1622,(R (R Z3099 u108 108) u116 116),Z5135⟩,⟨⟨Z1008,(R Z7340 u118 118),Z1008,Z1008⟩,(R (R Z2142 u10 10) u34 34),Z3353,Z5636⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z6319 u104 104),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7561 u116 116) u118 118),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u121 Z2523 121),Z3753⟩,⟨⟨(R Z642 u5 5),(R (R Z6728 u70 70) u118 118),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1502,(R Z7810 u104 104),Z1502,Z1502⟩,(R u56 Z2874 56),(R Z4876 u8 8)⟩,⟨⟨Z827,(R Z6944 u70 70),Z827,Z827⟩,Z1649,Z3178,(R Z5375 u36 36)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z7385 u110 110) u118 118),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u44 Z2229 44),Z3467,(R Z5767 u36 36)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z6478 u116 116),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1379 91),(R (R Z7674 u110 110) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2642 u116 116),Z3858⟩,⟨⟨Z691,Z6801,Z691,Z691⟩,⟨Z1518,(R Z7846 u118 118),Z1518,Z1518⟩,(R u121 Z2938 121),(R Z5016 u36 36)⟩,⟨⟨Z913,(R (R Z7001 u70 70) u104 104),Z913,Z913⟩,(R Z1787 u36 36),Z3246,Z5436⟩,⟨⟨Z1107,(R Z7438 u110 110),Z1107,Z1107⟩,Z2345,Z3525,Z5841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5954 u70 70),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,(R Z7457 u116 116),Z1114,Z1114⟩,(R Z2355 u38 38),Z3564⟩,⟨⟨(R u65 Z447 65),(R Z6502 u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1384 91),(R Z7683 u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u56 Z2652 56),Z3864⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z6823 u110 110),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,Z1534,(R u121 Z2943 121),Z5026⟩,⟨⟨Z924,(R (R (R Z7010 u70 70) u104 104) u110 110),Z924,Z924⟩,(R (R Z1813 u97 97) u103 103),Z3263,Z5462⟩⟩,⟨⟨⟨Z88,Z6024,Z88,Z88⟩,⟨(R u71 Z1194 71),(R (R Z7483 u116 116) u118 118),(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R u44 Z2436 44),Z3620⟩,⟨⟨Z512,(R Z6612 u104 104),Z512,Z512⟩,⟨(R u27 Z1402 27),(R Z7729 u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2762,(R (R Z4741 u8 8) u36 36)⟩,⟨⟨(R u71 Z761 71),(R Z6861 u104 104),(R u71 Z761 71),(R u71 Z761 71)⟩,(R u27 Z1572 27),(R u121 Z2981 121),(R Z5092 u36 36)⟩,⟨⟨(R u91 Z977 91),Z7296,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1970 37),(R Z3312 u120 120),(R Z5544 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6092 u70 70) u118 118),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1249 u120 120),(R Z7541 u104 104),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u44 Z2452 44),Z3696⟩,⟨⟨(R u74 Z592 74),(R Z6694 u116 116),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u21 Z1461 21),(R Z7792 u116 116),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u56 Z2862 56),(R Z4826 u8 8)⟩,⟨⟨Z805,(R (R Z6926 u70 70) u110 110),Z805,Z805⟩,Z1632,(R u57 Z3106 57),Z5165⟩,⟨⟨Z1026,(R Z7364 u110 110),Z1026,Z1026⟩,Z2196,Z3373,Z5691⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),(R Z6371 u104 104),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1344,(R Z7640 u118 118),Z1344,Z1344⟩,(R Z2565 u34 34),Z3784⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z6775 u116 116),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1507,(R (R Z7815 u104 104) u118 118),Z1507,Z1507⟩,(R u56 Z2879 56),(R Z4902 u8 8)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z6956 u70 70) u118 118),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1656,(R (R Z3205 u110 110) u118 118),Z5382⟩,⟨⟨Z1095,(R Z7395 u118 118),Z1095,Z1095⟩,(R u44 Z2239 44),Z3489,(R Z5780 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5994,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R Z7464 u104 104) u116 116),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,Z2404,Z3572⟩,⟨⟨(R u74 Z491 74),(R Z6569 u104 104),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1389 91),(R Z7697 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u56 Z2660 56),Z3875⟩,⟨⟨Z734,(R Z6833 u110 110),Z734,Z734⟩,Z1546,(R u57 Z2947 57),Z5058⟩,⟨⟨(R Z932 u66 66),(R (R Z7014 u70 70) u104 104),(R Z932 u66 66),(R Z932 u66 66)⟩,(R u98 Z1848 98),(R u56 Z3273 56),(R Z5472 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6054 u70 70),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u56 Z1210 56),(R Z7504 u104 104),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u44 Z2440 44),Z3647⟩,⟨⟨(R u91 Z548 91),(R (R Z6616 u104 104) u116 116),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),(R Z7771 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2806,(R Z4760 u8 8)⟩,⟨⟨(R u71 Z770 71),(R Z6872 u110 110),(R u71 Z770 71),(R u71 Z770 71)⟩,(R u91 Z1592 91),(R u57 (R u27 Z3014 27) 57),Z5100⟩,⟨⟨Z985,(R Z7304 u118 118),Z985,Z985⟩,(R u57 Z2067 57),Z3317,Z5591⟩⟩,⟨⟨⟨Z185,(R Z6264 u104 104),Z185,Z185⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7545 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2471,Z3742⟩,⟨⟨(R u74 Z605 74),(R Z6700 u116 116),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1483,(R (R Z7803 u104 104) u110 110),Z1483,Z1483⟩,(R u56 Z2866 56),(R Z4838 u8 8)⟩,⟨⟨Z817,(R Z6932 u70 70),Z817,Z817⟩,Z1642,(R u121 Z3144 121),Z5184⟩,⟨⟨Z1036,(R (R Z7371 u104 104) u110 110),Z1036,Z1036⟩,(R Z2217 u108 108),Z3380,Z5735⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R Z6390 u118 118),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u74 Z1350 74),(R (R Z7661 u104 104) u110 110),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2594,Z3823⟩,⟨⟨Z675,Z6782,Z675,Z675⟩,⟨Z1511,(R (R Z7834 u110 110) u118 118),Z1511,Z1511⟩,(R u121 Z2930 121),Z4957⟩,⟨⟨(R u65 Z872 65),(R (R Z6978 u70 70) u116 116),(R u65 Z872 65),(R u65 Z872 65)⟩,(R u102 (R u98 Z1749 98) 102),Z3211,Z5394⟩,⟨⟨(R u21 Z1099 21),Z7409,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u37 Z2281 37),Z3512,Z5789⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6006 u110 110),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1148,(R Z7474 u110 110),Z1148,Z1148⟩,Z2418,Z3579⟩,⟨⟨(R u74 Z498 74),Z6582,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1393 91),(R Z7707 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u37 Z2706 37),Z3882⟩,⟨⟨Z751,Z6837,Z751,Z751⟩,Z1550,(R u57 Z2954 57),Z5077⟩,⟨⟨(R u27 Z941 27),(R (R Z7025 u70 70) u110 110),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1882 37),(R u56 Z3279 56),Z5481⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z6071 u70 70) u104 104),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1230,(R Z7509 u118 118),Z1230,Z1230⟩,Z2444,Z3665⟩,⟨⟨(R u91 Z557 91),(R (R Z6620 u104 104) u118 118),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),(R Z7775 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2850,(R Z4801 u8 8)⟩,⟨⟨Z789,(R Z6879 u116 116),Z789,Z789⟩,Z1606,(R u121 (R u91 Z3040 91) 121),Z5116⟩,⟨⟨Z1001,(R Z7335 u104 104),Z1001,Z1001⟩,Z2117,Z3341,(R Z5610 u36 36)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z6302,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7557 u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R (R Z2487 u104 104) u108 108) u110 110),Z3749⟩,⟨⟨Z628,(R (R Z6723 u70 70) u104 104),Z628,Z628⟩,⟨(R Z1499 u85 85),(R (R Z7807 u104 104) u110 110),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u56 Z2871 56),(R (R Z4861 u8 8) u36 36)⟩,⟨⟨Z823,(R (R Z6940 u70 70) u110 110),Z823,Z823⟩,Z1646,Z3173,Z5318⟩,⟨⟨(R Z1040 u116 116),(R Z7375 u104 104),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u44 Z2224 44),Z3447,(R Z5760 u36 36)⟩⟩,⟨⟨⟨Z396,(R Z6463 u104 104),Z396,Z396⟩,⟨(R u27 Z1363 27),(R Z7665 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2632,Z3835⟩,⟨⟨Z685,(R Z6790 u118 118),Z685,Z685⟩,⟨Z1515,(R (R Z7840 u110 110) u118 118),Z1515,Z1515⟩,(R u121 Z2934 121),Z4964⟩,⟨⟨Z904,(R (R Z6986 u70 70) u110 110),Z904,Z904⟩,(R u98 (R (R Z1762 u66 66) u97 97) 98),Z3236,Z5409⟩,⟨⟨(R u21 Z1103 21),(R Z7430 u116 116),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2333,Z3521,Z5805⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R Z6016 u116 116),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u71 Z1180 71),(R Z7479 u116 116),(R u71 Z1180 71),(R u71 Z1180 71)⟩,(R (R Z2432 u103 103) u109 109),Z3614⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z6596,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1397 27),(R (R Z7720 u110 110) u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u37 (R u21 Z2719 21) 37),Z4131⟩,⟨⟨(R u71 Z755 71),(R (R Z6857 u104 104) u110 110),(R u71 Z755 71),(R u71 Z755 71)⟩,(R u27 Z1558 27),(R u121 Z2976 121),Z5088⟩,⟨⟨(R u91 Z967 91),(R (R (R Z7031 u70 70) u116 116) u118 118),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1959 37),(R u56 Z3284 56),Z5493⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6086 u70 70) u116 116),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1239,(R Z7535 u116 116),Z1239,Z1239⟩,(R u44 Z2448 44),Z3689⟩,⟨⟨Z570,(R (R Z6664 u110 110) u118 118),Z570,Z570⟩,⟨Z1446,(R Z7787 u116 116),Z1446,Z1446⟩,(R (R Z2857 u103 103) u120 120),(R Z4806 u8 8)⟩,⟨⟨(R Z801 u8 8),(R Z6917 u70 70),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1628,(R Z3100 u116 116),(R Z5150 u36 36)⟩,⟨⟨Z1011,(R Z7345 u104 104),Z1011,Z1011⟩,(R u98 (R u74 Z2152 74) 98),Z3355,Z5656⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z6320 u104 104),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1307,(R Z7562 u116 116),Z1307,Z1307⟩,(R u121 Z2529 121),Z3754⟩,⟨⟨(R Z643 u5 5),(R Z6729 u70 70),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1503,(R Z7811 u104 104),Z1503,Z1503⟩,(R u56 Z2875 56),(R Z4878 u8 8)⟩,⟨⟨Z828,(R Z6947 u70 70),Z828,Z828⟩,Z1650,Z3180,(R Z5376 u36 36)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z7388 u116 116),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u44 Z2230 44),Z3470,(R Z5771 u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6480 u116 116),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1380 91),(R (R Z7675 u110 110) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2644 u116 116),Z3859⟩,⟨⟨(R u74 Z698 74),(R Z6802 u116 116),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1524,(R (R Z7849 u116 116) u118 118),Z1524,Z1524⟩,(R u121 Z2939 121),(R Z5018 u36 36)⟩,⟨⟨Z916,(R (R Z7003 u70 70) u110 110),Z916,Z916⟩,(R Z1788 u36 36),Z3251,Z5441⟩,⟨⟨Z1108,(R Z7440 u116 116),Z1108,Z1108⟩,Z2348,Z3536,Z5850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5966,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1115,(R Z7458 u118 118),Z1115,Z1115⟩,Z2382,Z3566⟩,⟨⟨(R u74 Z486 74),(R Z6503 u104 104),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1385 91),(R Z7684 u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u56 Z2654 56),Z3866⟩,⟨⟨Z724,(R Z6825 u116 116),Z724,Z724⟩,Z1535,(R u121 Z2944 121),Z5029⟩,⟨⟨Z927,(R (R Z7011 u70 70) u104 104),Z927,Z927⟩,(R (R Z1814 u97 97) u103 103),Z3264,Z5463⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6038 u70 70),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1201,(R Z7484 u116 116),Z1201,Z1201⟩,Z2437,Z3642⟩,⟨⟨(R u91 Z541 91),(R (R Z6613 u104 104) u116 116),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1403 27),(R Z7730 u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u56 Z2764 56),(R Z4753 u8 8)⟩,⟨⟨(R u71 Z764 71),(R Z6862 u104 104),(R u71 Z764 71),(R u71 Z764 71)⟩,(R u91 Z1585 91),(R u121 Z2982 121),Z5093⟩,⟨⟨(R u91 Z979 91),(R Z7299 u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1972 37),(R Z3314 u120 120),(R Z5550 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z6096 u70 70),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1251 u120 120),(R (R Z7542 u104 104) u116 116),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u44 Z2453 44),Z3713⟩,⟨⟨(R u74 Z593 74),(R Z6695 u116 116),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u21 Z1467 21),(R Z7793 u116 116),(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u56 Z2863 56),(R Z4827 u8 8)⟩,⟨⟨Z808,(R (R Z6928 u70 70) u116 116),Z808,Z808⟩,Z1635,(R u57 Z3112 57),Z5172⟩,⟨⟨Z1027,(R Z7366 u116 116),Z1027,Z1027⟩,Z2207,Z3375,(R Z5710 u36 36)⟩⟩,⟨⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),(R Z6372 u104 104),(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R u74 Z1345 74),(R Z7652 u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u98 Z2577 98),Z3786⟩,⟨⟨Z671,(R Z6776 u118 118),Z671,Z671⟩,⟨Z1508,(R (R Z7816 u104 104) u118 118),Z1508,Z1508⟩,(R u56 Z2881 56),Z4937⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z6974 u70 70) u104 104),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1657,(R (R Z3208 u110 110) u118 118),Z5383⟩,⟨⟨(R u21 Z1096 21),(R Z7403 u104 104),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u44 Z2242 44),Z3491,(R Z5782 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5998 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R Z7465 u104 104) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,Z2405,Z3574⟩,⟨⟨(R u74 Z492 74),(R Z6570 u104 104),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1390 91),(R Z7702 u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2662,Z3879⟩,⟨⟨Z737,Z6834,Z737,Z737⟩,Z1547,(R u57 Z2948 57),Z5066⟩,⟨⟨(R Z933 u66 66),(R (R Z7015 u70 70) u104 104),(R Z933 u66 66),(R Z933 u66 66)⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),(R u56 Z3275 56),Z5473⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6066 u70 70),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 Z1214 56),(R Z7506 u110 110),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u44 Z2441 44),Z3651⟩,⟨⟨(R u91 Z550 91),(R (R Z6617 u104 104) u118 118),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R (R Z7772 u104 104) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u56 Z2808 56),(R Z4784 u8 8)⟩,⟨⟨Z773,(R Z6874 u116 116),Z773,Z773⟩,(R u91 Z1596 91),(R u57 (R u27 Z3015 27) 57),Z5101⟩,⟨⟨Z989,Z7308,Z989,Z989⟩,(R u121 Z2093 121),Z3326,Z5596⟩⟩,⟨⟨⟨Z186,(R Z6284 u118 118),Z186,Z186⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7553 u110 110) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R (R Z2482 u104 104) u108 108) u110 110),Z3743⟩,⟨⟨Z608,(R Z6702 u118 118),Z608,Z608⟩,⟨Z1489,(R (R (R Z7804 u104 104) u110 110) u116 116),Z1489,Z1489⟩,(R u56 Z2868 56),(R Z4847 u8 8)⟩,⟨⟨Z818,(R Z6934 u70 70),Z818,Z818⟩,Z1643,(R (R Z3155 u109 109) u117 117),Z5190⟩,⟨⟨(R Z1037 u116 116),(R Z7372 u104 104),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z2219 u108 108),Z3441,Z5736⟩⟩,⟨⟨⟨(R u71 Z384 71),Z6458,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1351,(R Z7662 u104 104),Z1351,Z1351⟩,Z2600,Z3829⟩,⟨⟨Z679,(R Z6785 u104 104),Z679,Z679⟩,⟨Z1512,(R Z7836 u110 110),Z1512,Z1512⟩,(R u121 Z2931 121),Z4958⟩,⟨⟨(R Z878 u85 85),(R (R Z6979 u70 70) u118 118),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u102 (R u98 Z1750 98) 102),Z3232,Z5400⟩,⟨⟨(R u21 Z1100 21),(R Z7426 u104 104),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u37 Z2284 37),Z3515,Z5793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6008 u110 110),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1152 21),(R (R Z7475 u110 110) u116 116),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2427,Z3589⟩,⟨⟨(R u74 Z501 74),(R Z6590 u118 118),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1394,(R (R Z7708 u104 104) u116 116),Z1394,Z1394⟩,(R u37 Z2708 37),Z3883⟩,⟨⟨(R u71 Z752 71),(R Z6848 u104 104),(R u71 Z752 71),(R u71 Z752 71)⟩,Z1551,(R u121 Z2973 121),Z5082⟩,⟨⟨(R u27 Z945 27),(R (R Z7027 u70 70) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1883 37),(R u56 Z3281 56),Z5485⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z6072 u70 70) u104 104),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1232,(R Z7514 u104 104),Z1232,Z1232⟩,Z2445,Z3666⟩,⟨⟨(R u91 Z558 91),(R Z6622 u104 104),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),(R Z7782 u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),(R Z4802 u8 8)⟩,⟨⟨Z793,(R Z6880 u116 116),Z793,Z793⟩,Z1620,(R u121 (R u91 Z3041 91) 121),Z5127⟩,⟨⟨Z1002,(R Z7337 u110 110),Z1002,Z1002⟩,(R u44 Z2118 44),Z3351,(R Z5616 u36 36)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z6314,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7558 u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u57 Z2490 57),Z3750⟩,⟨⟨(R Z639 u5 5),(R (R Z6725 u70 70) u110 110),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1500,(R (R Z7808 u104 104) u116 116),Z1500,Z1500⟩,(R u56 Z2872 56),(R (R Z4865 u8 8) u36 36)⟩,⟨⟨Z824,(R (R Z6942 u70 70) u116 116),Z824,Z824⟩,Z1647,Z3174,Z5320⟩,⟨⟨(R Z1041 u116 116),(R Z7376 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u44 Z2226 44),Z3449,(R Z5761 u36 36)⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),(R Z6464 u104 104),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u27 Z1377 27),(R Z7666 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2633,Z3837⟩,⟨⟨Z686,(R Z6798 u104 104),Z686,Z686⟩,⟨Z1516,(R (R Z7843 u116 116) u118 118),Z1516,Z1516⟩,(R u121 Z2935 121),(R Z5013 u36 36)⟩,⟨⟨Z906,(R (R Z6988 u70 70) u116 116),Z906,Z906⟩,Z1765,Z3239,Z5431⟩,⟨⟨(R u21 Z1104 21),(R Z7431 u118 118),(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2341,Z3522,Z5818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6018 u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1182 71),(R Z7480 u118 118),(R u71 Z1182 71),(R u71 Z1182 71)⟩,(R Z2433 u103 103),Z3615⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z6606 u104 104) u110 110),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1398 27),(R Z7723 u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u37 (R u21 Z2720 21) 37),Z4147⟩,⟨⟨(R u71 Z758 71),(R Z6858 u104 104),(R u71 Z758 71),(R u71 Z758 71)⟩,(R u27 Z1559 27),(R u121 Z2977 121),Z5089⟩,⟨⟨(R u91 Z970 91),(R (R Z7032 u70 70) u116 116),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1960 37),Z3291,Z5494⟩⟩,⟨⟨⟨Z141,(R (R Z6087 u70 70) u116 116),Z141,Z141⟩,⟨Z1241,(R Z7536 u118 118),Z1241,Z1241⟩,Z2449,Z3690⟩,⟨⟨(R u44 Z574 44),(R (R Z6690 u116 116) u118 118),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1447,(R Z7788 u118 118),Z1447,Z1447⟩,(R (R Z2858 u103 103) u117 117),(R Z4807 u8 8)⟩,⟨⟨(R Z802 u8 8),(R Z6920 u70 70),(R Z802 u8 8),(R Z802 u8 8)⟩,Z1629,(R (R Z3102 u108 108) u116 116),(R Z5156 u36 36)⟩,⟨⟨Z1016,(R Z7347 u110 110),Z1016,Z1016⟩,(R u98 (R u74 Z2163 74) 98),Z3357,Z5661⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z6338 u118 118),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1329,(R Z7563 u116 116),Z1329,Z1329⟩,(R (R Z2537 u97 97) u117 117),Z3756⟩,⟨⟨(R Z665 u69 69),(R Z6771 u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1504,(R (R (R Z7812 u104 104) u116 116) u118 118),Z1504,Z1504⟩,(R u56 Z2876 56),(R Z4886 u8 8)⟩,⟨⟨Z829,(R (R Z6951 u70 70) u104 104),Z829,Z829⟩,Z1651,Z3181,(R Z5377 u36 36)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z7390,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u44 Z2233 44),Z3471,(R Z5773 u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6482 u118 118),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1381 91),(R Z7678 u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2645 u116 116),Z3860⟩,⟨⟨Z700,(R Z6803 u118 118),Z700,Z700⟩,⟨Z1526,(R (R Z7850 u116 116) u118 118),Z1526,Z1526⟩,(R u121 Z2940 121),(R Z5020 u36 36)⟩,⟨⟨Z918,(R (R Z7005 u70 70) u116 116),Z918,Z918⟩,Z1791,Z3257,Z5443⟩,⟨⟨Z1109,(R Z7441 u118 118),Z1109,Z1109⟩,(R Z2351 u38 38),Z3539,Z5851⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18600 ok18600)
