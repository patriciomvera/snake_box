import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s29217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 57349) (lf 57349)) (node (lf 10773348927599370633250) (lf 8412490009113151242280) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12027736546106338197510) (lf 135805524607056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127639781) (lf 1062946276331094064) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 110512261177481) (lf 3375481) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304007577741) (lf 9150422825756193669166) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 130851011411976) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 140752387571806) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283283) (lf 1144019868133081152) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716797751741530132) (lf 1080990369707769956) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 69825364451415) (lf 8707854071681992327180) (lf 69825364451415) (lf 69825364451415)) (lf 70926889492573)) (node (node (lf 10537361549) (lf 9371702679952213475356) (lf 10537361549) (lf 10537361549)) (node (lf 12148121757) (lf 98415820800014) (lf 12148121757) (lf 12148121757)) (node (lf 108203214755541699262988326) (lf 96766955749396) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 9297996775047603634216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876611) (lf 16577822828) (lf 876611) (lf 876611)) (node (lf 13503516619794991923246) (lf 990900775847329862) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702671) (lf 9150593965840568942644) (lf 11879702671) (lf 11879702671)) (node (lf 12618104422856248573974) (lf 8190993956846249820172) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712114357)) (node (node (lf 10268893319) (lf 6641530511643681980440) (lf 10268893319) (lf 10268893319)) (node (lf 2023615) (lf 806222407751811080) (lf 2023615) (lf 2023615)) (node (lf 140202699612319) (lf 8191048001141289992206) (lf 140202699612319) (lf 140202699612319)) (lf 16980549853)) (node (node (lf 10551816850382935736334) (lf 7822257242551085383708) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341883) (lf 98416223453204) (lf 8523341883) (lf 8523341883)) (node (lf 66527500754985) (lf 120956211920916) (lf 66527500754985) (lf 66527500754985)) (lf 3293453))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289417) (lf 9150593959243499175976) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 8117206978352254140424) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 8707863110767084290118) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 927837191354310790) (lf 1116985074618228776) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35737416622125) (lf 1080981571198697536) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832853203) (lf 7305703363693911605260) (lf 14832853203) (lf 14832853203)) (lf 2039929)) (node (node (lf 84122774184073) (lf 1080958478769815576) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 1112516660436992008) (lf 12416622745) (lf 12416622745)) (node (lf 1585337444088905808) (lf 8191246159524894654478) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 140203773386943)) (node (node (lf 10671595665) (lf 1080987066340999196) (lf 10671595665) (lf 10671595665)) (node (lf 1441222253865320496) (lf 891811144321777712) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 132506789388457) (lf 891797393983979546) (lf 132506789388457) (lf 132506789388457)) (lf 3244315))) (node (node (node (lf 13356032135) (lf 3539307) (lf 13356032135) (lf 13356032135)) (node (lf 128655344124076) (lf 1080980470344876076) (lf 128655344124076) (lf 128655344124076)) (node (lf 1071978770998018190) (lf 792708306576998408) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 958547) (lf 1071978764487606352) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 954848892573876252) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320616) (lf 1144037464077221984) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12839492372788973043740) (lf 9445624755439914237964) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389615707)) (node (node (lf 981886983952629915) (lf 1080987066072563736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2056379) (lf 9396215820) (lf 2056379) (lf 2056379)) (node (lf 7315726437) (lf 9445723835731228196878) (lf 7315726437) (lf 7315726437)) (lf 70926620958785)) (node (node (lf 864778000343957648) (lf 6862999530218191224862) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 811075) (lf 108863664291910) (lf 811075) (lf 811075)) (node (lf 16040960235) (lf 130852219371546) (lf 16040960235) (lf 16040960235)) (lf 3309873)))) (node (node (node (node (lf 90119) (lf 3408193) (lf 90119) (lf 90119)) (node (lf 3154452519) (lf 8264925063722461151272) (lf 3154452519) (lf 3154452519)) (node (lf 1035945575865450695) (lf 14764925020) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 132507057627309) (lf 127555160834096) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7379454313395251101828) (lf 3473785) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026184060967) (lf 1117002670428586030) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308438262509879316) (lf 8707854069482969071624) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1728691) (lf 130857722298476) (lf 1728691) (lf 1728691))) (node (node (lf 7822122132367603810436) (lf 131956428898400) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516153) (lf 1117024664419237990) (lf 516153) (lf 516153)) (node (lf 105784551419033653416149022) (lf 8781650055176219508748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17249050875)) (node (node (lf 14832345237) (lf 6641611578635998052380) (lf 14832345237) (lf 14832345237)) (node (lf 1135012671697354924) (lf 16577052686) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 128108608413863) (lf 108861583835156) (lf 128108608413863) (lf 128108608413863)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (node (lf 3825606697) (lf 1080969474959999016) (lf 3825606697) (lf 3825606697)) (node (lf 1794253) (lf 17180917879) (lf 1794253) (lf 1794253)) (node (lf 140203907735783) (lf 1071965570347958342) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828892453707908) (lf 92368640958504) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131404458762415) (lf 8412670162993851039802) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976533143) (lf 7305577262904345001996) (lf 122609976533143) (lf 122609976533143)) (lf 16443547861)) (node (node (lf 10671546503) (lf 9150287705672744402968) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 806241099449761800) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194702) (lf 9445426598155821203470) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023824991)) (node (node (lf 10671579279) (lf 9297996768450533867548) (lf 10671579279) (lf 10671579279)) (node (lf 12953575599) (lf 1071955127537877012) (lf 12953575599) (lf 12953575599)) (node (lf 1621353597059760168) (lf 130851816718356) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3244303))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 1044931881915957384) (lf 1080990365681238056) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989319) (lf 8781289765007005958152) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363561) (lf 14898937936) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731956873) (lf 131954280759307) (lf 9731956873) (lf 9731956873)) (node (lf 1369121227842879528) (lf 9371954901322555981888) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16846151899) (lf 8191147079233580695564) (lf 16846151899) (lf 16846151899)) (lf 13872528070710259515448)) (node (node (lf 101715094446217) (lf 8264952076524132401176) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711688377) (lf 806229005090111500) (lf 16711688377) (lf 16711688377)) (node (lf 17248821469) (lf 1044913185855504398) (lf 17248821469) (lf 17248821469)) (lf 9445881518900173848766)) (node (node (lf 15100797081) (lf 1080989265364287516) (lf 15100797081) (lf 15100797081)) (node (lf 1581247) (lf 11811577904) (lf 1581247) (lf 1581247)) (node (lf 132506789159081) (lf 8707755000186771390490) (lf 132506789159081) (lf 132506789159081)) (lf 3359007))) (node (node (node (lf 1188963496369373188) (lf 3342701) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3288702989) (lf 9150611975841031946284) (lf 3288702989) (lf 3288702989)) (node (lf 184724396580942) (lf 8117459179931387346952) (lf 184724396580942) (lf 184724396580942)) (node (lf 811091) (lf 1153049056546455632) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 864783497096069160) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827363070096) (lf 136355549610104) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 139103322218709) (lf 1044912086343876620) (lf 139103322218709) (lf 139103322218709)) (lf 8255266875)) (node (node (lf 15944730714125) (lf 1135039057694261272) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953542829) (lf 999876091076919308) (lf 12953542829) (lf 12953542829)) (node (lf 15906676963) (lf 8781713106670514438158) (lf 15906676963) (lf 15906676963)) (lf 141304224751857)) (node (node (lf 1008911880251703440) (lf 8264979101420431556638) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 14295834757) (lf 1112511167039520838) (lf 14295834757) (lf 14295834757)) (node (lf 16040943843) (lf 9445777885523826507802) (lf 16040943843) (lf 16040943843)) (lf 3424565)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 8264952085320225423400) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575865442438) (lf 14899142750) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9298240007368015970476) (lf 8560280138883256778800) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 61026049777679) (lf 8486340042399976734772) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482325) (lf 9445732839631948070920) (lf 16443482325) (lf 16443482325)) (node (lf 8121131061) (lf 8707863122861712195676) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309060) (lf 131956831551590) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515687) (lf 1144050660901109880) (lf 1515687) (lf 1515687)) (node (lf 140202833862875) (lf 666610815545278478) (lf 140202833862875) (lf 140202833862875)) (lf 141304224719085)) (node (node (lf 10537312397) (lf 9150368772665060474908) (lf 10537312397) (lf 10537312397)) (node (lf 1135012671294636188) (lf 1112516660839645198) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 9076870068535266394310) (lf 8707754996888236507156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211529))) (node (node (node (lf 172037) (lf 3490133) (lf 172037) (lf 172037)) (node (lf 7046897705) (lf 963880282695057448) (lf 7046897705) (lf 7046897705)) (node (lf 1925339) (lf 6493884492663606050824) (lf 1925339) (lf 1925339)) (node (lf 131407411994799) (lf 127556637229126) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9961593105864873598986) (lf 16107307075) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12819226767) (lf 9150620990736868098106) (lf 12819226767) (lf 12819226767)) (node (lf 1108007568553853078) (lf 6493947545257412608012) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 991351)) (node (node (lf 1253401) (lf 6641539518842936737816) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 74774777298952) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918370892693662) (lf 8117360104038119899150) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 115457138711704186634616894)) (node (node (lf 14966579351) (lf 9150449837458353291292) (lf 14966579351) (lf 14966579351)) (node (lf 17114325179) (lf 1112497969947000858) (lf 17114325179) (lf 17114325179)) (node (lf 136904835916005) (lf 8707863083279293595668) (lf 136904835916005) (lf 136904835916005)) (lf 3227925))) (node (node (node (lf 9597689991) (lf 3457383) (lf 9597689991) (lf 9597689991)) (node (lf 11745468579) (lf 9372062974519473537064) (lf 11745468579) (lf 11745468579)) (node (lf 6375989263) (lf 8191020976244990836744) (lf 6375989263) (lf 6375989263)) (node (lf 132507057856689) (lf 17180917840) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97316510998665) (lf 131956428505155) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783081) (lf 1135039060378615872) (lf 106114751783081) (lf 106114751783081)) (node (lf 9224371956933029675162) (lf 9445525676248111906828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141303956185273)) (node (node (lf 32437673631771) (lf 8264979098121896673304) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 792710508217499660) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 120955809267726) (lf 15504023779) (lf 15504023779)) (lf 70927023841377)) (node (node (lf 12953297049) (lf 1117024659453181980) (lf 12953297049) (lf 12953297049)) (node (lf 1581233) (lf 990890336124108848) (lf 1581233) (lf 1581233)) (node (lf 9150634525732254580904) (lf 1044919782925271066) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227941))) (node (node (node (lf 84122371432583) (lf 3309935) (lf 84122371432583) (lf 84122371432583)) (node (lf 1450157) (lf 9372080991117006307372) (lf 1450157) (lf 1450157)) (node (lf 6107619411) (lf 1044909887320621064) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 122060555403356) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 1144006673993547816) (lf 1220629) (lf 1220629)) (node (lf 417827) (lf 9150612004428334268512) (lf 417827) (lf 417827)) (node (lf 9298167940976811344028) (lf 120955675049996) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114816747)) (node (node (lf 1279072873654468628) (lf 9150296715071022415900) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12550774941) (lf 1071955127001006092) (lf 12550774941) (lf 12550774941)) (node (lf 16443613413) (lf 693635711844433940) (lf 16443613413) (lf 16443613413)) (lf 141303419248833)) (node (node (lf 1859747) (lf 900825489194090526) (lf 1859747) (lf 1859747)) (node (lf 125358554317000) (lf 1153057307581481030) (lf 125358554317000) (lf 125358554317000)) (node (lf 2056427) (lf 8117459201921619902512) (lf 2056427) (lf 2056427)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 7084387486198430908456) (lf 15503515811) (lf 15503515811)) (node (lf 15638012041) (lf 16577790056) (lf 15638012041) (lf 15638012041)) (node (lf 61030076833839) (lf 8781650074967428808752) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1206980094170578948) (lf 3441021) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11142328842871013425166) (lf 131954818580532) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1098999269653364884) (lf 7305550241306580729868) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852564533) (lf 8707908159957497610334) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838659603) (lf 1135043455203901560) (lf 5838659603) (lf 5838659603)) (node (lf 1466535) (lf 16576544819) (lf 1466535) (lf 1466535)) (node (lf 140202833862863) (lf 6493947546356924235790) (lf 140202833862863) (lf 140202833862863)) (lf 17249050861)) (node (node (lf 17044242358287) (lf 8486313007608072929308) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362592287) (lf 1153057303823384590) (lf 4362592287) (lf 4362592287)) (node (lf 9076870067985174806694) (lf 1044916484390387732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3195229) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289447) (lf 131954818482216) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679501) (lf 8559919828922833928200) (lf 1679501) (lf 1679501)) (node (lf 9372026984762366017710) (lf 8560280150977884684358) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 783713206245908614) (lf 131951999082526) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131404458745999) (lf 1035937878343729216) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241869907) (lf 8559982881516640485388) (lf 6241869907) (lf 6241869907)) (lf 2040055)) (node (node (lf 1261038683667218452) (lf 9150296712871999160344) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120705081) (lf 990890333439754248) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 8781442890692871716878) (lf 70925010329693) (lf 70925010329693)) (lf 141304358887647)) (node (node (lf 122606218076303) (lf 1135017067730141212) (lf 122606218076303) (lf 122606218076303)) (node (lf 1581121) (lf 12013748250) (lf 1581121) (lf 1581121)) (node (lf 132506789404873) (lf 8191147086930162090010) (lf 132506789404873) (lf 132506789404873)) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3228009) (lf 10134610055) (lf 10134610055)) (node (lf 12550791331) (lf 9298023798844391161900) (lf 12550791331) (lf 12550791331)) (node (lf 13893165199) (lf 84671522357256) (lf 13893165199) (lf 13893165199)) (node (lf 1085498367919587504) (lf 1071977664975962192) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1204243) (lf 136355548954691) (lf 1204243) (lf 1204243)) (node (lf 132503030849681) (lf 9372081002112122585152) (lf 132503030849681) (lf 132503030849681)) (node (lf 68725987057693) (lf 8191246158425383026700) (lf 68725987057693) (lf 68725987057693)) (lf 1121531563521933496)) (node (node (lf 85232590957988797898440714) (lf 9297996766251510611992) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564859) (lf 98415686582284) (lf 1564859) (lf 1564859)) (node (lf 15504007331) (lf 130851414065166) (lf 15504007331) (lf 15504007331)) (lf 70927023611969)) (node (node (lf 12953264273) (lf 6862945487022662680606) (lf 12953264273) (lf 12953264273)) (node (lf 17248559289) (lf 1112516663121346608) (lf 17248559289) (lf 17248559289)) (node (lf 7449976939) (lf 120956614574106) (lf 7449976939) (lf 7449976939)) (lf 3457327))) (node (node (node (lf 110512261111943) (lf 3424627) (lf 110512261111943) (lf 110512261111943)) (node (lf 1941677) (lf 7822257252446690033710) (lf 1941677) (lf 1941677)) (node (lf 14698586323) (lf 120955406614536) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 140752253354076) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 109964048859200) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466531) (lf 1144046261780856928) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 130851279847436) (lf 1826911) (lf 1826911)) (lf 16846119099)) (node (node (lf 1286299) (lf 7084306414808068325404) (lf 1286299) (lf 1286299)) (node (lf 16980123829) (lf 806241099852414990) (lf 16980123829) (lf 16980123829)) (node (lf 61029942616135) (lf 8707556838504631844884) (lf 61029942616135) (lf 61029942616135)) (lf 9482770506746634698944)) (node (node (lf 3557138473) (lf 1080987066475216926) (lf 3557138473) (lf 3557138473)) (node (lf 125358554316932) (lf 2023504) (lf 125358554316932) (lf 125358554316932)) (node (lf 1639370194860933164) (lf 11811815472) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3522871))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 10773348923201055637508) (lf 8486276985408123666472) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 98531217821735768159698950) (lf 135805658841168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 1071953475720052784) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218125) (lf 900825490267832366) (lf 15906218125) (lf 15906218125)) (node (lf 981902380739747986) (lf 140746616209416) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056371) (lf 129757942218856) (lf 2056371) (lf 2056371))) (node (node (lf 117110136316053) (lf 126457260146790) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622741) (lf 1117024664285020260) (lf 12416622741) (lf 12416622741)) (node (lf 52232909938719) (lf 9445723834631716569100) (lf 52232909938719) (lf 52232909938719)) (lf 68727329366109)) (node (node (lf 14832345243) (lf 8486276978811053899804) (lf 14832345243) (lf 14832345243)) (node (lf 16980025517) (lf 78073312182286) (lf 16980025517) (lf 16980025517)) (node (lf 131407277777123) (lf 8191147083631627206676) (lf 131407277777123) (lf 131407277777123)) (lf 3227907))) (node (node (node (lf 89070240841860) (lf 3342667) (lf 89070240841860) (lf 89070240841860)) (node (lf 1384489) (lf 9371783751342576058408) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 15973376110) (lf 876635) (lf 876635)) (node (lf 13503584176538449985582) (lf 999907975236288582) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 9298167918430513791028) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631495) (lf 9445372553860781031436) (lf 122609976631495) (lf 122609976631495)) (lf 16980549861)) (node (node (lf 14429659287) (lf 6862891440528599253016) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 806225706286743560) (lf 1368215) (lf 1368215)) (node (lf 140202699579599) (lf 8559982882616152113166) (lf 140202699579599) (lf 140202699579599)) (lf 16980484317)) (node (node (lf 10551960982613777399830) (lf 8264979100320919928860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 135799618797588) (lf 4228243487) (lf 4228243487)) (node (lf 66527500738601) (lf 122055723565076) (lf 66527500738601) (lf 66527500738601)) (lf 3326221))) (node (node (node (lf 1543577607) (lf 3342687) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160329) (lf 9298167911833444024360) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376005711) (lf 8190993954647226564616) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107241) (lf 8781650087062056714310) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 864785690951942188) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416622121) (lf 1080987068756918336) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846135515) (lf 792710505600253964) (lf 16846135515) (lf 16846135515)) (lf 66528306077753)) (node (node (lf 10268893321) (lf 6862972505321892069400) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 1071955126732570632) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490653) (lf 8560181040999756775438) (lf 141302345490653) (lf 141302345490653)) (lf 9445881521099734106334)) (node (node (lf 15100797085) (lf 9150593952646429409308) (lf 15100797085) (lf 15100797085)) (node (lf 11806492703664705568816) (lf 1112497971423395888) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 136904835899561) (lf 108861986488346) (lf 136904835899561) (lf 136904835899561)) (lf 3277083))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128655344107682) (lf 1080981569856520236) (lf 128655344107682) (lf 128655344107682)) (node (lf 184724396580942) (lf 96766150443016) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007715) (lf 1153043558988234832) (lf 1007715) (lf 1007715))) (node (node (lf 82814444134824463330082835) (lf 131951865495580) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8855234388183685070992) (lf 1035953272043389028) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709890978005) (lf 9395896332) (lf 123709890978005) (lf 123709890978005)) (lf 8389615675)) (node (node (lf 981886983818403986) (lf 9150593950447406153752) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845856923) (lf 16577036300) (lf 16845856923) (lf 16845856923)) (node (lf 7852630117) (lf 8560289127390813863950) (lf 7852630117) (lf 7852630117)) (lf 141304359002353)) (node (node (lf 1008893188419813520) (lf 8264952079822667284510) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 14295867593) (lf 108859637760070) (lf 14295867593) (lf 14295867593)) (node (lf 15906726115) (lf 140747824168986) (lf 15906726115) (lf 15906726115)) (lf 3326257)))) (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 6912548903) (lf 6862999535715749363752) (lf 6912548903) (lf 6912548903)) (node (lf 963883583378350214) (lf 16577691740) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9298240007368016167116) (lf 129754184122416) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7379454317793297612932) (lf 3506553) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637904994319) (lf 1135017068938100782) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832804051) (lf 9445723832432693313544) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056518695862450) (lf 140753327095916) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957885309074) (lf 1135030261064368224) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123072213014) (lf 1135039062928752742) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664121374) (lf 8781695091172493295628) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139105067180253)) (node (node (lf 1286285) (lf 6862972507520915324956) (lf 1286285) (lf 1286285)) (node (lf 1135012671697354908) (lf 990890333842407438) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 131407143526599) (lf 8117459186528457113620) (lf 131407143526599) (lf 131407143526599)) (lf 3547567))) (node (node (node (lf 73733) (lf 3293521) (lf 73733) (lf 73733)) (node (lf 3288670217) (lf 9150449844055423057960) (lf 3288670217) (lf 3288670217)) (node (lf 1925325) (lf 17181892736) (lf 1925325) (lf 1925325)) (node (lf 132507192058031) (lf 1153030364848586822) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171471) (lf 94567664214060) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 8486457139288823463994) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108007568553951430) (lf 666609716033650700) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16443547829)) (node (node (lf 14429708439) (lf 9297861658262689251352) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 891811141637423112) (lf 1515577) (lf 1515577)) (node (lf 8265145767599913156766) (lf 7305703364793423233038) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023726687)) (node (node (lf 12819095707) (lf 900825489059872796) (lf 12819095707) (lf 12819095707)) (node (lf 17114341567) (lf 792718200235491354) (lf 17114341567) (lf 17114341567)) (node (lf 1621361843598311464) (lf 140747421515796) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3293455))) (node (node (node (lf 2617368583) (lf 3359079) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468488) (lf 1117024660258488360) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449731143) (lf 6493920521460625080328) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074417) (lf 15570108496) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 97316511015049) (lf 131954280783936) (lf 97316511015049) (lf 97316511015049)) (node (lf 1369129474381430828) (lf 1080989267780206656) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14967070875) (lf 8560081960708442816524) (lf 14967070875) (lf 14967070875)) (lf 13872496543863466164280)) (node (node (lf 12416393353) (lf 9297969744653746339864) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 1112473779751305228) (lf 12416524441) (lf 12416524441)) (node (lf 140752589668572) (lf 1062927584633421838) (lf 140752589668572) (lf 140752589668572)) (lf 9408965512754617893054)) (node (node (lf 12953313425) (lf 9150611967044938924060) (lf 12953313425) (lf 12953313425)) (node (lf 12953575601) (lf 12013928496) (lf 12953575601) (lf 12953575601)) (node (lf 136904835670185) (lf 10335420442) (lf 136904835670185) (lf 136904835670185)) (lf 3440927))) (node (node (node (lf 1188972292462395396) (lf 3162479) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7315267629) (lf 1117024660526923820) (lf 7315267629) (lf 7315267629)) (node (lf 22549364817) (lf 9127460872) (lf 22549364817) (lf 22549364817)) (node (lf 679987) (lf 1071986461069115472) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 109962438246440) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 138554572865660) (lf 1466419) (lf 1466419)) (node (lf 139103322218701) (lf 1062926485121794060) (lf 139103322218701) (lf 139103322218701)) (lf 17114833147)) (node (node (lf 51129237069845) (lf 6641539521041959993372) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980123835) (lf 1044912086343639052) (lf 16980123835) (lf 16980123835)) (node (lf 134706081112293) (lf 9445795893325266255886) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751809)) (node (node (lf 1008911880117485712) (lf 8486340030305348829214) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 15369576581) (lf 1112516664597741638) (lf 15369576581) (lf 15369576581)) (node (lf 16846282987) (lf 9445795899922336022554) (lf 16846282987) (lf 16846282987)) (lf 3506485)))) (node (node (node (node (lf 548899) (lf 3162439) (lf 548899) (lf 548899)) (node (lf 11342766215) (lf 9150395800859894513704) (lf 11342766215) (lf 11342766215)) (node (lf 15638012103) (lf 16577708126) (lf 15638012103) (lf 15638012103)) (node (lf 9298226494919463764140) (lf 8707854091473201627184) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 122891) (lf 3375485) (lf 122891) (lf 122891)) (node (lf 61027123585039) (lf 9150422829054728552500) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832803989) (lf 8707908112678497615880) (lf 14832803989) (lf 14832803989)) (node (lf 8389566565) (lf 9445777921807710224476) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 136355549151352) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 1144052859924365436) (lf 1515671) (lf 1515671)) (node (lf 123710025195679) (lf 81373390077966) (lf 123710025195679) (lf 123710025195679)) (lf 141304224719069)) (node (node (lf 14832345237) (lf 6862999529118679597084) (lf 14832345237) (lf 14832345237)) (node (lf 1564735) (lf 1112518859862933518) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 9932767252) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 7046766601) (lf 1008916278968844328) (lf 7046766601) (lf 7046766601)) (node (lf 128657491869900) (lf 630578719991365640) (lf 128657491869900) (lf 128657491869900)) (node (lf 140203773452463) (lf 129755660517446) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81605370723245044522893318) (lf 136349106503747) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16040583343) (lf 9298276008120105762874) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 7305604284502109274124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040503)) (node (node (lf 13745439023113) (lf 6862900447727854010392) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639541) (lf 135798813491208) (lf 8120639541) (lf 8120639541)) (node (lf 9371950412022486253726) (lf 8191147080333092323342) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711701987074490430)) (node (node (lf 12819095695) (lf 9371810766343270563868) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 84670381948954) (lf 12819226783) (lf 12819226783)) (node (lf 128108608659657) (lf 7305703371390492999706) (lf 128108608659657) (lf 128108608659657)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3506535) (lf 10134560903) (lf 10134560903)) (node (lf 12550791341) (lf 9372080988917983051816) (lf 12550791341) (lf 12550791341)) (node (lf 7449731087) (lf 8559955857719852957704) (lf 7449731087) (lf 7449731087)) (node (lf 141303419347121) (lf 999920069864292432) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11879456909) (lf 1135030259721961483) (lf 11879456909) (lf 11879456909)) (node (lf 97318524493969) (lf 1144046259633373248) (lf 97318524493969) (lf 97318524493969)) (node (lf 1810525) (lf 891789697402585100) (lf 1810525) (lf 1810525)) (lf 1153058410315284712)) (node (node (lf 50029859659795) (lf 8412553050711841521688) (lf 50029859659795) (lf 50029859659795)) (node (lf 1414197357364863026) (lf 1112485874379390988) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 15772459235) (lf 122055320911886) (lf 15772459235) (lf 15772459235)) (lf 70927023841345)) (node (node (lf 15100780697) (lf 1135039057962696732) (lf 15100780697) (lf 15100780697)) (node (lf 17248559281) (lf 999897535378866224) (lf 17248559281) (lf 17248559281)) (node (lf 9150666052579047833768) (lf 1062934181703188506) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309861))) (node (node (node (lf 110510650499207) (lf 3342703) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686285) (lf 6862999539014284247086) (lf 11879686285) (lf 11879686285)) (node (lf 5839151123) (lf 1062924286098538504) (lf 5839151123) (lf 5839151123)) (node (lf 2007267) (lf 127558113624156) (lf 2007267) (lf 2007267))) (node (node (lf 29139004497941) (lf 1035922481959714860) (lf 29139004497941) (lf 29139004497941)) (node (lf 417811) (lf 9298185957018279116896) (lf 417811) (lf 417811)) (node (lf 9298167940976811278492) (lf 122055186694156) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17114816731)) (node (node (lf 1279072873654468620) (lf 6420223628153316507676) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 16980074669) (lf 1112519959240359948) (lf 16980074669) (lf 16980074669)) (node (lf 1099008067021611234) (lf 84672327663636) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 9482770506747171700960)) (node (node (lf 3020234787) (lf 1008916278297755678) (lf 3020234787) (lf 3020234787)) (node (lf 116561924391044) (lf 655411) (lf 116561924391044) (lf 116561924391044)) (node (lf 1941613) (lf 8191246178216592326704) (lf 1941613) (lf 1941613)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 8264979106917989695528) (lf 11745419399) (lf 11745419399)) (node (lf 127556839325832) (lf 15838576691) (lf 127556839325832) (lf 127556839325832)) (node (lf 69826438324271) (lf 8707908134668730171440) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1206988890263601156) (lf 3539325) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 91277957943850287122137102) (lf 1135017069340753972) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 639588118269378572) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 9445777922907221852254) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838725143) (lf 1144050654458658936) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 630578718045208584) (lf 1466519) (lf 1466519)) (node (lf 123710025097375) (lf 7305604285601620901902) (lf 123710025097375) (lf 123710025097375)) (lf 17249050845)) (node (node (lf 52228882915343) (lf 9150395794262824747036) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523358271) (lf 806241100255068180) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 1062930883168305172) (lf 1908841) (lf 1908841)) (lf 3195149))) (node (node (node (lf 1155205) (lf 3277149) (lf 1155205) (lf 1155205)) (node (lf 128104447402121) (lf 1135017068535447592) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611405) (lf 9445363544462503018504) (lf 15906611405) (lf 15906611405)) (node (lf 8855513644349823500462) (lf 8781641079862801956934) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 927828394321764486) (lf 864783491727163403) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8781505959783715618958) (lf 131954818678848) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241869851) (lf 8707556834106585333772) (lf 6241869851) (lf 6241869851)) (lf 2089207)) (node (node (lf 10330428896601853558792) (lf 6862945483724127797272) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 1112510063367127048) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329681) (lf 891790796914212878) (lf 70925010329681) (lf 70925010329681)) (lf 141304358887615)) (node (node (lf 122606218043535) (lf 8265096193911231774748) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441187619047669808) (lf 10335739930) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 132506789404841) (lf 8560081968405024210970) (lf 132506789404841) (lf 132506789404841)) (lf 3490073))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 15772016803) (lf 9371810775139363586092) (lf 15772016803) (lf 15772016803)) (node (lf 16040845519) (lf 8191047997842755108872) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731837104) (lf 1153042459476590672) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1543675923) (lf 702645114417414168) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 1135024767264325718) (lf 132503030833297) (lf 132503030833297)) (node (lf 12839492374438441861204) (lf 8560181039900245147660) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1153058410315186360)) (node (node (lf 85232590957989897410068490) (lf 131954818351128) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325083) (lf 135799081926668) (lf 12819325083) (lf 12819325083)) (node (lf 1053968771944571042) (lf 140747018862606) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70926889590881)) (node (node (lf 15100747921) (lf 900812295054360606) (lf 15100747921) (lf 15100747921)) (node (lf 17248559281) (lf 1062947930162167856) (lf 17248559281) (lf 17248559281)) (node (lf 7315742819) (lf 122056126218266) (lf 7315742819) (lf 7315742819)) (lf 3506479))) (node (node (node (lf 110512261111941) (lf 3473779) (lf 110512261111941) (lf 110512261111941)) (node (lf 15906218125) (lf 8264979110216524578862) (lf 15906218125) (lf 15906218125)) (node (lf 14295916691) (lf 122054918258696) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 127558247841886) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 131954281414720) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 9298276029010826690656) (lf 1466515) (lf 1466515)) (node (lf 53332690034719) (lf 140746884644876) (lf 53332690034719) (lf 53332690034719)) (lf 9372081034554964132026)) (node (node (lf 14832345243) (lf 8264898035527627112476) (lf 14832345243) (lf 14832345243)) (node (lf 12953428125) (lf 1112485874513608718) (lf 12953428125) (lf 12953428125)) (node (lf 57731273252903) (lf 9445426601454356086804) (lf 57731273252903) (lf 57731273252903)) (lf 9482770504547611443392)) (node (node (lf 6778363945) (lf 9298167906335885885470) (lf 6778363945) (lf 6778363945)) (node (lf 1630279) (lf 135804584968272) (lf 1630279) (lf 1630279)) (node (lf 1639378441399517228) (lf 990888681219424304) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3359035))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 10773348927599370633220) (lf 1080958479843557416) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 127008023060679) (lf 14764703795) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091597) (lf 120958090969136) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 6198790635083801870468) (lf 3424633) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1433647) (lf 8265006131814288850990) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 8191345235418162102280) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 130857453863016) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 16107765904) (lf 117110136283269) (lf 117110136283269)) (node (lf 16443154581) (lf 1135039062794535012) (lf 16443154581) (lf 16443154581)) (node (lf 69825364451359) (lf 8560289126291302236172) (lf 69825364451359) (lf 69825364451359)) (lf 14020102025499227619420)) (node (node (lf 10537312397) (lf 1080958479038251036) (lf 10537312397) (lf 10537312397)) (node (lf 16979959965) (lf 135799216144398) (lf 16979959965) (lf 16979959965)) (node (lf 128108608643271) (lf 8707655917696434176020) (lf 128108608643271) (lf 128108608643271)) (lf 3260675))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 900825489865179176) (lf 2751782921) (lf 2751782921)) (node (lf 12175328519692063621130) (lf 16577839214) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13503584176538181550126) (lf 1044943972181082182) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 918820095555379332) (lf 3539327) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318524477583) (lf 1080990366486544436) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631447) (lf 5682263784414951669772) (lf 122609976631447) (lf 122609976631447)) (lf 16980549845)) (node (node (lf 10671546515) (lf 8264843990133075312664) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 806229004821676040) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 8707556835206096961550) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345131228)) (node (node (lf 10551960982613777367054) (lf 8486340029205837201436) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341871) (lf 12013699092) (lf 8523341871) (lf 8523341871)) (node (lf 1621361843598311524) (lf 127553281785876) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162383))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 828759099802173576) (lf 9371954888128416448552) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449747535) (lf 8559928836122088685576) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363565) (lf 8781695123058330501190) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731956877) (lf 131952938606636) (lf 9731956877) (lf 9731956877)) (node (lf 35737416605737) (lf 9150593972437638709312) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853147) (lf 96766418878476) (lf 14832853147) (lf 14832853147)) (lf 70926621024313)) (node (node (lf 10268876937) (lf 9297942723055982067736) (lf 10268876937) (lf 10268876937)) (node (lf 12953526441) (lf 806222408020246540) (lf 12953526441) (lf 12953526441)) (node (lf 15101321437) (lf 9530114062) (lf 15101321437) (lf 15101321437)) (lf 9445881521099734106302)) (node (node (lf 10671562897) (lf 9298167905236374257692) (lf 10671562897) (lf 10671562897)) (node (lf 1441222253865271344) (lf 98418102501424) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 136905372803273) (lf 8191246166121964421146) (lf 136905372803273) (lf 136905372803273)) (lf 3440925))) (node (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (node (lf 128655344124066) (lf 1080987067414741036) (lf 128655344124066) (lf 128655344124066)) (node (lf 184724396580942) (lf 8191147077034557440008) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007699) (lf 1062977062656868432) (lf 1007699) (lf 1007699))) (node (node (lf 10134659219) (lf 774711504548495400) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 131956697792612) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 139103053766869) (lf 990868890010124300) (lf 139103053766869) (lf 139103053766869)) (lf 8523833435)) (node (node (lf 981886983952621714) (lf 9298167903037351002136) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325083) (lf 999876089398845452) (lf 12819325083) (lf 12819325083)) (node (lf 130307766132963) (lf 8781650056275731136526) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002305)) (node (node (lf 1008911880251736216) (lf 9150395795362336374814) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 15369609417) (lf 135802974240838) (lf 15369609417) (lf 15369609417)) (node (lf 16846266603) (lf 8560289133987883630618) (lf 16846266603) (lf 16846266603)) (lf 3375413)))) (node (node (node (node (lf 286727) (lf 3506497) (lf 286727) (lf 286727)) (node (lf 6912598055) (lf 7084360464600666636328) (lf 6912598055) (lf 6912598055)) (node (lf 1035941177416278150) (lf 14898937907) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9298240007368016167084) (lf 130853695766576) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7379454317793767399558) (lf 3539321) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61027123601455) (lf 7822257255745224917044) (lf 61027123601455) (lf 61027123601455)) (node (lf 121510330785941) (lf 8560289124092278980616) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 140753461313646) (lf 2007157) (lf 2007157))) (node (node (lf 7822230218758660702340) (lf 1144037460319125600) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515699) (lf 1144046262183510118) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424395685918) (lf 6493920524759159963662) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 16980599021)) (node (node (lf 14832345229) (lf 8264925057125391384604) (lf 14832345229) (lf 14832345229)) (node (lf 1135012671697289372) (lf 999897533097164814) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 127008828350631) (lf 8191246162823429537812) (lf 127008828350631) (lf 127008828350631)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1409392645) (lf 1409392645)) (node (lf 7046832169) (lf 9298023796645367906344) (lf 7046832169) (lf 7046832169)) (node (lf 1794255) (lf 5460866824533992112136) (lf 1794255) (lf 1794255)) (node (lf 140203907735759) (lf 120959567364166) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9961593097067773902854) (lf 105562780491840) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11745419407) (lf 8486511182484352008250) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951382) (lf 81373255860236) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443416757)) (node (node (lf 14429642887) (lf 6198817661073102192664) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 74772159815688) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194654) (lf 792711605111881742) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023726655)) (node (node (lf 14966579355) (lf 8265006121918684200988) (lf 14966579355) (lf 14966579355)) (node (lf 12819325103) (lf 806241100657721370) (lf 12819325103) (lf 12819325103)) (node (lf 1621361843598295080) (lf 8781641052375011262484) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3326223))) (node (node (node (lf 4764852231) (lf 3408231) (lf 4764852231) (lf 4764852231)) (node (lf 8560118009301034123400) (lf 1144046258022760488) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302181903) (lf 666607517010395144) (lf 5302181903) (lf 5302181903)) (node (lf 141303419363505) (lf 15838576720) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879456911) (lf 131955623100483) (lf 11879456911) (lf 11879456911)) (node (lf 1369129474381414440) (lf 1080990367291850816) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14698569883) (lf 8707655913298387664908) (lf 14698569883) (lf 14698569883)) (lf 13872528070710259417144)) (node (node (lf 828746454143238280) (lf 900822190256504856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622825) (lf 792710503654096908) (lf 16711622825) (lf 16711622825)) (node (lf 6913040483) (lf 1071934784022380558) (lf 6913040483) (lf 6913040483)) (lf 2105473)) (node (node (lf 15100797073) (lf 1080990364875931676) (lf 15100797073) (lf 15100797073)) (node (lf 17248559295) (lf 11812134960) (lf 17248559295) (lf 17248559295)) (node (lf 9150666052579048063144) (lf 990876586591518746) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490079))) (node (node (node (lf 1188972293469052934) (lf 3211631) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59926672416781) (lf 9298276000423524368428) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 990866690986868744) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 1153051255569743952) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 1008898685172187176) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 139654084493438) (lf 434227) (lf 434227)) (node (lf 9298167940976811344076) (lf 1071933684510752780) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16980599019)) (node (node (lf 51129237069837) (lf 6862900449926877265948) (lf 51129237069837) (lf 51129237069837)) (node (lf 12550840493) (lf 1044933529236733964) (lf 12550840493) (lf 12550840493)) (node (lf 15906709733) (lf 6493947549655459119124) (lf 15906709733) (lf 15906709733)) (lf 141304224686273)) (node (node (lf 1335331) (lf 9150422816960100646942) (lf 1335331) (lf 1335331)) (node (lf 15369674957) (lf 1112518863621029958) (lf 15369674957) (lf 15369674957)) (node (lf 1958123) (lf 891809488611885104) (lf 1958123) (lf 1958123)) (lf 3522869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 9297969753449839362088) (lf 15503532199) (lf 15503532199)) (node (lf 13490512009) (lf 15570108467) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007367613317292) (lf 8560289146082511536176) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 221195) (lf 3391869) (lf 221195) (lf 221195)) (node (lf 11142112670088899641358) (lf 9297996781644673400884) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134705007206549) (lf 8781695088973470040072) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 9445795936206219739228) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080579607) (lf 138554572406908) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 9372081032898448162936) (lf 2023609) (lf 2023609)) (node (lf 140202833862871) (lf 8559955861018387841038) (lf 140202833862871) (lf 140202833862871)) (lf 17249050869)) (node (node (lf 14832345229) (lf 8264952078723155656732) (lf 14832345229) (lf 14832345229)) (node (lf 4362592315) (lf 1071955127135223822) (lf 4362592315) (lf 4362592315)) (node (lf 9076843046387410583718) (lf 990873288056635412) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 1026930677478359080) (lf 57727649128457) (lf 57727649128457)) (node (lf 1810637) (lf 76974940848136) (lf 1810637) (lf 1810637)) (node (lf 140203773255855) (lf 130855172161606) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 87420906365063) (lf 131951864864796) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040452239) (lf 963880284305670208) (lf 16040452239) (lf 16040452239)) (node (lf 1794139) (lf 693631313797922828) (lf 1794139) (lf 1794139)) (lf 974951)) (node (node (lf 31337759285257) (lf 8264852997332330070040) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543145) (lf 12013600776) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 8560081961807954444302) (lf 1843297) (lf 1843297)) (lf 141304358985967)) (node (node (lf 14966579343) (lf 1008916278163537948) (lf 14966579343) (lf 14966579343)) (node (lf 17114325167) (lf 135800021450778) (lf 17114325167) (lf 17114325167)) (node (lf 128108608659625) (lf 792718202181648410) (lf 128108608659625) (lf 128108608659625)) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3539303) (lf 11208302727) (lf 11208302727)) (node (lf 15772016813) (lf 1080962878158569516) (lf 15772016813) (lf 15772016813)) (node (lf 14966972615) (lf 8707529810309797806088) (lf 14966972615) (lf 14966972615)) (node (lf 141303419314353) (lf 1044956066809086032) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456905) (lf 1135030259721961539) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849705) (lf 9298276011418640646208) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725987057755) (lf 108861046964236) (lf 68725987057755) (lf 68725987057755)) (lf 9445854497302812360888)) (node (node (lf 85232590831888008332066826) (lf 8486340027006813945880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751532957909018) (lf 891811141905858572) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789603) (lf 127552879132686) (lf 15369789603) (lf 15369789603)) (lf 70927023808609)) (node (node (lf 12953297041) (lf 1144046257217454108) (lf 12953297041) (lf 12953297041)) (node (lf 2105537) (lf 1112511165563125808) (lf 2105537) (lf 2105537)) (node (lf 9150666052578913616040) (lf 1071941381092147226) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359023))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906250925) (lf 900818893197967406) (lf 15906250925) (lf 15906250925)) (node (lf 102157552558725185994768402) (lf 1071931485487497224) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007251) (lf 129757136912476) (lf 2007251) (lf 2007251))) (node (node (lf 46731190542357) (lf 131952939237420) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 1117024664016584800) (lf 1482931) (lf 1482931)) (node (lf 9298154428528259072156) (lf 127552744914956) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 17114816699)) (node (node (lf 10537361557) (lf 6641584557038233780252) (lf 10537361557) (lf 10537361557)) (node (lf 16980074653) (lf 806225706689396750) (lf 16980074653) (lf 16980074653)) (node (lf 1892455) (lf 8117261028144852451348) (lf 1892455) (lf 1892455)) (lf 9482770506747171700928)) (node (node (lf 6778331171) (lf 1135017067864358942) (lf 6778331171) (lf 6778331171)) (node (lf 125358017413252) (lf 1466448) (lf 125358017413252) (lf 125358017413252)) (node (lf 68726792429613) (lf 8560181059691454447664) (lf 68726792429613) (lf 68726792429613)) (lf 3473719)))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 8486340035802906968104) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 15839158380) (lf 745551) (lf 745551)) (node (lf 69826438291503) (lf 8781713125362212110384) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1206988891270258698) (lf 3359103) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879702695) (lf 8486511179185817124916) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470535) (lf 78074720927756) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114405) (lf 8781713150650979549278) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 1144052853481914492) (lf 10268893331) (lf 10268893331)) (node (lf 1564839) (lf 806221308240166920) (lf 1564839) (lf 1564839)) (node (lf 140202699612375) (lf 693632413309550606) (lf 140202699612375) (lf 140202699612375)) (lf 139104664527069)) (node (node (lf 52228882882575) (lf 9297969746852769595420) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341807) (lf 1112485874916261908) (lf 4228341807) (lf 4228341807)) (node (lf 66527500755045) (lf 1071938082557263892) (lf 66527500755045) (lf 66527500755045)) (lf 3244301))) (node (node (node (lf 1220741) (lf 3342685) (lf 1220741) (lf 1220741)) (node (lf 101716705222793) (lf 1144024267790204968) (lf 101716705222793) (lf 101716705222793)) (node (lf 14832738445) (lf 5460875831733246869512) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762365821102) (lf 9445723866517553774662) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 927837190414786694) (lf 864783491928686632) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1450033) (lf 1117002671636545600) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 8781343810401557757964) (lf 6376087579) (lf 6376087579)) (lf 2023655)) (node (node (lf 1261038683667218440) (lf 8264898033328603856920) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120639513) (lf 1112511162878771208) (lf 8120639513) (lf 8120639513)) (node (lf 70925010313297) (lf 108861181181966) (lf 70925010313297) (lf 70925010313297)) (lf 141304358756543)) (node (node (lf 8191210140077751713934) (lf 9150539909450900865052) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705568816) (lf 16577151002) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 136904835915945) (lf 8707655920994969059354) (lf 136904835915945) (lf 136904835915945)) (lf 3162395))) (node (node (node (lf 13355835527) (lf 3342697) (lf 13355835527) (lf 13355835527)) (node (lf 102266259734690) (lf 1035937877001551916) (lf 102266259734690) (lf 102266259734690)) (node (lf 14966972559) (lf 8707556831907562078216) (lf 14966972559) (lf 14966972559)) (node (lf 1153054011731804336) (lf 1044957166320730192) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1812111379) (lf 810733704497758236) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 1035951073020133472) (lf 132504104607889) (lf 132504104607889)) (node (lf 12839366271999406669852) (lf 8707754992490189996044) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2056315)) (node (node (lf 837756402579759250) (lf 8265105198911463276568) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845889723) (lf 9395658764) (lf 16845889723) (lf 16845889723)) (node (lf 1876069) (lf 8191345238716696985614) (lf 1876069) (lf 1876069)) (lf 70926889590849)) (node (node (lf 15101075609) (lf 900815593589293086) (lf 15101075609) (lf 15101075609)) (node (lf 581699) (lf 1071955129416925232) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 127553684439066) (lf 8255283307) (lf 8255283307)) (lf 3178801))) (node (node (node (lf 92919001391241) (lf 3539315) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686285) (lf 8412553062806469427246) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 127552476479496) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 129757271130206) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840616371454885892) (lf 1116998270368809024) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639445) (lf 9372063005305799114848) (lf 3825639445) (lf 3825639445)) (node (lf 69825498701911) (lf 8191345237617185357836) (lf 69825498701911) (lf 69825498701911)) (lf 2072701)) (node (node (lf 10537361557) (lf 1080956280014962716) (lf 10537361557) (lf 10537361557)) (node (lf 16980123821) (lf 891811142040076302) (lf 16980123821) (lf 16980123821)) (node (lf 61029808365639) (lf 7305703368091958116372) (lf 61029808365639) (lf 61029808365639)) (lf 9482761497348356702400)) (node (node (lf 6778429481) (lf 1135039058096914462) (lf 6778429481) (lf 6778429481)) (node (lf 12027736550504854511682) (lf 127555362160720) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788191944845590572) (lf 999895880608383024) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391803))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 6862972514117985091624) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 14765416540) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091565) (lf 122057602613296) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189316623) (lf 1008916279371497518) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995624981) (lf 8560280116893024223240) (lf 51132995624981) (lf 51132995624981)) (node (lf 1859763) (lf 140753058660456) (lf 1859763) (lf 1859763))) (node (node (lf 6641530511650192507012) (lf 136352864796792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098979476296319124) (lf 9372063007504822370404) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105785658228184424664186958) (lf 8707863078881247084556) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224768237)) (node (node (lf 1286293) (lf 9150359765465805717532) (lf 1286293) (lf 1286293)) (node (lf 864793395117523100) (lf 12013649934) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 131407277777095) (lf 891794095449096212) (lf 131407277777095) (lf 131407277777095)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 8265006128515753967656) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695949) (lf 17180917811) (lf 1695949) (lf 1695949)) (node (lf 140203907735787) (lf 1062958370958999622) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828891648401540) (lf 85771571191836) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155279) (lf 9298276004821570879540) (lf 105015240155279) (lf 105015240155279)) (node (lf 118211661586583) (lf 6493920523659648335884) (lf 118211661586583) (lf 118211661586583)) (lf 16980549813)) (node (node (lf 14429642899) (lf 8486204919017992585240) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 1112473779482869768) (lf 2023575) (lf 2023575)) (node (lf 140202699514015) (lf 8781343811501069385742) (lf 140202699514015) (lf 140202699514015)) (lf 2089087)) (node (node (lf 10671579287) (lf 9150422815860589019164) (lf 10671579287) (lf 10671579287)) (node (lf 8523341855) (lf 990890334245060628) (lf 8523341855) (lf 8523341855)) (node (lf 13282196222757368004648) (lf 129752305074196) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211535))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 1044936280432255142) (lf 1080989266169593896) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5436465167) (lf 8707502788712033533960) (lf 5436465167) (lf 5436465167)) (node (lf 132507192107185) (lf 14764703824) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316511015053) (lf 131953072824366) (lf 97316511015053) (lf 97316511015053)) (node (lf 11215908654132681343016) (lf 9298167925027583557696) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070931) (lf 8117360102938608271372) (lf 14967070931) (lf 14967070931)) (lf 113643749955258445950943288)) (node (node (lf 12416393365) (lf 6862999526919656341528) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 1112467182681440268) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 990869989521752078) (lf 17248821471) (lf 17248821471)) (lf 9445881521099733975230)) (node (node (lf 12953313433) (lf 9371954881531346681884) (lf 12953313433) (lf 12953313433)) (node (lf 12953575601) (lf 135801497845808) (lf 12953575601) (lf 12953575601)) (node (lf 136905372803241) (lf 8560181047596826542106) (lf 136905372803241) (lf 136905372803241)) (lf 3490077))) (node (node (node (lf 9740061028098481635332) (lf 3309933) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 8486529189186280128556) (lf 1417261) (lf 1417261)) (node (lf 22549241934) (lf 108860778528776) (lf 22549241934) (lf 22549241934)) (node (lf 1007667) (lf 1071984262045827152) (lf 1007667) (lf 1007667))) (node (node (lf 10403094675) (lf 783718703803252776) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497287824) (lf 131956832010342) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 121510733455517) (lf 999876089399083020) (lf 121510733455517) (lf 121510733455517)) (lf 8523833403)) (node (node (lf 1286173) (lf 9298194924635115274264) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 999897532962947084) (lf 16845856923) (lf 16845856923)) (node (lf 15638241507) (lf 9445777878926756741134) (lf 15638241507) (lf 15638241507)) (lf 141304358904001)) (node (node (lf 1008911880251736208) (lf 900822190659158046) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15369674953) (lf 16577511494) (lf 15369674953) (lf 15369674953)) (node (lf 1941739) (lf 8707863086577828479002) (lf 1941739) (lf 1941739)) (lf 3391797)))) (node (node (node (node (lf 548871) (lf 3522881) (lf 548871) (lf 548871)) (node (lf 11342766243) (lf 900818892795314216) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575462789254) (lf 14899634270) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8855504637150434525356) (lf 140749300564016) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7379454317793767399556) (lf 3187075) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026184060943) (lf 8264979113515059462196) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916693) (lf 8707863076682223829000) (lf 14295916693) (lf 14295916693)) (node (lf 8389599349) (lf 8560289170271767347292) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230220957683957892) (lf 131956697333860) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564857) (lf 1135043461646352504) (lf 1564857) (lf 1564857)) (node (lf 123710025195735) (lf 7305577264003856629774) (lf 123710025195735) (lf 123710025195735)) (lf 16980599005)) (node (node (lf 1810589) (lf 1080959578549895196) (lf 1810589) (lf 1810589)) (node (lf 1135009372759752860) (lf 1044933529370951694) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 131407143297191) (lf 8560181044298291658772) (lf 131407143297191) (lf 131407143297191)) (lf 3178761))) (node (node (node (lf 106501) (lf 3342675) (lf 106501) (lf 106501)) (node (lf 3825541129) (lf 9371810772940340330536) (lf 3825541129) (lf 3825541129)) (node (lf 1925327) (lf 5682227753418909384712) (lf 1925327) (lf 1925327)) (node (lf 140203907735727) (lf 122059079008326) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9961593105863866925062) (lf 16107307019) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16040452263) (lf 1080987068354265146) (lf 16040452263) (lf 16040452263)) (node (lf 1108003719927611542) (lf 8781316788803793485836) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023543)) (node (node (lf 7895918115861830975622) (lf 6420178589958019465240) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 98415418146824) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161129118) (lf 96766553096206) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 115457138711704186634747966)) (node (node (lf 10671546511) (lf 1080969474154692636) (lf 10671546511) (lf 10671546511)) (node (lf 12819325087) (lf 792718204798894106) (lf 12819325087) (lf 12819325087)) (node (lf 132506789404901) (lf 8560289130689348747284) (lf 132506789404901) (lf 132506789404901)) (lf 3391763))) (node (node (node (lf 4765048839) (lf 3424615) (lf 4765048839) (lf 4765048839)) (node (lf 1044936280432255112) (lf 9298275998224501112872) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7449862223) (lf 81372987424776) (lf 7449862223) (lf 7449862223)) (node (lf 141303419347177) (lf 15972810832) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731940489) (lf 131955757334539) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 1117024661869101120) (lf 132503030849709) (lf 132503030849709)) (node (lf 16846119067) (lf 8781442889593360089100) (lf 16846119067) (lf 16846119067)) (lf 141303956283625)) (node (node (lf 1269787) (lf 7822257240352062128152) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 806241099718197260) (lf 16711622809) (lf 16711622809)) (node (lf 7181492323) (lf 1152999578523009038) (lf 7181492323) (lf 7181492323)) (lf 70927023841401)) (node (node (lf 10537345169) (lf 9150620974244193681436) (lf 10537345169) (lf 10537345169)) (node (lf 1581241) (lf 16577331248) (lf 1581241) (lf 1581241)) (node (lf 8855486620552901755048) (lf 999883785980477466) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195173))) (node (node (node (lf 1188972293469052932) (lf 3285391) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7315234829) (lf 9372062976718496792620) (lf 7315234829) (lf 7315234829)) (node (lf 5839167571) (lf 999873890375827464) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 1153052355081388112) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 131952670801960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483379) (lf 9150621006130030886998) (lf 483379) (lf 483379)) (node (lf 8265136760400524181660) (lf 1152998479011381260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 16980599003)) (node (node (lf 51129237020685) (lf 8264852999531353325596) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980074677) (lf 1044912087350706188) (lf 16980074677) (lf 16980074677)) (node (lf 16443580645) (lf 7305604288900155785236) (lf 16443580645) (lf 16443580645)) (lf 141303956250817)) (node (node (lf 1368227) (lf 9297996769550045495326) (lf 1368227) (lf 1368227)) (node (lf 15369674885) (lf 1112519963132674118) (lf 15369674885) (lf 15369674885)) (node (lf 1925347) (lf 108863462883376) (lf 1925347) (lf 1925347)) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 9371756729744811786280) (lf 11745419427) (lf 11745419427)) (node (lf 128106595147913) (lf 15570231400) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 8707863098672456384560) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 11142328850567662002214) (lf 900825490670485556) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443416725) (lf 6493893502061884063756) (lf 16443416725) (lf 16443416725)) (node (lf 8389566517) (lf 9445804943405474496604) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838675991) (lf 139654084034686) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 98418102820912) (lf 1564851) (lf 1564851)) (node (lf 123710025162911) (lf 8707529813608332689422) (lf 123710025162911) (lf 123710025162911)) (lf 141304224653533)) (node (node (lf 1302559) (lf 8412526031313100505116) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 1153019920428040206) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266164902) (lf 999880487445594132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326217))) (node (node (node (lf 1122437) (lf 3490135) (lf 1122437) (lf 1122437)) (node (lf 97318121824393) (lf 1035937876733116456) (lf 97318121824393) (lf 97318121824393)) (node (lf 1941709) (lf 8117197971152999383048) (lf 1941709) (lf 1941709)) (node (lf 9372026984762366017742) (lf 140750776959046) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 96217938927759) (lf 131951998779403) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 1008916280579457088) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376104027) (lf 84671790792716) (lf 6376104027) (lf 6376104027)) (lf 974935)) (node (node (lf 10330428896601853558792) (lf 8486213926217247342616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 16577003528) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051153) (lf 8707655914397899292686) (lf 53332690051153) (lf 53332690051153)) (lf 141304358985951)) (node (node (lf 14966841503) (lf 131954818383900) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 10335182874) (lf 17114325151) (lf 17114325151)) (node (lf 136905372803303) (lf 96767358402586) (lf 136905372803303) (lf 136905372803303)) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 12550774947) (lf 9150449846254446313516) (lf 12550774947) (lf 12550774947)) (node (lf 16040714439) (lf 693629114774667272) (lf 16040714439) (lf 16040714439)) (node (lf 1153054011731837160) (lf 1062970465587003472) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 792713258540826760) (lf 131956831207491) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132504104607919) (lf 9372062987713613070400) (lf 132504104607919) (lf 132504104607919)) (node (lf 68725987057749) (lf 8117459182130410602508) (lf 68725987057749) (lf 68725987057749)) (lf 1153058410315284664)) (node (node (lf 85232590957989897477251082) (lf 9150422813661565763608) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414197357163462682) (lf 1112497969007476748) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 15772475619) (lf 129751902421006) (lf 15772475619) (lf 15772475619)) (lf 70927023808577)) (node (node (lf 15100780689) (lf 9372062967922403770396) (lf 15100780689) (lf 15100780689)) (node (lf 12953526449) (lf 1044933531652653104) (lf 12953526449) (lf 12953526449)) (node (lf 1925227) (lf 1153006175592775706) (lf 1925227) (lf 1925227)) (lf 3440943))) (node (node (node (lf 110511187370119) (lf 3391859) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417357) (lf 8264952088618760306734) (lf 1417357) (lf 1417357)) (node (lf 14430150867) (lf 1152996279988125704) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 130856648556636) (lf 2007219) (lf 2007219))) (node (node (lf 46732801155093) (lf 109963243552820) (lf 46732801155093) (lf 46732801155093)) (node (lf 1532083) (lf 1135039062526099552) (lf 1532083) (lf 1532083)) (node (lf 9298167940976408625308) (lf 129751768203276) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16846250171)) (node (node (lf 10537361549) (lf 6862945485923151052828) (lf 10537361549) (lf 10537361549)) (node (lf 12953493677) (lf 1112473779885522958) (lf 12953493677) (lf 12953493677)) (node (lf 57731273482311) (lf 8559982885914686996500) (lf 57731273482311) (lf 57731273482311)) (lf 9482770506747171569856)) (node (node (lf 6778429475) (lf 8265105202209998159902) (lf 6778429475) (lf 6778429475)) (node (lf 125358554284164) (lf 974928) (lf 125358554284164) (lf 125358554284164)) (node (lf 1639378441399517284) (lf 8707755012281399296048) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506487)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (node (lf 15503515783) (lf 9150422822457658785832) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 15838666860) (lf 876623) (lf 876623)) (node (lf 13503584176538450182222) (lf 13288210502) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819243183) (lf 1080987067951611956) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 8117206980551277395980) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114389) (lf 9445795937305731367006) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 6420169582758764707864) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 1112466082901360648) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 84671925010446) (lf 122610245099679) (lf 122610245099679)) (lf 16980549869)) (node (node (lf 52231030431759) (lf 900822190524940316) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228341791) (lf 1112497969544347668) (lf 4228341791) (lf 4228341791)) (node (lf 57731273498665) (lf 1153002877057892372) (lf 57731273498665) (lf 57731273498665)) (lf 3260685))) (node (node (node (lf 1105927) (lf 3162463) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 1080987067146305576) (lf 128105521225897) (lf 128105521225897)) (node (lf 15906480269) (lf 78074452492296) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762097385646) (lf 8560289158177139441734) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 927837191354318991) (lf 1116985074618007563) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 26941189365801) (lf 1135017070146060352) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967087323) (lf 9445426597056309575692) (lf 14967087323) (lf 14967087323)) (lf 2023639)) (node (node (lf 10268893333) (lf 1080956279746527256) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 1044933528968298504) (lf 12416622761) (lf 12416622761)) (node (lf 1585337444088922204) (lf 8117459183229922230286) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 140204578824415)) (node (node (lf 10671595673) (lf 8486511165991677591580) (lf 10671595673) (lf 10671595673)) (node (lf 1441222253865320504) (lf 1112516661644951578) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 136905372803301) (lf 8781442897289941483546) (lf 136905372803301) (lf 136905372803301)) (lf 3195163))) (node (node (node (lf 13355901063) (lf 3441003) (lf 13355901063) (lf 13355901063)) (node (lf 128654538801314) (lf 131954818514988) (lf 128654538801314) (lf 128654538801314)) (node (lf 16040714383) (lf 7305703361494888349704) (lf 16040714383) (lf 16040714383)) (node (lf 1153054011597586608) (lf 1062971565098647632) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5570207763) (lf 109961632940060) (lf 5570207763) (lf 5570207763)) (node (lf 7084346957107568115856) (lf 131956429357152) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12839492374438441861148) (lf 8781541968785162420236) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8523849851)) (node (node (lf 981871590655615122) (lf 8412724187497681911832) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1532059) (lf 12013633548) (lf 1532059) (lf 1532059)) (node (lf 7315693667) (lf 8560280120191559106574) (lf 7315693667) (lf 7315693667)) (lf 70926889394241)) (node (node (lf 15101075601) (lf 8264925058224903012382) (lf 15101075601) (lf 15101075601)) (node (lf 680003) (lf 108857020432435) (lf 680003) (lf 680003)) (node (lf 13355992209000642732130) (lf 129752707727386) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3211569))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906250925) (lf 8486340039101441851438) (lf 15906250925) (lf 15906250925)) (node (lf 14430134419) (lf 129751499767816) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 130856782774366) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840616371656237060) (lf 1135012668878323776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7852204085) (lf 9372081019704308629600) (lf 7852204085) (lf 7852204085)) (node (lf 53332690001951) (lf 8560280119092047478796) (lf 53332690001951) (lf 53332690001951)) (lf 68727732019293)) (node (node (lf 121506572230805) (lf 9150341751067296202780) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980123805) (lf 78070694699022) (lf 16980123805) (lf 16980123805)) (node (lf 108203214782563847118798886) (lf 792714903646765076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162371)) (node (node (lf 10773132750418941853700) (lf 8264916056523206393896) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 12027664488512300269574) (lf 135805256138832) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399468076) (lf 1044931877553176624) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p29217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112c730424384860ca23fcc30b10221fe23dfc8910f7d3fe62f78ff8a05717542e985510b3106e626581b9205540b63c8879b91221e6a80cc027203140ae0af801d017540a637987469ddf009c11a809b1dde0b323dec0270f79409e1588328a04b014401a8084a0470ad47565021856a17b412f44af8d7e12ba80fc5f10d15213e443884ea03b17b413047e3900a1f8a80dc4770d15406611a8ed290ef21dc3364fe18e723f82800c2b50bda40023e6c8490f99405e20c8f8ca02b403c3454fcd9072209a432c1b91f9901be4328891104d01b6037800100d9404e248848b200540461db87468f6321fc3d84845910a211241ac8871069403e2f78432a01b17c4804500b83e2008a804c5ef0d15401e15a8fde9eff12fc7bf5005a00610ca7b1c6bf1ec5400e2f585e90d154006132801f01813ffe7218e29089e388a721c4450886390a7fec35104c53fee26581609ff307c41324fb58a8e3ed27fbc7410a5d3fd639c863c9e2f10d478b4ff3897e3f727f8c13100cd3fb60bb8fed01493fbe29c84de9fdb10a40af4feb828a021a7f4c48509c11e8e40287a29fcf007c05e4fe58c921cd431e4839912220e27f1c22b00d53f863248fdf8bda18f27eec5ed08653f6e25f852e9fb3111c69e4fd781ce3cb27eac051019202ea7e9c0271f893f461a88fcf8bda09927e6c0e71f97132c0af4fc9804e026a7e3c7e110553f1620f8faa9f8710a42138fc18d7e1aec2944fbf86321a1c2c947bd81321e643cd888f11221ef43c88155001601aa7dec0cd1f770aac05e4fb9836a3e627dbc02700d521be1af81608f8721bc3e14fb58e7214ba7d9c03701151c2638487150d153ec602b841508193ebe1168ef49f5b08ac1644fab9f4e026a1e6c3cd07b20ca27d4c2fb05f2008a7d3ceb30bf53e961368ef29f473e2c7564fa18296021a7cfc4471aa53e762218e2e9de7009c11a8ef29f37161c209840c9f330ad40604f978efa18bc3bb4f95856a02f23f0c8410fc13e4e0da852a9f233abc194840d081e083c22a802308fe12b27c7c2430292022a7c6c03d086a124c1f94ee388763b8a7c5c1af03660ca27c4c02d013e3acc2fc48679082219a298c439015114b6298842d0a593e1e316862708653e1609384ac8fdf1aec1d887ee8e8f1aec3a34f83831e061c24c47a58f4a223c3c74f8186260c3c0de4f7f8a8a13ca411c82308493df604d8f7b88ca3de63d1880510593c0e35c8f029e9f1e74035879390fe1e4a36dc6b90db522767a7889c9eef1e9c7bac89110c93b4635c8ed09e7b3cf41804f73869e3b427b6c5c71ed90d56177815106a93dc617783549edf227c44e4f6d8d720d3436a4f6b897a066c0aa4f699026218a7b3c1551ecb3adc3cc4f038b963c0a7b1c477095d3d8640b887f0f513d7e41f888f10491fa644387e89ebb03dc18047fb913e1fea7adc2150b293d667a083009eaf1594345487590ea0c0279dc6b9069a3cea7a2c0f31e8a0c027aac6b90b861b527a9c3b50c753c2e35383068fdb068c1858f0b0f951e2e3c587ec86030bb41804f518d761bac3a1413b9e9204ea7a7c89f11013d364058885910e22127a5c13d1e931e2444548758fce220a407c78b101d1ee63dc813c90a321d44284f478d721a841a186d49e8b3d0409c4f438f6a04e27a0c7e70f6d3cfe2a885949e7b20243f3c8970fcd1fbe37a87468f1b1e343f7830a9097227c4254ec582720c2c76287b48f731ee4443880a9e771a6c36a4f398dd61a2a79bc6ab060d1eee09783288f131e243dd4f3585ee1aec37a868a860f0bd41834f33873a3cc637183529067227c4194f2f8dd61d123d9c86f0f653cb6262815e9e571afc091847709593ca635c869d1dfd3c9e33f85729e371ae478d4f25872e0f0e1e18f2386163b144034efb8d723bea790c6bd043215642c94f1f8ce21a0424c4f1d8e2e1df42768f1b869a1a7c36c4f19959e2c3c3a98b109e2f062424984ee9e2b06b4789c0e702bd3c460c68f0f8076029242dc185007202923c3c78710b5128635b84a09e1b0d2436d4eab80763aaa14dc29b06161f5c785c8870fe53c2635c8f029e0f00ec782c439014d3c0e1a686da9e033c0418f87489147228c3ecc8750fb13c0635d84ad0d021d0a127c2150b2d09261248311049d3bfe1a686d89dfb0d3c36d4efb869e1b6277cc21d0aa2164a77bc69d0da53bd601782691de7026c778c2c91ddf1e6c44887de9ddb02ec05e8089010e04ac1d9834b1d5d3bae151863a9dd31e7c41dc86f10753b9e351868a9dcb00ac119806a9dc7179c2194ee18bc210ca76fc145020d1f4e42087d29dbb131c3454edb86b606ac0ae4ed9851e02ba76bc4cb08651f4601787d10137024404d4ed584563b4e023806a9da31a6c36b40af812602ba767c2a101793b3612080889d9702240438ec98696091a763c89710ed204e44788129d8b227c3f74ec3803e3b062c3840c9d7f01340574a5d8af2297275ec7991d77223c3d24eb982860ca275bc88f0f793ad63df88910f4d3ace43388410f411f46101879d10fe1f42423c849108d3ac61ca835385de0d4a237c46f093d3abe35e821506513ab622f80c09d5710e41fa4ea98696048c2578ea5029a115402b808308192c26584859f14953a9e10a85929d4b048c2564ea3847e08e41944aef8d6a1adc57743bd865a0ef2750c54d0afd) (ReplayFast.packedGroup 6 0x3ffc2195101a1fa406287fc197218305a486050fda05a3f2287dc19b015943e62f390f784ea432a87ac43f0066033c13d80a6a1e73af475f50f18f36027a864c037219106fe0648051037e06cc0d790ef9f120212876c43b21d71c5c305489f8c8e115c2f080d500ae10dc01b841521920fcc044840b0296050c7958f910e820aa431e428181aa015c21b8037082a43247c283f3011205142b4856d046e164c44f40d381a60a0478350e9832e0ee40f450e78f32027a872c77d0ef61bac3a550e3817a070406050e187621bd43a54f578ad63d5a86fc5510b254376213842f0c1d1fc642887f0a1b702ec02c8328a1b311dc25650d78bc2191c30750a388a6428a86ac5e10c86183a869c4bb02b13ae60a58eb8a1a31e8c04c489f913e103a867c4370ae2184c35283f8a19b204c3c750cb886e19442b6860ea193105402b8086a143192443f87392141431e06e816b02a9431609281290045430e75d80aca18303740aa45fd8dfa17f285fcf75217b1c042ff50bb8b0e102285cc1ed1f9d3b5e22d8ed6a16f0fcc85ac6a90ae502ce75a80b2a167157424283f8a163015c01150af886221fa856c7010bf542ae06e84bb01261f0414280af0f4e1efc3c090791ffb07b47fe47c184be09840f683510f061f040ac50a98f1204f2853c0d321493c3e21c8f0ea14b09cc78350a380823b62850c4310c6d427e06a83db03c142764088413002e0fda84dc1751e2542661df87fd1011425e320852d212b15d4849c49b0805424622c805d050a03020abc4bb02ad423e247868aa11b0f6c32682e6a117200c452508982de00b404f5087807a0fe2842c1752001121e00d825e88eb132c43f40df890e127406f8474a10704d403350818d3a16c42a88572a0ff1ce43bc507d82863e2283dc03700ae10540445079897641de06e8158a0eb15e4200507388021884838c841103141be4018352a0db009c04c506b886a00f424983f8a0d3104c7c6506788ae41962c3863aa0c712f444b5061808202b282fc26d1f91417609f81470651416e22b840aa0b30334155845f017d07de0fb877ea0af01040575055885e097a81ac45900ba3e52803c45900ba0302800c0e702113fde04d8001015d3f961478ebe9f7f066c43d800b01593ed601081069f37176414786229f1f01744084f89846e08f41944f6b88b2017405d4f1d80821e6475d80ae9e0310d47c24eed86a23aa622f90009d4310ec78e4e6180a23bb2721c0911f11227e23b8ea8912f00b47b34895888240d2448c44108cd223e2f58fe4910f00d47c7487f88b63ed243ec45b1fed21ee04a8f6a90f31aec78048778d6a3a822c0c6b50b0115fe35a857e893f1adc24f446f8d6e11ba364c6b10d911b3635886cc8d8f1ac436346cb8d621b2a398c6b30e611cce35987328e5f1acc397440387ba100a1abc2ef06ad056e04a815a82b302540ac4157812a055a1fec3dd07f910061ee840090d716745744155812a0552058c093016102ce04980b2815b024c05643ff87ba0ffa1dec395077902660488098813b024404e409f8122027a430c81f1cc1212622f9006837311740dc481f8882390a408c4571f35200e4088802900b221c40f47af910e1eba3d6c8050f591fde44887f68f0322443c047cf91221f3a41bc849106d20c642488308f8f21243e3485f912e21da071c89701c5216644b88948ffb225c3fe47d5913e1f523e4c89f0f911e0e43f8782907f21fc42c481790fe205a3f9c88f0fe51dfe447877e905f223c4354821911e20fa336c87d0cd9207e43c866c903b21ec33645df90c2177a40dc85f0bbd11d64178474884b207c21247f7903a10923fac82108491fce40d842486171fdc18547f18fea0c2a3d7c7f306151e163f8830a81c71ebc07140158f0a00523c0c78100291e0e3c180148eff1dfc00a4ebf889a024c75f4f85806e0fd27b9c6b91ee53d6e35e8f5a9eab11fc7c24f2f8d763cba79fc34d1ea93ca635e8f3e9dfb1ae477e4ef78d723bda786c6b91e193bfe35c8efe9df31af477c424f8d7a093a3a1c6bb0e851d2e35d874a8e8b1aec3a246d98d721b6236ac6b90da91b4e35c86d28e931aec3a440ef85f603ba36bc6b90dad165635e85948b331af42cc45918d7a1642753c6bd1d4d164e35e85928b2f1af42cb4ec388ae3b0a752c6bf1d4912ae35f84aa89671afc25944ad8d7e12b2258c6bf09610ade22f82b68cfb19f47df45c38b863ca2577c6b115dd3b3e066805d08b23b3a7b3c09102d203747b3809ea0a7115c2194fff89863ffa828c23d046e06ac827c1a7065141362aa802285a303340a29025047a08dc7c582d103c121c6152832890832104438504b8ace15bc345504988360fd2823c72b0c453e4e22e84bf0a8a3e4a7ddc45f1f750b467c580cd07960b441948059017141162b085fe83c7024c3c887a700d202b4098819703c541060299040a0870f2c15482e6a06b024481a418d819e0632820c055065140fe2ec8622a07b15e42d24f11886a034c788503b86161fcc44387d7052d40e622d84bf0a8a14aa0c6c43d031a00cc0525035804e40d23cbc8050f2d40d681a8466a06f10d47884f2d82f63cb281ac8270f360262047c241011b023400b808ea06717b4151825ea063011c7db4ec7861619b476387f0856f016c15b80bca05f11e42684fff89821a2a730cfff0892)) (q (ReplayFast.packedGroup 6 0x377444b8da4a4db332c6188cc323623302934c431085a48fe35e86bb0c81402e15a84c1086210b412f8261003e0be40f880bd1d5a072c38d839109e21ab47ff8f350d721dda082d23f098a12fc082900b24d20ebc12b90c5a18a06f2092c125004549a68058105247e49a4389926d09e149a626284bf24d206f41938129024a492c1288022a4db13941ea86ad0715402e082923f098a12fc1ea871b07220e3427882f50d5a0ebc0de8327025204948058ffe820b12fc262923f1f0249b41ea871b072213c4082926f8d5a0c1a936c27124da00ec01b80d6a4db0f540f5526b8e3613c2934c3210766492a933c2c304123c92932c4470161498e01a803901ad49862238466a2fb1a448be49cd8b42273292fc7fb11254976218842d24b71af435d8636a4b300ac92bc04100d5495602f840ca4a71f7c3cd919aa4a301048fb524f9d763afa926d13710f73ad443d524b9f9e3fe417c8ffe8c5718cc3158772a4934104045524794722b942d18ae8a48b1e6404d52438bb211143f950c38082430c3cc522182f24882286c19709361432920c26d0bf548fe1ea81e4a47b05b425d81549dd305bc90d84dd9dd2137291dc4b708861fda27bc04d080113c6278842909ed48e6094811f010d48de043808904223b2291ac72b0a1548ce3d18872a4630d2c1254fa79f4e027a917c04d07fd48b626581ad0a5548ae01b84151cc1431e25d90c6a45309ec913c5e704c548960a492238606041a877c0d521dd4886215842906be487e0b1921d8042098a90dc02d02de026290cc04707fd20ce073861586be058a306c60d08561852377c21d0b25198608b833102721ed43db88330fce127c3308300842f008c7d48217065104f608a813c8ddb1bb43778432a42f0ae40d980bea42b03340648c62a427105c02b8ec0a42310d42194f1b8b863c6c1fb520f8ef61de434d8efe9d6700bc2b08eb2a41b1a4436544a78d0a0c8c2538598a4171b9c7b8520980ba116405e520787360efa902c6290e91480e1cc83bea4033e1c3a251ff822a03dc09c51fd88c63d7c28351fb873247e63ae83390d923d341df51f7888e119c41680aea3eb178430851f38dd61d1a7f7c4b71fdd47c625f845b086547be01791ed84de026a8f5c64708be18ea8f4c46723cf107c2fc51e5888a119a8f1c5610fa147864168ebea3bf477483a48198b521e1c40c51dda35222428edc3b70e95476629e8462a3af099c04f51d58bae1bf43084669909e20d42bf8669093d441e3259106a3a710c430751d182f6131427751cf8c7647361428ebe9d8f0cb4763508f892e423a8e5d1ad08c94726861878e884b109441d84da9e2b05d478a45cda2561ae42e6512b8c2a183c376912aa38f15b483551c58ada43528e1c45d036a02ea8e0c1b503cd46fe27691bd8bca178c24891bb89161a2a8dcc3db05d146de43385f8a367111c8d98464905b1eb441651b58fe620928d9c8251d7641828d8c02b229646be44891ad8f2e20b23c2c0e30f0946ae38b84eca353205c41451a79ef202628d2c0271d6717e4759809aa347009c8d0c891233f3de404d519d89761fda82cc1b520b1466e016809a8fbb3aec3ee51998aaa1544011840f081a11547aa51978b120ca28cac4550819464e75d9184a3230074045518f8bc218f2891c5ed2245462e06382732315463643881bb837602ea8c5c2a1014e02f4215801f04bd45d62649174a313132426391768feb219c3fa51878ff222328c2c04d089a02b28c1c7fb06a544e620c9138a303115c802517f851e02c2730c45900ae1034730840aa2e300cc8b84ed988a63b628bec3330d8d45ee27984ef0d4a1bb43455179899e13348bbc5690ae21a2a8bac5f1086545ce01d843922e3034413980a6a2d7014406588711f1245aa8b7c43b0c1d45b62ae87d09e27065c789516b829240928b4c12b0961459e2ec85f8848708ec12151658d4615ca8b1c4bf1dc5458622787f290e302ec43880bca2bf12348965027855a409a438c3b310e1457623f84aea2b71e443cd906ca2b303a48abc4a3090545567908410a2a7016402d8328a0eb112c83a5151a25a10ca800c17f2001453e03083288e3b02b475e8098892b10ec38e849509e945362f08ed6a22f445c345514b84663b4a8a4c04100d1451e12f826304220eb415d4ec188ae3b028a1c43f228545160798154a28709ec05447b38f661e7a8a0c589081d44fe134809aa27b12ec0b6815883ef07c42ad40fd83ee03f288cc6a1223144ee0cd8896a27310dc2b68f84811f0354047429d853a097a89bc451033602c244fc1070d5a0422140c89f050144d623d8498a26706d422e8fd4856f032422f82b71f163f52898c0c900a23e5622f8f94a25f15242794fbd88be3ef21fec44b0af20ff2896c5e52257178c345512984ea40ca893c0dd02d221ea892c401050a15d431d5123856a0992890c4370865447e267836702c544762289056a23709d430750658bc2115c3219064a1f7114487d511986861b5a88bc0e9090543f62f090529ec309a411590fd206104462008f611d7d042e088801902154456134822b22273f248168fb6a223179c13a825ea21f00343e8510d83520302300c4370ad215c41f38fff09ea1804219510b899a1a2a884d02d0135441e066905905560adc0d981af1f163a8c1eb82e6a20b10ec30591038e3a) (ReplayFast.packedGroup 6 0x3bea955c21d05754aa639e81b70a5d210e3d68842a54f14d429751e1a3c222421b2c3651ff54a96164833505954a8e13b80a8a543021c2e48084a27f00bc89f5269888e010411a9268a53f131430a529d8e421a2a437c4c5030621ba94dc22b253309a4166529786be0572070c0e1022a0552419c17d10654a5602e8022a527428c14787dca4e349c47e743ef88a20fba3eec7dd05914a468d6846aa4d7011c9358890a51f17b432051cb80ba20ac8e588410846187a93fd27f015d4a360269074a51710ac13151b5a36a118a944c273018d4a1e020802708ce209c41288290f363aec3c9906d015a01a40b39285832e04c40f2528386be3fe2940c3ab08ba1d2293fc7ab1082188a93ec01f1e4210328a5c02b229549ee2258f96a4f3015c20652778aa2164293ac25d24e700840b152718fde1902937c197026214d40f4526d888e0104233926ba35a01aa934c467235a3eda92ec891235a40c214dc397053549360b2802104b93b4e0238ed3219a41d211bc051047a08dc7c580b8a4971e6c90d4f0584ee3c12917c05d1d8121960be8864a3f705b40aa51d39ef6486a8e5c4591056209442088210a16141c0cb849b0182104414285750c49070e0eb81c31ed5472606081cd017946ae29b844308d146561ea83d10cb9462e21491d2a29f00dc1fb514185de0e7c3fc454d841615342c05125888a11a2878c35f04c143462f0843b23e240a421948a191421cc282ac04d1d76204c89280ae818f031c15090d1014e005c00d90550179434615084270856121c8c550bb80de17e27d1c4191f093e5e02384009e4709b404d4aef8ad215c456dcfff09d92afe20f826f0bf12af61368fc4957304ac256483d89be434441e4ab7826207aa55ac0ed09052a6e3528498952f06d47b54a8b8e321832544c4bf0a8646aa26ec4dd01392a0e19986c894eb009c5074a3b80c2450202fc05f229d28de21c83f294673de44484a31947a1e62446c88d0d95289601d83f8941f010422389f5a39601a24f8cf7b013127763cd882708d5276e02e84590815238622b90ba91bb10d41fc48dba352119a3cbc1971d591c4e2e482488c5710d42d2c03707f1139e226922e8967236c46e80f711c110f6223846487df066c830434b886a0fc21a3c193021502a621e819501510a66257919509590536358833d022a1eba090c0830b92106a08fc041239201aa08ec0dd005a16940ac410385ee0bd487840b5831e0e3203bc10324dd009603b8713004a10c489b84e5092204741f780b5062a0d1c7ff877d0eee18a40fb40b5a26e04741f7801702421c4c2728a330926124427380b500ee0094218814d06460c9c08f8fff03ee18ac7d180d724d5047689b84930922139405a8713004a0a647cb83d9029a0c9c082811c8533048403b91370922493438984e5092612fc0128f2b09ce02d426084c5086210b43a6861724d2492c0828fff023a097c1ea814d01de099c1b6877d0eee0c44195834b004618a40fb83e70812018c055829903ce065c2598796853312fc0e28aef13ea0a645418a8914ea277434891fa85332bbc14c89db058627c455b8abd15722ad42d084ff1cf5276e4ed8a25141e28c451b83a324060bb408d820d1e450a66577829913b6283c5188a3707460bb408d820d05350a6610482990fae1f544428807078a2a5c55e8ab90b4245f24facabf13ea2a6c51d8adb15160e5c17682090586046c14d4121a26e139c214803b04ee02a208ec121023a008a926c4310c923d9c92e8ffe816b44dc26284c1004a05140a180ef006e052c03b871309ca124405a83d50eed02d635d873b020a41040114077804a131425f842905f60bdc18d82f9062e19dc05a82b5037a493401b802300e201dc1f984e724d70f540f3524d85f60bd48d1830d0636053401251a38312124c01e810ea307111c0574b21a3ee2c82157c2af05660ca289bc18f24d543c60c783d50e360e2a805c22d148d1c4e3898025069e1ae426084310db219240c783d50e361de47b38fff1e6a3efe17a838a9ecf159c2c181f68e271c4c34f8c2f831e13c2616c82508d128f675b8ebb08a23efa51ac79b104e119a519c3db0c9a1df2481c64523e921768c18880804b063c01248578aca3ffa3e1d137249a1e9c00190f08967240c47585a1120d095e2568410820b0be40f88ffe816b49a49254025820a402c1ea871b03d6079427880c9016a065c0d784910e3613c4138827704f20ad49348267098212fc216924b05ee0d441b682571ffe009425684fd0f8612cc67a8c3519c646c466a44b3885a130425f84ad09fa1f0c25987c30836131425a8c591f1a225c62744b3885a130425f84ad09fa12cc3cb47c3886210b432485830c751e5e26284b508363e3493844fd8b161042259c4c10b36092401384f1098a12d4218841b1f1a03bc01183ef03ee15d4314877d0d8226dc4ad8a990f2e03cc51a4025856a130426284bf096a10c421688490eee190432486c10aea15442c58493096603bc011802509fa33dc3cbc7971ece36446cd91a318a91e5e6e98c5d234637222d2c7c30f3e027a27ec41b049249c451a8c2d0b4a215c42e879b0f2e026c93682351da628f45198a3109fa3362616cc2d10ae1692616c79b0f7e026c61780dd02b528d62d288570f3628d404d8c2c946b15841198a348b4b15842d2527199ea))) (q (q (ReplayFast.packedGroup 6 0x3bd29b3c17b26cd4ece1ea817903c94ec60c484f0a75f05bc3808fa6a75b0df40f2534f88924d3a769c2351da54eae17a810c9de33bc47915317888a4c5a9d4c5bb0cb14e9e2218e9ca74b0bdc17c8fce82ef0c0c08540a582ee02929d1c44f269d4e862a284bf10f94e7e37e838aa73b0614083539b88ba06d4060539982f210c40b04f9983523e62979c49b032e4c620bbc017003203140d4817725e54e5e35f86bb0a594e5606282b5017d4e4e1218eb901194e462bc85a8a71f06a4437538d8a7a11aa9c5c1b5056a401a7dcc45d1f714c360bc930c9e5b06a479642538722094c1c5538980de17fa9c3c5d908961fca9c2c5d908961fda9c1c837093d3bb60cb8eeca7030eac3a4537f888a38329bec58f08211e5e01f8796a6eb02549ba537b888a3202444c5d90bf521464288888a6f302549a8537788be1aec35e928f856a4a3a7e8c7270c81036601080d91fa14dd625d9242a6e7219c2ff537181d6008a9b7c441088637ca7e3c4671f8e0b220a0c03502820394084536d82920c0c1a3417d82fa058a160c2c5058228228cbc14101ca04ba443c417110e465c206535988b24d629b5cf3f00453f467e8815aa1730d4485c536980363f3a953d2431049188e2ec882710da44943118727254d4d9e2628160a69f02549a7536586be0e329b1d17b086506ee0cb900680b301640dd5361897605b426f535f87a20e429aec42908621842438c05b10e14d6e066805d1ed606bc43853598d7a1afc02e8410a65706a40b0519f819a0a9c0d980b8a23712ec25b8c5a992314dc29e8c9087af0f5c11f82e8a0f305148124129819a0aac05f90790bc2117c323863d02520b9434183db0e8d398613f916e847b467c233412b8bce446a03dc07b0196482415382a51ed611640288035265640947d4814922d64cc4092c6bd082101ee0659209054e3dac22c908b00a2090411e812500f61034205867d02563aba092c23d0482032c90482a7054a3dac22c908b00a23ea4730933108221af47908124a6af09fc95853558876182c21884eca6a7112c90c535188864d3e25e87f2a69b011c83a534b897612dc6e7518d88ba0144065918ca693179c1508260871f0bd417b838ea68f0bec17b8162a68b175c3f95343898a20ca9a0c4cf22154cfe3cd9334a62b179c98a533d8042057299dc5e70c254ce621493378862184a99ac827235502fe22e81b5017d4cce391838ca3d7109c2178612a1b73e2c86d41298556117c2f091eb1f7618f417182e5017e04a41db83451d5d4cc635f812b06514cbe38c91f2a65b10ec391818f1efd411e2279046961b15e43958b0c824b01447c4807b02494cae0a09024a4cf4b8c412507d81aa41f211bc0c9046d466619a92668cf319e48cc52d39ea24b4a7fbc4471fed47ee0b691faa27712f489d411d82d204728ffc33123fd3ace1378eb2a5fb11148ec50a188b6428206fc3dd01bd4aa62a392a8a44b00d491240258a9200928f5c2ab23d5038e17980e2a57709e497e40a5818a029227bc44d09ed485e1d092ba8a9b167c2a644fd88ae13f27b3c5ef1ecd44de2a49136a41b0ccc906520b8742482a83cc45f242d11d60d684749eab05ac83c4a37807628da512c439144907de2f781f680ef0d0403b4f3f8d7e3d5248ec69d1e7d246e3958901923624043ae891ca56310ec958532984f21944120932781aa0f441744f1382ce3c4a992c45522c54c8e262817b09e54c862f390f087530ea415d531f8e464c0a98ec43b0e464c6e2f38610a63312dc28453178bb2188298ac35f243a05727afcf5f0a15069e0738edb07a205d4419835f04e210c496a8263070e09840d3801f00360c0c10b5313854643c2842c035028a42127a9cf530c6d4c460168098a61f15442da8ea6a61b039c94b530b897e3f5e2a284ee8a6300ec298417f82fe3f5a984c4151f094c1e2619176a60b11047cb5303898a060c27a4edb82f23b6a83ed303010e41f4044530380aa014c75c8f8901194bfe0d692fea60309c41ac829f04b94bfe265817902bd4bf62f3835904c14bee25b8ee89fd700d47f552f9851e3bd21a7c34f0dad3b3601b84191d994bde2bc8910a5eb088c10152f382be10b405d52f1850a415a977d02d00d9078e02081e2a2df179c8b752eda232175285dd0bb11214bae015822b24d54ba634f86d2a5cf003410152e58bda192c7755019804e40648168f22a5c70f7425b84490fe54b8601e90489e2b132c78a44dd82da137296fc5e704bd4b7601b841507e54b6e11992d9805649b296bc4510159458625b9160a11701440658fba8e5f09a404f463f87421b9c1a9908b0e5d18e631f842f0c714b56073815ca5a71d243f783ab0719480e37187048d331a6418047b9822a0cdc3dc9202a5a3045c09c52cf8ff61f927acc0f31eb204da966cd6d02da329a965c69706014b262e38f088ed71dac1a48ed0a58f063c95e4a838d222a0a962c69b0da54b0e1da8748a1df06c40db90eea187430c83652c18d924afe3828859110549fe229927ea3f31a3c8fc51fb897647ec7b2809ca57b1c6c27952bb8dce1cc28adc0270082456c03552b9867e3cda95bc6a1256d012e024804b0f5d4ade1a186d8a0ab113482a52b58ca61c6430852b38a7a33ea958c7230c214abe29a84689fdb05ac65b40a5835205dc7f680a5003a109c05d52ad8d3e) (ReplayFast.packedGroup 6 0x1efc0aa5427806a509aa54c43910b5509e17a82fb028a509aa53c44720ad3b7e01a8edea94b116c7fa53b78aea4eda9cec2f505f600e49ce54a384563bd294ac2f905f64a529a3c17b268d526e2f0843b23e10f4e0a283d284fb0bdc17a827d2935525e17b82fb292d52860b38ede80f301e4168549d886e5272a4fc02f23413076a3e8c1ca93b15b420983f4a9370f441c353a5850a4e92a4cc2f705f606a4a4bc17902b95256a448c1ca5f714dc97d549384562cd2a48c2f905ee448aa47c827104a1e6c75d8ff6a91b47dc00093d0a91710dc2b6860aa44f099c913548984f2489e17c82f7244d521e13b948586320c5c17c82f704ba098c2f682ba968708ac5a1522985f20bdc914548380763ea2a40c027047951fe4129124a82b0be417b9414871f064c1c75193a3261e62a3ec2f905ee09d4913547b850a3f3a8cfc4370826467aa3cc493180d0e3e391838ea1fb10ec87e5477983a0be4a2650b1805a27c279ec2f905f642c21decf3d0779518602b82d0a4071a5c9015347898a4d1a9e1d46108cd4dae02e8459278649f49b55475a8c24492a39c009001e490a2fec55d0bfa13b2a38c48507ed05f6073836302f951be384946d8efa1de4368873d065151263cd9448a3db009c8f6546b846601b22abc5570b2551a63e6880ca8cf2fd43455465a6ea2092a31d1e528c3209ca2fc79b23dd215e2b58856a177176485d545d83261c8c1c7945b886e064c3918f8d092641ac3009459885a13d2a2bd23b2669512641391e4a8831ad47cb543f8e2e4d52a04c43b287d4c1e2609306a77b43e467b534980564efa243c3f107ee10ac24353338bce44828b1c45d22c53f9e1af90f104ba10bc7f3527584e250228cfc56d07e140ae13f856d205545ae073817c8ba7088c2e9508b8e024f8a40cc5790466158440c927a9ebf13140c19274819744b4a0e405980b2032c8458c24819701649448b6300b24d645f380592266304c065805926b201448998bf9211621848cf82a10172065c0d48bbd097a45ac6109441185614ec9fd872b1ebd467e065805900a23b3460c518d86be06fa8b5c09107ba09bc2b0938710c6459a02cc059121f0144168c0371f5102162b0890e80b3016404241bf84ea4d2203dc36122ed016602c803500f60144065919f20f20b447c481bf27790166065845d00b24634187916a810b5124042423787a209fc9994085819648ac01b8051233e422c15080b9046e06bc0d480851d7207bc011822101de1a142c853b9805e4ee2a2ac02f0479514e21a84f294cf15845334123824612c2a28c3d127b1513e22e8058a89b0a84888544b888a110c6844a69a5720e22533ca6714021684534544981960f4412093d985424f62a02c1a92809095e344867d04ad511e1ed854903d52436395890ca88b17943a254439e6e0e228dcc27f2371510613f8653280d46e632991b8a87f1c8c991529d8e1e4a72a1ec27104bd50ee7c081e0891b12340748108a8732ba457385a1147104361c0810ca86f05b46ef532783da1dfa730c18f07a209fc39183911cc24ae499354358e562b8210dc0ed02c5085e10b821b06510b8e142822305c549d61af9274a01313140c7835f016a058c3878721004203b48048262a22f05b451e4f739ee61dac0f54ec58676010482b80ad04123b12171c2e103be0b8a645cc91190a14ec645470b8876125427a870b222d50ce13a8610a25709fc306871f22553f5e25f81891fad50c60c383d103d52a2e13f8a8aa85f10c427a542d888a3592762c11507463b12a15c1ef04c950a6073942782ea041aa12c55d0255508e20b840aa8430a7c95d47078e0e1a2a3eac1390f6a1f5414b541f8ca23982a0ec7230876184a9d5c4a50a554c060c388e2a46b194486e516f88a612f40cd9234a05719448b743d385f64eaa174c0550482506c138903326020ba4815904107a619dc36b541b8d7a1ae42e943c7853e0f1c16f4eeb8bda3baa8d3d1a724c150664129260a53f060c94f541784e2503a939c35f21e209742189272a82b0a8c7e754138e723f7e1518fdea8231954a05540f906610c4878540d8542401aa05c3d305c1502632a940787a60b92a02c17903c13bfe17b82f904c91d2e872920f1dfe19c43a554038dfa0e22a00c22324b94ffe06693fd854202fa9fdc53b08c54fe66278f1518b14fde2c388e124aa18dc7a984ad0d021d1a9fac4510fe54fce3808888a7e33a1c64192131c6d4fbe13882e0a7db09c48195373a6e61e829f5cc5702d231328dbc7a10bb246da9f4c83b09c14f9e02b840e86df0dbc13153e58b0a07da5a0cb41167e0ca29f1c5d90bed4f8668e81691a214f7e1818328a54f4a9c8f253dd85ea0bdc1c353db8846136a9ecc27105bd4f5e0a2808ea05b3f248169148a7ab0a1416f53d38d721aec3bd53d1888e08f29e7c1ad02f20d7c7fd53c785464f1a760c6fd0ef90aa632a84570b0e3b0492a82a91d453b0632a8ec0a79b4d040b253cba3b60792925c7a72496364a9e4c16d22b54f1e13882e49d83115c2c38ec10ba6495403086d106520aa6154873b0c714f1622b858725c94046829863d23e2130c80853c380ba102a359c6b30d6a187a80fc2651ff2407a9e0c16901314efe222823ca77b465c9ddc4ab08ee061c0a053b982d24e8c87352ef84564bbc89f53b7836a42829dac22b050a)) (q (ReplayFast.packedGroup 6 0x3bcc5974b35971652445e082f905ee2cd459f8b8f20be01045cb8798966b2e2ca488bc1166a417c01392690f4208f4a9f886723cd2f06a488bc1282a2f145bc8b4f1652550e223948097835244a0a82f905ee2f145bc9461178251ec8f0554186320c5c186831b0ac22d02a9fc561171d54f6a489484944b15cc33b868909322892a9dc18b1e1d54e61158319062e0c3418d822d16812e2e3258b8b17ea52445e58b35170e111c02082f905ee08aca9bd47b0fb9521e22387dc972f3aeca3d91829717192c5c58033290e01447d44b8d80de11a25c5c64b0c9200dc909949505f20bdc2f68fcf29220a14a9b8b5f23de1e6475d82f905f62e2c5be9183007e008a5c5c4410f321e6c75d88271d7e11a45cb853d0a762e2ca608b8caa6f2f145ac8be121e62e022f5c811002e104c470842b0bd60fcc1fa8477209554d61d181150f1945462b89150aa67015404455319b7205a46c14b0396064ac299bc3ab0e8d33466688701199919ee33d8498a2d705ac65840ff805a03fa8a4c44722913406134826b1a01442e8b5817d221521c603b84f0864b0c944384c31986208cc6654fed995a3fb46784845886e0fe23d9d1eb29964cdc29740ff82de486c3d980fe86ab0e7c1aa453f908a14faa97c051017154b621b9086aa570084132489d913a485a435c86b15c951662139458a997109c214852ea85f39e4a65537d80c2115c9be4b09909e15fa581c42b285d2b9e213840c93a34f9c20584571e41273635c86bb0ee5261e4e889cd12f921ae4358ae69307261c2ce8982880f101c5848b02aa3b009c816459f9472167c57342a580b60a9405c55178c764382109c405095d083e109820ea9530314a5454e5912246a42735327a9ca545a8b4c7011fdd3c9e026951d20e91a6e3698ef70d36182a774c26b1f590f163fd83c49dc31fbc31c4b01a64e0992524c2a32039083e10780228d3303cc34c4a478de21d0a383c5391dd1081632782048c7f117c770461b885617bc8bd456b8c3618fa2b2c5e704c10816102912d0e2215ac30642058c1e18442b585650e0d08060158066800b081400282008b4719c479345178a2e45a2258c6850cfe1342203c407148e167452444078b46168458043bd86721a441de412d9e7e008c203812d096154a60cd811ea2a346248a8518ba312462a0c8c1910a61549e22a8ff2aa4b178422d9120aa4710dc96e5521807a5272a8fd24328fd54768d492609d6b449c75a83ee93eb011c4fa551b84de390aa8cc02102c90ae615c8eac9463133c266904a878752e40b68a30866b1ad419a820b07850f161cf8f3087830f1418483c0a9e310b421786fa9e9b1a4443a917c9e333d348be4a4b8eae292a589d4f11e322c4c569551780ae105401b90c901123cac98793e6a78300dc9e040a9807602a2a8ac05d27353b560158ed49faf10d47eb54f3806e105402b808aa9e31c9ca7954d18eae53c2897c43b225d0f1e13883c6a69f0f749a7531584f24c529add35926b5037e25b80de9f37114c7cd54bd8692534213ec18b04f94e861d094bc87a700d41e95159898e4562915c90f24552a2e3298a8aa62706dc9d0519780a6465a83cc0c920f145762f69312824f049c8ae50ab82d642aa3e0c0950f8103f601880fca12f116c84b4f9180be3e423dec0950f793a869e98ea0a397113c8e5517b886245eaa89c6f108655316a6287a6aa23123c825540d83525032a87c6a90931543606a8ecc8223013439c845b0c7a18dc14285750221221e02b8886a70f176422786209f430f749c342b780a20adc0648fa09fc700ac7f1550b8ca61c5c9ae912eaa131f2c0d15259845649628a4c467235a4522154c4130551541e41384d5224954164088017293927d622089f48feb17643fa9166aa071a142b94f77a2ce3ddc7f252418bb24902a80c28f1f5d53fe217860aa9fb1a143398498a98709bc2ec94c2a2ff114c8bf46038c06459286cd25521b14c4e1389312a9f705140c381e0a0e34a3483894f98af217642258620a9ef18bc1da8744a1e743cc89f54f596263c62a79cf1929e62c4e3ab8b12a9e71d3c5684b138eba2c4aa78c74f0eaa2b1aa77c31b0d1212b23eec7dd015d53b60358ec5229118c6318821d0aad14c613b853082fb133c0be53c1a612105402b867921691c2e7ff870a9ecb00b48608f65278140de0629036a25f1c5c89752fb890a4beaa6fc0371f0a0fcc35494dea9d7116c320863b0e72197a0c2c477081502a614180a8807300e40c29142a9d33aec76c54e7a37a4842a72c45529c7015c206930f01113f5e2498fd6a9c3179ca6fc5ef0ae55376013879b2971536e00b83f2a827116ca0954d99df61dda83fc54720fd404e80994c0a9af1c6448150b5a61242d496e54d582da41b2a69c027013d2a2621d8a888ab308642ac8594a7774eec258488d822a450444654d18ede16fc36a54cf8b7e3bdaa66c53b299539e6a668e790a6e394247fc74f11fd533629c853b1c8d532e7408e490a7a39c2a64c2b520c9531e41394c58f3644faa61c7011f55530621a91f0a97f02f41d980baa97b1b9c1a954bb88761c5c481535b88b24d6aa5cc16d013152de23f812701dd4b5e02092d6a96b1a7c36b54b3805e4f428eed1dd260952c6a0a8c22a95f5254137802f27a22e1aa56c02f04de3acc20f823ca957017422c840c82ab) (ReplayFast.packedGroup 6 0x65412b8bfd0cee0c3436c80630d0e0c642f994610b2a097403c8573080d097603186870cee15cc435425781aa1064031830d05f23b34a3082e8832b0164a5783bc814f15d498b40a1979602840bc83d104e24f72050cbcb077a0284053816705ea0bec5dc816d02d22e9c01e9479021d029e17a82fb23462ee40b48ba481432f2c1e882f705ea028437e82d081430ef401780990f42219ca4a83bd04de525444494b080c7065405080a717b6018c133826f169e062ca9e93dd07aa196a0cac06304d65252053d22700c50286a3e827d00c6525405382f704ce02840ca864d05f209bc5b68b7104ba0a141508b4520e24b6c5aa94611639065603182670caa0282053c26f16b102861e8819480c7018c0509477014d028603180a10caa17cc1e88271032b1a0c33b82f705ea0e241c3818f0e49034622e8545036a3f6a063c45900ba276c2dc84108143029c03180c705b60b3c90480a117fa03445f040a18be602840538063018e0b6c16792090cfa01640ca825705aa0e842f986770d0e15cc13982d70af22b8a16ac319062e0c3418d82d48743018c0538059018e0b6c167920908350b5e16b8b5484e755049a4856116d9095e3438677087200ec2b99048818f029c03180cd00c6029c0638059032a0c6418b830d063609cc12b82d596824d245b642578142029c139825700c6031c02c819505aa2c7440c8b5485ab028433e8063014e01640ca82d514ba0b5e9a48b2a85ab018c05380590835095e18d805d08b22a5c12b427380c6029c050867d0cee0c345fe80d117c24a5490494ab05aa0fac36c8a6681a3018c0538059165e20640ca40a7885e018c16b8b5904e6018c282842f05ae2d64068803305f20bdc94580a685af065403194950bb20be417b82f5005e09c412e82d707411416217819500c614145c08b2f16b2114c13882f905ee097414286899e3a3f22282c06304e6018c17c82f71e0e0b6412e442fa95e018c1ded0a716bd0b46138838884ef15748d241958142308a0c6c28f08a61f72031c06301420c6418694950be619642e0824506320c5c4878fa3057610ac77f406381422f2c0318bf5292a17cc32c8195031a243c5ca844708ce209c3cd919b290a09dc5b8418d921e10648f28827104a1e6c75d818c809711142ec8863105e1acc43487e31d760a3c7cd8ed901620b2c952839b28e6141402586e511410636078818d23362d1476c803f05a10d5e22285d90d663aec1478f9b1db202c416592a50dbe0e6ca398505009622820cacbcb29260652126c04d29d106360c68a3680c72f2c0ca80a1292a17cc32d8659174a061c03182eb049a2d0a175c2f505f63b7a126d49505d61bf4126888885d70bdc17a83d50715093643487a3227e2d7a031d49506320c6c9ce81451686520ca54803f00c6104c755855d22ce218c75d8ed9170d065605082f705ea06543a6824d17ba2f14a4a810307aa2f44175838b070e1bf43b4888910c621a475d87a304ee2d3c8448b9b06ae05b45d69499284e525c78a8b791652065c96b8bd286af0bdc17a897f12ea25dc1de897885d752542ec8b1705d6059c0c58179030e2d3c5d68b9b09764224721802d023a1e647d393750d261b8c1f083df117a0b1e42f8809078109360ca80a117ea52542f98659049a0b1c0818c23050a0a3c5c3817903160be417b835704c90e86a018faa86af243c2229495085e438c02e835716722c9458e8b2b0976025489f8fa10f310d5e015926b047a2d52163cef503162d7a126d49501420be417b824d0bae17641328263050a09dc77a8b70849b166c3a682f705ea09341638a19141625dc3b3876f0eda1dc45118a1f1442286c36f869122fa136495f42c7849a166ca4a874d0d121b343b186e70f2a0c241ce839f07420b1c3ef8f750f7e17ec1ab8a2b0ece29421abc6e322fa3d34441885906ae431c90147638e9a1bf43b687630ed217ec45e88bb145e28ac431920b22fa4d4444e4795849a1a2436687951e6228b23cac76727423cc452946e785ee0bd43b7838a8d9b166c3a682f705ea1ffc4018885113645f4366876f0ed20e2a366ca2b0eda1d34515897f149e1dc490184d914811a263a682f5141a25d43b3876f0eda1dc450b8a13142a284437383a10d1e13641a9925f0e0909362cd82f705ea0ee41268a0b07160e543a6876914260ce41df880b110a1b32126c3b90b3652543a6832d049a0e541df880b100e22143fd8f6f22fa1a2437e87630ed217ec45f88c114a2218c9059351242d1a2617b8fbe849b0ee417b82f50b360e2c196874d0ec61da45118a1f1e32481a0cac0a12912196a050cb3524525254a0a8689166a2e2c17c82f701422f5c59f8bfd032a03145c78041088e54e4a9b40a1966a1a245c5953b05f20bdc0508b29178a03145cb8b7881430c3418c824d0d0e19dc17b82f52a7215cca41803f10b615847728a010f221e540508f750fc217fc16686fd07720e2a42dcb2f018a4e945904689966a2e2ca4480cf0329063633b8689031a12620cac6870cee10e4787885b032a289259ad491166a2d7c5e08b8116ea51845be4b7585ea0bec2208891047a209c01b802d0f362dd4a50809c97832e2c5e08b5f23ce2ff49d28faea3cf2d7c93082f905ee51eca474b35a9220be417b8b3516b22c745a28b97a8f6494259ad49517822e2c59a8bfd274a)))) (q (q (q (ReplayFast.packedGroup 6 0x29ec564d5350fc9286e37886f30dba19fc33886810d76018c50d8ab912aa166410e8219203d2ae655c89ef152a2af608a8a218d223d1250dc6f10de619fc35889931352248c4d2896d05da1d6c2cc8a83040e087456488808d831b74360837d06f60da416e876706ee288450d82e9132626a449189770d221d6c08a85a11c1e1b1c445822b21510ba6174893b128e25642d086910eb6136495f86c685d304541748a9515731d6c26c82da94370dec1b48377151e268c50d895101e6168408a8abc94432ae44ec42e981e60ba455e875b0b4228824b9c20b041a25ca57ec1152281166631492050b32115421986090cb52b8e7a586ca959354d44c54abda41a3d2409c4ab993c227b44b6893310eb168434880f310ea483254bc637043a18f2538c41519a929be8ba901494db015c04492391f21299e21b83f294bb15640114a178e0214f450b48bd8bc2190c31b48bb917a22ea52dc53d171a42f2529c8570c7d125639192b1092a2c0a527c1b503c928962238f7c942f2af4517424b83de092a387caf515ee1d7456143af8e1e05a41d78c58942b152495e4871a56e09e41c8472183ca1b640648f80875f0ebc50b435d86ba0e2a1d7c169142a03541d790c902ce01641e881e1032e347c33e8dc2875f05a45de8a1502d20f4415e80a1075e1c84438890302ce03c45128143006e035402c8f8920fa293c20a8a5314b63724a568dc694b700b4026823d23ee099c9ea4a539a4a52b46914721806e0164223844116ee346c20a907c875f05a44818a1500b20ebc223844314a64c4c69043af942a059c0788903005a21c4390814b075d293e01b8435083228ac27483f2875f0354527809b0f36209c183827107960e1c1d792af03cd293e1e58267060e0d641c3487182ce240c50a80d5149e1524a23887114b5293e0b38169120628540788a25149d296e138935e949f01646ef8d1f23de10d4223879b1efe209c527846894a7111c2228d26944b035421d8723265a39841e8932904fe25fc1c880b50ca6438495b8de31bb6246c6f04a15942a28944818169005a059c5294679886a4b7424584912612015c20a8037085a130c2048f3d0cf21a2a52cc6290eed295e221853b145d294e21a8ddf04da3c8c52887a1083e110c2208abd10ce17e437e855d1efe4c246e24a5184da08f2527cde30a76376a520cef725d22372517cf7b1e4528b61ea907e945710d401b84191f460fcc2b3856f09163ffc94e84f2944b059c0b48903005a285413c91390e46289499c941d0c1a44bc2f0865c944b09a404d879b104e2ef489c8037265a1c8c2f994950876283427984f5225e14d48de83e72562197423482b7088e110c6904a23a98e11a250fc3c720f9286675d85d90fe6003c76c470f8e1e285e0b48dca942b05a46db4a138bce09e49584a119ffe4d8a204c6bf0d7a1022506d3072671280637e924093af3c8c75e8ed893670a3ca51470f920605a401681670e1e37744d994ad1bbd26ce9968ddb088608f413389b304d236da4d9c4351bba4cb46ed872307a2542c4bf935f1bc637849698f470e56240406692db1a3d1c3e0b48167005a1c3c2098dc31122209c3cd89d68e1f275c3ce879b0f26209c500870f1b863d840238db700d20f4481581311bbe07ac13780cd1366347a387cbb9177a271c3874a018a6a151423284431bb5275e8f7913f1bbe40ac6db470f97722ef421a84f309de1c3c390848b0d16412c9f249c7886a1304261904b07e2124421684311ffe16142ad801f081926ce04d87991d76111c020902d13634a1405649ad95fa2bfc3ae8ac892ff191c8fa49799ffe122c8019210920705a40b78dd8918336840b68d72917f1c64327860c917b22f452c874f14ad22f63ab875314d922ee5388a5b0eba29ba450c22d11dd04360868108913b1c6413c890291374624a92486983de0ab496f485b845600ac1f548598a3e2ae2418c41309160d2a417c827104a1fdc75d84fb015920b61cf8f7103461f344004823872e47e205cc0cd1e5a06a400e80b8901305e498a480386e24cea3d2c4bf258d137e41c87f723aa137a3cac537096e46d23c5c64b04820354821823a8ee309b48b3886310d23aec3d18ed900023c8a3b7c53723a51db628582850e4e18f23b4c057082e022a3b1c43527811b9e2ec8eb28dbf00dc99346cd84d608ac94946a1a4de080234ac03d213610a451883f48d0f09a411e4683819248aa33ed185105a224233bc6e306a905560aa87a68b730d7c13181f12215141628289b113661d544d645058a0a275c3ac89c28a0b1d5c3b089c6892b10c424a915e891308d4949442f80c2163c206440789aa49021f5c04124ae1e9476c43bd851e218c4348867009620bc3f1882b1f360b2c3ac9124874308a4002832d05990d3e93691f708ce4524112822f104a3aec05683a3022a40ea1a1c5e10c8e4d5a18dc02f2212452a18bc437007a21148ac915085f3123c08442f788b619147fa42f581264fd2174c0f302723d24541427389b203e413942db867a1a3c96042d7a3fe3d047ae42d58d3e0d3a107c037041e3eca168c39b0eb204e43988f6f0f690b3e3508343060d09f623b829884e71a5418087eb0f1620c444d84890cca1c1212eca471ea2184211dc23b00aa014c9c9423b810e022411d8eb884af1bf441e41958bb2114c4114079983a) (ReplayFast.packedGroup 6 0x18b4909852b26d212bc089814d02a205cc0fe833d15c507f649881fd129505ce55381fd13c9054603192c90b8a49220a6c14d06623d620a6c20704260e740a6820d06660cbc10e815102e6068c3318b090f95087649c92c91259084e49781fd1289081e4b3893703fb1b8c0b9c151105905361ce82ef0d6a08343fc87af10aa1ffc2bf866306a504de03082dd07561d9c1bb837b06fa03d40e583cf03be0bbc0ec86bb00c604dc314862f0c4e18b4051814d0cea1a3433887470a5605cc10482071256247c4938f87073a1ad410680d70c1253ac2cd81fd242624a425783330eb6044c2ce4207840e189c3178629027a53aa103c33100c61aec317862d041214ac3468675014618a430b82ef0b3607f406b8065242612bc0898ae3139e26444b886b5041a081c57e87b510aa47fc43b89bd0d52272a104d153018107f6051862f0d3e16fc2e283f7229e005c9cd80d682e71a34313862f0c52185c4b58921133a26244cc86e3041a3e1c35a860929d6166c0b98afd03fa21544cd88770b7e265a0b9c33d0676266c9648974829b04dc051814d027a05ca0fec39f10ba1b2a0b9c76705ba197c99b86810c4e18bc1e781cb075607641b486bb00c60994754942b0042007c06b8329025e484c25540a381463e1a0a6c1cb03be04dc316852b0e7e189c317862907560da41e786bb00c604f40a68f670d1612940b8d42b0651053616e94ea827b18247c3413785ba1d9c1d593810e8a1bc432d865d0c120a0c219845d2272035a030c2dd07561d9c1bb837b06fa03d40e583cf03be0764030892512de27144ca827306621a5c09b80f101ee26ec4c694b513861ac409c87470e8a480431486270c1226fca75820d0b36223209cd4531e3d04de09e83c50fc901861e781df03960b741d581d906fa0dec1bb86bb00c604dc078810b029a24d44f189fb04e60cc409e87eb0f124b444fb84770272044c19484af200e27cc0858477095e018410e821324c63ed4110414d8ece07641bb837b026e042c24280f103be03d41be839f02a205344b28aa311aa234c08a81730f8a1f2c3ff81710342068c1aa8451096e1ba4212417386621fa418086990d222bcca678afa829b03d40a8876703b20ddc1bd8137021603c40ef86770ffe1fa40a6894925960ccc0fe8962829b1fa407a86e3073e0eac3b3837701e20f3c0ef82ef022a20b427c9337240a4e04338862f027a2a7453b820d029a1b5c550413d86624b2a09bc20901ea04dc0a8876706d20dec1be81cb02c2077c0ec89650dc619dc40087c705b6182409e83af1af605c43808d78827b028c0b9813d05ad0b6e3b383ab1f0e48049c086f109f210cc41685230236257216bc0a30c1232ea0fec69f297a3db44af81fd1279082607a813702a20b741d5876706d20dec1be81cb02c2077c08a945304120b5c7c393810e8a13e436e882c85af35ec6b68d75014618246b88ca51af200bc50b42098ece0ddc1bd837d01ea077c0e5836902c204dc08a8151075e03cc55186e30cee20b440084f90f8e4cdc9c081730de218b47c39121014632ec09ec701197d04de1bb837d01ea072c0ef81d9126a278c4fd833101e64b2c3f287fb1e6609cc4ef40f5839603d207cc0211f9d03d61be837b06d20b741d5876706ee04f407c80f5152627b44d38ab305da0cc408a80f325961f943f58789026e0194104867f0de61bc41398a81040e2ac431492050b32087c32d939b0506035a139c76705ba18bc13c865a841353dc3a28a810c522ac4103c6b505d103d607c83ab0ece07641be837b06d20ddc0ef820704121a34338869f0d3a53dc3a284f10216185c13982d713262a545478a8d09b203d46d042d786f60da416b82db0a7e1f943f5884b0f1221dc10691ff14f114fe19883011eba03cc4d042db8ece166c78642d786620bb435a8aa914fa3d741068ac884e71a7c27889e113d225b44f784d901e63682104c76706921b5a103c3490ece0eac36b868d0ce21a7c3a28629152227ac555833105ad03e61b4876703b20ddc09e895706f60df40ef820712b2248c4a884d9128e13c4085894f01f23682103c349296904f616e83ab0ece07641be837b06d20ddc09e874729ee1d1427c86170c52077c1048947124625644a1895512a20ccc3ad820d129a087449d82070b4209ca104c33d041208744cf82db022a279a16dc33d14422a54547868f0eb6136429f86c884131ac416d8a0b13c2264c54a8a7315222a3c08a868f04120e8c2d082070eb6199c2ced1870d8d0b6e35882ed05b626a44d2896d134625dc4c589730b421d6ca9a888122f90b6e34882ed0d6203cc18087e505b628744ec8a0705d30834a9a42db8d2203cc18087e505da1ac443a89eb14fe0824a9a42738cc645f4428857e827b0da41bb813d06660cf44a3413d83be04f2103cab912660ba44aa413d86d20dec1be82dd07561d9c1bb83b9040e04f454789a313d22af44a8421d81021c4a09ec2230de6058436e8267143608744c989a9124625b43ad8e0f05b62a0c16684d51106222c3ef87e70f121e6c3df92cb027a027483b8065197e092438985c11d55087636e8ab9128e2564348875b09b209cc382894f113222148be859d129a0f9c4a942078de21bcc33f86b106fa0dec1b482dd07561d9c1bb86c114362ab454789a313d225442cc82ed0d2203cc103821d0602)) (q (ReplayFast.packedGroup 6 0x9e4a0e418383060f12496c5e121d524ae2f691f092534a447f1492786be03e2492c70103f64f8a0b2c27106be493207cd1851d7e065c14280f902c9248e0738fcb1c2d248632494a4923f1184219491980324642416c45b0dda20b2481c5e70d2d05de89c8cf482930504194814902ed223615a825e905b116c92d8edd08651e5604a919c8b73433c2dc46b9807e43ea2c6c275297512e629e89f087ff1764026809308820f748f2888d23ee1e5441388250526163475d8813097246141ff811b1059174635e86b90ba1236e0cb8285212d2356867858291a71764048802f04de47bc7d587990f36541c7d04801805e2002460c82523551fae1ac82b104c101be9f9806f25f9160e13c889d0bc2117c31f82b52576407496f836103e215643458641098e1d9a082c6430bc210ec31f87eb10ae19cc2c181050ab522667fe8f5490f721ec87d48938c9a504a446d46523c9222e44885612711221614791f68fef0f7425d8095104e20943df87f710263d5486384f7073e1ba42a785dfa0de177a018c0312155220e75d90fa822317843228110910300ec95148778c9e43b243ac01f27d92176137823c90b300ac02383dd104a0bc4412884b10261ad498248518466497241ac093005611041ee8827104a3aec4098ebf230a4c1490c926b05221864149811b045e1fdc8b088349097024c015804708820f74413882510523aec40987931d7e4614982921900d608341d1811b045e1ebc3fc87cb10aa15fc2a787f7247612ec0d148358f5e12eca84482d83461f2c41a849e900309a48d047fba35a46aa3f5c5e108be10ec5299104869f0104223802b069d1fa613d86668fcf05e41af932a8fcb179c13242f3819254ba178c2f105e61dfa319c6ad067e0c1a1dac3b50c663cba3edc2150b6a3ca2276c5350be6525432987170ad215c44e6843b1ffe13b48de94328f8f42dc7c247c5833611440b6871c8bc7178c89047b588ee10dc1fa803d09311aa6354901a8f4b0314a9d478d890a453a3c4cfcd09b51b266e58d931a8a39248938ce2843f1d4c3ab89188433086410f80228613226444988851ede1b2418487308ecf40a4a898746829b0cdc0a68f42877b11041de44078122101c9214713987205bc62941d3897e074a378ca590ef91b5e33e94e523c2046c36b46e38f3247ba36ec35f02f24cf413246d7874640ea365c22b04663852363c26506da097a200c3d50ef90ef646d840086ab17641de85f886030c049678354830306048a146b189aa1fda1cac39521321ac2360c6b90d761dd2358c6e31d610f162f383c48d33063c50a469784fe4ad22a1c5430f491a3602b89d0867b0cf4968467f877253d233bc74d2999199e21b91c48cc711f442c442f88ae10ba316d4152a79189e9e9946c8c13115c8084111889a04422d9c45727ed16869a390088b3f00b49d7459d885645ea2ccc43b2a1516361ee93848a7f1f343ed452984f2098a1b7c38306dd148e1a68ed089e30edc79744af817a072c06044a584f2184a23fc7f10afd0ec625d8fa086cb10dc8a8405380ae014c257413b822e0cf409d86c885f7015ca1142db88b63f820e9c0370852131c7c2950f07e5052e0a2814b0a8a074c0e484f10a4610ac214842700420d94a5b82db0a65052e0a28143006e052c213845508b60fcc291812708f603bc0d693670a5a1bd41d887a50e89052e17d8145028600dc0a58f8507e6148c248847b097e48440778fc10aa605ec508414b804210ac0a581b729960b6e1d884a4829710dc7e1842905f600740a2814b006e3ae483e85290a7e073c0e281d90a56049ca5b847f081a10bc2c48ffb0b1a196437a8f350e8a0b6c1fb92ad0d4a1df216dc2db0d461df229fc4371f860bec00e81450286052c01b808904763e44093922d01de19d4342847b0ae60fda294cfc308520bec0a594cb0a520714536812689e30bec00e81450286052c01b854503b6022475784f10a46109c214853324f2049a291c0371f0a0fcc354913489e3050c17d814b006e00740ed80891d5e151c0a286bb0a3214542888eb920fa08ec108852309e21d141fb8a670b45148ea9294eb0a2f10aca6f44f18a5614cc2a285471e3e1d12252c3b504c9128626290fc890712fc248848b14dd112e2f3835f04f25464131442582f206a498a43c586be09e490f43ab88864fea1ceca971e5218da19dc89b086e0fd2197c59f15c90bbe02b821f0b290bb6a95816285d30a8405c42dd84da063414780011de10ace15985ed06b2099216dc69d20961b6216bc41311c109ce7ba88390a7a1c049ed90ac8443112c839421d920645ac663404b80962222109c435091613bc24192dd0a2d08260299370840f355402c8c7c83fb382c6ab805918fd05ce2d99276829b04541cc878c827b12fc2794113946a0272051c6b7061620dc250406184e60b743b381cb01460f3c030811301ad04dea89920082271d9c1d586bb00c60824316928081470a0c051865a80c30b743b38061232a04f432f40f58a7214dc6eb4061826e018416e80f50396077c0ec83ab0ece0ddc1b4837d079e044c1bd8369079e0df41d58767227205320b8cfed02a30ebc460414d8d76018c32d86270c5a484c7fc8171029a1a0439f942f095630bc8cb8138829b1aec3a393ab0d15044e2cd80650d7619d434686710e8e1d1427c86170c52) (ReplayFast.packedGroup 6 0xafe0888061057e10d4495818b19e50afe026818b088210d47d1856716c615bc5af8fff1fba106401b83f30916400c825818f253a0d8451586fb0a6a18d423482ed104a220c65b41e388b6013475d8813015e461414281970c76425481c411180c204440f18533005e15fc15f8c628aff099c3338e0a857f0afc7e4453380c200bc8f7826f18c60afe3cc8ebb230a065c409844124323df424d84ff2072381a0f1c11100c20afc89f87991d7646142f68197298231ec437894c8223062c66280db83164bac61a406181b639cc06d81e30222018470240718a762892030d1391cea106401b804d012611041ee83fb0a6644fc0178799145e3aec4098535180e302c73880af230a17b47b3845b050a065c23787410e7e0834295849b024e08ec20185750c764f3c6ec806103da007c0f7877f1d7203747d98da10b82423c8a740618bda097c7e7802300c20dc403881e48a67110402685ed227e00bc3cc8a2f1d76204c73c80af230a43ec324828509fe376420185750c7610b449340db81b6382406d81e3022215fc89c8e0b1796013422091ef0f321e6c75d8813104e02bc8c28285032e2f3c70385b508b6192439c888f0c7208342ba90930a6516d68ec8e0e8aff036c0f181110a6e44e4705854f805e13861378a2481b7078c3c680db0882013489f87991d7602bc14282fd05fe3a0c236ce7b1d0e0bde2f082f685ff110416dc02f14a1036e3c681e3022244e406d82db050a43ca16dc2fd1cfa0b6c74542fd84d200bc07fc53d1449036e06d82851d7e517c3d340db888209b420c827301b6153c29a942f227e1e6475d9185032e0134057828b050e204c3d087d3005e116c6148c2b184e09b420c80930c2e0f742f68eff1ece11bc39f820d0a56126c20193cf1bc612ec0cc87e50fe636ac2ed85dd211e15fc8a7884d10aa412c23682fe81b71104136804d0a9e44fc3d087990f3a1e7c4338ebb0f6220ec05782870516036a07dd0af2949036e75d804d01260f7401782f10a6a19242f68eff1ece529460980db02da12ec3f28da3028a03ec242908f09c21cd437e83d50ef103ee3248419006e44e48a783f30aba109c2ff863d0c761bf439d90810b6a1bc41ec924881b719242f694a51822304c77f9185005e0fec6ed80f90ffa04c40a281231b4605bc40d848501fe03ec17e80db0fd9206e20c914f14622ad482547fd832e4eca3f2c4bb023a03741a88b0081f3133c07c478d8f1a078a3dcc35103da1f923c6c5370cd700bc332c2691449153e220802f145d078e0c581e31989139e0c58cc483c7062c67881110316078c24fccf5031644e467b446f809a3aec40980af11b64612139c53d08d2209c52d8273045315743c641e38be6013404986170316110423391f7104e2094142828705161f3c75d8813230a13dc27385750d6a046c0f18b6b0bda53ac6828945093a176c2ee857f109a0bfc42a420d8852131c8258fa283c7110423388251d76461440984e7023613dc35a819710561f8441387bf009a47dc14582870222185c0c583dd04d6078c29a8537041a053c3ca85db0bba15fc426885310aa1ff441b849f0cd611cc3fc8229059a0ee41a990d302ce07940a2817083c709ac2208467104a3aec8c2881309ce046c27b8827009a47dc14380650c2e062c1ee80370832153c10687950bae176c0f1857f0c92214c41b846f04e633ea2a7c44108ce209475d91851026139c08d84f70d6a209c3e7804d23ee0a2c14380930c2e062c4a2849d0bb617742bf884d10aa2d7417fc26b10be1fe417f8563045200120f1c44108ce209475d9185104e241482a8adf084e076c0ef894312b61ee455d41118222318c0f184fba98e49820f1c967022304440f181671129078e088802709f6062c05580d70c2e11040f182bf1c26384433382671275078e013804d08820afc4a591ab08ca14d429e81e31c1e1e6ca5c89590f1e01a41ea8ab6857f009c220925d112208f441282bf249d044627d8617031611042a78ccd198e2d345a8884b08ca46ac29e81111991153e27d818b19e2185c026809308820f7492c802b045621643c8878f023e46ac75d881312b202bc7cb921903321e54143854f103615fc332938310a513ee49084fb02ce22544b1493b92763f22490c18b0156035c4b284fb831630d4631804d088247bc0178799145e3aec057828518fa31e42f68a170a6e320c4908c7a88ff204c02683dd09f613fc0ce82f508fe100a4b3c18b186925962208963004e09bc49d91ee92c7062c9758cc492773df43cd893a92bf1c8c4bf495d8e6e412a07cc36701f1256675d8813041907d63c081f303ea42ea4abc0250d31255630789538c26254638c865c929f04c487448039136435a298c03b1005062e0c5853088ff176c23f481b9d76204c75f84f7050e153c2bf884f1035200e0c591428067033c0198f048f970dd440146699abe0164643420da30a3afc27b84e70746083408d81a30cd21f2a43dc04d10f504460888e0e929b066c62c4923924636f24a5c09310b1252629b8d52928f10a42138741036e14ca4a2d2672355250e7ba90bd216609ca49ec4c9086524ee29a81e292730afc542493788be3f7249ac45f126710d47f9410588be1784321925b020905de7f287a90f263b540bb417f997a05fc6574183898a060a0bbc177186924c62ae892f8bce))) (q (q (ReplayFast.packedGroup 6 0x1a60a980b9057e02347eb84f90056011c8d7806900d608bc1128093008e062c22083dd19ee2d745b08cad23ca47dc9538133104a0a4c409830b243211c49c140d1897e033482c80bf08ba034489082a72889054e05c808d00c2062c9ff8c9c8173054c05c81e3857e023403082bd03162d745b0834e82a7018487c80b901260afc0158047011a062c22083dd03c6341c5b28b69254e47948fb926d104e20941498291045e3aec40991852432046c18587cd0346054c0fa41e381720afc049844107ba477444888251d76204c75f91852432186427f8503236902e605c90f900c102e6046818b017233da08bc54b121102e605c8061011a045c15e80a103162d8c8838cf8822f02340f140b9857e00ac023808d00c20af40c5844107ba47948ee926b1056209441482231082204c3c9921900d2045c05c857f0e9a19541ed8c9d019a22bc17388fb05e20a1419a839b207d15fe8f288271eea00ac935818b19f633c449293f28173018404682bf008e00ac8f288290f2601a4098818b193a02e4066818f288d02e68f28825105621042ec818b07ba32746798cfb208e4de414280b9196d14ce0c5808d19e9144613a8532867b3ae43dd42bf811a062c15f8cf5083230d215fc08d031633d403082bd011a02840c58c3516c60cf2120d225208104de12080370832035450f408d811a04dc0178061293e09bc15f8e730a2239ec51994b9279e3772288c04d08821f1460c8e831bba069c4048da5032e15fa15fd49f04de00bc03086690f0a14443c682bf146652e41e893cf1a46033437d42bf857e358a3c6cc4527fe32323c2c6690a2246ac413879b29721e1415f8d548cd319a415f8d5e8f1703fc7434785988a324c39dd18d18b115fe0b7871c826f023409b8061088215fca4f873b04ce09bc3c290f918fd1e1689c8241083203549eb83d105be0a1475f87a70f36486c6d3457f8afe018239dc467009a00bc048844107ba209442c881305e2510441a472d830e079237dd40127b115fe2bf86b5a1f239d22e6c05918f107ee20c81fa8a67033415083d105c90f1ea318d58840f518c73f408d80c20af4050808d078e527c13382070a66173231aca0d1dc517369968e7a8a6702ac21d83fb09f230644af85198e46179c2308a0d2421081e03083fb040e019420d8f8d1aaa3694066818f03060ebc46f43c7811a0f1ca4f451180b235521e3c26f1d05023604680610ca200bc8d082672639023609b8061293e00bc133826f086a023463f83d1183e306c61085a1078d023606a8241006e1064475808d07e607e403b88f688e7131434c43c7888222449358895229220941d783939d763b1219ec0d5048200dc1e3823a83f7192c15e80a1048200dca0d878a826f018487c8061026e07ec15fc0cd005e49ac111945083f7016415e80a103f62cdc88341fb857a07f402c81f3a8c6320209bc02f088208f41378d56823344c464e40e38e4e463a06dce770a6e39fa030c18b01b6331406d80611c1a0afc29980db1c12518c0178091179611041ee8e0b086e15b4702863501e200f484383f5091e125c63180472692099c45f8e0f0a7a4bf493589f5104e20944f891dd044608bc11281f303f6204c178816d0aea1ad43c093530b9a046423985c50f0a038c1c9872d0f6e0cf45788b070a96144428c81368c6b18d422085370d63474c6c04635805e4794413879b243652e46c193cf1ad916d6048916111810afe06d8533057e234c702453381b6518c7058e09093f15b449742bf9c1244e4705428b884e10b434c40db9002036a0bbc051019214ca07cc183075d036e0bb806103160bfc06d849f01b6062c15f818b186a011c49480f910b6126c64e8f9319ee33cc2b685e70a7621dc67d40db886a062c13580db006e33d45af8b6308323e8c2ae8f7705163272299d4bf047505de0c5817719e90afe9758c3882ef0afc0bb42ff831633e215fd2eb03162d7c5b18c35006e1064145c0c904760ac40d982f282ef062c67a8061051601840c58cf9193a05dc67b428b8316036c678841904d6062c22083dd04e633e464e8b5d0bb23f94049804b0f4e3aec358947e80c30a2c29980611c120bfc15f857f1c150bfe70282ff2262318a17fc02f088215fc705866704ce026c7be87990a6e14f44098e0705fe383a2bfc4412785018629980611a5d14ce400828a88ff09a4a2a43a1897a0474776906285ff4edc7cb428b80c2062c1458cc4857f17cca4a81048517078c89880da83c7062c64e40f988823b54866921880c3018407c81e30516382421a82bf125639ea15fd13f0f323aec8c28197009a43ec74188091bb90a2e17f8e0883c703e4088c18b19e903e615f8061022210d489c80370832405c7d183f303c6122c07c8435125639f207cd4951c1630846d3913f04d2412c89d879901f2377a0f1c419086a00dc1f9848b1f46405c14581e31256381a0f1c44104da10d47d185670aba106401b83f3202e44fc01787a10f3228bc4338ebb0a6a17e42ff91850bae1bf40cb83a1097e116c0f1846f272e14ac031873f0d510e8624585670ade303c609904b1ffe063c09c428b85162f2c5e78d81209647bc137913b0f3203e46db428b8aba0134049861708820f74136913f005e1e843cc8a2f0fc21f4c75d881305e202bc8c28287051613fc20186b5074211fa07ccebb01f1) (ReplayFast.packedGroup 6 0x44e13681128613473431e4297852e437217fc17d211d0ae61d790b0852f25448f5424b88764c7a118c43b0c8a24b20fec64503f907d60bc836302c101862f2893c809f01848d8804e82434ddc0ac41198bce0a5a027c121031630d4125804f03ea178421b8061023208c402691df0be65254090818b088222448f083bd050a15d45b18cf308b645343208cb70e7e226c3fb85a503ee423c656424b846204648d588251d7646140cb804d21f6013c090818b049507d603081f50463013c090806103160fec11880370be652542cd8b6302b2327214bc27921e108c6027812100c2166c0c58437193a33e402c91e5198a20ac11687872722179c2ae827912a90466090818b023230d20fec43b0e2e24b42a4829682330464027823103f90a5e2b8856907ce2b6a118c18b024233c4090818b04620a56a4d8cf284630134090818b046211ac4128ebb230a43ec0cb824b901232da118c43b0a76227467d41fd80c204640fac04d0242062c8ef8cf882b310dc2f0827911a90466090818b03ea0564090818b02310566027812100c2062c448882b0f0e33e4662822d272215744978cf0809f013c0c5812119ed013e030856102b222444138825102620ac3c387cf0242166c0c581fd052e013c14a804d23ee539427b82850d6e15ec15c82ff16361b5c2f6832b046216b419986c5000a30ec133864d04be092ca0542ff80c2056414b829505722244412881309ee15eca7286b7009a47dc1428561104e07f4027882b0f0e1f3c090818b01aa2d7436b82310b5a0ccc362800519f6099c3269406857301840ac856103fa013c09082fe852b04840c58c3503eb016464e404f91222094409882b1082209c7ba84410af24a342ec91df03ea4f8c84594f90c3e013c37f83a50e62228c14a429780c207f409084e683fb224441587870fc21584116826b0b5a0b24445882305990566090818b19ee05640908061031607f467c8cf100c215844488825102620ac3c382bd0242062c1ee8c3516ba2d8402c85ed193a53048f094e50cfa13dc679849d033e140c2bb857b05ea0a5c36b85dd0fb208c440e86c30b5907f6448882b0f0e21044138f75104a158422085790bb2477c9f1903d03ea187ca39868f0dca1d3c184870483eb224441288131056210422085790bb2477c1fe861f0a0251ca0acc12100c2062c67b8cc5045a22442b0826b1116209c4158f750f9e1f843c385f9000a0b342d685dd0d220cb43ae92c0825710ec2f08647054609d409592df12fe52ec351855903e20afa0a4c4371dad0486030885100c204840a481fd07f6110401784d3295a166c15c81590bc2191c0fa94b90f321e6c82a8827084e116c2328697285d07d60fa915d01aa31620accf2708820c2c0ac8de08617309426981a7279e36a406d91d285733c9ca568e892966099c524835f02b2377a0fec14900c204841fd844108fe52b42cd81fd057214cca4f826702520c2c61f42b9a95a11fc0fe802f23ca209c3cd921b29720a9c02c873a854f2e2468981a71a3d0526030812102920a9c1ff41a3852e14fc0d142a79e4e110423f94ad1c1a1784a59826723c2056414290f11b6d05262208061024211fc1ff82a708820f74a56949508fe00bc6318e0d179e34bc8f29133047a209c70382670f3600dc2da921b2972175c6c085b91b6d048603094ad292a166c1fd8121086e052427f85cd0bc20ae401b949f04ce435c8678569073518d61fd830a873725fc32385e1113a0e6c81945cd8b9a3c9c73b45cd8b9a354227fc149088211fc7024149824201840a4834309fd177e21b87170a924d744e691bf0c2115fe7c98f63151114ce64080591ab113fea569495088200bc448823d104e099c3cd809902ce16642cd83fb0e464cb41e892d326be4adc27f80ab1e4e1184612863489ff13fc2998c81187e31ec066891a8a67016406a8d531236356227fcd5b00b2320a0a4c12100c213fc0a443d9891645dc39a87730ef20f6436c44ffa95a5254220847f005e224441388250f363aec04c82a7230a065c40483af09fd0a9e63191311a5d05260908061295a5254220847f005e166c448823d104e099c3cd8099054e052432e44ff979e516c6c042a7925e15c4a7092b08293059c391912f226e0f2c5068493075e2e72090c3ff0882018423f802f295a02442cd83dd07f6224411e8827104a099c3cd8ebb102602640b384ff0c2e052402691e129ca461427b8c7f05e20a141d186b7032e046c2bd82970fae1ebc1e880d505ca0b7c0f0864d1e120484483833911f10526a569495054e059c02c8b9322ba40cc52483af03e207bc1b083591a2e423c0a444ff80c22244a568441104a204c23f81fd251a3a221ffc44100c211fca568e0a87971524a04439b8ab20afa0acc891104e1efc3cd844107ba05b425d87952972000400183bd247a05642bb86e9073e177a19ac5710ad21c2a185c0d503e90b9e15786c6857f0a8c524882d1dc10ae6a5694950b360fec6448b3b054609d421b8647222225fc86b8559113618e4a10932e854f52b40468c4683eb191c151827520662924172855907960f6c775863908b61bd43a341e38ab218ea0aac3b70571054e50684f4817305548c2406180c214ca046c8751f7901ae9598cf080d303348e0406180c2078c0a9406180c243e40a9808d00d2062c67b83ff19e1)) (q (ReplayFast.packedGroup 6 0x10dc8a68db313ba53520acc583029204a422f80310bc20564718864324b600bc2f9949500721a8a0acc4430be652542cd847f0ede2f0c0ac8d7c84af4484a4584b504ad0c3627c845f017a3ab48e481970366072c2858767144e19043ab830c873712dc29b84430556191c31c803f23563eec756839b10490526018814919aa38b401881fd18ce18d469e913f0f323aec22382fd20ae0a1417bc2f71c5d05260fe8031029231a469f8df125b643e471c414983fa00c466a81490cfa37bc0188c671b8638bc69e94d50f323aec2239057050a178487b85e10c8e139a35bc03118cd19f601885e10cfa31a469f8df125b643dc71c467d806200bc33e86a38a6e110c8d58f7d104e099c3cd94b90cce371a33ec02f2356209c414879b0f2652e462c8d1b0466495a0a4c0310bc219f48ae81491be51a3e87c8e3e8cfb00c4017844322ba317c6958df1008214dc31c8df50cce099c7be4669833614dc8d946398ff63b9217bc2f71c6d07f689881fc8c6b4cfc89f458d88ae16341ec42bfa4260afa316c00b0e39183e24889788b5b00bc4f845aba372170c3ba41fda1ea07f2281c16d1b6d0f66323827514921fbc7ef430d8aea16aa140d49b1c5d07f614081fd0cf243f20fec28100620c3470f8be719aa17cca4a8037227207f499683ff1c6e00bc2d6809b0f36209c234833b8a7638ba0fec2310c8a07f42a487170ae20f64533430d850201e489c812a850344e421b82810a06105402b92dd2612416c217857108ee126419d8145061a091ca7945e59e5616e6a798247062612b219dc43726124b7420a805720b615a422b84090d5211dc217803722723c7c0a294f3048e0c4c19d84ac8a07140c0188e1e8a0700c471680310502140c2dc8def0b9b3f6423f45b98be6525401b8b5714e20cea281c2810b0600c428145b582da36ca281cdef0a0644fa2d6c2691bdd160e0188cd4857f1054864907b085e3b22140c07901aa191c01b91390bc2160c92d8281057d160e06a80372272115c15f45038f36209c8d58e2e87ff110c2238d40857f191c21b85e1054609d481990cf12fe0b942ac81f1057e1d9431c43c5845a30e219acf151a390a0e32287191459005641d801484f73f5c19a41838876131431f403984f2488413d4031807217843239357006209fc333418190f628f400190e68073060c141803903020ffa0c1c18101520ffa0c0c5ad009e351428183c50302160c1348183009e0fec2da818905d62fe419a45b5809e39240278dcb2276364a2d6d1310a05160e281949b07890cd601b814503121234249906b09560cd2281c04f0a0637e22bdcba317421a2a2bbcbf928cd140e027913f0f3a1e4c2818c6a8a673d9c8474503845640c2280cf151b6913de0db887c873720840714283809e391c0278df9078a0a0c1cd921b0f3a1e4c0278ed518d50f1689c803087370ffc3f4803084f709e40f190d5099a133c7ab41e382f20f12071c45f032e02dc071850a806300c40278e46806300c402783fb04f6013421b80a10736078c29992e10ae215a42bb85830c8e140c0178501005e191c21b804d0bc2013c2bd87c518ae452c18d878f04ce204c4bf84f70d2e15d415f457b98de15ec6e7458398c20ff49e48db48aef45741fd843725c20284226804f178e31841fe9179004e456c789811e8a7f39243e28dca8a0710dc9708569007a178422d925b073a1cfc847841b14cd0e6e13d804d0126013c1ee81e30a6615dc2c1802d24361e643ce8ebb1d6e3afc142839b0a0637421cdc1e3009e09ec01881810a6615dc2c1921b0f3210dc1cd845b0a7d0e6e75d8ebf050a191c2f083fb0735160e6cc8c4d1ae215ee11993c88aef00c48ae81808a7f486c3cf883b0f3a1e4c0b7804f0a7e452c2f0827f0d2e25fc63b86fd1fdd14fe027914b18dd14ce01886350301140e06e8f550f721e0a0f1c04f03c6034c67145019ba21f1472e44e788b60e6e31d8559225104a613a812884f7013c0f1827f025235120acc03d02b1078e0188181809e37e2018c04f1c8e013c0188e4a82431914477403183c600e40f18121007606042f0827b009a113402783dd050600c46e54283809e364a0f1c12101560af402783fb0506106c0f1428382420ffc01b8283073608b489f87991d763afc14293a509cd13fe12f860f03da45b2273c4370bc2013c1fd8279113a503c867825f0aca1b4c0f6855903e20d843e8855d108a1f2c847898302da2ed21cdc283006e04841ff84370bc2013c1fd8279113a433c369822d227e1e6475d8ebf050a097c2b290f103da15643e8855d0f96260c0b7816d1ae10a0e13483fe83c7035c2734121809e392c0278d45073617cc1418121009e0fec0f184fe82430fec487812083c7117c2f08267056a078c96f439b809e392c0278d4500c617cc14183fb0736048601b812089ff4404635439b84f2013c1fd806304d213fc2f0839a89ff440459944e784920ff4475449d870a4eb2074c0e901ce1342141c283009e3512240d17908650a0e141804f0f4a33aa1fec3fd090231c2141c28307fd12061fe822d18c10cce011848101dd0a0e1fd8283066510fe00e815c87ff013c67143fd845608cc6ff43bd845630c21cdc88d00360562199c43f0c7e178422f82b50c5a4ddc446858321e2007c2ac86750ce2134481185210c810c2e18e8f291ea5) (ReplayFast.packedGroup 6 0x130426185f3292a4d6422b85e104ce45dc506910309ca162c46e801b0ab5060e0fe8009020a04849ac85f3292a038c21d863f098613041de8cf5049212d402e84430bc245dc1188cc519f60eac29d882b104a1f843c3882105920a14186412b89f21632090c105052a0022082c00900620414090812b0bc2190c221802b2916199c38b82671efa14ec71b412b80620024082828082430414004843b006204ac2218121030618fc117847f25b634aa0c1c5f3292a520423f826717861c8c506412b820a00240fe80310256060c117949b1a8249a46f9422f9bea05646a14183887617cca4a80310c7e060ca4d84b5098613046e28be91be638fc8bb913f1f5e44549708799050a00fc6c68eb721fe3ab2095c105001204862f994950255041600485f3292a178422b8129020a08bc155844308ae10ec2f994950bc20484a40847f04ce10cc39192db16f62832090c4a10726048487e439397222f640acc0412229048626084c30be652542f081210982130c221802b1f9205647be8799046214ec75d8d6707de37a2155c6430b0e22f47a985e10c86496c21d843321a2215c118422f801204a40828457087617cca4a85e10866526c26184c1045e09a45ea8120845f3e7ca40410580120414221843b0c7e130426185f3292a4d642f08121290105662f9949522ed0416004843b0c7e130426185f3292a4d642f081050243099c8bb941c820b002409485f3292a0414a4d86cb12620482094d49b0b1904868879112808720941c9926c80733de4a6a400983fa00e463c815925b60024090844308fe00e47028039008604a20acc03902b204a2090c0390252048496d8159aa0a39ca090c0391ce235449c581288087038c6a84039801207f402180390242166c0ac80d7049230fc631822d05fa23bc3228c82844b11fc631415980720024094845703fa191c112822f096e14dc2f0802f2356209c412879b02b252e404c819702ce4c5462c429b98b20a0e0b689f0845f191c11782830a7a504c6414283805e10f4413879b2972316421b914c845f178421b822f0d2e322a117c02f087a209c3cd915d2972316a112c039008607f461f41218072010c004812903fa048461f82ab08ae31f42c388bd18c60bf463d873919050486094803903fa4f1463e4039808600240fe8039044a035c96d823303fa166c124822f0a7a04846ad422f8cfa34ba112c03925b600e400480430252089429e86471292504c6ad4225886e115c2f0864724b600bc2f99495044a52e404d826721ae120468f4225886e115c2f0864724b608cc2f994950f3a1e7c3c9883b1dca0034112826712fe435c37e848126c2347a112c7d10aba09fc86b40398012010c09484570bc20a0c2218537044a4194321828524b64f1401c90571d7630b201cc02f0be652542328f7d104e09a43cd94b900723462112c2830a6e0024021802f025208946aa86651c11089622b85e10c8e0af46aa84b70a6e110c01786170ede46ac53a882510523aec0ac8793294e06740cf9257045e08943ea42838012010c09481fd0506035c14d95050a6a00bc6aa844700823824115913f04d21e843cc879d0fc23aec3c982cd20c2253c033429b808607f414180d7001204a4a8282491aaa39ec704822b05fa23b42a38e86850704a4141853d2a0a0a8c23642838252010c00493c5057a185c6aa802f088e0104507843d104e2094414879b1d761e4ca5c80ad015e495c08a83a3044a068a021c009025207f4141804305360aae31a8c628537017415e92151f75010e14184b70a6e110c0948009005e07f430b84e7055611fc11986390736119402180450492209c414879b0f2652e4a3582b50156482480381cd039606a45048a2717562ebc19b829a89cf110c02e84570b0e22f42088727093647f2155c12900120a0c07182b5200e06a429b8443005e3df42328269104e53746dd4283825207f4141938b18f50a0e14181290012038c155938b056a14f40fe9209200e41940e081a904921b2c74d84e71bc90aae094938b0252002414180e3056a07f4904900720ca07340e081a904921b2c6f2816d12f50a0e004812903fa166c14180e304920aac1428faf18c50aae07182ab2412401ca8a81c1035231946458c5b045a139e322816d12f90aae9c58c65045a3ebc1429209200e07340e081a912f605b462d42838252002415a8233200e54540cb81a91bb6095e0b684bb0f79038e02e8fbc801333c409482570012532467a40098292095c09481fd0b3608cc14182490556110c29b863923560024005800f104e20ac41287bf24761e1c41082b5096e017422b9209200e44348e48a09032e038c65b815b0a16139c2b545218936141a273c64500ba115c2f09209200e47241868197039618142858a2705ef1d4c52142ab84ae04a49c58cf28507115c2f0864705560e6c803863d224214846794257829204a412b950519e9095e96d8c9c82b3111c75d88210eda49920a4c1fd186904a609480311c5904a60a48583025200c40ac828304ae14f415a82f684af00bc22f803109ce19f432185e11be610dc12b914d0b69139e018867d1be90a0e0ac858303fa052409486b708be00c411984e70a7a0a0c1348faf08fe444c142841d007e44349cd8ead1b8a065c351c16d0f790a0e6f982831c1d139e273867d93ba44fa273c0311be6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x484c20b86471cfe0a3c679913f0ee20b743d0855d0446210405385ce8c8f35746508d65088a25245114645809e37ca311c26b1aa630341aa8e7e8c17082c724458d851e4c5a2abc459082628dc755805d081a16144ed832503223c7a2a6cfa32426132625092dc874f4034908420b809e38ba024c26d0bb20a3c229877105ba3b647cd8fe522fe4a94310820b0a9a01241d387f0871f115c1bfc0251fb90de63d6819486d74dcc79143318ac208b4017826b1e461f447d78799002207b41428eb71f9e0d441af913d1b9d0c46a1c8e4a858b10dc577935483f30c440fc8723029107e6004874d06223d440fc80090a762be43958e0d12121ca41624301aa422a6c8cf42c58e9a0c043b58ed1069a09e41624319886e4c24250952286032bd42c1837f06f20dac0e581d913822a7c55789f912c203cc198869106010c461c784c90a7617cca4a84370e9a002418c818f06220eac35d874921c2291c9c0830f0c160e2ca2d8f36899314ec3a680090a960c621d5cb1303be0ef218cc74d15ee0c641d5874f1e1a2bd21c7c5e729150c4621b874d00124ba477b869b0db61b4c520862b071e0fc418983110cea005c20d84ad0aae104218cc74d15f24e047a8831887571d341d5831989921c3a12ec31921b507e687c80090c4610dc3a6827f04ba14ec2c6854b07a209fc3a682811e763d1c0fc4643a1f23a12290ca470e861bcc219450d88b2017439584430a76209429091cb10420a142ba90070a1a104231fd34b097a3732290c45900ba14ec227872b105620948e58841104215d482384110846148231ec0c90e924b0c0d9952e8c6b1e6475b86c88c471d343919357031e09fc1e8935f148e4464589460787de210c8b746059452292c52641f994ca2a7c0fc8a3e8bc3035c2dac24907fa23ba1c9c43700120e4c58980d70e92291c3a1831d061e182c34086f321be091c8908461082a53cc75293e68b1b10dc13f931a8677013c19d45838502160c3b087591621160e1408ad30eaa2b3a2bdc3af1b31086e0bc821a82c305e40b0456b907a107425c455b95762ba43ab8aec89931d243a1830f0ce21b521c7c42729fd05ae0b5846d075e362a106c4c90419064e1c7819285731aec15c43258d7e1aa218cc31906491106263915687ff11041ff450b88a220ba27fc4450c4512560498a1885a30cdc1684483886a120a0c9c193092913ee00494ea8427130410944e78826271a107c055041d12861f386de832b024c0ca432586460c92236c16b02da0ebc6b742c1858224e451344659bda14ec6f9416b99ae32a40b58cb2887b07540ef84f287b3115c02b8125085e3ae4045439b95ea0e6c57b42c5958629941628a3e877b244c48b874f12290eae57c8af70ea62b0a1cdc74f15f10e4e48a89130eba23ea118c42f04610d0ea5b8022861b14d40f242c3935e25f4161898e843f240410f88ff11f90bde4d694d115f61d4c56241258d7e049209dc94114aa29ac531869102750ae63528f3885571ce42a3877a85032be457a8757158508c6998805f20b507f638f868a801314c400441839c1e14f47024105836e1d0429640f5a5223b92018c3b723e5002600480311c3e0024671810501ea00240fe93c501ae060c1348df88307190c13c88f482931d342a54105a99203d600480f5020a2d645ad872321fa04a613c8a0c820b03d400481fd06861c8c1fe8249020a035c87e812904d22f1c090410581ea1c8c21d93590c7e0414090c267244e2832082c02f013607f400480f509420d0c1fe8dcb0f421f846fc9491087618fc26084c3096a4d6402e87230012516c16482852412401c0cb81cd0cc6225c61784fd092215ea07ac0f50012338a07ac1fd020a092400483fd01ea035c6fc8269025103d621b81fd020a092400483fd030603d46388c6d0462315c0b68c6100ba115c09086451f5e31dc1429209200e54540e681c1029231ba090c1211f5d08c60fe8009020a0ff41248437030603d46308c7108ae08941428fae830701742f0826704d2535c6fd8e0f1f2a0ad487890232a2a36d40e681c11bfa05b40a4c53912f503d60048e470306052421b863f096a07f4082824900120ff422b8df9046219147d78eef050a48248039515032e06cc0e681c10ece0a0435180f51bae27fc522860705ed0a066e78e6302da25ec3ac8980846310dc2f082b5045f09e427f422580ba44320c1c05d08ae3e620a4c0091c9504ae779812192fa0a1487141058012338c00481fd18d6115c2f0864724b60af4050810504ce048421b8802824310dca6b83d8820b00247258437005e026c3ce87930466191c772800d284a1f42004c1fd006204146338009020a0522004c457001217cca4a85e105560482094c27911c90486004810503fa04840948183293604aa0c1c443044904ae63284fb188504a60948008824300242508105087607f49ac863f01c6526c25a84c30982048422185f3292a11fc8bb823120d6383c625853b057104869ac85f3292a319462d8c8d1f5e0a148039177032e41ac7b28c50820b00c40828cd5001217cca4a85e108ae0aac090844300121284082802b03fa060c09583bd045e2d1ca948b4a845f110c250802b0be6525411782810a763314494829580823272095c12102560022140cca32a5232fa117c2310ae215a47ff90fc8307060c004843b0c7e) (ReplayFast.packedGroup 6 0x864039847700ea453a039cea50b7101560198055089e01cc03e86da810b152438d840080fb02040428e4a80e7015401b844f07ce0f94039808300fe2284725407380e644dc728407380ea12ac03e808b256e1a7436c83490ae60c4c0438ce300ea09ac0178e4b114215740398f23209a1e84077886706be05e49cf85fe8117168c13580a71c9603dc045810d20f20f4c842808701ca03a438286ab06060e0c1bb836d0ae61b047fc900f055e1182045c26b1c9603dc0458ce281ef08b4502408b814e09ac7258691226222840178e1f1c9615741358f231c8e1e843cc88671d763adc2ff86fd01161aac1b683810ae63fe42a88285130e3afc0b78d10811739441ea877d03ae0e2c1af86c880fb02040458e51226e01f4671408b810e1aac19f8573048e15542a9813a810f061c085407d8b86088c1358065257203dc7238d9300fa05bc1c284b280fb39441ea8ef511f62454411891280eb19d4a814055806e113c043914f1e0201d402a92ad02010156045891900aa01f42ca86850ce653f408092b7035504069238e4a80fb0cbc7254075889e00dc0438f85084e3c0428b826b014e04040a2807500fa3b2491b82150a7d040622780371e36029c043914f1f0a109c05e84851e0209ac6718e47096e392c4358f5b042a53f4123833f068a50a46e58f81030e0bba043c44f03b219cc2a8808702023bec1884101889e021c67181d90aa2157401b86c312320c4495b8ef702023e342a4843504d600bc79187a10f32219c75b85ff0dfa4c8c36441018aa219cc3428037020253f40d5cf83020d040601b86c31a8a145c1f984271c3e338c0178f230f421e643f088411d76473c36a4087806e021c21a83f3089e3c6c08086991ca1040627184e50355021e0ec8551089e145c01b80a7010e0514a7e83f3084e1a8a043c44f006e07642aa86850b46145c043848507da53f467182b302020cfc107824685671b0c13580a7285218fc38284d11b960f540c3843308c20acc86282ef861a13747234087806e113c78d81d90d0a12ac2aa851707e60bbc043833f048e04ee10886c6810f03c41358065010e042c1c2813a85df157413592b9010e338c37e802f06d5076622785a30a2e00dc3e3857322ca109c21a86ab0d3a021c177831124ee18d4185839d03b2076c3be874685df0bbc1884087884e029c11187db0d46021a07bca611282295407b813a8d4709ac0a2807500fa48dc29fc63b0d21021e0d5808719c506ae2008e50810f00bc21380bd0a960f543ba81ab02f2075c0438d45007e14fc35141ab8716094ca8b40bd80a2032491b80bc82c306ac1ad816085df0bbc7ad8fb28e0b33bc7158e5b1a9e06046eb46f584920ff451f46e588724b7498482bf09411b6e7258561201518d679487db2a65155e01d92950aad113e0c58ce304d61b6c20980a70c6a113c21a86f50dca1c1237ad05f0f422104433841313b63e3ca778e4f08b24d642739211082652ac2c2857500ba459c9c3855d050a20c487191c90b39113e22786f48e0b417c37dc7991d761e8442087e10da91bd682f87991d761e8442087e108261b5447086bf29de17ac8338285223a3512227d05f0f3220843d0884110ce104c4ed94ab1f1e126c2ba844f1c9d187e7958106889f017422c844f0bb249049c3861f0dfa0a143939007044a12bc8e481970c7e1de4a1785088c6b18d463546e59022174ca6d46df8dfa4c8a36dc63519c631ac70f802720be08ac0238f4e8c6b00cc31a46c380a20324043401180221f4231ac6c30dae18d467146d788321a6ca7986d71e560bec9f384270b623e8a36bc03725ba0fdc21390811f611b565f98bf71a8a0124727469b80ae10642e185bd15ce3e8a31ac6c3242609ac20c863505f64f9c2138fa30a9a157498794f303b607640178f230f42219c8b385ff1d8239ba31ac6c324261a6c01b84191e7e1b540a28f2b1d4a00bc96e83f708fa109ca7181c5039e3c8c0af86348dab1b0c909869b006e1da411186c59a8a4be472746c38d86338a35bc285032e1ada361c0a70d36351470f913f009a1e6475d8fe51d7e461487d8e4f050a065c6e586b78bda1b72354c1970db906060b681808d4710ac2138d471dea0b74142863b1cb11a6e20c80c912091a467238ce31c3e393c6c984b701223e843cc90888c6701dc319808a814f39f40c580a71c9239eca568cf28d03111c3358faf227e199429a82850f3200340f6825f04ca3aec0568371032e0da40f24667809e52b466c466584da08b48f143259e56453a053ce07014e392402783251d3e3904305c54902050c96724804f014e0c9481b860b1c5d0c9672480a7064a013c7178d5319e619ac29a8e81020710d4081869907aa4f4c27343259c92029c02784351c5e104c9ac89db29de139c34c8e80814f39f40538e49064a082c305c4131d56157451b86230ba7104c2c3845721b20b5a192d4a9041600ec20992951d5628dc4ed85671e3e0c92053ce7d0c16392405386650826354c679864704da39fc2c3845710220b5c92a8409007e53bc2f585b320ce0a1415794870da2174a332c45900ba3e3c6798e7f0bb211141368a231ce231ec013905f04563eac3d087991dea13644338407050a438c45a40a79cfa3924053860a8c8f0b74111828f04da1dc42ae85cf0aea4c5c43688730f361eb47fb40a78d06)) (q (ReplayFast.packedGroup 6 0x27472782dd04464f3c1d783b7174236542419136876f0514a79438fa2660e3c6a24397835a05e40f3438f813a05bc0b693cf1ae237540a282dd044653ca162c69b1e350a668998299058a0cd46a342c587aa151c1628335886a150a162ce59072e388204ec26d22661bec04e40498f323aec3d088410fc2012214cd133058a0a640b7816d066a3442162c3d50a8e0a640b693cf1baa0e5c6e042998a8e44cc9e7826d013a0f541c782c50532065c0a2872c809338a45ef8be300910aae05e87390a8e0edc90983d5055641fc90787151df653ca1dbce4d076e0e7470f43b7a26635121abc14506ad0e7639c8547089a17b423786e2872f0a3c2ec804d1fca49fc3d387271eea28043bc42efa79e375a14cc2ef0716486c3cc8ebb05320e3e3d0884110ce1e6404892410dfa1de43938f9b1a760ec468e438b805a02447358e291a9a3754136809f07ba113425d8139268a1e62177cd711b3a361c6888d9b09760f7418842c59c5207646a642999a963f947134139a1121e6475d802d012238a46a68dd507ba013409c41d19c1e39b47158cef1a9e375c13683dd012200b4844804d0f323aec09cd1cd0fc902f604290f5010a002405e8139063204ac06781cf19f504e605e8247017a338a095c145053102f601b8085227200242f981d1292a04ac1778e0f0a921c5c4e682c50926122c24891bd21da0f9c2b491771ffe04e477180bd08c2073c18c42efa272002417786830632073c7438e8d2a02356a177c5f3292a013c1778e3686ef013c71a424f809e38c2095c1d1010a10dc004812b049e033c43086451bde02441ee8e0506ee360425b853702de209c01684df0f36475a127c0850012051414c81d1025637bc02781d08257013c095824f019e38ba127c04f0012051414c8e2e8257013c221824f019e04ac23488270f360e06716921b1b11093e221804f0012051414c812b1445073e33c84372272152438b912f087a073c75094f283a30e0412740bd81921b0c0e880bc870339445fa82ee849f093c6fc40cf886e00dc89c841525ba4c242b880cf0931093e1278085086e00dc89c80091c9e392c17a8d450d06032470f857912220de693b859129fa0fe2191c02f0e5d0a6621b9139082a4b7498494f300ae123c2b48ea7081e0a6419185e4849f051404291390012393c72582f51a8a1a0c06490251c3e093c97b42f5a2720bd21bbce051c1a14dc892436da85e045a19fc44728590bd61478faf1c9506360268269045a06320ecd19301390216042804b1c1502160c5804b010a3312053c6f90715021617a804b1c1e029c38d83d50a921de40429137031e10d40818699255a130c4ab93ca814f0bd40ec833f014e012c702836d0a6e0ddc7c794751c190ddea568e0886db318c013853709c234ba19ed2db1c110bd619f804b06910766053833f0096383c0ec8cc485e7013c66041d981420764177d137010a1a7c1ea871b0d82063c2a4843514564c8c04592ad0e4102f602886c3017a022491b8ecb08be0bcc18e81c90e950766177834900e6432402b8415006e484c2a6842703b2102a177c2ef1c0a14dc22186b085df03241ea8145030e0d2403992130dae0bbc17a833d0a6a153c698436b8a9e346219ec5371a5e36dc706911728fd0bd60a282f4841f061c0a280e727763b6c912820f2082413c19e401184de00448fd4357830e07aa1aac6bd081d0d260278dee867f012c6fc43338fc2210475d8048865f09b48cd405f80be1032192c1451b250c461bc8fe4861b354473b8c051812012202ac04f1c65012e0c5804b19ee0154053844308fd0c2e9878fb085eb0f540c382ef039a4c32177c77b21ca0edc0f242db8cde19ea159c04f1c590abe027812b8a6e38b2025c18b0095029696d8e728077017422c803b0872031405294a91e0e48247b58255035e0944199843281ef44fc3d0886704da08b47d78561059a17fc41185a68097029c02a80f7009604ac123c04f19a9012e135804a83b3538c192404b80e6484c095868303b2110c234882b104a1f844208b5d193a33e41ab804a83b3105429b8b5d193a33c413584351e024b742ae80730ba606ae1aa8cf88257110c16d410f8d023a4a07bc0f719f6015407b80a70256320a080c5eb0b6503de02a80a7020230d40278cd501ee104c305844319e209ac1158537096e46ac41588250fc2208416482850356035c64e88b1115e0bd408785d720cd06ae4ed92f3200d03de61a80f70886119c41388290f9e1e4c67a813b84d600ac2b092e71dc904060278101025604ec2a4810318cd0406027812b027610d46338c7d0dce040209dc443021a288a095c443004e2942087ccf119f21764a2b410d8a6e31e2080c38f190103de11583c4819f015c23d84770d1a008a045c549031e0f540429137255a07aa043c42725b9015602a8e4c80fb3cfc30f810e80ab062c03e844f00aa0ff4124826b0bc2021c269818f12fa022c0678ce300ba11641fe82491dde3bcc2da8285072e401c8e481c50dea24fc19b83bf101a211c2a040cf886a31dc6198699226e131424993ea811710d47348ce90d3244dc26284930af5021e1358e4b1c8e31ac67185e100ba11641fe82491de604ac142816d044a372a03ec44f00aa0ff4124841b14710156227807300a901d606786e480e7105402b80372782109c2058fb11e7e) (ReplayFast.packedGroup 6 0x9b401b802f227e285c52b87a110ce03dc21a814100ae1a0c20a93092782157490991670556188a0a0c435009e05042ae85611f4638c20a0d13f0f42219c027826d22ce2afc2fc8a230bae0cec8f88e3481ef00bc50b804f1c5a1a0c0a08415242603da0a0d13f0f323aec3d088410fc200bc50b830c81ef00bc50b93c1084e49e42ba913f0f421e1c3f080f71ce5041e2238443194103ce0278273088e3262058cce301e6106408384151c8e0504041818f028a0c9470f81c712fa0ebc9c780b0828303cc04081071c8e063c20c841504d600dc3a68e1f1c96071c2b0814103922374058913322623924727863d02e62c32058c02f1a8a1b14791844d0bda53043cc8ebb1d6e02c20e4cd93005e063c1f3849113920b2c9c783ae82830f745fc8bf5031e024401b93431fae124c24681410212372c724936d068e008425e8449060a1fd480682e71c9d071e1168e4a81e7041c040829919c603c401b874d1c8e10d40c783f3136e0ebc94f84c5279e21bc00e8633153203cc4ad82d50392071c2ad803109e507760c78037086a0fcc2458f010ace28ac825929d03b607741ae823a85972fe45fa848b1a8a3c8c3b887a10f32393c4338ebb1d6e400c8098abf01610a660838e471f1a364a083c26b0102041c14c8107010209ac0878ce28533106467190890f42392c43385612179043e0e79089090a1e848a788670aba42f2083c3250102364c38084d304d600dc3a68187021e041c20a870104d6061c6718dcb053205b40649300820f00dc3a68a5f15d60df41c181070216246424b87250dd6148c2ad42c5806e0b12114c701005e44fc7d587a10f3e108c433883b09b608a485e42999a8a387c6e5844d005e05b400184bb13a626140cb883d0a6a12720ebcd57088e288c2238417242614ec7448e7d04d244fc14784550f4249e43f088410aea0b2c3ac862483a7077c56841cf82de1c04844859f0f3e108c9f440b18d921314058886e821f061c78a80e702fa50bc2a5889f0e4a2bda058c19706be02c414282ec817b274c0eb8af6810300cc04080bd021e073c67d80092266356c7078e8d24c20a3c134948e839f020405e810f0012073c1a480bd021e00240e981cf886e073c98441d38102013c66a8081021e002402781d31c69073e22a83191f62073c98783b7019d086602791331c6a34f4a808e3083a7531c8f2410f8432382c10c810f010202f46628e0f069211545e58057024a0a6420a81d32552115402b8415081612a40928fb117960de470686e71c1108660878081017a0864a4a8cf700aa3a2c22a841500ae102c2548fb103a60494899829925520de46ab8e892a023a0a10cc081021e02f410c824719f60f1420a81d308aa4aa402b840b09523ec4092803716be0de41a142198102043c05e91330432356c05e8081021e086417584551f62015c0928415081612a40e992a922662e1c1bc8299006e0d0e03f81d885d7013c8998d3c843308641c7841500ae00dc17584551d1a4f3c1ca42eb871e11547d88575009e01946d593f1065e1e843f0878701ed086601b82eb00ae115420a8fb10aea08641a1832f0f4221041e2858d05550de62c482431d7253ca155c455024a308c1558e768687015c22a8125082a00dc1e2837917520d0a1bcc26d06f10d0e1558dac843311547d88575077e486c3d08841078a163422a841500ae102c25184a91f62151c01b8c2300fe0f54a5b81d904320d0a1e2c05708aa049401b8fa905310efe02b8455024a105401b8ba5053201fc6d483958c8e07621bcc28f29190bae136804f05d636221a1c58504290bae01693d0842b4f4ca37410f810202f40878e0f028a151c1ea818703ca06dc0d893d317960de41a4410f828a020405e91331fae0d0c02782151c7a3a546818d6100ae53cc11182dd1d2e20442f6810e842b3a2c0c382eb028a0e3c02b8455082a3ec4a79812508160854254839719f644cc6ad826d030e3c540a28447072a079429a8a22872f0f3c1e48328872b111c0cb80031bc50e3e0278e3686870d0c02781450a8e061c1ea81e5036e06c49e98fd705d60de47164343828a151c0c383d503ca06dc0d893d305d60d0c1bc8054868705142a3818707aa07940db81b1032e4f4c1758f1522660d0c1bcc05708aa1054a798887081614949074343809e3354027826d0685000e0b691fb000618b21a1cdc302da47ec001800b1a7a0bbe223871c83b3102c93e8342813b15845824081806637e4671809d017a4cb4040809d017a076472d816d05dd07660b385470e320f543be913910e1020604e80bd265a394404e80bd2266151c38c83d50efa020489c807f256e372c0048437227200dc06783791c8e44e400481d91a9a34ec6888d49243615e43cc8acd154a2c2c75b832d072a3d520ecc0091c9e492c1c74081817a027438c854707aa1de439e8009226605140c3835703ca065c292852703b2015c205841101024aac16141d99c3e351413481d8871f44e47f295011c49052e0b7816d0a0235fa04ec09d1bf101fe1ea854725fe06b41cb93b300fe052a14cc547082a0a6421781451d72074c27b40b9889a01340a2818703ca065c05c80030e39027604e8ce2855710d424183f28533484c39c80570a8e1054a79905b085e483c25483cc813b394472680bd2266351405e82ab05320e3c02b8455024a))) (q (q (ReplayFast.packedGroup 6 0x1cc85a826f0a8e11d419a94cb1d6636d46fd8197083e000a008c0750162004432c8719086e001405c932d07961a642a482d50cf2364c7148be51a76388c6e583af02420a3c3e140b980ea004432c800504fa38a471295011a75004603a80b101ee02e40be80df00ea02c439c84750a8e0024002822d01b234ec6a58d471a3a4f042b094cb032e004206cc0df0bda116c03a80b10e7211d42a38009000a0f5401b80631f5e0a1427d923f01d206dc06c8e2100ae105482d858b07b2128c38482fc81b3065c89f87991d6e01d47d78285001200cc14c806301ce107420f8eb31c4e374c20a82bf0462431c06c81c1244a366a074c7390a8e00dc43f94cb0a5a131c9e0812700a62972073d13f0f323aec00180ad1ba6003433240df88b601d405887390a8e002400283d5006e018c7128bff00ae105482d93c11f62128c214858b09ee1c2417e83d8817300240028075016213e40398e251a7603dc7138eb30bae00bc7108faf0cca0a1400681ed0f8a09941af8dc0800b00cc6718df9017244cc064807501620f540028659086e1c6406f818f051644dc34c85491faa124426181eb23b6536206fce4701be01d405880050cb21c6421b85e704f2184c2ae8dcb02da393c7258579045a0c8c2d4883f0f3902e66fc80e700ea001432c80b9265a392205cc0750162001432c8719086e04a405c8d471a3a05b46a48d4d0af20fec116802f04d20c8c2f382790f42184c3e9855d24ee080c50181ed038d02e603a80050cb204a405883fb017209cc1348e591b3a179c09c40b98e3210dc1fd83d5006e372c723816d097602e42f382790a8e03a448f412981ce01d4058807f01be37f2073cdf901ce01d40588063000a196421b8719030244dc34c8dcb0926364c1d780dd10f62e14094418180ea02c400286590e32039c1ea81811a8e39640c68e54830313e431f843707f6118401b85e704f24484309927701d206046a48d1d1a2235342bc822d04d20474501835114d10606017804d0f8a09cc6ea40e9828a061c1c6836109a203a423c8108800b01d4058800501ef10d44ab40e79bf2037e03a80b101be05e41ea80050cb21c6413c936481bf10d42394005a26201d4058818101ce112427c800904d2085c31f80f7000a352c6a38b7f17064f8468e8d110ac20c8c08e90631c861e843d1839f0dd20d4c2ed886701be1ffc2ff87031009001627c863f005e09a4224809107ba013489f87a10f321e8c43387e10fa63aec3f982f121f6461475f822d1b9a374c5d98d71033e067414382cd01be15842ed85dd0bfe00143818ec6842f3514104d13f0f323aec8c286b71d7d039e03a80b101ce06060be80091c9a0e746a2417d8012397c72e83311ca5039e073826902ef391c6a281811b9503de6a48e551ba2066c00140e7830e01d40a2803700c605f40739085244a227c76d848f0aee03dc0f8820881ef2fe42bb82172505022607b80890b823e8c1fb842705b605da173c04f19ad050e89c9213028509f6067812b886e4c242b4814529e60bd40954143882a00dc03a80630cb2196c17394f30286021c35e85af06f24c241fb842708520bec9548f2a810f105402b8fb127ce09f4043430b88aa45d217ec2c50eed0bd622a8ea71f610b9e2dd85c11f62109c98442d589264ec2079c04f19c203cc66e41d183a2367a165c4451a710ade221833e8557487488f4081810244fa14cc26b04d233aa0fcc02106dd075e22391ab096e125441241c984da020404d40f780a2032401a8145254102c632f80090cb902063d083330f3101d60e480b103f24c94040874d039202c489c81f901ee19e400483190d0601d439181d683f307240588437261200240678145025653cc22a830a83af10dc3a6843d072507260e483491bf2072605881d7039244cc04081f92266082a0e4c1c903ae08be0278d3c839302c4004808103ae43d4509804f22720724117950119a908be0278e3905fa336a0e4c04f0392337a0ebc0b12272075c01b80810e9a290411780091a8a0324899863d0e460ef20ebc22f016202043a6829903ae43d464d41d78e9a0a6489c843703ad0a66064913306d9075e0eb8d48845f02c487a8ce322720bd41174273a98a3f92117c437001233b473381d784d208b47d782850bce08ba0e4c2fd1c75071e2f38279228d02c60588e0b016202040e481c704e610d434180752782075c67b4273810202c40e48273038d03de20a80f684e701d467b86831aae19ac11dc53d1ce9074e29e853b1d2107260e380b100a9071e0588e4c8357074c57b40f79dfa03da08bc74d0a960eac22a8515081503de16294f2816300cc0588cc5022e10d405880f72612157413793c1242647bc3d0886722ce383207bc0f701620d2208bc0b1198a03dc05880810e9a060c08b868304de00bc5128d310e0205ce017826f23de3f147bd414184de00bc8f78a250f3634c499a8d32822f03dc05882f301ee02c4040874d030609bc0178a2501021d340c1804f1a560324899811681ef37e4058c0b101ee05040b9826b086a4c242ae86832782484c5ae81ab193905ce07b82470161050607b80b101020504341826b19e2105413984471939050613580f7016202040a0841904d6013c66b8cdb271a158485f8826828303dc058808101e700dc0278cd716aa2d5c03780f3056e337a07bc0b10102) (ReplayFast.packedGroup 6 0x9c020844724c249444138825229249b43cd8ebb044e535405683a3022a068a06cd0a702024b6c05080d9048e03ce22b8413081203ca073d05d01cd040602790a701424b6c67a8cd501fb192c22d841305ae161c20484a9094617ac31b8f530e7e3a8c82585ce819f193407d4089a14e02246ac80a1193a52b4067804f01ef355469e8b8901e7192c20982a90201033e0678027009e35546898d3d17120aa478a8d5b1a3e05b406f40cf804e013c0b780df1aaa033c69e40e7a11e042206fc53d0e0215aa06ccb6b16de0d3a067cb890552356a05cc0091c6502266ac80818012355a03ac16508621b72039d34d23524492029c6f908650126a4482790bce04641af8263004207bc0f882bb07520c8418783b308964f34214871f2886184a019c74d00231924042400380ea018c00191390832050c00284351e0215bc2b385bf0022196c019834900ea000c0a180052272018c21a84191e0215bc2b385bf0022196c6fc803380c610d420c8f010ace00dc1f9848b00a644c42b785bf0022063c019804907fe01cc511824680e7013c29a833b17e228aa029c18f097e3dfc2a2845b1f824a72024c419006e10d41f9848b1e02159c2b7806300a62f940244053883200dc21a83f309163c042b3856f0066018c0298b5b00933ffc94e804880a7014c039407f80ee0772039d1391c99014e20c802f227200cc14c9131006e10d41f9848b1e02159c2b7855d00c6026c3d088670bfe1bf40398b8500a501ce89c803305321064780855d005e026c3d088670bf2175c2ff86fd0f323aec0268ebf230a0a140cb807317f643ec36e8bb480e7106401b843507e6122c78085670ade018c029cfff00931a2c7ee83611f0e53c2008c3d50e361a642a487770d763ffa002c003002200140a18033048d00460198ce3000b0014008800302860d22008c005002244cc0018143083244e401b80751bda38046fd8d2d005e09bc1ee814b013e1e843cf87a310ce20ec02487011c1e192403f8e031b6a12ec0ca40498bfe17ec2ae84231fd20fda002c005000600440a1804f01bd001600280030286387a002c003227202440089133083200cc03a829900920014024800322720044899814300ea44fc3cc8ebb1fca014c32d8e591b3a01fc0b7838a80a7000c89c8049227e1e6475d8ebf050a1e743d88eb70f42219c017804d00660a641ee80910022106401b80531cae36549e783af1b9a03743c181ed1f9e0d4483b84230bf21574a3880fc80a701d400186492272393489980030286106489c8033006e014c2ae8fa307ee10ac24293cf03a2073c6c94053a17a17e42eb93cf03a1012600891331a8a00440248187028a000c20c9139006e01d4031865b00e60f542a381e5036206dc121924912324892024c0750006004422d8187028a106401b806317f20834024856f0b822464084848f07da4012024c003083200dc1fb848f1f4610ac03a801108b61134026913900660a640318049044616ec3ee82850c821cfc2994049830e051401b8fb31232014c9128947249100166a58d47000a3444324807f2112353468e83b10f31004600181430066012404482f30112000c89c80330092050c00880750102013c05c40898006050c008886100920d240278a23055e38ba024c0030286004403a8081227200cc0248cc319d6334c6728ce7193633b41ee84b70621012603a8003227200440408143012201246f68e011bf6380c6fe85d9005e09bc97192448103106401b8063019201440444049800644e400881430092351489f8799049a1e6475d87a110821f8436a8e6a8093389c69d8049227d01ce3578c0318022c6404040118066033c66280cf002201d400186490286106489c803300e5033e0019131028600441ff80750c9250bc5118348802300cc6718075000619248988143083244e46fc80330532033c002801104120362067c063019e387c06cc1771c91033e5fc820e8173336466b8c9919ba075c66f4073809e337413580f28023389c7108e231c5614e411440059a22352c6a3810f1a9d000e03a806301620f540398003086a063c38d869901d20042001c073000a000c0198247019e004603a8033000600140588011048d01ce0c3814500ea02c41ea80730a8e079405c8057082a1154a79840b058a14943bb87190023004432c4073817201cc004812a8173000c0198247000b000c03a80b101ce001405c8348800b01d406c80e7000a196400180cf0691036603a80050cb204ac06c80e780ea02c400286590e3210dc1ea806301ce063c34c854905aa03a613c892f141a0e4418a8f3681cf01d4002865904fa000c002821900060014430847e81bf44cc2e6400580ea02c400480f70022001406cc3490005004602b8457024a0042002d1310006013c0048075016200cc00284751c660364175816b088e044a06cc1450bda013c719804f1a7a1a047184005809e00cc1ff8e33000a0abc5114005809e199c71f400380ea02c401980050006334c05c80d9000600cc0028cd300ea02c45ad80090023115c7d8858b0c52105402b905b07aa00dc0318073216a151c251842929961c2427b82310de20d341ec4003800a000c3418e1e8007001403a80b1002237b405c800301b309f432c40b9886a19e434c4003800a00446f684571f62162c03a8629001238046ff8d2d0162)) (q (ReplayFast.packedGroup 6 0x6160c0818518f9063604884450a6e46ac14d8825000e445c9218c5c830b111401786e7053614dc6474181888a10dc2f38697192205f6017829a82ef2cdc0d341658e4a17c4155412b82f20f44138835f01460e1c78583d70256059209cc091088a547c00389f080bf10b4204404380be010a029c6f700a501ce13f83170272121425a918926721bf43c491e480bf01cc767805e82cb0e1c1a081ea829715bc8258a31201a0d9c1764143886e018429591210a5e128c896874506ca1c443064139886e018418b85e3211d017e853805e824707c412f411b891e4562073d34121350366a24906c80df00f420983f707e645644ae94ca80bf036402f806f0235028e0bc936480df17640378eb31aa901be2ec8eb307a2009c04885d9088a09bc8f680ff144a3eac8d287990e061bfc26a855f0fe6305460b812280bf036403980e7193a01cc209806f088a17640398413027201041e880a1005633cc22a93cf081233ec32a8547196e028c8c1927f0f4e1eac393879510821dec46393170da20a7c2ba805e81474f3c2098655196e12ec5ae8b6108aa102422285d9027209c402083d107f60284142829105265044111823f0472050c3c78067014602b43d387bf0f2a431c45c8cad036e06c401e8f90814704c414293cf196e2d745b0854700820fec0cb819903ca059c0c38cad01ba04d40518f2511962b043e084a9094617bc10a41438522166c2228ebb26ea02b41f088cb03320f04792880b0672213c46c85810b7a235a09cc0412356209475d80ad015e43ec0cb828500ea32da037c041088a14f4380806f25fa099c413882510723dd475d908b015a02bc2ae8197050a121c03a848509b612ec65b40e781ce009c04885d9088a09bc8f78fab00de1e643cd8d5b104e09c432a8469118a1354921412b8caa152a073c041004e17641e8844509a609bc8f680ff144a3eac8d287a10f4614d426c84d709aa1bf438186ff0abe210438e81950d66065c095845501ce19543be88b5119a1b3c7c1847908ee14aa073c3df07a2309c073412b82ca50ba091c3df01cf09c40bb40d981b2039c08dcc9d25b633d2073c44501ce119c413879b29aa486c15340e781424b6c2228e83086e046c41388250f363aeca6a906d2436415c0b3828504fe508488885650232008400d81ef03e20d846bb8bbf01cd046e97e89031d0d036603984d3014203f467b80a109a603f41e884450122009c6ab80410246046c1388139025614d460d8c1f1d16377c32a84bb02da535438e87990f3a065c0cc8ebb1d6e1e4c82b828505220364a0881870446369c0338f55026a0d44792826111964d12095c027025504e601384450a7a04aea1b89f082470104013853723561f144f88a25104a059c1338ebb20ae0a149398dde8237134c07e93cf1cf903f63288413086e467ca4e95210ada09fc16d8017246a0614895407382564a2409580a10272033408d85d901fa048c0a182a104e23f9c0398cf28287011c06680bf050a08842bc8cf480e70f7429b945700e6025465c41238142050c095411b82564a240a5812b019a028409c85d901fa046c9fe817d012a32da08dc3d10156134c0a781a902f250140dc81e7024605f42a5874d0caa233c46488b707820e6408d88070f9206820bec3dd28ae33ca0a5c0a1029604aa09cd289019a04e407e8cf708364ff430b84d30542513428881bf1e42194c870942f0a962b84543861d15b9052e944814381fa335209cc0fd25124ef207ed4630296013c04b84d308364794413879b29aa41b407e8139176211b421b803d25c2299c2b481bf06c2423a07ec14b23ca209c3cd906d02ce0f44066804f09a606a40dc81e70a9605f407e814282fb05e41e880cd280a06a484d92d5028e10b4214843106b6097434b8bec825704ac02790a719a904aea31812a82ef0b1c46141658caa09c4462412b825605920b5c04f25b638c20b2c16b009e05940698c9925b6336a0b5c04f21f205968538cdc8257013c050814b00aa4794413879b02564794413879b009e106ca6a8129086e00f49708a670ad2123c0b28f1517d20bfa0b2c04f1a7a185c27c84610ae210dc027802700821f140948165225a12020b2d2db17d5052e87c80548287013c6c89449243504e60278dc9007300e48f2412ba436343c96d8d8e8253371c96d8d1a819f00f4a968a670ada106a021c0cf0085049e99f91ee821f002474c8de704663b943cb8256819f023406740fd819a06a415283d102f250140f392312372152a067cecf06ed022622185372631010e8538089008633e401380cf0082111c96d8e8523de09bc3cc80ff1d76415c74682850caa0f6c137911304464fba06cc1e50262019c8cc89ae819f33e474486430082111c77282330f1e444c8ad8ebb04ce05b482b8de1050a4c82021c0a100120364067805501e603f40218129008218e473e40fd80123a0a067c0d9004e013c020844701424b6c07e810f04de3f243cc8ebb20ae02b41428197019e38bc3e2915d1b85043e013804f04de049a07ec0270082111c079810f23de1e6475d9057015a0a140cb80cf1cf61f148ae8ddc81e703f4079410f84de043a094c00908ea377c0138041088e05b4a6a871d0f32065c75d92f1019d010e60d8c1f00863a2a093c0ff1c6d043e013878a8087009c223853d271a29d48e980428203) (ReplayFast.packedGroup 6 0x1be269821d259900e601c841313b6126ca55857500ba134c2ab8101028601bc706807d27360a1466281711c1641b4919931680fb3834269807d050a018441581851082087498b8d8480fb401c0cb8061104e20943cd882101fe0224a988cc880df00e40a1810109a6155c20994ab0b1216142ba89db08b201749ac80ab014200f40c3807d09f24e6c0da91c30952128c142817300de060c07588271056061441c8841022e10ac096819d027e136c1da84852996076c08481f902150676707870119a205b46de412d883a108c25d86211b7d045e20983f522ea412a03ec187007a104ca5585890b0a276c22c805d26b23cfc096807d060a0c0c7c58245200e094412d82590562409c82e84a702121a2c08b83ed033a196c976419d87aa1c241c641178826134c1fa86ed086616c42d786f3010a045c29e839a80df151c1e6806f0c4e423c15c94cb0dd90616413882b0f3621048368ccf262e33320b9c03d0b0a104c32d85af0a8e01bc1fa908f0e6e532a0a1c10109a6155c20994ab0b1216144ed845900ba4d640509521233e383478f847709322a6c3568143273612a41cb825302ce070c07f879b104e4bf4707864f0429050e26893328203104c4ed81a902f24f3c79f929681d74dfc2344061a356381a01cc03b09a600e403080eb033a01748e181b5273613e42f9865926b202ac26980a10202383c0c18701027e4b14158814304923cbc0ef860502e630c20a1c1b500ba4e6c9ac82ad05623cbc296828109520e5a09fcaf7035627f40ed839912d2045419b81a528d20eea080c1870a8e0f545278147027e409a075c5f30cb2021429e874d09a638342a591250a1a234441293751b71018601c93cf0be6196426980850e9a14f4380806102f2116402e910d03520d7c3f3815d099e03ac39281010ce61bba030c74d0a962bda01cc14300c2333470e80391b790186269818500c2067670691e5104e1e6c07f821d1ada53546534141886e179c13c9333231646244a9406180ba116421b806127364d64050811b062e0d948478279028207da0c2c4d3030a063621b845900ba179c13c933310d212c42c9841108fa12b426883130ce21c3437c83070c2246541c441858142058a0bec03d1e7e0be42564163807a4dac0c3843708b201749ac85e704f24ccc43487eb096241742c984111e7e11f408484d107ce1c343094143829e06a42128ccd0cb238748f288270f3641b490d81671b0a248c432850d0109040622c805d020210420a0c6311df22552080cf3f095a13340af40ffa0da331206fc285032e03ea02fc0430316017a057c4470a6e12dc09c88c080bf017c057800901be331469780270c2e111c02080ff020238242c38db702da0bbc25c81972142383a07fc447004e002430b8db902c605b425c818081bf110c29b80df004e03fc06f80270a6e13e426980410f8a05046de40df992e19a465840af80be035c06f8d2f198a049c7058e0d0082009c269817d0a6a14f40c18db717922f341ea94d502da1e643ce82ef1d764dd43c981970332050c057417d804e140c4f84143915a07a48cc8ff081bf34bc02f80df067a527400b856d233e548420984d31c0e1154999840b098e147c287851d153609e43d940df824e14dc662802701be27c40b6836b1b79037e66280270a6e049c06f80ff8506346206fc02700821f1496d8dbb2a42467c97d8d6c80bf017c0a18cc51a5e009c004817d1022007407f81ad08ea3f2c7078e0b02ce037a07fc0091c2e09bc07f81818022383a0bec0270012185c0b184751c1e382c13780fe82c7040470a4143828612dc29b844308ae02842f681631022104c16b8587007e102424d88c1104204e428481970d2a474c68641638012058c69b8165a95a34d20b1c53709f200242698141008218e470d4143992e46ac4128041096e14dc22184570bda4b6c66582d70b0e126c09ccebb104202bc28382851fa1017e06b805f279e04e46628e171a6638640bc85d9004e134c0a091ed04de1e8c7d584d909aa229c0ca4139824e134c29b8cc5004e11a44f88827104a059c3cd8ebb1f92099c27c9273050a44740a08d36824f111c165405f80be5484024405f84f205da021c04300be03f60278c6680bf010c76790a700be01cc61a8c81187e31fc07e8893005e09bc07f8c8281fb31fc0938c7a80e70024640405fa14e028461a805f0122134c03980fd279e04e429e8c7f18b2320c25d865504de47bc3cc8271118a490a09cd3cf027101ce02f807318fe1b9c63e4073a79e185c22a843704fe01cc09c85350a7a313c62c8b37190612ec7b286970ca6065c21892a9028504e6222817c80e710dc08d80730a7a2cdc6418697151615c4896407388aa1114039819d164d04ae0bc83d104e20d7c05183870d4e059202fc05f09a6067c0c0841301fa0614095911b031a323c628816f027104ae13883d102f248841af9273014604ac1c382d305b20b3c2ea941b1462058c10d801915360fca0c0c19f00be111463d84b7034206048e9818d187906860cf83d10c2e09c405186fd02ee068425b8c8f0dce32320d0c02f107a1c4c0b786e718a905de1af85e703c62024131842d0cc6007c8aa405f89a6067c0bb841301fa061402f911b031a323c62d816d02710616a3a8c4680bf069c02f883282ef05dc0c2419f8a6e31ea0cec16d0b59)))) (q (q (q (ReplayFast.packedGroup 6 0x10d47c7802482033f243cd88270f42219c835855d23d1009602e85ed056a24dc81180250162182207fc0390092010c1a480ff1c1a382c9ac845901421114662948108ce209c3cd906d02ce1c8c21a812129ce13d207fce0d28c63312011c459086a08949049007035e07340e0802309dd03f62098459086a0fd41f9856f0916017a024c04901ef220401c405f8826102427383a68093010c050804f00720124004805f1a56325c69b80d102c9017e0048e0b0692040c02f40d1886a204416b8413002e1afc1f990130ba5017e21a80a116a64b6c66585eb09ce414a024c0431a5e017c01c8043009e034407b80491be611846fb92db1bea3b8c8e384c51afa3ad46d9404981a20cf4706906908260284705949d0ada467c00b8831092203a489688771c1e381c29d8607009236da07bc043198903460278def198a17cc0208093086a035c70685d901a241a4124865911de479445886cb104a142c9d1934306d503462ec8e071b023ad40808db680bf010c69780430072013c02f80d101ee03f4050932502523872068ccc1264a333202fc127009e034402f40fda5b637d207bcdef014203d202fc0a11982017c6674039808600e47024043808603dc07e40f9a65a146207bc0f70072010c7888c7881ef010c05080f7186a00240798c7f295a31f207bc04301fe0284021803918f2043461a80f7189e045c63d802d088e31fc13a8089190614ec07c89f0822f00b422a84bf0a8a3f048d38071075d043602181f318690406017826f144a3eac29a86de81ef03dc07fcecf187d03de07b8fd703124d0c13894191d7631fca2e80ff167a1ae459340f7986a41a4a569463192901860868c848087429c030808d008503461379480808700e4030804301a2013c69e80610072010c068804f0012040c71940ef898a05ec0af801901da052c1fa40d1814200240688d57001203cc96d8e8281a3028407980d101d652b4050804f01ee038e13794b281a300240688e7481bf111ca5380df20c10346a568e728087018401c804301c6091a021c24701420344075810701e633d423388290f26010a075c4352a4d03461738c9f01e64b6c67f407b8ca20f4413f818f283e1c8c1eb839103263cda034c18f07a21514034407187a2045a030c0390142018407582b3048e03bc87c841b01a221842f9804f004e082c0388f8d009e10d40df944d05d2006c1fa83f3091627c41d78b9f00f503be0278e35009e518c71940d1819a513c2bf80d081d73b3c03040d9888a4e9a052c43504fe1c8c0c781528047017424580ef095a008c1f489da80c300e403080a5056608bc06c805521f205aa06cc24706ee03ac29a85d9004e10d41378fab0dfa063c09e40a580c200e40508101024a02946a8843508aa4c946b48b9301b1029601c8061024a040405080a502524c947444129897e10d422a85451f820366241930b02ce0362052c1250d6a0292092c101078e0404081c26f2a85040664e8cf10142017c5b992db00fa342a02fc0f500be479207ac4550826102403ec413086a1154241917507e60d2c00c84412095018601c80a100c2091c03e822f056e0f440758535250d03ae01384e080fb013c69e807d009e390496d868e80fb013c1598071048e0adc23488251d76529c14283ef004e2894133804f05663d7c6e490f9025101c629d8e3300fa38da030c0390142018408083c7020203ac10382b7024a009c07a810300e23a32092c027086a176407a90690206049475a826f144a3eac29a853b0dfa4c8c6f141259b5601c613780708207152432a810281eb0f442f981250cae009c11e826701e904962a492868203327407582b719e6040467c83d116c633ec29d8607196e045e13885a082030f6c2a4804108ce209475d80ad032e024c1f7810103ca04c48a48007005205fc95384b51e2e32b2080c17b196d03d6020802724da47dc171928681d733c401382b710b903a635f835481974d0c12583630922122c183831522ee032a053d0e125a61c641c6407d8a6a1c5c32984ed21da27348de943e80c309c4075806119ee39d405383d100fa14d40c782b708ce209c412879b1d7641b41d780e9092641ac89b8ef725a6195c2c18deb1ad60fbc74f407d804e0adc4f88469075e209475d807d01d335e46d883ef1a2d01f60c783d1056e124c89b86571aae11a44128ebb004e01048c1807d05c649b2030c061004e508421b85e70d2e1d2487c827107a203d44978723031e15c405a83910da60d84074803d28b6124c16a80ff003a0424098853503b6283c10f8b9881d324bc2b485710e4610dc0748f3709ea0c548dd40ff8e46516c2499459024903d6a178027056e27c42348167104a3aec15b854b1aa201f602089b114e9018621b85e70d2e43e403e872321f210dc1e8818f00c214d416a80e909e501f603e8cfd0a76340a075c0eb04e20f4473a8c210b4103ae13890f902ed029e8348ddf1aae369c75a8e7c8113194c2ef407d99fe327c02080f480c311ac02fc8290f2633d4021c2951dc900e60218c6300860d24021805f007600e402e8fb90072018403e89db056a01be22c805d2412401c87181af038a05f2030c2b508b2089403780ff1ef2018203ec039056a00e422c805d26b20284904900721c612bc0d781c502fa4df427e8f8b0606042c1f1848f092e423c8c086ed014d) (ReplayFast.packedGroup 6 0x62c01180fb0316010c67c40238086062c0278cd50316104ca55845900e6010c01c82bd007617cc040802319e614ec04280630b5e0d2c418849100bd008e0c58081086a104ca55858513b6126c9ac8459008601cca258039007611a441588250fc2210441080231dd20a149049007044a065c0e681c10a1212d425e921109de2d24245859c804741a420994ab0aea4d6401d8b671a1203f4273931700360a1401140818316010c08180bf082652ac2ba8081050a040c01c82bd007617cc03989db01be1d3404293a908b2017425791c905820362040c18b0086020206cc03b0072010c0c58073289611a44158841104e3dd420994ab0be60af43a680850b6e15d422c805d19f2472c44493170e4e1bf414280d88207062c039804319e5037e0c58073008600ec01c82bd0be6196ca17854b10f2021457c8cf30e5633e205fc53719e101ce0c580730086040c05f8b5f01a102fe0c580730206204401f84131d860b5c2c38039057a037c06b84550812010c01d8c9d19e22d7c223826b045617ac3ee80bf050a33ec7e7864104be1c0429e851506e6242a081c18b01be010c01c803b19f203ee3668c9c81bf01cc0c58413008654547c794ab050a15d4040c039007633e498b826b010101ce021804b809e062c66a404381f601cc04b804b008600e401d826d004e026c3cc8ebb009e08bc8518e3480e7116c499804b007200ec136802701361e6475d80970086013c1178e2d00e6192406f404b809603ee01c803b04da009c04d879b104e025c02182bd0be603ec19d8085071e192440f846681f7013c7ce8468802300e415e803b0be619dc008942e8097025c0254073807200ec50b8e368097012c021803b00720ddc49a81b5004e013ca5182851c5a285c71b864901f5010e01d8039057a010c06b8073021a104c82f879d0f261e6475d87a10fc2219c13680270206115c16b85d3081253bc84e85eb01a215742fc841f294628bc142942f0c92419a086c073008600e401d905f0f36209c89287991d76428c30b87a110821f8401389491aa62e245c3830d14ae10d427386991ab501ce01c82bd0086035c01d807320be1e743c987991d761e843f0826d020604344088017082610d48f883f50bae09da086d05f0f3a1e4c3cc8ebb0f421f8413680270056161c209845508122e1c6a885eb142e02fc6ad41039ab200ae115929b077200aa039c0390076417c3cd8827224a1e8443392410f323aec851841308aa10243f08b870456528c94d807d1aa2101c41188b11152171c4594043809601cc20989db29563e3c01d803920be1e6c41380270be60af40218e7f050a295c8d59007010a39dc2d78831035e12b2039c03b007201cc01c9515050a3e3c02140f58bda49c2015c02b088e010483086a11449020643987e31f5901ce13593488077013c039803b18cd01ce01d80550a6200ec086803900760204123403b80e600ec63f40a98b0e17ac32480bf010901ce08180a9007601cca4a803b01ea040c01c8c3f00120af424f8a1304f21974391843b024e2c7c5068698824f00e41478faf18f9040e298803b01ea040c01c8127188230dc030866a824f00ec07a810301ea002415b80390076067c5118c348207002401c8103187e30d463e9501190104862238c488207104c22a949d002e102c25183010ada10dc2f384a481eb00eca4a8c7f08b24d649998103024203d2092c5e7086e098c309801b15362112090c4592666104ca90856d233e276c23b8a9b04f24ce206dc085029228fa06cc4af0eed010ea518cf8807700e406c803b04564b646ab403b8076010a06cc5310087010c06d8cf6808700e406c80db0086355c9348e82821f0af4115824911dd036606d80430072116406c82b52a2a08940878039057a10d4012410f84d23f24a40879d08861e4c0878e9081b3036406dc0db007205640048041110a33e206dc043292a036c64e85e726b21164890810301eb11649ac803900120af407a40db81b600e40048269004e4efc6ac40db8bce4d6422c912101b6040e26184c122ee24ba07ac141001210940b1818c81b700e4004812101ea111406d867c81eb049c01c4081a89204b2025c027020600e2021c0390102049467b9495008603444d98e88808703d40218e75088e288c15e81d30a6e012c74e86491d3d010e07a80411db23aec41280431ce903d613480271f921e6475d90a3292a03d45128e890b0e17b405f823b1d15049605582bd0012179c209949d0ada467c21b801b04f224bc30992df04c61c7c09f4081810252540928d57292a049467b80d9824200e406c8126824b00e415e85e704f204a4209949d0ada467c21b801700364f94497861301d24b7c131871f024a04fe1d687b514760aea096c2691f9104a613c85e708aa104c2b68437224210249f2830b0c26131c0fe40819f1e0202093c0270d0d0496352843708b2276c89086ed08ee4d04268412180724ed4a8a40bf88b602fa08bc4431aa5043602780091c69040e13493be81ff09fc05387190ca616ac5454061833e018207bc19709fd02fe39c86490c6d012606680be808746ac73e40398086318c07b8043009200e407f8103001204340278df7022e52b46fa411781fe002402180490072040c086804f1bee47bc3cd8827022e4dbc23484650301045e07f8049126a00e2086c2f30207)) (q (ReplayFast.packedGroup 6 0xa8c2f6800100f20164004803701aa0f4400882df05ca0ffc4a4864d25921fbc2a58641084e1f1c041846303d207ac413819706ea059c3df82f702ae34a201cd4ad001b000400281fb0002035403c8005001a105402b842f219203a40158eb8801b003401c403b803a0902006c00122e60f4406a80050012003403c8059006e17b413882a322ba4fb49e38a4905be15640f8864d25920d44035801107fe1fbc2a584630c82209c21387bf0f8e020c0f481eb032e0dd40b382f702ae32fa008c2a30bda116c91f8010807300048b9800d19e100ae13883591491004622d83d101aa17b413882a327da292416f8021003e15640f783591f12190475c81b1025e14540f4400d800a0024000800d24261d8a006c4350002013c00840058002000c0028039008500160008079001a0014027802b01aa10d401b803b083215341f9808f17de01fa021c00d06ed00ee3b18e4480570014000800d0b361d8c1bb400d809e0032011c27f0e46016499683d1031e02d41c880cb00460c9c18a83210cde06f4a7d8306804709fc39183d1016a063c1c880cb00b210d413d80a50922008a006c02b00020034002892f227215c42f9949504ea022436985f3292a09d400280890002035402c80390e464cb40c780f907a24b4c10f8bf08073000400180d506310036006802b80060002011c3d1031e4d7c7bf807728760c1a006c00d1c6600340028001086a518c008d17119a900360008005086a4b7498480d509410016000800500170164001400580160acc006804f0009001e13f81e306be45e42668124800b001c00580232892000400283d101aa10dc00585e70d2e0e040088356804b03fc2a54023800200140698cd4802353ec2a585130a364cca003c00b06ee002c02a8001000a0354852804f001634f48f28001000a013c0058827104a1e6c0128ebb00224dd400394b919a900461338f750f3617640278011000200141e88023025605e41af92210dfa49cc1c385f7050a157493285a5032e01dc84f40259eea222437e879b0bb21114027800101aa09c401188ab0f2a0042011c3d104e2028a008d1ef196500361bb800b8002105402b80e9006e0014a86807901aa41f47f5907b063e0c7404390df1d4e53f48a740018016013c633800d0886002c63d800d088e002c61f938b00010036027800b18ce000401c82bd007617cc22b802b002210d4006802500be0204042400d801a0046015802300160184025806d18f100360758001801601cc000844502410006027800b18ce008c01c82bd00e6010c01d85f3001a02fc21a8001004a021403186590cb6104c00882dd0ee2088c2ae85d1015d000603980430a6a00e4011803b0016000205fc03b00160184008845523de00e4147803b0f321e6c75d849522fe12d407b40018002059c0254001897e10d42ec826d027a13bc37e849324823eac4318001005a3aec76c8c3c8097012c011407380e611140064073809e002c6338043001a002c01c82bd007617cc9ac807300c20094042843500c6196432d80af89ce1a62039c0390046116401d81b52a2a0a140258073065e0ebc3cd84cb09fd01ce011806d02ce4d6422c8535001601cc7c984bf1fae48442518b230c3501ce0058c7880db002c0b6816f27f1012e01c81130075010e005937b005700e45118022804b002c29d8c7a8047002c4b34011801630fa006cc81001700ec00694ad0016010a006c04b001700440068039001600ec011826d290249a408b40238316004400580390076003408380ae8023062c01c800d001600ec008828524a23e9464e4011831600e415e80d70022092411a803b0be6043c32c80b10e7223c43a685ed0c2e018c475845509f248fc47384fb074a10142c78733114a203c2a381050a5a06c41e6832911d20cac903400d801a10d40088039057a0094011800d086a11640058039002200ec15e85f30cb202143a68521007617cc01c82bd00221964042845900ba08d4124802b050a3e9401d80390316512c057402b949a12bc8e48a290eb228fa011c00d086a002c008803900760af40128459097e484411a85f3057a1964a8a824904aa008a006c00b007652b4005818b001a4e2c036802b19e101b601c800b007601cc235402b8a6e33ca006c01100720af41248235007617cc32c802b001a021429e80da801b5454142800c8057062c678400d807200ec1358039046a062c7e3844519f1002e01d8039017e417c3ce87930f323aec3d087e104da062c15e800b01ae00440158d54801700e401d80d1086a02fc136802720be040411e879b1f8a209c37e846b0a6a4c8c01d803920be1e743c987991d6e1e843e9826d004e08f4221841d002208ac77a911300da0a14006800b200e54540ff81971bca45146d740d1817e00ec01c905f0f3a1e4c3cc8eb704da009c11e844308b200441158ef51f6e0a1400590072a2a08940cb8e8f247a379205fc011022102be039846681030dfc058407390521e4c41387cf046a04ea021c011049d008e1358a048023010c039818b00460044123805f85ae53bc06840118086062c0278cd5007600e403980430316017c0838023002211a44138f75104a17cc209858708ae204416b85d3081200fc24d94ef213a17ac2ae8cf3193a04e405784231a0217e202fc04f0086062c0118f8f19a9008e01d80390086) (ReplayFast.packedGroup 6 0x4406f8f110072016403185d904de004c036881900f2004c03683dd1e2200e403480bf07a2033415082e904e24f6408082e50b824ee483580a280273c4401c8069017e033407f935b281a3dac080819720c6028c181814709260d1a008c00f001a033407d806900f60f4413f8723031e0e442cc80a7256e087c043400f801a4a240068043011e00e400780df019a09bc2ec809100b2018c1508ecf009201b405f881925c601e443193f324ea021a007c00d00b2023c1508511037e3b3c02486530ca2438420d80bf010e152ca179434801b00343d28038801b003401d808f0006018c82f822b0f3a3bd43c98285001e5454008400f807609b4001806320be1e8443391670aba08ac77a82850bb21e6405f800f20d6028c079934f20c606ec036400f817e00ec136800300c6417c3d0886722ce158c2af822b0fc20b3477a8289051a0a1437380790f3a1e4c3cc8eb70fa617640178fab0be602440418081008612dc08286ff25c64584042806d0026003c1ef8459018e08940ff82010cda01bc0808151065a03843fc400d81be00dc22e9333099604048b18043098e03ec07f9189096a00ec134800300c60034051811d008a0d4400f812504a24e6a006c22b02da0c8c3ce879304d2020c04080f1007a00ac03c800d1ddd00de0018063017e037c01d80ff01f6023c01b8067014602b4079d38f020102b61158269004e05a483194d3032e1e843f0849f00f23b4c164909100d9019e0c4906b1f1a471c20d84590c0100de00180df008600dc03384250201019e051803b0006018c021913f0f3a1e4c1158269086e053c02281ed00361f44015855d07f209e414b8f1f205e4cca022d13f0f323adc7aa83510bce14a201bc03b00c644fc3ce8793045609a401380df0106020404780f1007a00ac03c8ed31f5e3bbc036828508b20894006810080575274008d03100d90036115911525de095c0228112800b02a404b85ed015600bc137801109f2530402180050076000c06b8f2300c61e843cc879d008208ac43387e11d763adc3c980670056021c006854708ea1ce403c8249020215842fc88f111da12ec0b680e1059a04ec2ee82d0805702a4017800500763c8c3ce87930006018c020822b00ce1e6475d87a10fc2219c2f680112982010c13780830102024c38090ad02560b347e9842108460a1414380ad02264f3c08d8100800b17b400894c1008602a41378893010e1c04002806323da1e84433802b208a01e2015c01108b64b942ba80a90bda53044498087000a018c02091ed0f32204c07f80f300da113420183dd0c961e743c987a10fa6010c15184f904de00bc04993ed04e20f449e781ed05c2040411184bb023607fc3308066800b010c380826f01fe00dc0938005025e01e2008c0a904de17b405f84510022018c8f686890f320a1475d83ef25ae1aa40804011815209bc01780ff006e000c06a812700f2158400880050f421f4c15193ed04e20f440f692f505bd00460938003015209bc07f80fb01aa00dc9f6813904e200ac1e88011031e00840f781f1010e1fbc5208eb911760784109929c8153062c01c400d88b6021c39c808701fe03ec2f685f301521924184806c800b0354017804301f6422404f80a302da05140068101000a50c209dc041012604f409d91a4827b469420f868882770a14210811a827309c4524412f8ac24dca096c8e3070a2452095c26d02561a22091c00901bd039e88e92d7050a065c09180e68257107c856412984da073a052c4930149049e0fd800282434d1c09040058a9605140ba909f01aa0af405090510009048621a91d1022a17a4307411b805a037408e90b90efd045e0c39222822b13142194113822a0532082c02f298500ce004803281ef07bc14e4061899e07d202fc571092e54b201ac06100be04140e480f6804b061c1e8803501aa003401283568223051406a90c8821f046c2a3811129961cdc825810e8223104c01e83f307ea0c2ca88410f882600f49f2908f07ed041e20c93d680af035401b8057020e1054213842920fa05840ec410d84560faa083c4c926110006000934a820b00045964103800233aa080c0011b9503fe0008bf481fb000465a40fb80022fe207cc0011cc903de0008c7281d7000471340e98002397a071c0011b35037e0008e4c81b7000467240d98002395a069c0011ca903460008e528197000467340bf8002392205cc0011b2d02d60008d948167000465540af8002367a051c0011b25023e0008e4e8117000463a408980023962043c0011ca1020e0008bf2810300045fb407f8002373203cc0011c9501de0008cd280e70004710406d8002387a035c00117c9018e0008c6a80c30004630405f80022cc202ac00119d1013e0008d44809712f40cd80b301ba056c1a8823680870004723403b800237e201cc00119c50016151908c800300040028002801b03541e894fb030e05140db803b21dd00160008079000a00dc006841500ae03a4015907c801b013c002800d01710046326808a801b000403c8005006e4fb4015801f001a1054074907c801b012c01c800504e229241a893ed03e24574151800d000201e402c81fb01aa0f440088d2305be4f1c6b1826f0c9a4b2425e80431ace1fbc08e8d5f11763454301906a8097038c0064043800a4fb42ac84d304e229241a881f122ba))) (q (q (ReplayFast.packedGroup 6 0x3ec01c802104da0354080400b80be002a024c64900910196032808080c7019403e405f80f6018a028c05f00c5013602880628007000c026409f9de600ea010d3470041003e035800e80df000c0b84069a03200ea030c08f0c7501660478058809f01ac03040418006038a01ec003016900de00180b2804b000c051402380ae0da40674021886a023c94f817b098a04840128115003203b41fc84f50bd200da005c06300a202e2002c06b0db9000e011800b007a001c04180c1011e00d4001805d009e01bc05b80a7017613f49be8069038a027c002803d0106030404783e30082008408b402380da002e0c880390016018c02391150075000e01180028023004400140d58742000a01fc03f0005013e81a80028067013c019406f80de000a067d123000502160278084819b055400140c9895e000a063c7e70005031681180028187443400140c1a922000a05dc9db000502e67ca8002816f401c00140b1a656000a057d22f000502b68e4800281573dac00140a7a1c6000a052c849000502867548002813f3e2c001409b9d5a000a049c0c10005016e02d8002811f117c001408d809e02c201dc04f0075022e027865a81070ad40014081809e0912028c051000501f6027824880f703240014075818a000a038c0bb000501ae0d4800280d306cc0014067816e000a02fc0c30005017602e800280b34a3c0014041891e125c020908e80af4084001405385ee014c3ad87550ec22b62029c0530eb21d7c58a405395aa1d4456b404f800e023400140018002034425e807e809b038c05780b922d202d201bc4eb006d012e387804b0ebe1d6c567404b95a21d845874049820603e418d80ea808b000c22f80f48083014c80f403fa0420dcc89140378dda3b9a01ac003000e4e5482c8fb92266018c01f8039222a00ea017c039004e026c3cf883b00864d84080402d810e1c0409140258c1e10d42f4811480474d64035400b8016000e001804e8027048c0034011803e448a006c00300120032003c00d0007001c01c90a700050016084810b01ca4f7a001c0030a62037a001c03b000a1b340018062800f00940088013000e4cb40214007800e04040128063004e020c040800508a652e43cd8022800f009400380a31e2a004a008c011005a00947eb8012805b037c0218005004a018c0138007014603ec07f84530026024c78a810102da12eca5c90c30f32065c7d0806d0dce041403c810f010d00960028003000e028c088806d020e01e40268617004a00b406f856122ce218c4099074805b000c30b80070146009406a811100da041c03c857904ea179c07b859711e5009607d82bd014209bc06f80a50049008e0138041000e1e443d394ec8027018c0028011005a004c05f8493007a114c0138041000e3f24a8e87990f3a04c475d8793200243ec92b8bbb176e3b12009c02d0046001400880df017e114c34482850082009c4eb8013282e00ea016c023005709bc06f4023800a004430b80970156008c21b805f2a42471c05f80ff01f6033c230806d0086123c896802b04ce432c10280d7010e39e42a58521121900ae22980931f921a243cc881325c6186493d4023800a004402f80bf0bce01e411980fb01fe009c0208453021a3b9408f803b0f1e066c13a8ebb01ce0402009c02700860f0c08040118146001e00284530022001c020802d01060204009804302de486c86187a10f321e743d1819710ce3aec3c990a320ae00ec142829121f2037c13793f3010e0f6c13880750202066425d802311860652011cf252332420a009c0050022001c020802d002600ec4eb849f01bd004e0088013082601b40408083000a114c0088007005a024c87c80df0bb2008c13787990d1254744098fa105260a44099813526a649ec7d591a50ff211c42be86930dc219b2009c0fb01fe00142298011000e010404990f901be008c13787a10f321e7434488671d760a1483081970026040475a80dd017e1514015807d00d900ae13785d9086a00b41ee8fa1096a1e0c0f6802b0bfa0fc2015c49109164034a1e4013886a03ba008c00500f2004437380de8023004c1428007008200443ce87931dc9004608c80108027001c002845320ae1e9c3cd801301be008e8f68006800b023c0028122802700240478013000e114c82b87a70f36486c03c8043000e114c82b87a9102e4d34020803b01f601b49928071031e02fc0258100802700240038079011e09a42444011875e4c42007c35f27321b72003c063001e0024047800f000609fc06a8009063201b402683dd227201e407d82bd014200b407880930046010c2f380070202037494688150f7e22643c0400f805a004c30b801101be018c015808701f6185c017804302de003c07d82bd014204da007c02d001e01e2017c3db01aa0af40508435031e1524a239137066a1a6438d81e714564ab426191db0eed00ae06a80fb0bb20af405086170e9a0f44015826f0b3e010c0c7802f09d23dcc0f38a2b09e2195c2c1402f81f610d40c78f7f04de02fc89d8071020100ae2ec802b0dfa1c0402184350c564c0c2ae83af2a3500ae07d82bd014204dc07d82bd0142185c01680f100f2015c036802b086a010c0b7800e805717642d2855d251a3da42fb401381be00140474011800600d4045400f84de15848db809e801b013c047800d001e) (ReplayFast.packedGroup 5 0x402000c007006a004c0088075011e00043a6803f0106007c064800f012602b4053806f006201ec282400180221d340118001068a00d402f81cb03be0754006806500b60844049809b085a4e0401c80568003003400080230022018c02f40018e9a00140118003011617242dd80af002a121402c80130022017c0138035012e1d3400040158046000c2e085c9006a1d3404585bb07ee006c02c862f0089000e3a68005012e008c0088029069a24742e585bd006a017c00183f707e2019400c8017084e10a42158211014e0204030802f015a015a001c023069a1d34a5a4001803a1fbc037800101321e7c41d8003002a036438380e8802b004c04b806f01321e6475b8001012200ec094807300fe3e848608089032e0282002c0230e9a001400a85cb0b92013c0254015804600143a68f0300290016011874d000a023400a891d1d560084081809d00a900563a6808d0082008c008867f009614d400a806300a10016011874d000a24742e0802980fa012a00ac01300221d3401080bd003a01ba002c0230e9a3aac010802d000a013c57b40058026036c0088035019600dc02f802902061d3404585bb015e01dc1ee8047010617b4002804501fa01bc0f6809501ba00548b440418046088c008874d008602342e485c11d5601f40208021005a2b1a020c0130076014c06c804124361e843f0929880a700ec13682cd0fbe1e6c7e4805e80871d340278013008600ec01182230e9a012c48e8eab15a22b0c565802100a61c042fa803d24a60b32029c01301b214e401a80e880871d34021804f802600d42a5404380461d34781804a805f0c7410880610e9100b6009801100ea00d4065853901b5008e00980110e9a019c01a805f00ea00ec003854b285e008c029804b0fde18bc160802d00d6028200ec06b006a05e400e402d8026001c021874d005a00ba00ec04f0039008e00881cb0046001a00ec7ef0e861d1c0ae801d0199020600981670c2a01ba011c0c5003e008a033c0110102072c00980110102019c01d874d00ea07340e0806b00de0b0c04685c5137226ac3af89b481031d3404080350fde028400340818e9a001c03dc0a500b216dc0464039802601d401c40578e9a022c4e089d30ea22752008c011000e015c00f80b8802301ec787808100f6238c13c874d0116023405c80830022007c01a836906e601143f785b7043d0206009807b00de01ac1af843f010101ee13c807b06e2004600880b880f71d340b3808b06f601f403d4081816201ac216807080fb00d4009814880f723ec096875f121100e6063806e8043004c06d87010205004e01d80351102004c0038025017e)) (q (ReplayFast.packedGroup 2 0x4c003808f0012001400180d901a6002c006807300d2013402f8070801b02dc0558285013e017a005c013007a00d4068819700d6418c03f4003800e002c0008007000a00d40048085011a025c001804900f201a40364005801200aa001c05d000e023c7e487991d6e009403c809f050a02dc0618197218e) (ReplayFast.packedGroup 0 0x2a400080350006001c01980868007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29217 : (runProg 6 (evenMask 217) (s29217,get4 s29217 0) p29217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h56 h80 h82 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z905 18),Z5321,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R Z1788 u36 36),(R Z6620 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2784,(R Z7664 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z186,Z3858,Z186,Z186⟩,⟨Z1137,Z5529,Z1137,Z1137⟩,⟨(R u121 Z2109 121),(R (R Z6867 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2940 121),(R (R Z7826 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z495,(R Z4858 u8 8),Z495,Z495⟩,⟨(R Z1330 u30 30),(R Z5853 u56 56),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2394,Z7024,Z2394,Z2394⟩,Z3172⟩,⟨⟨(R u94 Z705 94),Z5087,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1543 94),(R Z6138 u104 104),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2618,(R (R Z7231 u44 44) u108 108),Z2618,Z2618⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z5361,Z985,Z985⟩,⟨(R u37 Z1883 37),(R (R Z6644 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2829 u56 56),(R Z7770 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,⟨(R u85 Z1177 85),Z5635,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2195 u44 44),Z6896,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z546 91),Z4908,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1389 91),Z5958,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2424,Z7063,Z2424,Z2424⟩,(R u94 Z3203 94)⟩,⟨⟨(R Z745 u16 16),Z5129,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u27 Z1566 27),(R Z6202 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2656,(R (R Z7272 u44 44) u108 108),Z2656,Z2656⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1034,Z5400,Z1034,Z1034⟩,⟨(R u37 Z1959 37),Z6742,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2858,Z7788,Z2858,Z2858⟩⟩,⟨⟨(R Z352 u69 69),Z4303,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1203,(R Z5728 u56 56),Z1203,Z1203⟩,⟨(R u101 Z2307 101),Z6973,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3052⟩,⟨⟨Z593,(R Z4962 u56 56),Z593,Z593⟩,⟨(R u91 Z1423 91),Z6016,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2461 u16 16) u44 44),Z7140,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3257⟩,⟨⟨(R u80 Z805 80),(R Z5174 u56 56),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R (R Z1630 u16 16) u30 30),Z6458,(R (R Z1630 u16 16) u30 30),(R (R Z1630 u16 16) u30 30)⟩,⟨Z2686,(R Z7362 u104 104),Z2686,Z2686⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3809,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5477 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z2009 u104 104),(R Z6821 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u57 Z2917 57),(R Z7810 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4759 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1249,(R Z5773 u36 36),Z1249,Z1249⟩,⟨(R Z2354 u38 38),Z7008,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z668 u69 69),(R Z5038 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z6075 u44 44) u108 108),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u18 Z2554 18),Z7162,(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3283⟩,⟨⟨(R u80 Z824 80),Z5235,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6570 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2729 101),(R (R Z7381 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z941 27),Z5333,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1812 u97 97),(R (R Z6631 u44 44) u108 108),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2795,(R (R Z7669 u44 44) u108 108),Z2795,Z2795⟩⟩,⟨⟨Z190,Z3862,Z190,Z190⟩,⟨Z1155,(R Z5548 u36 36),Z1155,Z1155⟩,⟨(R Z2140 u44 44),Z6871,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2944 121),(R (R Z7830 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z507,(R (R Z4885 u8 8) u56 56),Z507,Z507⟩,⟨(R u27 Z1363 27),(R Z5863 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2404,Z7029,Z2404,Z2404⟩,(R u94 Z3188 94)⟩,⟨⟨(R u80 Z710 80),Z5102,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u94 Z1548 94),(R (R Z6144 u44 44) u108 108),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2630,(R (R Z7258 u44 44) u108 108),Z2630,Z2630⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z1000 18),(R Z5369 u56 56),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1891 101),(R (R Z6651 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2837,(R Z7774 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R Z298 u69 69),(R Z3987 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1183,Z5674,Z1183,Z1183⟩,⟨Z2214,Z6908,Z2214,Z2214⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z555 91),Z4918,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),Z5982,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2429,Z7067,Z2429,Z2429⟩,Z3214⟩,⟨⟨(R u80 Z752 80),Z5136,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1584 91),Z6226,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7276 u44 44) u108 108),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1038 u82 82),(R Z5408 u56 56),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1969 37),Z6746,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2890,(R (R (R Z7798 u44 44) u104 104) u108 108),Z2890,Z2890⟩⟩,⟨⟨(R u80 Z384 80),(R Z4537 u56 56),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5737,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2316 101),Z6977,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3075 u44 44)⟩,⟨⟨Z605,Z4984,Z605,Z605⟩,⟨(R u91 Z1427 91),Z6038,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u80 Z2477 80),(R Z7148 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3262⟩,⟨⟨(R u80 Z810 80),(R Z5179 u56 56),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u94 (R u80 Z1635 80) 94),(R (R Z6465 u44 44) u108 108),(R u94 (R u80 Z1635 80) 94),(R u94 (R u80 Z1635 80) 94)⟩,⟨Z2692,Z7367,Z2692,Z2692⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3817,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u18 Z1107 18),Z5496,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6850,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2926 57),(R Z7814 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4788 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1253,(R (R Z5783 u36 36) u56 56),Z1253,Z1253⟩,⟨Z2367,(R Z7012 u104 104),Z2367,Z2367⟩,(R u57 Z3123 57)⟩,⟨⟨Z676,(R Z5052 u56 56),Z676,Z676⟩,⟨(R u94 Z1528 94),Z6083,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u98 Z2573 98),Z7170,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3301⟩,⟨⟨(R u80 Z828 80),Z5251,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u98 Z1753 98),Z6584,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u101 Z2738 101),Z7394,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),Z5345,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1817 u97 97),(R (R Z6635 u44 44) u108 108),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2803,Z7674,Z2803,Z2803⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3868,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1167,Z5593,Z1167,Z1167⟩,⟨(R u98 Z2160 98),Z6877,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 Z2950 57),Z7834,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z511,(R (R Z4894 u8 8) u56 56),Z511,Z511⟩,⟨(R u91 Z1380 91),(R Z5870 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2411,(R Z7045 u104 104),Z2411,Z2411⟩,Z3195⟩,⟨⟨(R u94 Z714 94),Z5112,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1552 94),Z6156,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2641,Z7262,Z2641,Z2641⟩,Z3352⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3713,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1004 18),(R Z5374 u36 36),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u101 Z1901 101),Z6719,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2845,(R (R Z7778 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4035 u8 8) u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1188 85),Z5699,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2221 u108 108),Z6920,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z565,Z4924,Z565,Z565⟩,⟨(R u27 Z1397 27),(R Z5999 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2433,Z7112,Z2433,Z2433⟩,Z3234⟩,⟨⟨(R u80 Z757 80),Z5145,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1592 91),Z6260,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2675,Z7284,Z2675,Z2675⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1069 85),Z5416,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1973 37),Z6759,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2898,(R (R (R Z7802 u44 44) u104 104) u108 108),Z2898,Z2898⟩⟩,⟨⟨Z391,(R Z4659 u56 56),Z391,Z391⟩,⟨Z1232,(R Z5748 u56 56),Z1232,Z1232⟩,⟨Z2325,Z6981,Z2325,Z2325⟩,Z3096⟩,⟨⟨Z621,Z4995,Z621,Z621⟩,⟨Z1447,Z6055,Z1447,Z1447⟩,⟨(R u121 Z2516 121),(R (R Z7152 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3267⟩,⟨⟨(R u80 Z815 80),(R Z5187 u56 56),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u94 (R u80 Z1646 80) 94),Z6470,(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,⟨Z2697,(R Z7373 u104 104),Z2697,Z2697⟩,Z3491⟩⟩,⟨⟨⟨Z172,Z3824,Z172,Z172⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5508,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u57 Z2076 57),(R Z6859 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2931 121),(R (R Z7818 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z459,(R Z4798 u8 8),Z459,Z459⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5840,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2378,(R (R Z7016 u44 44) u108 108),Z2378,Z2378⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5070,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u94 Z1534 94),Z6094,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u98 Z2584 98),(R Z7180 u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3310⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5258 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6600,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7654,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),Z5352,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1860 98),(R (R Z6640 u44 44) u108 108),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2819,Z7680,Z2819,Z2819⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3876,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1171 u21 21),(R (R Z5613 u36 36) u56 56),(R Z1171 u21 21),(R Z1171 u21 21)⟩,⟨(R Z2166 u108 108),Z6892,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2955 57),Z7843,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4901 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1384 91),(R Z5922 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2416,Z7056,Z2416,Z2416⟩,(R u94 Z3199 94)⟩,⟨⟨Z735,Z5122,Z735,Z735⟩,⟨(R u27 Z1559 27),Z6168,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2646,(R Z7268 u104 104),Z2646,Z2646⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3743,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1022,(R (R Z5378 u36 36) u56 56),Z1022,Z1022⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6727,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2854,Z7783,Z2854,Z2854⟩⟩,⟨⟨(R Z347 u69 69),(R Z4239 u56 56),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1194,(R Z5712 u36 36),Z1194,Z1194⟩,⟨(R u37 Z2281 37),Z6928,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4934,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1401 27),Z6006,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,Z7116,Z2438,Z2438⟩,Z3245⟩,⟨⟨Z765,(R Z5155 u36 36),Z765,Z765⟩,⟨Z1606,(R (R Z6266 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2679,Z7338,Z2679,Z2679⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1079 85),Z5462,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1997 101),(R (R Z6772 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2908 u104 104),(R Z7806 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z406,(R Z4711 u56 56),Z406,Z406⟩,⟨Z1237,Z5752,Z1237,Z1237⟩,⟨Z2345,Z7004,Z2345,Z2345⟩,(R Z3102 u108 108)⟩,⟨⟨Z643,Z5000,Z643,Z643⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z6070 u104 104),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u121 Z2529 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3274⟩,⟨⟨(R u80 Z820 80),Z5196,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u80 Z1651 80),Z6480,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u37 Z2703 37),(R (R Z7377 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3540⟩⟩,⟨⟨⟨Z177,Z3837,Z177,Z177⟩,⟨(R u94 (R u85 Z1130 85) 94),Z5523,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u121 Z2096 121),(R (R Z6863 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2936 121),(R (R Z7822 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z478,(R (R Z4849 u8 8) u36 36),Z478,Z478⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5849 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2382,(R (R Z7020 u44 44) u108 108),Z2382,Z2382⟩,(R u121 Z3150 121)⟩,⟨⟨(R u94 (R u80 Z700 80) 94),Z5077,(R u94 (R u80 Z700 80) 94),(R u94 (R u80 Z700 80) 94)⟩,⟨(R u94 Z1539 94),Z6122,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2600,Z7185,Z2600,Z2600⟩,Z3314⟩,⟨⟨(R u18 Z894 18),(R Z5294 u56 56),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7660 u44 44) u104 104) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z906 18),Z5322,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1791,(R Z6624 u104 104),Z1791,Z1791⟩,⟨Z2790,(R Z7665 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z187,Z3859,Z187,Z187⟩,⟨(R u94 Z1141 94),(R Z5532 u36 36),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R Z2112 u97 97),(R (R Z6868 u44 44) u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2941 121),(R (R Z7827 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z501,(R (R Z4863 u8 8) u36 36),Z501,Z501⟩,⟨(R u94 Z1345 94),(R Z5857 u56 56),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2395,Z7026,Z2395,Z2395⟩,Z3175⟩,⟨⟨(R u94 Z707 94),Z5097,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1544 94),(R Z6139 u104 104),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2621,Z7233,Z2621,Z2621⟩,Z3321⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3670,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z989,Z5362,Z989,Z989⟩,⟨(R u37 Z1885 37),(R (R Z6646 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2830 u56 56),(R Z7771 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,⟨(R u85 Z1178 85),Z5636,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2207,Z6900,Z2207,Z2207⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z548 91),Z4909,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),Z5962,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2425,Z7064,Z2425,Z2425⟩,(R u94 Z3204 94)⟩,⟨⟨(R Z747 u16 16),Z5131,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1570 27),(R Z6204 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2662,(R (R Z7273 u44 44) u108 108),Z2662,Z2662⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3757,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1035,Z5401,Z1035,Z1035⟩,⟨(R u37 Z1960 37),Z6743,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2886,Z7789,Z2886,Z2886⟩⟩,⟨⟨Z380,Z4327,Z380,Z380⟩,⟨Z1206,(R Z5734 u56 56),Z1206,Z1206⟩,⟨(R u101 Z2310 101),(R Z6974 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3067⟩,⟨⟨(R u80 Z596 80),Z4967,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1424 91),Z6022,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2464,Z7141,Z2464,Z2464⟩,Z3258⟩,⟨⟨(R u80 Z807 80),Z5175,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1631 u16 16),Z6460,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2688,(R (R Z7363 u44 44) u108 108),Z2688,Z2688⟩,Z3446⟩⟩,⟨⟨⟨Z139,Z3810,Z139,Z139⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5484 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6822 u44 44) u108 108),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2923 57),(R Z7811 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z429,(R (R Z4764 u8 8) u56 56),Z429,Z429⟩,⟨Z1250,(R Z5774 u36 36),Z1250,Z1250⟩,⟨Z2356,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2356,Z2356⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z669 u69 69),Z5039,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1483 94),(R (R Z6076 u44 44) u108 108),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u18 Z2559 18),Z7163,(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3292⟩,⟨⟨(R u80 Z825 80),Z5240,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u98 Z1749 98),(R Z6571 u104 104),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u101 Z2732 101),(R (R Z7382 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),Z5340,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1813 u97 97),(R (R Z6632 u44 44) u108 108),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2800,(R (R Z7670 u44 44) u108 108),Z2800,Z2800⟩⟩,⟨⟨Z191,Z3863,Z191,Z191⟩,⟨Z1156,(R Z5549 u36 36),Z1156,Z1156⟩,⟨(R u98 Z2148 98),Z6873,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2945 121),(R (R Z7831 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z508,(R Z4887 u8 8),Z508,Z508⟩,⟨(R u27 Z1377 27),(R Z5864 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2406,Z7032,Z2406,Z2406⟩,Z3192⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z5103,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨(R u94 Z1549 94),Z6146,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2632,Z7259,Z2632,Z2632⟩,Z3339⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3694,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1001 18),Z5370,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1892 101),(R (R Z6652 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2839,(R Z7775 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z300,(R Z3991 u8 8),Z300,Z300⟩,⟨Z1184,Z5675,Z1184,Z1184⟩,⟨(R Z2217 u108 108),(R Z6909 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z557 91),Z4919,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,Z5994,Z1394,Z1394⟩,⟨Z2430,Z7109,Z2430,Z2430⟩,Z3219⟩,⟨⟨(R u80 Z753 80),(R Z5138 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1586 91),Z6245,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7277 u44 44) u108 108),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3784,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1039 u82 82),(R Z5412 u56 56),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u37 Z1970 37),Z6752,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2892,(R (R (R Z7799 u44 44) u104 104) u108 108),Z2892,Z2892⟩⟩,⟨⟨Z385,(R Z4539 u56 56),Z385,Z385⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5739 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2317 101),Z6978,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u80 Z608 80),Z4989,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1428 91),Z6040,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7149 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3263⟩,⟨⟨(R u80 Z811 80),Z5180,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u80 Z1640 80),(R (R Z6466 u44 44) u108 108),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2693,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2693,Z2693⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3818,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u18 Z1108 18),(R Z5503 u56 56),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R Z6856 u44 44) u104 104) u108 108),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2928 57),(R Z7815 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4789 u8 8) u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1254,(R (R Z5784 u36 36) u56 56),Z1254,Z1254⟩,⟨Z2369,(R Z7013 u104 104),Z2369,Z2369⟩,(R u121 Z3132 121)⟩,⟨⟨Z678,Z5060,Z678,Z678⟩,⟨(R u94 Z1530 94),Z6085,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2578,Z7171,Z2578,Z2578⟩,Z3303⟩,⟨⟨(R u80 Z829 80),Z5253,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R u98 Z1754 98),Z6588,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u101 Z2740 101),Z7396,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z970 91),Z5349,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1847 98),(R (R Z6636 u44 44) u108 108),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2804,Z7675,Z2804,Z2804⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3873,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1168,Z5595,Z1168,Z1168⟩,⟨(R u98 Z2161 98),Z6878,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 Z2951 57),Z7839,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,(R (R Z4898 u8 8) u56 56),Z512,Z512⟩,⟨(R u91 Z1381 91),(R Z5871 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2412,(R (R Z7046 u44 44) u108 108),Z2412,Z2412⟩,Z3196⟩,⟨⟨(R u94 Z716 94),Z5115,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1553,Z6160,Z1553,Z1553⟩,⟨Z2642,(R (R (R Z7265 u44 44) u104 104) u108 108),Z2642,Z2642⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1005 18),(R Z5375 u36 36),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z6723 u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2850,(R (R Z7779 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z326,(R Z4039 u8 8),Z326,Z326⟩,⟨(R u85 Z1189 85),Z5705,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2222,Z6923,Z2222,Z2222⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z567,Z4925,Z567,Z567⟩,⟨(R u27 Z1398 27),(R Z6000 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2434,Z7113,Z2434,Z2434⟩,Z3236⟩,⟨⟨(R u80 Z758 80),Z5147,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1596 91),(R Z6263 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2676,Z7334,Z2676,Z2676⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3791,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1070 85),Z5417,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1974 37),Z6760,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2900,(R Z7803 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u80 Z393 80),Z4665,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1233,(R Z5749 u56 56),Z1233,Z1233⟩,⟨Z2329,(R Z7001 u104 104),Z2329,Z2329⟩,(R Z3099 u108 108)⟩,⟨⟨Z631,Z4996,Z631,Z631⟩,⟨(R (R Z1469 u21 21) u30 30),Z6056,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u121 Z2519 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3268⟩,⟨⟨(R u80 Z816 80),(R Z5188 u56 56),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u94 Z1647 94),Z6474,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2698,(R Z7374 u104 104),Z2698,Z2698⟩,Z3495⟩⟩,⟨⟨⟨Z174,Z3825,Z174,Z174⟩,⟨(R u85 Z1124 85),Z5509,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u57 Z2080 57),(R Z6860 u104 104),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2932 121),(R (R Z7819 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z471,(R Z4808 u8 8),Z471,Z471⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5841,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2379,(R (R Z7017 u44 44) u108 108),Z2379,Z2379⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5074,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u94 Z1535 94),Z6096,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2589 u82 82),(R (R Z7181 u44 44) u108 108),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3311⟩,⟨⟨(R u18 Z884 18),(R Z5270 u36 36),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2753,Z7655,Z2753,Z2753⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),Z5356,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6641 u44 44) u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2821,Z7682,Z2821,Z2821⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3879,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1173,(R Z5615 u36 36),Z1173,Z1173⟩,⟨Z2170,(R Z6893 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2973 121),Z7845,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4902 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),Z5953,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2417,Z7059,Z2417,Z2417⟩,(R u94 Z3200 94)⟩,⟨⟨Z739,Z5124,Z739,Z739⟩,⟨(R u27 Z1560 27),Z6186,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2647,(R Z7269 u104 104),Z2647,Z2647⟩,Z3373⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3746,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1025,(R Z5380 u36 36),Z1025,Z1025⟩,⟨(R u101 Z1939 101),Z6730,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2855,Z7785,Z2855,Z2855⟩⟩,⟨⟨(R Z348 u69 69),Z4269,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1199,(R (R Z5713 u36 36) u56 56),Z1199,Z1199⟩,⟨(R u37 Z2285 37),Z6929,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z589 u44 44),Z4940,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1402 27),Z6008,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2443,(R Z7137 u104 104),Z2443,Z2443⟩,Z3246⟩,⟨⟨Z768,Z5158,Z768,Z768⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R Z6267 u44 44) u108 108),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2680,Z7339,Z2680,Z2680⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1081 85),Z5463,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 Z1998 101),Z6774,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2909 u104 104),(R Z7807 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4733 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1243,(R Z5766 u36 36),Z1243,Z1243⟩,⟨(R Z2350 u38 38),Z7005,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3103 u108 108)⟩,⟨⟨Z644,(R (R Z5017 u36 36) u56 56),Z644,Z644⟩,⟨(R u94 Z1476 94),(R Z6072 u104 104),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2537 u97 97),(R (R Z7157 u44 44) u108 108),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3276⟩,⟨⟨(R u80 Z821 80),(R Z5198 u36 36),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u80 Z1652 80),Z6482,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u37 Z2706 37),(R (R Z7378 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3542⟩⟩,⟨⟨⟨Z183,Z3839,Z183,Z183⟩,⟨(R u85 Z1131 85),Z5525,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2100 121),(R (R Z6864 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2937 121),(R (R Z7823 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z481,(R (R Z4855 u8 8) u56 56),Z481,Z481⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5850,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2386,(R (R Z7021 u44 44) u108 108),Z2386,Z2386⟩,Z3155⟩,⟨⟨(R u80 Z701 80),Z5081,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u94 Z1540 94),Z6124,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2604,Z7187,Z2604,Z2604⟩,Z3315⟩,⟨⟨(R u18 Z896 18),Z5296,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1765,(R Z6612 u104 104),Z1765,Z1765⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7661 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u18 Z909 18),(R Z5323 u56 56),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1799,(R (R Z6629 u44 44) u108 108),Z1799,Z1799⟩,⟨Z2793,(R (R Z7667 u44 44) u108 108),Z2793,Z2793⟩⟩,⟨⟨Z188,Z3860,Z188,Z188⟩,⟨Z1148,Z5535,Z1148,Z1148⟩,⟨Z2117,Z6869,Z2117,Z2117⟩,⟨(R u121 Z2942 121),(R (R Z7828 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z505,(R (R (R Z4864 u8 8) u36 36) u56 56),Z505,Z505⟩,⟨(R u94 Z1352 94),(R Z5858 u56 56),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2398,Z7027,Z2398,Z2398⟩,(R Z3181 u30 30)⟩,⟨⟨(R u80 Z708 80),(R Z5098 u56 56),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u94 Z1546 94),(R Z6140 u104 104),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2623,Z7235,Z2623,Z2623⟩,Z3323⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨(R u18 Z992 18),(R Z5363 u36 36),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6648 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2831 u56 56),(R Z7772 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z295 u69 69),Z3886,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1180,(R Z5643 u56 56),Z1180,Z1180⟩,⟨Z2209,Z6901,Z2209,Z2209⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z550 91),Z4914,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),Z5966,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,Z7065,Z2427,Z2427⟩,Z3205⟩,⟨⟨(R Z749 u16 16),Z5133,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1571 27),(R (R Z6206 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7274 u44 44) u108 108),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u82 82),Z5402,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1961 37),Z6744,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2887,Z7792,Z2887,Z2887⟩⟩,⟨⟨(R u80 Z381 80),(R Z4355 u56 56),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1212,Z5735,Z1212,Z1212⟩,⟨(R u101 Z2311 101),(R (R Z6975 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3070⟩,⟨⟨(R u80 Z602 80),Z4977,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1425 91),Z6030,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u80 Z2465 80),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3259⟩,⟨⟨(R u80 Z808 80),Z5176,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1632 u16 16) u30 30),(R Z6462 u104 104),(R (R Z1632 u16 16) u30 30),(R (R Z1632 u16 16) u30 30)⟩,⟨Z2690,Z7365,Z2690,Z2690⟩,Z3454⟩⟩,⟨⟨⟨Z141,Z3811,Z141,Z141⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5490 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6824,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2924 57),(R Z7812 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4784 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1251,(R (R Z5775 u36 36) u56 56),Z1251,Z1251⟩,⟨Z2361,(R Z7010 u104 104),Z2361,Z2361⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z670 u69 69),Z5040,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1487 85),Z6081,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2568,Z7165,Z2568,Z2568⟩,Z3294⟩,⟨⟨(R u80 Z826 80),Z5244,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u98 Z1750 98),(R Z6572 u104 104),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u101 Z2734 101),Z7388,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3618,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z954 27),Z5341,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1814 u97 97),(R (R Z6633 u44 44) u108 108),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2801,(R (R Z7671 u44 44) u108 108),Z2801,Z2801⟩⟩,⟨⟨Z192,Z3864,Z192,Z192⟩,⟨Z1157,Z5589,Z1157,Z1157⟩,⟨Z2150,Z6874,Z2150,Z2150⟩,⟨Z2946,(R (R Z7832 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z509,(R Z4888 u8 8),Z509,Z509⟩,⟨(R u91 Z1378 91),(R Z5865 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2407,Z7041,Z2407,Z2407⟩,(R u94 Z3193 94)⟩,⟨⟨(R u80 Z712 80),Z5108,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u94 Z1550 94),Z6150,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2636,Z7260,Z2636,Z2636⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z1002 18),Z5371,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 Z1895 101),Z6714,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2840,(R (R Z7776 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R Z322 u8 8),(R Z4007 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1186 85),Z5688,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2219 u108 108),(R (R Z6910 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z558 91),Z4921,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),(R Z5997 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2431,(R Z7110 u104 104),Z2431,Z2431⟩,Z3220⟩,⟨⟨(R u80 Z754 80),Z5141,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1590 91),Z6246,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7281,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3786,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1040,(R Z5414 u56 56),Z1040,Z1040⟩,⟨(R u37 Z1971 37),(R Z6756 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2894,(R (R (R Z7800 u44 44) u104 104) u108 108),Z2894,Z2894⟩⟩,⟨⟨(R u80 Z387 80),(R Z4607 u56 56),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5743 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2320 101),Z6979,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3077 u44 44)⟩,⟨⟨(R Z615 u108 108),(R Z4992 u36 36),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1429 91),Z6053,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2490 57),(R Z7150 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3264⟩,⟨⟨(R u80 Z812 80),(R Z5183 u56 56),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u80 Z1642 80),(R (R Z6467 u44 44) u108 108),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2695,(R Z7371 u104 104),Z2695,Z2695⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3820,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1111,Z5506,Z1111,Z1111⟩,⟨Z2064,(R Z6857 u104 104),Z2064,Z2064⟩,⟨(R u57 Z2929 57),(R Z7816 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4792 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5785 u36 36) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2376,(R Z7014 u104 104),Z2376,Z2376⟩,(R u121 Z3136 121)⟩,⟨⟨Z680,Z5061,Z680,Z680⟩,⟨(R u94 Z1531 94),Z6086,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u98 Z2579 98),Z7176,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3305⟩,⟨⟨Z830,Z5255,Z830,Z830⟩,⟨(R u98 Z1755 98),Z6592,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7652 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z971 91),Z5350,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1848 98),(R (R Z6637 u44 44) u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2805,Z7678,Z2805,Z2805⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3874,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1169 u21 21),Z5596,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2162,Z6879,Z2162,Z2162⟩,⟨(R u57 Z2952 57),Z7841,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4899 u8 8) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),Z5872,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2414,Z7049,Z2414,Z2414⟩,(R u94 Z3197 94)⟩,⟨⟨(R u94 Z717 94),Z5120,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u27 Z1554 27),Z6162,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2644,(R Z7266 u104 104),Z2644,Z2644⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1008,(R Z5376 u36 36),Z1008,Z1008⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R Z6724 u44 44) u108 108),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2852,(R (R Z7780 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z331,(R Z4175 u56 56),Z331,Z331⟩,⟨(R u85 Z1190 85),(R Z5709 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2276,(R Z6924 u104 104),Z2276,Z2276⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z579,Z4930,Z579,Z579⟩,⟨(R u27 Z1399 27),(R (R Z6002 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,Z7114,Z2435,Z2435⟩,Z3239⟩,⟨⟨(R u80 Z759 80),(R Z5150 u36 36),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1597 91),(R Z6264 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2677,(R Z7335 u104 104),Z2677,Z2677⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3792,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1072 85),(R Z5439 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1995 101),Z6761,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2903,(R Z7804 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u80 Z396 80),Z4667,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1234,Z5750,Z1234,Z1234⟩,⟨Z2332,(R (R Z7002 u44 44) u108 108),Z2332,Z2332⟩,Z3100⟩,⟨⟨Z640,Z4997,Z640,Z640⟩,⟨(R Z1470 u30 30),Z6066,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2523 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3270⟩,⟨⟨(R u80 Z817 80),(R Z5189 u56 56),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u94 (R u80 Z1648 80) 94),Z6476,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,⟨Z2699,(R Z7375 u104 104),Z2699,Z2699⟩,Z3536⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,⟨(R u85 Z1125 85),(R Z5511 u36 36),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2086,(R Z6861 u104 104),Z2086,Z2086⟩,⟨(R u121 Z2933 121),(R (R Z7820 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z472,(R (R Z4809 u8 8) u56 56),Z472,Z472⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5847 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2380,(R (R Z7018 u44 44) u108 108),Z2380,Z2380⟩,(R u121 Z3144 121)⟩,⟨⟨(R u80 Z698 80),Z5075,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u94 Z1536 94),Z6102,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2594,Z7182,Z2594,Z2594⟩,Z3312⟩,⟨⟨(R u18 Z887 18),(R Z5275 u36 36),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2771,Z7656,Z2771,Z2771⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z5358,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),(R (R Z6642 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2824,Z7685,Z2824,Z2824⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3880,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1175 85),Z5633,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2181,(R (R Z6894 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u121 Z2974 121),Z7846,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4903 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1387 91),Z5954,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2420,(R Z7060 u104 104),Z2420,Z2420⟩,Z3201⟩,⟨⟨Z742,Z5125,Z742,Z742⟩,⟨(R u27 Z1564 27),Z6188,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2649,(R Z7270 u104 104),Z2649,Z2649⟩,Z3375⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3749,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1032,(R Z5381 u36 36),Z1032,Z1032⟩,⟨(R u101 Z1940 101),Z6731,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2856,Z7786,Z2856,Z2856⟩⟩,⟨⟨(R Z349 u69 69),Z4271,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1201,(R Z5714 u36 36),Z1201,Z1201⟩,⟨(R u37 Z2291 37),Z6930,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4945,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1404 27),Z6012,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2449,(R (R Z7138 u44 44) u108 108),Z2449,Z2449⟩,Z3247⟩,⟨⟨Z776,Z5162,Z776,Z776⟩,⟨(R Z1628 u30 30),(R (R Z6268 u44 44) u108 108),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2682,Z7340,Z2682,Z2682⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5468 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1999 101),Z6776,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2910 u104 104),(R Z7808 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4755 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1247,(R Z5769 u36 36),Z1247,Z1247⟩,⟨(R Z2351 u38 38),Z7006,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3105⟩,⟨⟨(R Z665 u69 69),Z5029,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1477 94),(R (R Z6073 u44 44) u108 108),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2541,Z7158,Z2541,Z2541⟩,Z3277⟩,⟨⟨(R u80 Z822 80),(R Z5225 u36 36),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6486,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2708 37),(R (R Z7379 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3545⟩⟩,⟨⟨⟨Z184,Z3841,Z184,Z184⟩,⟨(R u94 Z1135 94),Z5526,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u121 Z2102 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2938 121),(R (R Z7824 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z484,(R Z4856 u8 8),Z484,Z484⟩,⟨(R u18 Z1321 18),Z5851,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2388,Z7022,Z2388,Z2388⟩,Z3158⟩,⟨⟨(R u94 Z703 94),(R Z5084 u56 56),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1541 94),Z6134,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2606,Z7229,Z2606,Z2606⟩,Z3316⟩,⟨⟨(R u18 Z898 18),(R Z5308 u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1786 u36 36),(R Z6614 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2778 u38 38),(R Z7662 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z936,Z5328,Z936,Z936⟩,⟨Z1811,(R (R Z6630 u44 44) u108 108),Z1811,Z1811⟩,⟨Z2794,(R (R Z7668 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨Z189,Z3861,Z189,Z189⟩,⟨Z1154,(R Z5544 u36 36),Z1154,Z1154⟩,⟨Z2124,Z6870,Z2124,Z2124⟩,⟨(R u121 Z2943 121),(R (R Z7829 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z506,(R (R Z4865 u8 8) u36 36),Z506,Z506⟩,⟨(R Z1357 u82 82),Z5861,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2403,Z7028,Z2403,Z2403⟩,Z3186⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z5099,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,⟨(R u94 Z1547 94),(R (R Z6142 u44 44) u108 108),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2626,(R Z7257 u104 104),Z2626,Z2626⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z5366,Z999,Z999⟩,⟨(R u101 Z1889 101),(R (R Z6649 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2834,(R Z7773 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R Z296 u69 69),(R Z3979 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1182,Z5650,Z1182,Z1182⟩,⟨Z2211,Z6905,Z2211,Z2211⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z554 91),Z4916,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z5968,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2428,Z7066,Z2428,Z2428⟩,Z3211⟩,⟨⟨(R u80 Z751 80),Z5135,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1572 27),Z6210,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2669 u56 56),(R (R Z7275 u44 44) u108 108),(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1037 u82 82),(R Z5404 u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 Z1962 37),Z6745,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2889,(R (R (R Z7797 u44 44) u104 104) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z382,(R Z4407 u56 56),Z382,Z382⟩,⟨(R Z1223 u56 56),Z5736,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2313 101),Z6976,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3074⟩,⟨⟨(R u80 Z603 80),Z4979,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1426 91),Z6032,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u80 Z2471 80),(R Z7146 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3260⟩,⟨⟨(R u80 Z809 80),Z5177,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u94 Z1634 94),(R Z6464 u104 104),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2691,Z7366,Z2691,Z2691⟩,Z3456⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3816,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1095,Z5494,Z1095,Z1095⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6849 u44 44) u108 108),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2925 57),(R Z7813 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4785 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1252,(R (R Z5779 u36 36) u56 56),Z1252,Z1252⟩,⟨Z2362,(R Z7011 u104 104),Z2362,Z2362⟩,(R u57 Z3118 57)⟩,⟨⟨Z671,Z5049,Z671,Z671⟩,⟨(R u85 Z1493 85),Z6082,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u98 Z2570 98),Z7169,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3299⟩,⟨⟨(R u80 Z827 80),(R Z5248 u36 36),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u98 Z1752 98),(R (R Z6576 u44 44) u108 108),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7389,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z964 91),(R Z5342 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1815 u97 97),(R (R Z6634 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2802,(R (R Z7672 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z193,Z3866,Z193,Z193⟩,⟨Z1158,Z5591,Z1158,Z1158⟩,⟨(R u98 Z2152 98),Z6875,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 Z2947 57),Z7833,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z510,(R (R Z4890 u8 8) u56 56),Z510,Z510⟩,⟨(R u91 Z1379 91),(R Z5869 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2409,Z7044,Z2409,Z2409⟩,(R u94 Z3194 94)⟩,⟨⟨(R u94 (R u80 Z713 80) 94),(R Z5111 u56 56),(R u94 (R u80 Z713 80) 94),(R u94 (R u80 Z713 80) 94)⟩,⟨(R u94 Z1551 94),Z6154,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2639,Z7261,Z2639,Z2639⟩,Z3351⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3706,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1003 18),Z5372,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1896 101),Z6715,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2841,(R (R Z7777 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4033 u8 8) u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1187 85),(R Z5689 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2220 u108 108),Z6915,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z2999⟩,⟨⟨Z560,Z4923,Z560,Z560⟩,⟨(R u27 Z1396 27),(R Z5998 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2432,(R (R Z7111 u44 44) u108 108),Z2432,Z2432⟩,Z3233⟩,⟨⟨(R u80 Z755 80),(R Z5144 u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1591 91),Z6247,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2674,Z7283,Z2674,Z2674⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3787,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1041 u82 82),Z5415,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1972 37),(R (R Z6757 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2896,(R (R (R Z7801 u44 44) u104 104) u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u80 Z390 80),(R Z4633 u56 56),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1231,(R Z5747 u56 56),Z1231,Z1231⟩,⟨(R u101 Z2322 101),Z6980,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3089⟩,⟨⟨Z618,Z4993,Z618,Z618⟩,⟨(R u91 Z1430 91),Z6054,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2499 57),(R Z7151 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3265⟩,⟨⟨(R u80 Z814 80),Z5184,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R (R Z6468 u44 44) u108 108),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨Z2696,(R Z7372 u104 104),Z2696,Z2696⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3823,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u18 Z1114 18),Z5507,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u57 Z2067 57),(R Z6858 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),(R Z7817 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z455,(R (R Z4795 u8 8) u56 56),Z455,Z455⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5829,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2377,(R Z7015 u104 104),Z2377,Z2377⟩,(R u121 Z3137 121)⟩,⟨⟨Z689,Z5066,Z689,Z689⟩,⟨(R u94 Z1533 94),Z6087,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u98 Z2581 98),Z7179,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3308⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5256,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u98 Z1758 98),Z6596,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7653 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),Z5351,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1854,(R (R Z6639 u44 44) u108 108),Z1854,Z1854⟩,⟨Z2806,Z7679,Z2806,Z2806⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R Z1170 u21 21),(R Z5598 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u98 Z2163 98),Z6889,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2953 57),Z7842,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4900 u8 8) u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),Z5907,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2415,Z7050,Z2415,Z2415⟩,Z3198⟩,⟨⟨Z724,Z5121,Z724,Z724⟩,⟨(R u27 Z1558 27),Z6166,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2645,(R Z7267 u104 104),Z2645,Z2645⟩,Z3359⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3722,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1021,(R Z5377 u36 36),Z1021,Z1021⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6725,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2853,(R (R Z7781 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z334,(R Z4237 u56 56),Z334,Z334⟩,⟨Z1193,(R Z5710 u36 36),Z1193,Z1193⟩,⟨(R u37 Z2278 37),(R (R Z6925 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z586 u16 16),Z4932,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1400 27),(R (R Z6004 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2437,Z7115,Z2437,Z2437⟩,Z3240⟩,⟨⟨(R u80 Z760 80),(R (R Z5153 u36 36) u56 56),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1598 91),(R (R Z6265 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2678,(R (R Z7336 u44 44) u108 108),Z2678,Z2678⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1073 85),Z5461,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1996 101),(R Z6771 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2906 u104 104),(R Z7805 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4695 u56 56),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1236,Z5751,Z1236,Z1236⟩,⟨Z2341,Z7003,Z2341,Z2341⟩,(R Z3101 u108 108)⟩,⟨⟨Z642,Z4999,Z642,Z642⟩,⟨(R (R Z1472 u21 21) u30 30),Z6068,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u121 Z2525 121),(R (R Z7155 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3271⟩,⟨⟨(R u80 Z818 80),Z5191,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u80 Z1649 80),Z6478,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2700,(R Z7376 u104 104),Z2700,Z2700⟩,Z3539⟩⟩,⟨⟨⟨Z176,Z3835,Z176,Z176⟩,⟨(R u94 (R u85 Z1129 85) 94),Z5514,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u121 Z2093 121),(R Z6862 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),(R (R Z7821 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z475,(R (R Z4828 u8 8) u36 36),Z475,Z475⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5848 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2381,(R (R Z7019 u44 44) u108 108),Z2381,Z2381⟩,(R u121 Z3149 121)⟩,⟨⟨(R u80 Z699 80),Z5076,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u94 Z1537 94),Z6108,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2597,Z7184,Z2597,Z2597⟩,Z3313⟩,⟨⟨(R u18 Z892 18),Z5285,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7657,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z982 91),Z5360,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),(R (R Z6643 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2827 u56 56),(R (R (R Z7769 u44 44) u104 104) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z272 u38 38),Z3881,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1176 85),(R Z5634 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2193 u44 44),Z6895,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2975 121),Z7847,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4907,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),Z5956,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,(R (R Z7061 u44 44) u108 108),Z2421,Z2421⟩,(R u94 Z3202 94)⟩,⟨⟨Z744,(R Z5128 u36 36),Z744,Z744⟩,⟨(R u27 Z1565 27),Z6200,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2651,(R Z7271 u104 104),Z2651,Z2651⟩,Z3376⟩⟩,⟨⟨⟨Z88,Z3750,Z88,Z88⟩,⟨Z1033,(R Z5399 u56 56),Z1033,Z1033⟩,⟨(R u101 Z1941 101),(R (R Z6741 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2857,Z7787,Z2857,Z2857⟩⟩,⟨⟨(R Z350 u69 69),Z4301,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1202,(R Z5715 u36 36),Z1202,Z1202⟩,⟨(R u101 Z2304 101),Z6931,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u80 Z592 80),(R Z4948 u56 56),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1422 91),Z6014,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2458 u16 16) u44 44),Z7139,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3251⟩,⟨⟨(R u80 Z804 80),Z5173,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1629 u16 16) u30 30),Z6280,(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨Z2684,Z7341,Z2684,Z2684⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3805,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z5469 u36 36) u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z2000 101),Z6820,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2911 u104 104),(R Z7809 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4758 u8 8) u36 36),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1248,(R (R Z5770 u36 36) u56 56),Z1248,Z1248⟩,⟨(R Z2353 u38 38),Z7007,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z666 u69 69),Z5036,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R (R Z6074 u44 44) u108 108),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u18 Z2548 18),Z7159,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3280⟩,⟨⟨(R u80 Z823 80),Z5228,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6569 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2722 u21 21),(R (R Z7380 u44 44) u108 108),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3546⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,⟨(R u94 Z1136 94),Z5527,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u121 Z2106 121),(R (R Z6866 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),(R (R Z7825 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z485,(R Z4857 u8 8),Z485,Z485⟩,⟨(R u18 Z1322 18),Z5852,(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨Z2389,Z7023,Z2389,Z2389⟩,Z3166⟩,⟨⟨Z704,Z5085,Z704,Z704⟩,⟨(R u94 Z1542 94),(R Z6137 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2616,(R Z7230 u104 104),Z2616,Z2616⟩,Z3317⟩,⟨⟨(R u18 Z904 18),Z5320,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R Z1787 u36 36),(R Z6616 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7663 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29217 ok29217)
