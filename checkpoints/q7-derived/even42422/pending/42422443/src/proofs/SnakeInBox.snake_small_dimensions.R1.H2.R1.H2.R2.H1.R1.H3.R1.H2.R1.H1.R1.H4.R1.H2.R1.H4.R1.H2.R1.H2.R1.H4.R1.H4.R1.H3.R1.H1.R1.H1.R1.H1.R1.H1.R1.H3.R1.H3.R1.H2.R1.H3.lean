import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s31219 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3293461) (lf 155655) (lf 155655)) (node (lf 106113677910173) (lf 1117010368419266646) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 1153057303689166860) (lf 12819325087) (lf 12819325087)) (node (lf 66527500754985) (lf 8560009904213916385294) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918828891447050372) (lf 3391829) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4094042157) (lf 138550008840236) (lf 4094042157) (lf 4094042157)) (node (lf 1925327) (lf 990888681219186736) (lf 1925327) (lf 1925327)) (node (lf 17248936173) (lf 129752305074196) (lf 17248936173) (lf 17248936173))) (node (node (lf 14429642887) (lf 13087522846) (lf 14429642887) (lf 14429642887)) (node (lf 434227) (lf 8264916056523206393896) (lf 434227) (lf 434227)) (node (lf 1108007568553853078) (lf 9445363544462503018504) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872496543863466164280) (lf 129753110380576) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86322065875085) (lf 878300894658461736) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 9298185932829023305780) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161194702) (lf 6936696424625011425292) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099734106302) (lf 129757271130206) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597603) (lf 3227941) (lf 1597603) (lf 1597603)) (node (lf 3557138473) (lf 92369177608216) (lf 3557138473) (lf 3557138473)) (node (lf 106115691323553) (lf 846775146168942612) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 8560181040999756775438) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574514024582) (lf 3514795) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7315365933) (lf 13423345728) (lf 7315365933) (lf 7315365933)) (node (lf 5302181903) (lf 13288128563) (lf 5302181903) (lf 5302181903)) (node (lf 1153052362330144944) (lf 8560009910810986151962) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 720660063086346376) (lf 14228676692) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1098981675319574676) (lf 9371810772940340330536) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14967070875) (lf 8117288043145546956808) (lf 14967070875) (lf 14967070875)) (node (lf 16980599003) (lf 8191201142220318539824) (lf 16980599003) (lf 16980599003))) (node (node (lf 6936696433977169445004) (lf 1008913530458210348) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311901) (lf 9150612004428334268512) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821471) (lf 8117414146134136815628) (lf 17248821471) (lf 17248821471)) (node (lf 17249067261) (lf 8707908159957497610334) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 10134610055) (lf 10134610055)) (node (lf 11745419427) (lf 123155772080156) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 12013748250) (lf 1859779) (lf 1859779)) (node (lf 1639370194860933164) (lf 9445795893325266255886) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 138553498501216) (lf 7449485359) (lf 7449485359)) (node (lf 1679561) (lf 15570231400) (lf 1679561) (lf 1679561)) (node (lf 9224480056518695862450) (lf 120956614574106) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120407194837147) (lf 878296495538143256) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023575) (lf 8264925065921484406828) (lf 2023575) (lf 2023575)) (node (lf 123709890978005) (lf 130851011411976) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658288700) (lf 8781650074967428808752) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606352326811) (lf 109964250480692) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021021) (lf 806222407751811080) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 8560280119092047478796) (lf 1876069) (lf 1876069)) (lf 17248821441))) (node (node (node (lf 756688309476966532) (lf 3178821) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128105521160329) (lf 123156577386536) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012103) (lf 16577200160) (lf 15638012103) (lf 15638012103)) (node (lf 69826438291503) (lf 7305703368091958116372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230220957885309074) (lf 3539321) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 7822203199355556839452) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879316) (lf 1062971569863491678) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549845) (lf 8191147090228696973344) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069837) (lf 954870333855924252) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526425) (lf 8486511174787770613804) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 81373255860236) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104127525053) (lf 8781695117560772362300) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140077751713934) (lf 1135012668542779456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808193998979228) (lf 1112477078286237708) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892455) (lf 6936642382528994508814) (lf 1892455) (lf 1892455)) (lf 3326217)))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 1117015862219309152) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 846775145766289422) (lf 17114325151) (lf 17114325151)) (node (lf 15638257893) (lf 96766553096206) (lf 15638257893) (lf 15638257893))) (node (node (lf 25840603750407) (lf 3178845) (lf 25840603750407) (lf 25840603750407)) (node (lf 368653) (lf 116559910174766) (lf 368653) (lf 368653)) (node (lf 1925339) (lf 1044931877552939056) (lf 1925339) (lf 1925339)) (node (lf 1958121) (lf 8707854076080038838292) (lf 1958121) (lf 1958121))) (node (node (lf 10330320810210796666888) (lf 13087637548) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1532083) (lf 6641611585233067819048) (lf 1532083) (lf 1532083)) (node (lf 8255152219) (lf 78074452492296) (lf 8255152219) (lf 8255152219)) (node (lf 1153058410315284664) (lf 8707854082677108604960) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230797) (lf 1026927928699289640) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026781) (lf 9298167925027583557696) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918370892693662) (lf 8707583855704349605900) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2105473) (lf 130857453863016) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (node (lf 160532187676712) (lf 105563317338136) (lf 160532187676712) (lf 160532187676712)) (node (lf 141300197728441) (lf 9933086740) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449960547) (lf 122055320911886) (lf 7449960547) (lf 7449960547))) (node (node (lf 5570256915) (lf 3457383) (lf 5570256915) (lf 5570256915)) (node (lf 130304812916909) (lf 136352327729216) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695943) (lf 1044943972181000243) (lf 1695943) (lf 1695943)) (node (lf 2007267) (lf 7305703371390492999706) (lf 2007267) (lf 2007267))) (node (node (lf 828750302635262088) (lf 15033983072) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564857) (lf 8412670153098246389800) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 8117360100739585015816) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 8560181059691454447664) (lf 17114816699) (lf 17114816699))) (node (node (lf 8117414155484147122316) (lf 1116999921515298860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570745373) (lf 9372063005305799114848) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101304993) (lf 108861046964236) (lf 15101304993) (lf 15101304993)) (node (lf 141304358969537) (lf 8781713156148537688168) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 13356032135) (lf 13356032135)) (node (lf 15503515783) (lf 139648446742556) (lf 15503515783) (lf 15503515783)) (node (lf 21744091220) (lf 1044919782925033498) (lf 21744091220) (lf 21744091220)) (node (lf 15906726117) (lf 6936669407425293664276) (lf 15906726117) (lf 15906726117))) (node (node (lf 10182981059645553180693) (lf 3342703) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 7449468943) (lf 138553766936676) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 15972810803) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 130852219371546) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618172539944263818) (lf 963877532842246168) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120639541) (lf 9297969755648862617644) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 9445723832432693313544) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180253) (lf 8560181066288524214332) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606352326799) (lf 1026927929504596020) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557073053) (lf 806241099449761800) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315726437) (lf 8560289126291302236172) (lf 7315726437) (lf 7315726437)) (lf 3227907))) (node (node (node (lf 900812294652502148) (lf 3293509) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1044936279962468488) (lf 138549740404776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127556839325832) (lf 1062947929088426016) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943847) (lf 8560081965106489327636) (lf 16040943847) (lf 16040943847))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 1369121227842879528) (lf 8264979100320919928860) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 120960574963860) (lf 1071984266676387944) (lf 120960574963860) (lf 120960574963860)) (node (lf 991351) (lf 7305757417884556427296) (lf 991351) (lf 991351))) (node (node (lf 51129505521685) (lf 1144021518205829148) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622809) (lf 9371972904725949218860) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 8781316788803793485836) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513899808129212) (lf 129755660517446) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53328528793625) (lf 123158725681248) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592287) (lf 1112497969007476748) (lf 4362592287) (lf 4362592287)) (node (lf 128108608643271) (lf 8707529813608332689422) (lf 128108608643271) (lf 128108608643271)) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3293467) (lf 1204359) (lf 1204359)) (node (lf 123708011454617) (lf 1144037463741677664) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567457) (lf 1044933529370951694) (lf 70922862567457) (lf 70922862567457)) (node (lf 15638241481) (lf 8781442890692871716878) (lf 15638241481) (lf 15638241481))) (node (node (lf 1216014783430647814) (lf 3293533) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7315234829) (lf 136351119769646) (lf 7315234829) (lf 7315234829)) (node (lf 1810637) (lf 1071955129416925232) (lf 1810637) (lf 1810637)) (node (lf 17248919785) (lf 8707908119275567382548) (lf 17248919785) (lf 17248919785))) (node (node (lf 88520954929301) (lf 13087703092) (lf 88520954929301) (lf 88520954929301)) (node (lf 4094074901) (lf 9297942731852075089960) (lf 4094074901) (lf 4094074901)) (node (lf 6107586587) (lf 8117233999950018412552) (lf 6107586587) (lf 6107586587)) (node (lf 8523849851) (lf 8707908125872637149216) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506840682645) (lf 837764098019508268) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860085) (lf 1117015866312949856) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051105) (lf 96766418878476) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023808609) (lf 140753461313646) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1543577607) (lf 3309867) (lf 1543577607) (lf 1543577607)) (node (lf 1315106070263595048) (lf 125354526933016) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 141300197630113) (lf 792718200235491354) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846266603) (lf 140747018862606) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403111059) (lf 3178861) (lf 10403111059) (lf 10403111059)) (node (lf 129754989985965) (lf 16913072252) (lf 129754989985965) (lf 129754989985965)) (node (lf 14966972615) (lf 1153030368271532102) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 8560081968405024210970) (lf 2023651) (lf 2023651))) (node (node (lf 32437673615379) (lf 16644137080) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564851) (lf 9371954888128416448552) (lf 1564851) (lf 1564851)) (node (lf 53332555767837) (lf 8560136001704948105224) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 129754184122416) (lf 2072701) (lf 2072701))) (node (node (lf 34636831121435) (lf 1144021519279570988) (lf 34636831121435) (lf 34636831121435)) (node (lf 106115557187765) (lf 9372081021903331885156) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913040483) (lf 8781541968785162420236) (lf 6913040483) (lf 6913040483)) (lf 141304224751841))) (node (node (node (lf 1188972293469052934) (lf 3309885) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7046832169) (lf 123155906297886) (lf 7046832169) (lf 7046832169)) (node (lf 1468229558850871302) (lf 1153006175592538138) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16980484325) (lf 9445426601454356086804) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321931657349) (lf 3506547) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403384938639) (lf 139654889193596) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 17181335680) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 9445723842328297963546) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888236565) (lf 711654512359882780) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825541145) (lf 8412553061706957799468) (lf 3825541145) (lf 3825541145)) (node (lf 139103053652125) (lf 9445777875628221857800) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224719069) (lf 129754989428796) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218076303) (lf 1135009370007896122) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971885) (lf 999873890375589896) (lf 139100905971885) (lf 139100905971885)) (node (lf 7852630117) (lf 8707908114877520871436) (lf 7852630117) (lf 7852630117)) (lf 3326211))) (node (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 7181033517) (lf 102266124582956) (lf 7181033517) (lf 7181033517)) (node (lf 181426532859982) (lf 846773490995847216) (lf 181426532859982) (lf 181426532859982)) (node (lf 16040911023) (lf 8117414150532183326740) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893331) (lf 3383707) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783081) (lf 954873082634993692) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 1153051258992459884) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 8707709967489032486944) (lf 2040055) (lf 2040055))) (node (node (lf 33537050976269) (lf 864777999202385950) (lf 33537050976269) (lf 33537050976269)) (node (lf 8254873627) (lf 1026930677881012270) (lf 8254873627) (lf 8254873627)) (node (lf 123710025195735) (lf 7305604284502109274124) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023726687) (lf 8707854103567829532742) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53330676293661) (lf 1008922877850550356) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228243487) (lf 999897532962947084) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394310) (lf 6936669404126758780942) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211535)))) (node (node (node (node (lf 1335435) (lf 3211553) (lf 1335435) (lf 1335435)) (node (lf 1008911880453079196) (lf 1144050654123114616) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96718788228421268288241696) (lf 720657307662549012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016041) (lf 8560136005003482988558) (lf 16712016041) (lf 16712016041))) (node (node (lf 783713206178758790) (lf 3277151) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33538393350157) (lf 116560312827956) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738445) (lf 990895278289027123) (lf 14832738445) (lf 14832738445)) (node (lf 1941681) (lf 9445804903823055896596) (lf 1941681) (lf 1941681))) (node (node (lf 101715631349909) (lf 13087801408) (lf 101715631349909) (lf 101715631349909)) (node (lf 846777897163571348) (lf 900825489865179176) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16846135515) (lf 9445426594857286320136) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 9445795903220870905888) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914386137229) (lf 954857688331354156) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977645) (lf 1144040762612105318) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585337444088905760) (lf 8707655913298387664908) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 70926889590849) (lf 9445777921807710224476) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 9597689991) (lf 9597689991)) (node (lf 11342766243) (lf 98966515908636) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 846775146571595802) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941613) (lf 8707908115977032499214) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074131) (lf 3309933) (lf 46730922074131) (lf 46730922074131)) (node (lf 1062952877965025420) (lf 139652204838996) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972559) (lf 14898937907) (lf 14966972559) (lf 14966972559)) (node (lf 2056371) (lf 8117414153830718210074) (lf 2056371) (lf 2056371))) (node (node (lf 10404369013426366930962) (lf 17046790270) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564823) (lf 9298275998224501112872) (lf 1564823) (lf 1564823)) (node (lf 12839366271999406669852) (lf 120955406614536) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889361469) (lf 8560280138883256778800) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 86441664369572614550765582) (lf 963877534318641198) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399665309) (lf 2023475) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772475619) (lf 127552744914956) (lf 15772475619) (lf 15772475619)) (lf 141304224555201))) (node (node (node (lf 145138219417609) (lf 3408193) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121824393) (lf 102265856147496) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489772093634) (lf 846764694902824992) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9298226494919463764140) (lf 8117288049742616723476) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136316053) (lf 3424633) (lf 117110136316053) (lf 117110136316053)) (node (lf 1071953480082833550) (lf 8412471988117571960860) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6241820755) (lf 1062970470351863900) (lf 6241820755) (lf 6241820755)) (node (lf 16712114405) (lf 9445795899922336022554) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944730714125) (lf 837755301926486044) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622761) (lf 1026930677746794540) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811278492) (lf 5682263784414951669772) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224522429) (lf 8560280145480326545468) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8191075032088930599054) (lf 1008913531800387648) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401697964) (lf 1071955126732570632) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 129757943210210) (lf 9445804899425009385484) (lf 129757943210210) (lf 129757943210210)) (lf 3178761))) (node (node (node (lf 147337511141389) (lf 3244363) (lf 147337511141389) (lf 147337511141389)) (node (lf 163834346553388) (lf 117659287601196) (lf 163834346553388) (lf 163834346553388)) (node (lf 1925325) (lf 1112497971423395888) (lf 1925325) (lf 1925325)) (node (lf 140203773485231) (lf 9445624759837960749076) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546515) (lf 13087473688) (lf 10671546515) (lf 10671546515)) (node (lf 12953460909) (lf 9371954881531346681884) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 76974940848136) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 9445624766435030515744) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 1134993976845107230) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844221082) (lf 9150611976940543574062) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 8707556834106585333772) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887647) (lf 129757136912476) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756967207516225564) (lf 1144030866671910996) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 1062947927746248716) (lf 12953575599) (lf 12953575599)) (node (lf 9076870067985174806694) (lf 9445426598155821203470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326223))))) (node (node (node (node (node (lf 17314234374) (lf 3375385) (lf 17314234374) (lf 17314234374)) (node (lf 123705863954589) (lf 1144031966183538774) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325179) (lf 806232303759261710) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 8707583856803861233678) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828892453707914) (lf 3490133) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288702989) (lf 139649520484396) (lf 3288702989) (lf 3288702989)) (node (lf 1695883) (lf 990890336124108848) (lf 1695883) (lf 1695883)) (node (lf 1958125) (lf 130851816718356) (lf 1958125) (lf 1958125))) (node (node (lf 1253401) (lf 11275427880) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 8412490009113151242280) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 5460875831733246869512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 130852622024736) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103914386186389) (lf 109964250382376) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 9298185936127558189114) (lf 1548349) (lf 1548349)) (node (lf 8265145767599913156766) (lf 87970325725196) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099733975230) (lf 130856782774366) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6778363945) (lf 94568200896536) (lf 6778363945) (lf 6778363945)) (node (lf 141300197744801) (lf 891794094777851924) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449976939) (lf 8781541969884674048014) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 3539297) (lf 1204243) (lf 1204243)) (node (lf 7315234829) (lf 116561118134336) (lf 7315234829) (lf 7315234829)) (node (lf 7449862223) (lf 13289021510) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 8707583863400931000346) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302635278484) (lf 14362435670) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 466967) (lf 1026930677478359080) (lf 466967) (lf 466967)) (node (lf 14698569883) (lf 9445453616455050592264) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 8707709976285125509168) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117288054694580748428) (lf 1026927928967725100) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33538661785629) (lf 9371972933313251541088) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101321377) (lf 8560136003903971360780) (lf 15101321377) (lf 15101321377)) (node (lf 141304359002337) (lf 8781695136252470034526) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 11208351879) (lf 11208351879)) (node (lf 15503515811) (lf 125354795368476) (lf 15503515811) (lf 15503515811)) (node (lf 21744091220) (lf 10335739930) (lf 21744091220) (lf 21744091220)) (node (lf 1639378441399517228) (lf 9445804900524521013262) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10182836931263069331474) (lf 3260783) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 26941189316623) (lf 139653010145376) (lf 26941189316623) (lf 26941189316623)) (node (lf 1843405) (lf 16577790056) (lf 1843405) (lf 1843405)) (node (lf 2007157) (lf 122056126218266) (lf 2007157) (lf 2007157))) (node (node (lf 120409073901723) (lf 878297595049787416) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361316282518) (lf 9297942734051098345516) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890977949) (lf 140746616209416) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224768237) (lf 8707908134668730171440) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521357582479) (lf 954870335466537012) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138605) (lf 693629112828510216) (lf 106115557138605) (lf 106115557138605)) (node (lf 7047258211) (lf 8707854071681992327180) (lf 7047258211) (lf 7047258211)) (lf 9482770506747171569856))) (node (node (node (lf 900803497552822404) (lf 3195205) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 828759099802173576) (lf 125355600674856) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512009) (lf 990879885126164512) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538450182222) (lf 96766955749396) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7822230218758660702340) (lf 3187075) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 6862999529118679597084) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785941) (lf 1112518865231642718) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 8560081971703559094304) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569883) (lf 1008892087766876188) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711688377) (lf 8486529189186280128556) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 8117234002149041668108) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131228) (lf 120959567364166) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1318945) (lf 1144019867797536832) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 806241099718197260) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 81373390077966) (lf 61029942616135) (lf 61029942616135)) (lf 3178765)))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (node (lf 106113677893785) (lf 1117015865977405536) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 9529876494) (lf 1581121) (lf 1581121)) (node (lf 15638257865) (lf 8117360104038119899150) (lf 15638257865) (lf 15638257865))) (node (node (lf 43433863536647) (lf 3195229) (lf 43433863536647) (lf 43433863536647)) (node (lf 892973) (lf 123156980039726) (lf 892973) (lf 892973)) (node (lf 1794187) (lf 1044933531652653104) (lf 1794187) (lf 1794187)) (node (lf 2105583) (lf 9445723839029763080212) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345598996) (lf 11678081070) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466531) (lf 8264925063722461151272) (lf 1466531) (lf 1466531)) (node (lf 6241869851) (lf 8190993954647226564616) (lf 6241869851) (lf 6241869851)) (node (lf 1121531563521933496) (lf 8781641058972081029152) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121508719730843) (lf 783720902490964012) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 9371954901322555981888) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371950412022486253726) (lf 8781370831999322030092) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841401) (lf 140753058660456) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 81373256810629) (lf 3195179) (lf 81373256810629) (lf 81373256810629)) (node (lf 1315106070263595048) (lf 13423018008) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 106115557105825) (lf 1044916484390150164) (lf 106115557105825) (lf 106115557105825)) (node (lf 909419) (lf 127552879132686) (lf 909419) (lf 909419))) (node (node (lf 10134659219) (lf 3539303) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577741) (lf 138551351017536) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827023) (lf 1044943977214443590) (lf 1827023) (lf 1827023)) (node (lf 2007251) (lf 96767358402586) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 15301959780) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 8412724196293774934056) (lf 1515687) (lf 1515687)) (node (lf 68725718605909) (lf 8707655911099364409352) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 120958090969136) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615890572) (lf 1135001673426501676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 95507501207548606221221916) (lf 9372081019704308629600) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345474209) (lf 8117459182130410602508) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249067233) (lf 9445795942803289505896) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 92369580261406) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1071941381091909658) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 84672327663636) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524477583) (lf 139653278580836) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 15973376110) (lf 5704933395) (lf 5704933395)) (node (lf 8121131061) (lf 140747824168986) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043618171440365453450) (lf 1008913529116033048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543145) (lf 7084387488397454164012) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 8560289124092278980616) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180221) (lf 120958896275516) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365609119) (lf 864793392365174842) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472877) (lf 891811141637423112) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315726437) (lf 8707863078881247084556) (lf 7315726437) (lf 7315726437)) (lf 3252619))) (node (node (node (lf 1155211) (lf 3342661) (lf 1155211) (lf 1155211)) (node (lf 8560118009301034123400) (lf 139649252048936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 745551) (lf 1112518861070893088) (lf 745551) (lf 745551)) (node (lf 17114718443) (lf 8781442893991406600212) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080579607) (lf 3416479) (lf 2080579607) (lf 2080579607)) (node (lf 1369129474381430828) (lf 9150422815860589019164) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134154714497172) (lf 1153049059969204328) (lf 134154714497172) (lf 134154714497172)) (node (lf 1040503) (lf 103364830920736) (lf 1040503) (lf 1040503))) (node (node (lf 33537319477261) (lf 774706006654812190) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 8412580084404233699374) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 5903651734897633214476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9335178535360133824700) (lf 130855172161606) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53330676293663) (lf 125357748936804) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523358271) (lf 12013633548) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777095) (lf 8781316789903305113614) (lf 131407277777095) (lf 131407277777095)) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3326235) (lf 1335431) (lf 1335431)) (node (lf 864779649745649816) (lf 1035953271707844708) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35737953509409) (lf 1062947927880466446) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638241449) (lf 7305757407988951777294) (lf 15638241449) (lf 15638241449))) (node (node (lf 1216014783430770703) (lf 3342685) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094042157) (lf 139649654702126) (lf 4094042157) (lf 4094042157)) (node (lf 1941709) (lf 891816085010481203) (lf 1941709) (lf 1941709)) (node (lf 1941737) (lf 9445777882225291624468) (lf 1941737) (lf 1941737))) (node (node (lf 84122774184073) (lf 12483387450) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568025198314593337364) (lf 9371729708147047514152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8255135771) (lf 8559955857719852957704) (lf 8255135771) (lf 8255135771)) (node (lf 8389615723) (lf 8781695102167609573408) (lf 8389615723) (lf 8389615723))) (node (node (lf 103914654638221) (lf 878304193461829676) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064438813) (lf 1035953272043389028) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329633) (lf 8117360102938608271372) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023808577) (lf 8560289170271767347292) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 4764803079) (lf 4764803079)) (node (lf 3154452519) (lf 138548666662936) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 806241100657721370) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040943843) (lf 8560280120191559106574) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161240211) (lf 3195245) (lf 14161240211) (lf 14161240211)) (node (lf 129754184654988) (lf 17047289982) (lf 129754184654988) (lf 129754184654988)) (node (lf 16040714439) (lf 14764703795) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 8707655920994969059354) (lf 2023603) (lf 2023603))) (node (node (lf 10404224882845128286226) (lf 16644595832) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466535) (lf 9150611973642008690728) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 108860778528776) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558109) (lf 130853695766576) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 52229017165851) (lf 810743599766863918) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 135801497608240) (lf 106115557187757) (lf 106115557187757)) (node (lf 7181475939) (lf 9445624755439914237964) (lf 7181475939) (lf 7181475939)) (lf 141304224751809))) (node (node (node (lf 145137145552902) (lf 3326269) (lf 145137145552902) (lf 145137145552902)) (node (lf 7046766601) (lf 94569274638376) (lf 7046766601) (lf 7046766601)) (node (lf 1468229559387742214) (lf 1153019921233346586) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15906676909) (lf 6493974571253223391252) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (node (lf 131404458745999) (lf 5829873772398985314328) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 17180917879) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 8707863086577828479002) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236557) (lf 774704907143184412) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 9297996777246626889772) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344076) (lf 9445795890026731372552) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719037) (lf 130854501072956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122606218043535) (lf 1135014320964337722) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971869) (lf 1044933528968298504) (lf 139100905971869) (lf 139100905971869)) (node (lf 893029) (lf 8781695091172493295628) (lf 893029) (lf 893029)) (lf 3514795))) (node (node (node (lf 17985404941) (lf 3293511) (lf 17985404941) (lf 17985404941)) (node (lf 163831125229612) (lf 105564659515436) (lf 163831125229612) (lf 163831125229612)) (node (lf 1695949) (lf 846775148047990832) (lf 1695949) (lf 1695949)) (node (lf 17114718415) (lf 8560136008302017871892) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671562903) (lf 3539327) (lf 10671562903) (lf 10671562903)) (node (lf 11879702697) (lf 8265105201110486532124) (lf 11879702697) (lf 11879702697)) (node (lf 12618104422856248672278) (lf 1153052358504087662) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089207) (lf 8781496943784004911136) (lf 2089207) (lf 2089207))) (node (node (lf 51129237020685) (lf 954870333990141982) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 1035937877135769646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862875) (lf 84671790792716) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457138711704186634747966) (lf 9445723866517553774662) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53330676293657) (lf 1026937276360065108) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341871) (lf 1112511163147206668) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 84671925010446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244303)))) (node (node (node (node (lf 1597579) (lf 3277089) (lf 1597579) (lf 1597579)) (node (lf 1008911880453079192) (lf 1144050657881211000) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96718788228421268288176160) (lf 792714901700608020) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15638012073) (lf 8781496933888400261134) (lf 15638012073) (lf 15638012073))) (node (node (lf 927828394254614662) (lf 3318163) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 59927477755949) (lf 138550545711156) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906480269) (lf 999902477677985843) (lf 15906480269) (lf 15906480269)) (node (lf 2105577) (lf 6936696432321592819738) (lf 2105577) (lf 2105577))) (node (node (lf 101715094446217) (lf 1638539) (lf 101715094446217) (lf 101715094446217)) (node (lf 1098981675520925874) (lf 8265006128515753967656) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832853147) (lf 6493974564656153624584) (lf 14832853147) (lf 14832853147)) (node (lf 8255266875) (lf 9445804910420125663264) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506572181645) (lf 963864887586111532) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221977629) (lf 9371954912317672259668) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321437) (lf 8781442889593360089100) (lf 15101321437) (lf 15101321437)) (node (lf 70926889394241) (lf 8781713149551467921500) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 10134560903) (lf 10134560903)) (node (lf 11745435815) (lf 102265050841116) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 891797393312735258) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 68726792478821) (lf 8781695092272004923406) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 16577708126) (lf 16040714383) (lf 16040714383)) (node (lf 1859795) (lf 8560136011600552755226) (lf 1859795) (lf 1859795))) (node (node (lf 10404369013426501148690) (lf 17047249022) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 2023615) (lf 9372062974519473537064) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861148) (lf 122054918258696) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366109) (lf 8707854091473201627184) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88521357615255) (lf 1008913530592428078) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021045) (lf 135805256138803) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 129751768203276) (lf 15504007331) (lf 15504007331)) (lf 17249018081))) (node (node (node (lf 92919001325703) (lf 3440961) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 105564391079976) (lf 128104447402121) (lf 128104447402121)) (node (lf 7896134315035445444742) (lf 891800691847618592) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 8560009907512451268628) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (node (lf 1071961176731410574) (lf 6641602571436743295004) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5704933397) (lf 1112518865097424988) (lf 5704933397) (lf 5704933397)) (node (lf 16712114389) (lf 7305703374689027883040) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537051025429) (lf 878304192388087836) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622745) (lf 8412670155297269645356) (lf 12416622745) (lf 12416622745)) (node (lf 9298154428528259072156) (lf 5903624713299868942348) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664527069) (lf 8707854098070271393852) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627843104918) (lf 1026927930309902400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697948) (lf 1153019920025387016) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134155989721314) (lf 5682263785514463297550) (lf 134155989721314) (lf 134155989721314)) (lf 3211529))) (node (node (node (lf 95118293049477) (lf 3260747) (lf 95118293049477) (lf 95118293049477)) (node (lf 163834346553390) (lf 123156845821996) (lf 163834346553390) (lf 163834346553390)) (node (lf 1679499) (lf 11811577904) (lf 1679499) (lf 1679499)) (node (lf 140203773452463) (lf 120956211920916) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642899) (lf 10470121500) (lf 14429642899) (lf 14429642899)) (node (lf 12953460905) (lf 9372062967922403770396) (lf 12953460905) (lf 12953460905)) (node (lf 1108007568553951430) (lf 8190984947447971807240) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259515496) (lf 120957017227296) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88521223397517) (lf 1144001176099864606) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004373065261234) (lf 9371972905825460846638) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245099679) (lf 8781343810401557757964) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358756543) (lf 130856648556636) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10625756967207516225560) (lf 1008923977362178134) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 1071955127001006092) (lf 12953575583) (lf 12953575583)) (node (lf 1908841) (lf 6493974567954688507918) (lf 1908841) (lf 1908841)) (lf 3178773))))) (node (node (node (node (node (lf 1106053) (lf 3424537) (lf 1106053) (lf 1106053)) (node (lf 106113677910169) (lf 1026943873429831776) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226783) (lf 1112477078420455438) (lf 12819226783) (lf 12819226783)) (node (lf 1621353597059760168) (lf 9445453619753585475598) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7527046286980775231620) (lf 3359063) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7315267629) (lf 105564793733166) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 999897535378866224) (lf 1794243) (lf 1794243)) (node (lf 16040960177) (lf 140747421515796) (lf 16040960177) (lf 16040960177))) (node (node (lf 18143619768329) (lf 13087604776) (lf 18143619768329) (lf 18143619768329)) (node (lf 417811) (lf 9297933724652820332584) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 5682236760618164142088) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 140748226822176) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572230805) (lf 954870334661230632) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026805) (lf 1008916280579457088) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194654) (lf 8117288045344570212364) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881518900173848766) (lf 140752387571806) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 9463472261) (lf 9463472261)) (node (lf 6778429481) (lf 95667712540696) (lf 6778429481) (lf 6778429481)) (node (lf 106115557171377) (lf 9932529684) (lf 106115557171377) (lf 106115557171377)) (node (lf 8255283307) (lf 9445624756539425865742) (lf 8255283307) (lf 8255283307))) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (node (lf 59927477723149) (lf 123158187999296) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989263) (lf 16577511494) (lf 6375989263) (lf 6375989263)) (node (lf 2023669) (lf 9445453626350655242266) (lf 2023669) (lf 2023669))) (node (node (lf 828746454143238280) (lf 14362894422) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123072213014) (lf 1035937876733116456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 7305703361494888349704) (lf 16846119067) (lf 16846119067)) (node (lf 17114816747) (lf 108863462883376) (lf 17114816747) (lf 17114816747))) (node (node (lf 8117414157133615939732) (lf 1035935128222482476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570810925) (lf 9371981940512506298464) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490593) (lf 8707709956493916209164) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002305) (lf 9445777922907221852254) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355835527) (lf 3473719) (lf 13355835527) (lf 13355835527)) (node (lf 11745419399) (lf 136349911810076) (lf 11745419399) (lf 11745419399)) (node (lf 2654292) (lf 990876586591281178) (lf 2654292) (lf 2654292)) (node (lf 13429788191944845590572) (lf 5903651739295679725588) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182981046451145187346) (lf 3285391) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 61026184060943) (lf 126459138850916) (lf 61026184060943) (lf 61026184060943)) (node (lf 1843401) (lf 15839158380) (lf 1843401) (lf 1843401)) (node (lf 8389599349) (lf 127553684439066) (lf 8389599349) (lf 8389599349))) (node (node (lf 6862900449933387776138) (lf 878304192119652376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543157) (lf 6862999537914772619308) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766869) (lf 8560280116893024223240) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224768221) (lf 108864268189756) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606352326807) (lf 963877534721294388) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138589) (lf 720650710592782344) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315693667) (lf 8781641047976964751372) (lf 7315693667) (lf 7315693667)) (lf 3162371))) (node (node (node (lf 900812293645844612) (lf 3227973) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1044936280432255142) (lf 126455112319016) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128106595147913) (lf 1112510064977739808) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503516619794991923246) (lf 8117360107336654782484) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11215908654132681343016) (lf 7084360458003596869660) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007206549) (lf 1071978769118249054) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547829) (lf 8707655924293503942688) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888187405) (lf 1116978478823964700) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416524441) (lf 9150611975841031946284) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 8559955859918876213260) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131196) (lf 122059079008326) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 35736342749213) (lf 1144021520621748288) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 846775145632071692) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798886) (lf 8191020979543525720078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 1135030260728823904) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738221944865) (lf 12013649934) (lf 35738221944865) (lf 35738221944865)) (node (lf 15638257833) (lf 8191147080333092323342) (lf 15638257833) (lf 15638257833))) (node (node (lf 1215997190170861574) (lf 3244381) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4094009357) (lf 125356003328046) (lf 4094009357) (lf 4094009357)) (node (lf 1925259) (lf 1062947930162167856) (lf 1925259) (lf 1925259)) (node (lf 17248936113) (lf 8560289130689348747284) (lf 17248936113) (lf 17248936113))) (node (node (lf 10330428900450345598984) (lf 13087653934) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466515) (lf 8412499016312405999656) (lf 1466515) (lf 1466515)) (node (lf 8255168603) (lf 8781289765007005958152) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410315186360) (lf 9445723845626832846880) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88521223348365) (lf 878297596391964716) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504365) (lf 9298185939426093072448) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 6936768482219049484300) (lf 1843297) (lf 1843297)) (node (lf 70927023841377) (lf 130857722298476) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 160535408902184) (lf 116558433779736) (lf 160535408902184) (lf 160535408902184)) (node (lf 141300197728417) (lf 1153002877058211860) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040960235) (lf 129751902421006) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403094675) (lf 3211625) (lf 10403094675) (lf 10403094675)) (node (lf 130304812884109) (lf 139650862661696) (lf 130304812884109) (lf 130304812884109)) (node (lf 1958095) (lf 1062958375723958342) (lf 1958095) (lf 1958095)) (node (lf 2007219) (lf 8117360110635189665818) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 15302418532) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 9150593959243499175976) (lf 1515671) (lf 1515671)) (node (lf 51133398294557) (lf 7305757404690416893960) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 122057602613296) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 9298276031209849946212) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 17248821409) (lf 8191246158425383026700) (lf 17248821409) (lf 17248821409)) (lf 17249067201))) (node (node (node (lf 1122313) (lf 3178813) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 95668115193886) (lf 2751782921) (lf 2751782921)) (node (lf 1468229559387799623) (lf 1071955127940530202) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15906726061) (lf 8117261028144852451348) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190675) (lf 3359091) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015240155279) (lf 138555109113976) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 16577839214) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 8560280126788628873242) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618172539877081226) (lf 1116999920173121560) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543129) (lf 7896044227642150830124) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 8707908112678497615880) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067049149) (lf 122058407919676) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 87421577519247) (lf 963877535123947578) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472861) (lf 9127223304) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852597349) (lf 8781650055176219508748) (lf 7852597349) (lf 7852597349)) (lf 3293443))) (node (node (node (lf 1171595) (lf 3162439) (lf 1171595) (lf 1171595)) (node (lf 1044936280432255112) (lf 95669054717996) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 876623) (lf 1153009474127421472) (lf 876623) (lf 876623)) (node (lf 16040943791) (lf 7305757411287486660628) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838675991) (lf 3441021) (lf 5838675991) (lf 5838675991)) (node (lf 1369129474381414440) (lf 9371783744745506291740) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1098999269653364884) (lf 1071986465699643500) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974951) (lf 8117414157129253093408) (lf 974951) (lf 974951))) (node (node (lf 51129505521677) (lf 783713205909569566) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094124059) (lf 9150449847353957941294) (lf 4094124059) (lf 4094124059)) (node (lf 105785658228184424664121374) (lf 6493947545257412608012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872510601273245884) (lf 140750776959046) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 35736342732825) (lf 963886881576763476) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341791) (lf 16577036300) (lf 4228341791) (lf 4228341791)) (node (lf 131407143526599) (lf 9445399576558056931342) (lf 131407143526599) (lf 131407143526599)) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 1008894837821505688) (lf 1117018065000661092) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 70922862469153) (lf 1071955127135223822) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835899593) (lf 103363622961166) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593105864873598982) (lf 3162463) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3288702989) (lf 102266661453876) (lf 3288702989) (lf 3288702989)) (node (lf 1679501) (lf 891816092325429308) (lf 1679501) (lf 1679501)) (node (lf 15906709681) (lf 8781713109969049321492) (lf 15906709681) (lf 15906709681))) (node (node (lf 88520954929289) (lf 13087752250) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916265447573) (lf 7084387486198430908456) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967087323) (lf 84671522357256) (lf 14967087323) (lf 14967087323)) (node (lf 8389615707) (lf 9445777888822361391136) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682637) (lf 864785695783780396) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860077) (lf 1117018065336205412) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313249) (lf 8191147079233580695564) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023611969) (lf 8707863122861712195676) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543626759) (lf 3178801) (lf 1543626759) (lf 1543626759)) (node (lf 6912548903) (lf 92369446043676) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 1112485875318915098) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16846282987) (lf 8707854072781503954958) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062952877965025420) (lf 123159530176596) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13893165199) (lf 14765416540) (lf 13893165199) (lf 13893165199)) (node (lf 2056419) (lf 8781442897289941483546) (lf 2056419) (lf 2056419))) (node (node (lf 10404368998033204142098) (lf 16912572540) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466519) (lf 9298185926231953539112) (lf 1466519) (lf 1466519)) (node (lf 68725718556701) (lf 8117459179931387346952) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492573) (lf 140749300564016) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52229017165839) (lf 837765197531136046) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187741) (lf 135802302988339) (lf 106115557187741) (lf 106115557187741)) (node (lf 7181492323) (lf 120955675049996) (lf 7181492323) (lf 7181492323)) (lf 17249050849))) (node (node (node (lf 145138219294726) (lf 3350935) (lf 145138219294726) (lf 145138219294726)) (node (lf 57727649128457) (lf 95668786282536) (lf 57727649128457) (lf 57727649128457)) (node (lf 127008023060679) (lf 1153057304628690970) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484301) (lf 6936696429023057936404) (lf 16980484301) (lf 16980484301))) (node (node (lf 117108525703317) (lf 3375481) (lf 117108525703317) (lf 117108525703317)) (node (lf 855780697969049742) (lf 9371648634557661675544) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134419) (lf 17181892736) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 8707908122574102265882) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477275) (lf 878296495806578716) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639513) (lf 9371783753541599313964) (lf 8120639513) (lf 8120639513)) (node (lf 8265136760400524181660) (lf 9445804897225986129928) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224653533) (lf 140750105870396) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122608365592719) (lf 963877535526600768) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905906333) (lf 1112516660436992008) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099008067021611234) (lf 9445777877827245113356) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3547567))) (node (node (node (lf 17985536013) (lf 3162443) (lf 17985536013) (lf 17985536013)) (node (lf 163834346455084) (lf 13423181868) (lf 163834346455084) (lf 163834346455084)) (node (lf 1679555) (lf 891809487940640816) (lf 1679555) (lf 1679555)) (node (lf 17114718383) (lf 108861583835156) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268893319) (lf 3178881) (lf 10268893319) (lf 10268893319)) (node (lf 12953460911) (lf 9371909845535072895004) (lf 12953460911) (lf 12953460911)) (node (lf 122609976631495) (lf 6493884492663606050824) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 108862389141536) (lf 2023655) (lf 2023655))) (node (node (lf 51131384569877) (lf 963877533244899358) (lf 51131384569877) (lf 51131384569877)) (node (lf 105016045559963) (lf 1117002670428586030) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 8117261023746805940236) (lf 123710025195679) (lf 123710025195679)) (node (lf 115457138711704186634616894) (lf 122060555403356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625612834976808796184) (lf 1117009268907638868) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341855) (lf 1044933529236733964) (lf 8523341855) (lf 8523341855)) (node (lf 9076843046387410583718) (lf 8707556835206096961550) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260687)))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 1008911880453062808) (lf 1144052853146370172) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96718788228421268019740704) (lf 1112485874916261908) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835670185) (lf 108861181181966) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927837190347636870) (lf 3375457) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 59926672416781) (lf 105565599039546) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989319) (lf 1044938474622779443) (lf 6375989319) (lf 6375989319)) (node (lf 1908913) (lf 87971265249306) (lf 1908913) (lf 1908913))) (node (node (lf 101715631349897) (lf 1638595) (lf 101715631349897) (lf 101715631349897)) (node (lf 9002857885867424759956) (lf 9150449844055423057960) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070931) (lf 6936696422425988169736) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 103365904662576) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719730837) (lf 963877534184423468) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311925) (lf 9298185950421209350228) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490653) (lf 7305757406889440149516) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926620958785) (lf 9445795936206219739228) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 11208302727) (lf 11208302727)) (node (lf 11342766215) (lf 105563585773596) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 891811142845382682) (lf 1630403) (lf 1630403)) (node (lf 68726792429613) (lf 9445777878926756741134) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 126458870415456) (lf 3288719399) (lf 3288719399)) (node (lf 1695945) (lf 15570108467) (lf 1695945) (lf 1695945)) (node (lf 1859763) (lf 8707709964190497603610) (lf 1859763) (lf 1859763))) (node (node (lf 87421711769747) (lf 711652313336627224) (lf 87421711769747) (lf 87421711769747)) (node (lf 1368215) (lf 9372080988917983051816) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 127552476479496) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68726792364093) (lf 8781641067768174051376) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521357615247) (lf 1135002772938129454) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399599773) (lf 806221308240166920) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772442787) (lf 130851279847436) (lf 15772442787) (lf 15772442787)) (lf 17249018049))) (node (node (node (lf 110512261111941) (lf 3522881) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716705222793) (lf 13423149096) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486430125394151096454) (lf 1112497970349654048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 8707583860102396117012) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6641530511650192507012) (lf 3473785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715618958) (lf 6862963500321660567580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7852499029) (lf 1071977669606621276) (lf 7852499029) (lf 7852499029)) (node (lf 16712114357) (lf 96767761055776) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237069845) (lf 864776899690758172) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622837) (lf 8412679162496524402732) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976408625308) (lf 6493920523659648335884) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139104664527037) (lf 8781641074365243818044) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627843104910) (lf 1116998270033264704) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401632412) (lf 806229005090111500) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134156258156770) (lf 5903624714399380570126) (lf 134156258156770) (lf 134156258156770)) (lf 3227913))) (node (node (node (lf 774704907278172292) (lf 3293515) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1417261) (lf 125355869110316) (lf 1417261) (lf 1417261)) (node (lf 1695939) (lf 12013928496) (lf 1695939) (lf 1695939)) (node (lf 9372022478413690945710) (lf 122055723565076) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546503) (lf 13087506460) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912544936) (lf 6420241649148895789096) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553951382) (lf 8559919828922833928200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 122056528871456) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914654638235) (lf 1144021518340046878) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224227824150620029082) (lf 7084387492795500675124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612319) (lf 9445426597056309575692) (lf 140202699612319) (lf 140202699612319)) (node (lf 140203773386943) (lf 140752253354076) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625756967207516209176) (lf 1026938375871692886) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 1112519959240359948) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 7305631307199385174030) (lf 66527500755045) (lf 66527500755045)) (lf 3227925))))) (node (node (node (node (node (lf 1138821) (lf 3490073) (lf 1138821) (lf 1138821)) (node (lf 123705863954585) (lf 1035951072684589152) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325167) (lf 806241099852414990) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843598295080) (lf 6936768483318561112078) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 1171471) (lf 3408215) (lf 1171471) (lf 1171471)) (node (lf 499757) (lf 13423198254) (lf 499757) (lf 499757)) (node (lf 1925315) (lf 1112511165563125808) (lf 1925315) (lf 1925315)) (node (lf 17248936169) (lf 8560280123490093989908) (lf 17248936169) (lf 17248936169))) (node (node (lf 18143619751945) (lf 11543863340) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482931) (lf 9371720700947792756776) (lf 1482931) (lf 1482931)) (node (lf 6376104027) (lf 6936615357632695353352) (lf 6376104027) (lf 6376104027)) (node (lf 9445854497302812360888) (lf 8560280130087163756576) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186381) (lf 1008913530189774888) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026797) (lf 9150593972437638709312) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161129118) (lf 8560009903114404757516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9408965512754617893054) (lf 129757942218856) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3522857) (lf 10000343173) (lf 10000343173)) (node (lf 6778429485) (lf 98966247473176) (lf 6778429485) (lf 6778429485)) (node (lf 106115557171361) (lf 12013699092) (lf 106115557171361) (lf 106115557171361)) (node (lf 893035) (lf 120955809267726) (lf 893035) (lf 893035))) (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (node (lf 103915728511117) (lf 125357211287616) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731087) (lf 990900775847247923) (lf 7449731087) (lf 7449731087)) (node (lf 2056437) (lf 6936768489915630878746) (lf 2056437) (lf 2056437))) (node (node (lf 828750302635278472) (lf 15033524320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515699) (lf 1117002670025932840) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 96766150443016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816731) (lf 8117459201921619902512) (lf 17114816731) (lf 17114816731))) (node (node (lf 8117414157133615939724) (lf 1116987274916986924) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 9298276029010826690656) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821469) (lf 8781496932788888633356) (lf 17248821469) (lf 17248821469)) (node (lf 17249067257) (lf 8781713150650979549278) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 13355901063) (lf 13355901063)) (node (lf 15503581351) (lf 138548935098396) (lf 15503581351) (lf 15503581351)) (node (lf 2654308) (lf 999883785980239898) (lf 2654308) (lf 2654308)) (node (lf 1639378441399468076) (lf 6493947549655459119124) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10182981059645553156114) (lf 3309935) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3154436111) (lf 136354743648356) (lf 3154436111) (lf 3154436111)) (node (lf 123159128408264) (lf 16577822828) (lf 123159128408264) (lf 123159128408264)) (node (lf 8121131109) (lf 129752707727386) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043492070650799079562) (lf 878307490654584856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825639449) (lf 7084360466799689891884) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766813) (lf 8781641045777941495816) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224768189) (lf 8117459208518689669180) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 105014166282383) (lf 1008913530995081268) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472885) (lf 792708304630841352) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693667) (lf 9445723834631716569100) (lf 7315693667) (lf 7315693667)) (lf 3195139))) (node (node (node (lf 900812294652502150) (lf 3260741) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1044931881915957384) (lf 136350717116456) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15638012041) (lf 1044923081459916832) (lf 15638012041) (lf 15638012041)) (node (lf 13503584176538449985582) (lf 8191147083631627206676) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7822230220957885309060) (lf 3375485) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11215908654132681343016) (lf 7084387479601361141788) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134155184283858) (lf 1062977067421630568) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443416757) (lf 8781442900588476366880) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477269) (lf 1134992877333479452) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622825) (lf 9298185928430976794668) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938719) (lf 8707529812508821061644) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445872513900345000124) (lf 127556637229126) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 35736342749209) (lf 116561655914580) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 891811141905858572) (lf 4362592303) (lf 4362592303)) (node (lf 108203214755541699262988326) (lf 8559955861018387841038) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244301)))) (node (node (node (node (lf 1138823) (lf 3277083) (lf 1138823) (lf 1138823)) (node (lf 123708011454621) (lf 1144037459983581280) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862567473) (lf 9530433550) (lf 70922862567473) (lf 70922862567473)) (node (lf 16712016101) (lf 8707655914397899292686) (lf 16712016101) (lf 16712016101))) (node (node (lf 1216014782356905990) (lf 3277149) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7315365933) (lf 126455514972206) (lf 7315365933) (lf 7315365933)) (node (lf 8634058124478226382986) (lf 1112518862144634928) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1958065) (lf 8707863083279293595668) (lf 1958065) (lf 1958065))) (node (node (lf 10330428900450345582600) (lf 12080734260) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 9150368779262130241576) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 81372987424776) (lf 6376087579) (lf 6376087579)) (node (lf 2056315) (lf 8707863089876363362336) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638229) (lf 878300894926897196) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504349) (lf 1026937276695609428) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329693) (lf 7305703363693911605260) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 140753327095916) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1006706695) (lf 3260715) (lf 1006706695) (lf 1006706695)) (node (lf 160535408967724) (lf 123155503644696) (lf 160535408967724) (lf 160535408967724)) (node (lf 106115288670369) (lf 720660606197432346) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726115) (lf 130851414065166) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161191059) (lf 3309929) (lf 14161191059) (lf 14161191059)) (node (lf 103365905588364) (lf 15302459492) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695887) (lf 1071965574978715718) (lf 1695887) (lf 1695887)) (node (lf 2056439) (lf 8191147086930162090010) (lf 2056439) (lf 2056439))) (node (node (lf 32437539397651) (lf 15436636262) (lf 32437539397651) (lf 32437539397651)) (node (lf 2023609) (lf 9298167911833444024360) (lf 2023609) (lf 2023609)) (node (lf 68725987057749) (lf 103363220307976) (lf 68725987057749) (lf 68725987057749)) (node (lf 9372081034554964132026) (lf 127555160834096) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022454287) (lf 1144008872681259052) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899516968988) (lf 9372063007504822370404) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1153045214564941984) (lf 8560181039900245147660) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050873))) (node (node (node (lf 22541666164743) (lf 3277117) (lf 22541666164743) (lf 22541666164743)) (node (lf 3288670217) (lf 105563719991326) (lf 3288670217) (lf 3288670217)) (node (lf 1468220762757849094) (lf 1112519960179884058) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 139104127639725) (lf 8559982885914686996500) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525670547) (lf 3391859) (lf 117108525670547) (lf 117108525670547)) (node (lf 131403519221903) (lf 139654620758136) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 17180917811) (lf 14698586323) (lf 14698586323)) (node (lf 8389566549) (lf 8707854079378573721626) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286173) (lf 1144021517937393688) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 8264979109117012951084) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 8781695088973470040072) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 127555966140476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 105014032031887) (lf 1008908580441292858) (lf 105014032031887) (lf 105014032031887)) (node (lf 103915996946589) (lf 990866690986631176) (lf 103915996946589) (lf 103915996946589)) (node (lf 860261) (lf 9445732841830971326476) (lf 860261) (lf 860261)) (lf 3318163))) (node (node (node (lf 1269899) (lf 3211591) (lf 1269899) (lf 1269899)) (node (lf 3959808045) (lf 98967589650476) (lf 3959808045) (lf 3959808045)) (node (lf 876635) (lf 1153057305031344160) (lf 876635) (lf 876635)) (node (lf 17114718439) (lf 103364025614356) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838725143) (lf 3359103) (lf 5838725143) (lf 5838725143)) (node (lf 11879702701) (lf 9371810766343270563868) (lf 11879702701) (lf 11879702701)) (node (lf 134155184283796) (lf 1112519965682810988) (lf 134155184283796) (lf 134155184283796)) (node (lf 974935) (lf 8560136014899087638560) (lf 974935) (lf 974935))) (node (node (lf 51131384602653) (lf 837756401438113822) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228341787) (lf 9298023799943902789678) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424395685918) (lf 6936669403027247153164) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2089087) (lf 8560280150977884684358) (lf 2089087) (lf 2089087))) (node (node (lf 53328528777241) (lf 1008922874092453972) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341883) (lf 990890333708189708) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 6493947546356924235790) (lf 131407143297191) (lf 131407143297191)) (lf 3162383)))) (node (node (node (node (lf 1204363) (lf 3178785) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624773784) (lf 1135043454868357240) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241712) (lf 1153019920428040206) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16712016073) (lf 8117414147233648443406) (lf 16712016073) (lf 16712016073))) (node (node (lf 96217938911367) (lf 3211615) (lf 96217938911367) (lf 96217938911367)) (node (lf 7315267629) (lf 105565196386356) (lf 7315267629) (lf 7315267629)) (node (lf 15906611405) (lf 12616958003) (lf 15906611405) (lf 15906611405)) (node (lf 2105581) (lf 9445795896623801139220) (lf 2105581) (lf 2105581))) (node (node (lf 88520954912905) (lf 12886040640) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702859460757) (lf 900822191330246696) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853203) (lf 8707556831907562078216) (lf 14832853203) (lf 14832853203)) (node (lf 8389615675) (lf 8781713116566119088160) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719763613) (lf 878307491996762156) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860061) (lf 1117019164847833190) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337444088922144) (lf 8560081960708442816524) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 70926889590881) (lf 8707908158857985982556) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 4764852231) (lf 4764852231)) (node (lf 6912598055) (lf 94568469331996) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595480224) (lf 846761396367941658) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1126030764565946594) (lf 9445723835731228196878) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1220629) (lf 3260781) (lf 1220629) (lf 1220629)) (node (lf 129754989961356) (lf 138552693194836) (lf 129754989961356) (lf 129754989961356)) (node (lf 16040845519) (lf 16577691740) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 103364428267546) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501156891) (lf 16913031292) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564839) (lf 9371972902526925963304) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 9445624753240890982408) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492541) (lf 8191345257408394657840) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52228882915343) (lf 864786795295408174) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 135802974158899) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772459235) (lf 122055186694156) (lf 15772459235) (lf 15772459235)) (lf 17249050817))) (node (node (node (lf 1188972293469052934) (lf 3375425) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 89464347826477860678582280) (lf 98967321215016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127008023044231) (lf 1112485875721568288) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484269) (lf 87970862596116) (lf 16980484269) (lf 16980484269))) (node (node (lf 99516071190661) (lf 3408249) (lf 99516071190661) (lf 99516071190661)) (node (lf 1071961176731410598) (lf 7822176177757792567324) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 1044956066809086003) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 9445777885523826507802) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129505521691) (lf 783712106397941788) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 9298023798844391161900) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344028) (lf 78074720927756) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653501) (lf 8191345264005464424508) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7010483411371519295630) (lf 1008911878976176192) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7084401006900703232156) (lf 1062947927477813256) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1099008067021611234) (lf 9445795892225754628108) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3383707))) (node (node (node (lf 147337511141389) (lf 3195211) (lf 147337511141389) (lf 147337511141389)) (node (lf 1342130966965370924) (lf 116559775957036) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1794253) (lf 891811144321777712) (lf 1794253) (lf 1794253)) (node (lf 131407411994799) (lf 8117459186528457113620) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429659287) (lf 10201686040) (lf 14429659287) (lf 14429659287)) (node (lf 11879686313) (lf 9150593952646429409308) (lf 11879686313) (lf 11879686313)) (node (lf 118211661586583) (lf 6936606350433440595976) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 8117459193125526880288) (lf 2023639) (lf 2023639))) (node (node (lf 51131384569869) (lf 1116979578335592478) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 8486529190285791756334) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 8559982881516640485388) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358985951) (lf 127558113624156) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10625756950164884652056) (lf 1135023663659057236) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575611) (lf 1112516660705427468) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266164902) (lf 8781343811501069385742) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293455)))) (node (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 124256760676515) (lf 85772107743256) (lf 124256760676515) (lf 124256760676515)) (node (lf 106115691421857) (lf 846758097833058324) (lf 106115691421857) (lf 106115691421857)) (node (lf 9150634525732254580904) (lf 8117459183229922230286) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927837191354310794) (lf 3490145) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094009357) (lf 138550948364346) (lf 4094009357) (lf 4094009357)) (node (lf 7449731143) (lf 1071960072789655603) (lf 7449731143) (lf 7449731143)) (node (lf 2105521) (lf 8117288053041151606810) (lf 2105521) (lf 2105521))) (node (node (lf 6789122479188201341064) (lf 14228217940) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098979476296319124) (lf 9298023796645367906344) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16846151899) (lf 87970057289736) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 8117414165925346115632) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730829) (lf 1008900883859898412) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221912093) (lf 9371972926716181774420) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025212065) (lf 103363488743436) (lf 123710025212065) (lf 123710025212065)) (node (lf 14167680482238421467232) (lf 9445804943405474496604) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 13355786375) (lf 3473717) (lf 13355786375) (lf 13355786375)) (node (lf 15503532199) (lf 116558702215196) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 10335182874) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517284) (lf 8781713106670514438158) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719375) (lf 136354475212896) (lf 3288719375) (lf 3288719375)) (node (lf 15101173961) (lf 15570722920) (lf 15101173961) (lf 15101173961)) (node (lf 1728691) (lf 108861986488346) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 774702708119928856) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 900815594528817196) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441811996) (lf 129751499767816) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658419772) (lf 8707863098672456384560) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 105014166282395) (lf 878307492533633076) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021037) (lf 1112466082901360648) (lf 139100906021037) (lf 139100906021037)) (node (lf 8634112179769926238370) (lf 140746884644876) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141303956119745))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289417) (lf 116559507521576) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486466157489704943750) (lf 10737836064) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438291535) (lf 9445453623052120358932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7822122132367603810436) (lf 3506553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1071961176664227982) (lf 7084324429206577840156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820693) (lf 1112516666208354398) (lf 6241820693) (lf 6241820693)) (node (lf 16980549861) (lf 8117360113933724549152) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 954848892238331932) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526441) (lf 8412724198492798189612) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 6936642381429482881036) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 8707908141265799938108) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140627843072142) (lf 1116999922857476160) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298010295745849426076) (lf 1112473779751305228) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134156258181349) (lf 6493920524759159963662) (lf 134156258181349) (lf 134156258181349)) (lf 3293449))) (node (node (node (lf 918820095354028164) (lf 3342667) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 401453) (lf 136350985551916) (lf 401453) (lf 401453)) (node (lf 1794255) (lf 16577331248) (lf 1794255) (lf 1794255)) (node (lf 16040960233) (lf 127553281785876) (lf 16040960233) (lf 16040960233))) (node (node (lf 14429708439) (lf 10604339230) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 7084324435803647606824) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 8781280757807751200776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872528070710259515448) (lf 127554087092256) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506840682651) (lf 878296496611885096) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126003273486450842) (lf 9298023803242437673012) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699579551) (lf 6493974566855176880140) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106334) (lf 127558247841886) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521357631641) (lf 1035945575126450262) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325103) (lf 1153019920293822476) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 87970459942926) (lf 57731273498665) (lf 57731273498665)) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p31219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed40ee87a30b4242cc4bc49d7a16e078c83d81e7122d07760f181dd20f643120eec76f03c6275c8648f350b2a164c0f1806f00da07ac0f884110f3a3cb47958f1d205a4244091819d03ba2542848c369217e25da4ebd09113ad432e1b48feaa19343248608970a19301bc03680f3214a075c20489e2a18b430447f50c38b0e42d285cc06f00da0fec07f81d6a16f424448b48db87fa1eb421c43b5a16e249c46d90c321720ed447b50b9a16a430c46d90b703c6431485c50b583c601bc03681d921690ed603681e300de07a447f90bf07f610cc0eb83c9076a0cf4483891305aa431e137890aa18b0d8481680d50245430e85b87312177122c23d88fb0ab242ea816c01b0032001c007848301ee40b285cd0b7124e1cc4245847b0aa6247c2978f2a91b742dc0f18927122e1e6c84888db03e607c485f88f711f603cc85c8122a18301bc0368e09035e3aaa85dc06f00d642ec6b6816d1d590dce1818372a17f01bc03690bd865a0ca40eb50a580de01b485250bb82a6055c6c950b980de01b407981d707c607642af893921561bac388877510ae23c647888eea16f131448d50b591fe42ce037806d21663abc0d78e0ca16701bc03681b3036a37ba4eed06913b942c628781b7026942be1078436a15b029409a50ab80de01b407980d303ae243c20083fb1226105c48b486391ca218a854d03b088d429e3b08558a14b0fec21c832d03ad428e09a90a19fa21f8a84fd09900e540ce30e9032a13b03fc84dc4cd09fd426622290978fda21544355095800e005c10e83c701b9424e43888d30fe541c60369070a123078c037801b0032001c007848300da236c0ec857f0812075c816892703e623da46dc8ff03d6249a0f3c8ff03ce23da41ec8db1079423e05f8312909323c442445f58bea26ba0f2c8fb03ca23fa11fc60d047d410e03783bb2085423648b89310f2624e22fac9950f26269a11fc23f0be90bc61fc82f0a0d741ac18942f184760bc416a508b87f610e2844c6f106ce1b5c30c87068ecf1adc3b3508780d641b2818c35f07fa0bec21a4a0f941e40c2839c0d90aa9221683f8884941f41cc507508582ea35d283cc40320f10c4e1808312a1071bcc38e877e83cb079448b488191d62202840c307078e0d5c371831ca0ff23c446a507d926a1e6448b507b80de01b42bc81d8a0f301bc1848729070141de03582f9055d41d632b8768941f278c3ce8a0e91b3216c46d88d886430c1c19050738f221e4c4eb50718cea0b6282ac06f06124152837c30706ae0c72836c657056941ae41d88d6a0d341a4506879913ad41a63cb879d13c1419e4cf87971355077620481d683b3076419c81dca0cb05746b550638fca239440c50618dbe19442ea86b50ec5232e20488ca9c9339240b08e7090bb1b8c3b347d58faa2172402c8db100941561fb8378919701bc03680ff20a922a646588a8919b1bc436e835d0e0d1f5e3eb88cd0d45417e42c883b91d620ea452c7290f05210647888a49007042c19288411005417612386710bed39160b68e44a0b71ae41a150598dca0c7a82bc16102a639623e9c7d3100d41562bf81e0a0a70c2437987290d812866183831a863f0c1c18f4a17942e28643c789dca0a31e6c50b504f852241363138642a09723c444242db8e3a1e0216cc2d9066e0b6a824c1910439411e06288670fff23143ff5045899a13aa3b6c51b028d0c6618383188ed31db43538768a0870c24391837ea0831bdc07b84cd09f9409e18483788bbf1b843b5441d87ce1074192884110ad1766378902688771bd412185bb0be504a62ec86a90bbd0486094832d024110de21d8329086d2c765908b1b0f222c7281fc127024a06360c6903d80d600a403f48af90d218143e7c7cf115d40ee45a886591a6219281cc337086940de24c8029033601fa22ec43d08b940d6378903386ce1c32818ca1914121e544ee44ef86be0d9410d44e989d21aac277426d8d4e1adc273426784ce0cac136502f86ce1c2a816c0f301e2160c2458022a0570364275502986d21c32813c3690e154096036809ca0471b643825021852a407e03a901d85d2406e3f288e5106d4066036809b013a019403180ff080a0d947dc4fc780d63f1a80bc8e3105140562e48446a027041c742501182ee1cf403b853b201f1fa4806c8c5111d402e0d79009806e128404750078ba6111a418c7cf10614016316848ea007111c3e5c7cb10c94006223822f1fff21a4411c89b10453ff67e682749ff723944154ff9806e3fde16280909feb02447e6cfcd10553fce290848e9fe3093c7f7c03300a93fb631582c104e93fae36b87089fd309442e7822c9fcf097c0324fe591d6233a410c22d10421f2e3e587e700e921b6471886c9fc7207c47287da9fc3189c320484191e221027efc82911c61f8a7eec5c91f153f6e01b809081a3102438e80d09fb3024423682749faf1f8c7eac8e30fdd3f4e08a83429fa3238c4044fcf90163f3647287f09f970b2413a4fc99172226c3f54fc7892a02027e2c7e71f87234c4104fc1895e02727dfc5cb0c813ef629786cf0e81227e450889e9f77132427940d18de615e43d187828197032c06880229f731bd411f83429f6f0d8410581228cf71bcc33d8fb5848e17e27d9c23f0be53ec607b84fc9f5f011c22f4417868a0e1420b4fad8b62179237dc6e90df5) (ReplayFast.packedGroup 6 0x12640ca90fa8fc321543f040698fca01ca033c067000a01a27f2c73d0a75210e19286a31fca210a86fc46b21bd0276036804305a202728afc5170d8145760d38a36a2b709841a1515984ee455e4188810908f0c9442f884690172394405512f80da14840e8912ea2ab3a6c6c08d6f02ae368274dce9b02a605b475c4e9b9dda058474d515384aa01628a8c7db0fcb23943f2514f887e123a8a6c4151ea9433e03790ce93b327644f2879113bd223e44788c510cd452e28a8554a25f44bc0a351498e4e1e0a8a3c73d0c85444e12a807520360bb259ccb39165e1e4459e4829a22620a28a2d01b05d5450e01c802700c1450687f855886fb0c24200837c9ad735ac0b5815502de35d26b5d14102ee058c6b551419b0a057c74f513f8e723de289ecaad154a1e44554513b85623f1a89cc5950a7544de184837ca2171b048858441091d13fe37b843f09fd44d640d81f4a2671034175513184aa3fba467c8cf0d4544be008809aa25b0aec0d6809ea2573f44426512989ae1112877c15521dd449e2e49002a24b03cc7904aa1898a2a82891c015091d448645888e3105209d288fcfbf21531724854511d8d163db284ec6f72139446e2c091198dee03fc27f5117818e1ff646987fca22b029409c48099012444e4718860a22308ec16b50e980da43142c1809b099a43a241cc07710721faa1bdc30906f543ce24c806b21e5443e08390ad03ea443640488e3102d21fe28a887ea1371bdc84d510b8c6a18cc360409f80da027a884c40d03f1437e86f836d105e203c09b51078ba61902882c0a50185440e24885a9098d43ce0ca90f2a167169485951018d521ad43b550ff8e460dea87ec4410d8143ee012807e905723944158274a1f3163c29d50df88da437a87bd017116142b623590aca1eb045c03150f38562020a878c039204943be1b683ac909f231442747ed90aa1fb2870c10300a5206e462881a9073226c41c90e0a1db20dc17550eb9052238c41a488b91ca222a874c04109fd439e2c2851d21cb1bdc27f50e380da4334002809aa1c3093c17650df86da09da86ec5150b0d436e28a87790b3a161a86cc6e10ec9434603590d0a1af05bc29d50d580de02b43b650d380da434601c809aa19f02b42908146a19b126403690c9832a01fa862c6f70de6162a861c47708e6430637b86f30b0142fe2e48dd2a1770ccc35e85f2915f22bc22350b980e61f8c3f288e311ca20243ed81350002015285bc197043942d60a98feb014a428a407c8c5101d42ce3bc85868e8f1d1c3a986c0a157094481048b99172226c3f58072a0bf417c03a50a58e7a0a940bb90918c8641fe7e48076a0fb16244485069861a0c2c011505f9f92190a80fc255203d414633a87c2a067226c41c502d802e002424d80849fd705940394f2180ca018c1b281229e3f070c0e383429d4f08d47d647ab80f23f243204589913622e22c2c58908fe1612339c4810912160a2b9c7270de61eac2b9877e8cd719cc335848e943b03ec27e48a58de6100c45247838de61e0a18dc309076e0c6a50bc30701a60d6c18e49e380de0de6184837893c3285c50e89e10f16278a50ec7930f322872163c2c7083939962e790009413014c3f7c7ef11c61f624eec9dd20d241445044e07865a0ca40f04979a0fa24c2479c97112f21e644bb487f8b3e15623d4c87f08e10de620083788e131bc438443b5932204b44b541dd876a01bc0ee8f35126a1ea4107820911e623ec47f8427083e381c489830920f20e0449c86af0d4e1e2c38489309c0f01bc0968eaa8f730a2448347a9926a077479a83b5091611ec037806b000e005c49387a90f1a0d8c49c907907fa41c448984351216381c2ac88fb0a66364c756815904de1ee47328907040a0f0c06e4e07879209bc483496d86da057c4ac48ef91de25b2507c6f12065275e03a88078fce01543eec8d30fb91ea64988797124d1c3637883630c2e1c32105c6f10e1907761da842d20aa01ac49a891311e6082c10081dd072a0abc48341dd91fe10b4479848b00de120c0368ea71c0e07740db89311e421ea42c3420b924e24d4245847b0ab223ec29983971e3d077636286e9085a415448987170f120774037806b025a23ec10588f701d60d5437f88d711be23ac45088e9100e042c05b81a90a520db43a048f3a0aa244c037820f041223ec47f8397025a3a9a3dcc8ff1216244c096826f11f60f2448343b59dba07761da893511e607740f183cd0f7210da479d0c103ba078c4eb88f30f731ee40ee81e30f4a22cc85a49d7a1761ee61da8935218207740f187b911e7429447f48ef92d609bc4b748b38916120c2c390b90b0107761da81dd12690f8e83f88ee83cb239445941dd83ba078c0f290bf13ae283c0f1806f00da122c0ec84830b0203fc0eb840107c6157c85f8927122e24e448981f103e61bac38c88fb11ee1dd409188f30faa42aa507c789082e283a4ebc3b5126a07940f190bf03ba275c3da8f3493af1e2484684178de23faa0f2c1dd03ca245c79a83b50916120c20b90b30b1624e43c986f703ce24c48658934882f25ec4bc879312ee1bc486581e683cb077424584832186245c0f38789076a078c037806b216a23fc0f289350b3a0fa40d181a707821ec405b80d501a60e0c4898931123e243c1a786c9082e1e8e82f831283bb275c0f190b720f6)) (q (ReplayFast.packedGroup 6 0x10402183428a27127c8c045118a22144c27086a391061a8a279c4c909e613844408886a4db142c0d791b9026947d6313829123ea09e2935cfcd012545b621e916ca4d3206c3fa526780920d0a931c4a524c542b60d790ad011d499605280c4a4c706d40475261806e12840d7815324bf023c92ecfd700e5496e3118640a4b318b47f9c06f1fe5226e200889aa4af094c7f752558522449a929c02f00a549462e4924fa46601ca7ecc10700a517ae25985ea90870afc7ec4371804a01fa1b7c36f06e2210a8b6c62d22d9493624d82ab0105492e84b9188a4931ffc3f452478dba4832922d2311fb5490e1af8264a48312940db8092a47f037437380dea47b1c8c1be50d3839212e4869523b8b56156291cc359143145e625d9178a46f0a5491ac5cf200548ce84b8446a4631fc43f28074a45f18c431786c0a45b037406f922b8dce2862914c1c1028d489e0528159216148961448fcaa4471f3c3034fcb8c563f2a910c28300e9487e43a8896a397127c8e5521da3321fbc0285209894a4822906c35d0e11039e9068fee81c3039c00480e093af0a544eb521b84a6473490cd16f00a9485e29186c0a29f1d248af914f0d8148560de885893af093c4eb521387fe226a908d15100e5483e14a8ff1241b454403a520b82e6137c84f5209836e023a903cfd523dd481625d90d0a407137c06252019fae3f6a8ffc665117e3fec7f651fd84b201828fdc0791fbe3fb28fcc4df088947de3e291f2a3eb405c8f9c7e300f147c620187290f0d47be15f8fdaa3db129c164912e864b22a419251eb9fbe09d28f4c09b00820d0a8f3cfc30fce01e28f2c4cd09f9478e3ff80c6a333129c8cc51e1901e11c28efc25500aa45bc22251dd8a1e1ea44098134a3b7142c09c51d98a0e14e27e9c11d1fa5475e43591d58fda01ca8e9c0890265474622791cf0889472e2e791caa39f21b443051cd8b9e111a8e5c4470bc62184436845080d301a443751c990da1f628d7d1af2381471e2e991210c89471626880b4a38700fc03147798ef216028e0c0a502ba04d28dfc5d3014a189c23887a910ee203c4128865026a08bc0608448a37b03e407e8022a3773f5404751b9901e1fd404751b7837e052c8dac37b11361adc35384eb0ab546ce7fe8094a3631cd432351af901246228d6c6bb0bb946ae8c288609fe712dc7f951a9807e008a8d3c7350c85469631382bf04e9468e8b78446a34312ec871519f800a026a8cdd19b04e94676320903b2311466e41987a8a33300bc7fb5197912a229a42cc17922f5212e20c884b10b14656166837aa327141c3d451918a1604da8c7c7350a7946360b98078a1ff05e487f518b8a42238a8c4c4df0891461e4638664a30b142c3e351838a1644528c0c5e308a145fe332917d918e21ca8bdc0ad028d45e61679024a2ef143c8515175805e023a8b9c29d00e9044608881190685450616784bb013d44be0178090a21f12d402280a0a1ff02b406f50e98c4e0afc13b50db858a3f6a859c1b721624256000808ea0af188c16286668bd717ac22e425984b209741a1502b896a011404d5019805e1f8c7ea80909f770c248a04fad897243a2753c039203123ae0a8910e91d3063c84a48e58f121c22471c4b72165234e3768ea691a3056482b48cf8dce40aa45ec6ed1f59179e37685e68bcb1bb42f244f38dde13ca450c6ef1f751bfe37486fe8e071ba438146fd8dd21bf2380c6e90e011dd637587748ee71bac3b9489b861243fa42fc4b9225d215625b90da904f217c413481590be20523e8c8550fa1214e42a885290672154419482590aa2092409c85510251fe642a87f890eb239443a400391ca000a40fc8e5103d220e4508882912b23ac467487d91d623a2425c8eb1095214644d88508f93234c3e4487191a621c23e3c8e30f8d1f1647187c490f7238c45e487991c62252351c8d10d4511c643d847090ef21e4238487590ee11c2422c87d08e11f1e43a8470864b211419240038f8e000a3e8c7d100051f363e680028f931f2400147c58f8a000a8b8c06f00da0762865c17b00fe11dc0a34fdb89423f6a85dc6f121951c363de870c847f1bd411f4a1d89aa287216dc6f305b5417637a905ca0631eb4818476d80de1db2814c6f12051408e3789022a05f1bc4817414980de05220a2c06f0289052e037814a829b01bc0a6445f887a117a22cc43d08b102660368098814301b40504faf887a3eba3bfc6f30efd0e06184838086ff0c241bf47878de61e1a3c0c6f30f01051e0378146810701ac041408580d6021203ec06b00f91c2e378870a8e0f1bc438347058de21c123c2c6f30f0902d618680b4863b0c1c18e4fb58dea3ed22fcc6f50bf117c637a85f09f671bd47d945f38dea17ca2fbc6f50bed116e21e845a8b7f11042df421f8616087a04dc06d01353f060368fc0810301ac040407f80d601fa7d8c6f71f6113ee37b84fa8a071bdc28144fd8dee13f2280c6f70a01027625d809c8d671acc85d5089895e434a81bc7af2111231603590369187135c2aa48999186231444c50a382b202948518078a2df218c3ed516d8966123a8afc51922bd45ae239847f0aa945a61658342918f226c46351678ee2199a8b2c2a322c7174c801403d8fb61fc4029808f020606b410a403b807600f41a150c980d612648645161888e40ec32050fb80d6) (ReplayFast.packedGroup 6 0x18962d885c90c4a465c45e52c78a0e21e47ea859124c606d401692c6a6ab21b47ea803726aa023c278936ea43700bc90d4451806611429e9c59b098d4f4623682a30c81230e0a788c2a79f111429bc88f0a6d4f3643485890c7d4f2e07f84fca79312549a74f2180c6116c07b8f20a78f05b48eac53b23aa224a97ac103043922860e4902a864714542ce92f4821f4dac03b40ef81de2282084c10f064604229e2c3490dfd499e24a8370808f011c933531783124c5a9e1c7710cc54f0628a84b10b014efe0198052a77b0db476353bb89921382504ca0922e94ee60a98072a76f011425a845aa76b03dc87253b386720ca409353b1a02e09ca9d7c61b04cd4eb61c38a96a75712849aa4a39943e28e405f8a3ea753029485853a7836e45d29d2c17100e54e8e14f8078a74312bc04d539f89320654041539d8d921bfa9cdc5490dc21d8a2bcc57908121e129ccc5cf0ba638e29c4c499033e02125bec39f07460e4c5be4adfa7120e3c56d838515bd0e3e9c48389071e2d1a983c02f260e01527afc291051a3d7a9cbc0a5270a04e29c4cadd168a0e6c5a54d8d9b1a36969c48da49b1b4e5c148828f1b194e5e7918d98a72b065c1ee5393850e4e469c88b5716920e145a95391a7222d2c1c88b46a7230e2c1ce8b44a70703649c140f181ea03c4011538f805e2824048538d8ce211729c5c1970eb2155a9c4c29d1e4542ce7e88fd5094a42ca118c251062208c29c3c4471ffe08c29c2c80f0fd201e29c1c6e7063d3c8e14a829f1e45369614b82931b494e0607c8022a6ff174c6e8408d805e023220ec2e30466107204ac037094202523e5c7cb0889349601b802f1a494df60178054a6f70bac9778fdaa6f33f547ed5377a4824dd67e790b0a37746ec3f1537383a242229b8c29d0c854dbe0d68582a12b425409a536d82e64ce49b5d00f0a714da643191f88abb00dc22845578aae11dc2ae5367880a0b5a9b2c49500fd4a660a89298a6c7054c14e807681fb03f40798062a6c3403429f535f804a4a8a9aec4af098d4d6e3b8856ca6b3067c1538082a6af002403f5355806e113a9a9c73d0a79470628591c0a6a3223c29e534f88c6131a9a6c85311254d2e4098892a69311149a3c88f0a714d160de809aa68706f484451b7a36e051a9a0c11b267f0c5406e533d850609ca99dc62704f14ce60b98072a66f00cc227533582c201ca856c10702a2029406287fb1faa3f4485652a389364a8a999c4bb21e140be30e902ea66319c4997c2470be51dce29081488e43008c834824106851c7e38f8721091d0fce1f9877285a70b4c996c1c7013d09de1608276a657119401f85eaa26f12640ca85548e031b2c38043f787ee44da994c045096a40925cbc7a1080e19d416d4b9587d610625c9c66b0f01285e1e98a16964f1b8c50b4b2597262c9c59285fd16452e4e5ca86030c022e4a5cacb970bfe2e521f4c3e911b31e641a786ff11b2106287cc50721f14c9e28a84b7091d4c961518074a64718143e78872a64310243c3531f8aaa15742828731263b1f1c4588642a6371204339858108121e02953d2a722f54c660bf93178a36155298ac0a30ed94c4e014819b01094c46290818122f54c3e0b68072a61b0654926530b86d64c2628d814a8ef312dc3bc5307a3761f62982c179038245ea914c521245147de14491f6a60712e40e4809aa6031aec31b52fd85164bf297fc1af011d4bf631385cb0c8208b4412c82511754bee289862325994be6129828910414bde0199180a5eb1d542a952f383ca19027e4c6411f9201d2978c50b10e9477605291dca5df3f5441a52ed8b3a1562975c4a5036a024a974c8310fee0232973c8630889433e0e890cea5cb20b47e1822ca30f461c42252d9a5b2111a971d1e1027149d615d9274a5b70b0496d52e18e4644da96fc10301c54b7614b92dc9fc73f8c11652dd8c464b4c94a52db8c4e466a96ccfff04594a36142928ca39f473c22352d7a2d2074e0e9809aa3473fc42e991a2a5ab000402852d38b122112968c5d308914b3e31387c6a59b21c443b52cba1a2101487852c98972075486852c78ad613c422d52c585b22b82961c2c501254b06313828504e94afe3138274a57b052c44d81469d4f12d401f845d1d4e116a7fbc4a71fed4aee24c818900fd4ae639a85950a7d4ade1648fdaa56b0cf416b52b3a39a3ffc7f4527ba4f61db2958c87911114ab6433886b0ffe1f8495680c4a55300cc95452af8ab21554370871f0d814ab60008052a4df029493747298e52100c3c052ab805e4aa67ec916f23f14a9e200814aa54b12e40e890d0a5470aac04052a1859246ca22cc0490be6116294fc0330a2647247ec529da01a11c294dc2c91f963f347ed50ad805e42b294cc02f1fb21f6c3ec880b1faa42b2892d12500c54a5e0d791748b7721c44064243848616ec10f52958ba6496a948c03922d2096494852938c4614143e352918236450a8adc0ff0a01096e12d915aa51f1fb47f5528d8c4e3efa945c50f2513128c3e35169813645a48125233a46601e2943c3ff06f54a1616882d306854a0e271922ea2d310148b451d98b224762940c001018949fe0c2927d815a052a93dc1cf24f3123c0a5872b06f549de28a8552a4eb06b405052738a1e42d2938c32903b549be0d9850f026946060b292111fb1221e31582749107))) (q (q (ReplayFast.packedGroup 6 0x101406c81d907720fa40a988fa87d301ac0368d571b6a055c4ab82bf059236443478dbc8773122c23d859b0aa9084613780d301b2122c23d806b00da0ee41f482111aae06bc4a8815502ae367c6da855b0ec20f446dd828b12d508461f482110772258c13780d306b601b40a98b2712a2515c2cd85a11c4e38c439989670e72385418b870912ca0a243cc89528e6709bc069806d208625641b6897b1c290fa610883b912c609bc06980d9091611ec035806d1b060fa40af81611dd63bec2cd855b28ae0f44144896a87d308440358d830772258c13780d306b601b44a894570b36168477d8f0512ee259c39c87331dd60c5c384896505120fa44a9c953078625724bbc06b1b0609bc06990c692c709bc06980d9091611ec035855512ee360c77d816112c6257c863d04312b20db4775897b87a20a244a94977891611ec2aa806b00da25dc6ab8db5035e055c4a84977891611ec2aa848300da054c593896312a2389c0f5859512be515c4ae89771c610ee6108826f01a60364245847b00de01ac2418d731d3a0ee42aa8ec102da258c4a8859103d616544af8ec312ba3b2c4bbc7a50b0d0ee6037806b1ae6084474e826f01a60ee475b816b11f50ee6037806b1ae6084474e826f01a60ee4477cec102da23ea1dcc06f00d635cc137828904223a740368df301a60364245847b0b36156c76183d1036a25aa108c26f01a60364037806b0faa08446b98ec111f6247c0bb85351d6e24d41449454842309bc06c80d30faa01ac1dc8db520e2058c6cf821111fe086409683b112250846137806b0772036406987d51b6a41c40b18d9f062e01b46ab835b0b5a168c1088dbf0e1236dc0db897111e625dc82183d10f2623bc5cb897aa0e309bc06988fa877309bc06c80d30faa09bc069828907711f56245847b083716a42aa43b991f6241c47f815f02c204b47a583b7122509be863806f20e2392c20d83b904de1f54760817311f5431e03790711c96106c1dc826f040e23ec0b994511d8141c620d83b904de41c410388fb28a24102838c41b077209bc3ea88fb208305640b08e7a8fab122c23d85a90ab2420410c441b877209bc1ad812301e61f5420d8b271cae056447d441b861e040c13783b906b6048c19c833d01e61f5420d806d1bc602940ac80c30ffe1fa4a2986991c59106e03682d500da106c6f18e09014a056414180c3249201e220dcb271cae3b740ac841a964f054c0d789508fab01bc7258e9d02ca23ea20dc2bf12ad0ee61dc806f00d62c9a1dcc35b00da431c1dc812306720cf483843b9879e0ee41e283d3070609bc00c8007001e005c0f1820d03fe244c47f83ed126a245c48391250f36106c2cc85970a5e157c2b1891f2082248a20dc8a30faa0a0c20d50c7879e0ee448990c7120d515ea2b8dff036638a2a2bc1b7035e3bf2137c35b00de01ac0368d611aae35cca2b826f0246360c19c833d01e605440d7895107720f3c477907185aa1a3c16f426f80d601bc6b98d6104de053c0ae8db50b525142137c8fb28ae01ac0378d7300da355c00c8007001e005c10683d3078a0ee41e781ff122644944838935122e23fc3cd826f036e36fc6db869f20e1515e035806f1ae635841ad831d1b3e1a9c1b6815b06fe2564593c1a1041a2c9c0d4545587a2241a838c48b090607fc106890b20e2161a853c197214d514e1488078a7070d6c9c14b2781a6122c23d835b032e0c7459386e70aa527de0ae8d7292bf257c298853313ed257e4af852f12cd5146245847b06b64e0c2aa544f8c4e4242a26c86510ed512e21e843f2769449649489270045432e0de817b219601fc0088473013503f6202806300ca03f4892811b04760d0aa24c6db0bb1511e3bd81cb0b0d424e8498512a88b40a481a8066a16306dc8588fcf0129510e507902900c151061e48436a87f024c97782eaa87b05b403b434b85d20d2c175543b83120212a1cd32908d11d7e3af86c0a86714542559432a86f093c17454358ab21554247875f0e9a138c87e54338b36161aa18c181207923ae0ad81af081a041c47553a7894a4e9aa17d3e525de0ba2475c8eb03ea49a48ba542d892a0632896c50b06da44b2a15c4870cf950a60e780ad24f13eee7dd814aa84f0d7c21c53f3881e4fca13bc62b04ed15ae25a80452056116c0d684f10ad550962d184c6a84712e40e490e2a8430d6c18c541f8c560a24a0ec665280e09d2a0dc03f00c9506601b8512a82f0e2c0fc54158c2204a2a09c6b70d4e13aaa08c4870045216605688590a461db4a07d23f09ce037aa06c01308761172a05c49f08a145fe24f917f08a15026332940790662322a02c4a908c6500e01f845ca80320c491253ff851248947ef918ca7fb040c2c6821aa7f700147e353f980723f029fbc0251f8d47260198fef2392144a9fad01d00ed4fce39c83aca16f10ac85b53f190224fbe4188278a7db12640c48370816302c40dd8146a7d701142f553e98306433a9f3c16102694f9615f8090a78718ac9e153e38972026a9f0c4a908d14f7e39e93dd8c4642422f3c2350b62179a9edc1b5260d4d562509354a7b3189c88f48458c4e0a3c1b6884527af20c499d53d5a00e21a441885890ba60a2c313900126761914187836b0e620f7a9b7c49b055a020a8cbc50b02ae04d27f2c16f0b22141c7f2512d9fa2405c09b912d04e5) (ReplayFast.packedGroup 6 0x1ac1448dbc81b3036449388fb040623fa06cc019000e003c00b912500da38bc0378ec9036e3e0c0358dbd0062001c00b859f1ef6142c48788fb041a23dc06c84d7017e038c74140d9821e4db41468e83031e3d4a068c06f1d9201b4717806b1b7a00c40038017035e42d40fb92df1d0500c6068838300d601bc0188d7300da0b1c6ab40d192ae034403580311b3e0f3c48340d191f601ac03780311ae6079c06880d9078e42046cf815502c6360c3998db481b303440f3806b00de00c46b980d901d2055410e8d8281d3410c4ab806b00de00c46b980d91b3e0f4449f899f132a26441a681f10dd604b41f28dbf083225ac3ac885b10ae36d440288f102ba14c4085899901d203b44cd88cb099a26bc27e855f0e3103460f3821701a2079c035806f006235cc06c8007002e056c0b18d61061e36d2068d04312ae01ac03780311ae6367c1e88991025a25ac068826f0f6a36fa137c789248e17d210bc1e700d601bc0188d7301b2001c00b83c72102367c06f81630a9236d20f3c06b00de00c46b9806d1aae11ec0f382170f12491c137815502c60db46c18db510fe36dc0db8979076208244b7426f842e1e2492381e712ae01ac03780311ae601b46ab8d9f04de360c0d783b513c241ec47943b58786241a137c06b0062367c0f3895700de35cc13783b1078608241da426f842e1e249238978842f079c4ab806b00de00c46b98dbf04de1eec10b8d9f083a078c3ea441d80d601bc0188d7300da355c06c8d8302ae06bc6da891722e225c40f6893c84df01ac018806f1ae636fc10b8d9f12ae03641d887bf078610b44d5893f134e26446c183550d8a1c5c0ab86ff0e8221f446b421782aa058c6c185ab1b69079e035806f006235cc245847b0ab236d40ae816302ae09bc6b08d9f1b061b9c18a803100d6255c0368d5701b225740f38dbf085a085c0d6841d1b7a1a1e253926b1f95107603586810d1a1a1c159841d20a2262a0f3c8e503ce27724aec06b00da00c46ab82bf059236446de842b0d1a36fc92389dc92b30a2c6dd495780d600c413f8d910516254e34c8dba92a34c9484b92d0926301d47e2822e91b31b1446c41e787860f1c0f349238a164e149f3491f89ae112248bc48b08f61d6497649038eb2156238cc7190ee923a60da8ec291c700bc9088054909f1b9c822484b85060a3478e47b988c217aa375c7890f361e744d589a70dc648321dcc06f0dd60ee495f82c91ea60db476446eba67609e43158f8c883b0d7438543b980de4ef47a8432186ba1b7450c430f8a92037a0f3d067134d04be42787e882130a24732403182120364036812f1816303c0188e15051a0db44838913061e079c4814031806223ec1e787b8861f01ac17b82ae83cf23dc1a8806f20f2415482189e3204e0ffc49c8917126a079c47f890b0f1e03ac20e42c781b2122c037836d122641e482a904313c6409c1ff8939122e24d40f388ff12161bac163878f036e0b246648c5f199e238c65c412f806223ec1448907079e0424037812f06da244c813837f06521a9c50c412f80d600c447d8289120e0f3c15b82af00f21fac41892250d0a3d4a084c28900de310c61f806d1be600c406c8019000e003c00b88f711f6241c1e78eb7021204bc48b82c7126a1b8c2a6912503e63a740c88320858f23dc1a6806f0716244c83c89e3204e0ffc49c81e711fe242c3c780eb057e0b1a097c10900de00c447d8907079e3adc187840b034e247c03b87eb0fd2214440d812f075d069e37380db20dd04be398840b11f60f3c036806f1be6122c23d84d70aa616341078e9d03f206d4761859d05f242ba084c06f006223ec48383cf1d6e0c3c0358019000e003c00b81a91d82069c06d891f00ee1fac42881090816083c1d7852f2249042601888fb00de01ac1e781a901b6247c0d38ec11d6e245c08489350a5e1ce41c589271d96244c10185a520f2409c1bf88ff1d8624e419c86b70ad213f44914109806223ec03583cf0cae0ada018c0d900de001c00b814f077223a40188ec102e605dc7258eb7247e0a2418a88f7120e0f441e183b7126a1f5448b89130e120d341f287170f12212c1b9403187720584820815f1e960a2418a800701b2005c0a7923f02b201bc47488f7120e0f441e183b70faa245c4898709069a0f9409787890832216c03a88050fc6042c08480310f8923be4748e9d02c23bea474c15302da3b023eac917126a241c49886c5076e23641f289128e67001c06c801706ae122c23d855911d248b21dcc3b909ae1cca1d8c3b120a91cce14487ca8773053c06c848b08f601bc003801701be156c371908107720fa61f4815302b2395a1f4ce4b02ca3a721dcc14f08f6122c2ad8555002e001c06f806f00da084c2cf85ab01a2381c38483b902b2423476543b9a11a3a12137c95f141a14d44f74211851618ac16491c681b309bc06980d900de01ac036821107d235cc39981d91d3a0ee4477473380de0fa4108826f01a6036400c8007001e005c3ea820720e2254476043e9842209bc06980d900d60064003800f002e0fa483887331b061f541038db512a3247c29891248e6741c41f4821104de034c06c810300da057c0b08733022e1f5469c8e271e9600bc02982890fb6241c00183b7025e244a399c06f00da07641dc8efa87d30844037806d01e6078c0eb826f01a6)) (q (ReplayFast.packedGroup 6 0x1a540dd803b10b21d8424b867f0cb23324240862104e200b401b80f708ca11742f084a706060b24a04827a8377170418082891261031e2e780c681132b3c556879915a100ee2f5868500762f1407b8497192e0224618806f0a360a348b68bc281ef17ac63a403b8d0a325c044803b060a3114640829900ea1fac3f188510f8a310c0168037005e318c6538bcf08c6021c0dd80f697a310f42474bcd9fbe09e2342cc97053e1a125e2cc97060a00dc5e240478b9e011a5e2c7c50fc60a3403a468580ea1fac3428831244a33225e1c07519921fac31588311785011e14f804700e92f0e181828d04f12eee07981de811302240af8c9681130c14181905100e61fac3f188311fa204cc09c808908de09ea5dcd0a102652ede0a9815f18b1216601d85eb19011f4628d817f0ab117ae7908fdf244103de61280f7007632ca07bc0f70a5b1a6463d4243882a0baa07bc0f71fd61fac4188f2081ef410c62f40c7a4420a54023c7eb10463fe201dc03b01ee219c3ff80c7184900ee07b88611fa2011c61f824301ee21ac3f68073029e4c3c4308fd50076332462f8027094e045c42c81ad0592024a121c0f710d61fb4987830510c21f140178fd1008e00ec6648bc3178a23cc5e885070a5906fe458864481ef03dc83881bf048617ac222427184e231ea2f5c4d720dd090e07b816d20a200dc83d9071187e05b48288037194206fc056806f02da414401680f7004e10f46078243004509c61828270837f399461241bb804e23cc0bc811710b206fc0dd89a703bd14b6253862b05920a248cd40c789be031a27bc58f26b509c63e487f31fed03de5e6803b19920c1401787c90fe647b2023c16120cd00ee084804704e200ec2338463195100ee8388e650a5200ec8288073005a1fac41180f72656328207bc4ad189230ac5dd8ca9004e02b4607845b0bde17b42968c9d030603dc27b452d80ca092c14f8cb889ef02b401382ff06060c049a0834306ea052c57185250a460c5c36040f781ee13dca07403b829e05dc0b6803b265600fc61589a718cd00ee17f8bb7184630ec6498c5b134e009c05689ef268200ea138c30504e1011e182804704e300dc25087c50f9241443f187f300ea3f6c18287c510c21f44222852d04e21ea2023c109210241c473282ff184a2ee46508c3f179a17ac056802f000a0124828814f02ee05b464b8c5f13de011a840cca108c232f283dc4631941310e14c8c4282130c0408445eb994217ac65e507182c24cd48509066a0df30fc62f8027022e43fa833c3050606476a828c30523ed410e25484632205031e182830102e6031a023c04702224cfa820c515206b167c2aa4e65860a0c0499c84df1cc940be9259338a04317047fcc301045d3c8618182bf267939960b991170fcd230e22288c300e5391e26f92d09ad7061486a4cb9860208a2621c303060205ac20683aa981f12a4a014b27852e4a52506c51b0316156a4f7c17d06ea06fc0a249e1855a02024d7c5910a0e4db24d5c5cf249d269e01390f4933f00dc25090931ff1266e844936727f126661629020932b06ac51b497ba12e46324bcc5e3115d25de254845a92e30294162937692df009401f84a908c63c824b5c4b1091d259e7fd82bf258125960a3847f0135258e7e1882c807b00bc01e40cd819a008a4afc02f24c525762e792f892af0a74893493f891e24f621f90fc9273095490c9014926b4ad40ed4927835a026a48dc1890a36125403584af26ca0024006927a922f05449374913820e0544932490f8db61c12485d13122a245ca47fc507093a1f1a47dc525013e465423d48f784a64bf2479c5212609239608381211441232e283853c90ef126498b485b849e09fc017880500a9215e2828876908700a404248058fb23f543ed8ffb10851f5626684fa8f7f081c03147bb8a0e4a22399c03922f11bae25594248d8f0b14858468d85b22a1a2fac49b010915261b6862b25c5120e9b284af233d11ee0568144883b1c5c3a044199ad645521dcc56301dd0ed6363860307630d4c37e430f86aa4e72163cfdf257d09be72381611ab9085e36d902e83e31a9c38541e78c3240d2098c6e3143104b60cb890282171b2c9e240e98dae1c1206cc4070f090346388877481170f6c007c3ff0701001e0358dbd00de3b2400781531e0605647418017029e001c01881611ef6039426b815f1ea604b421589511f1a1d8415483e0801f01bc764806d1c5e01ac6de80e9001e000403c87e31fa2022c483812d05523d4c1b691d32761022e06c806b1b7a3e340378ec901d2003c03c87e30c4e01b471787eb10624afc04591851ef60ee43f3886501a21634245847b11f60f548948552801f042c6a080e901a216340378ec9199a01b4717806b1b7a332c23d848300f21f8c7ea90b31f0604b40078f03035e023c25081e6801f001c00788fb026223fc0ff81c5039647f2098c48b090606b42c39079122604c43e241e7a69e3daa096c06d1c5e3ccc16c82bf1215042e0378ec900da38bc0358dbd01d201e43f190b31f0603442c6848b09064d547b5891b08c2486c7c440d981d2241a068c06f1d9201b471780d91e0606bc0358dbd124e23ec47f917120f624e4074807701a21fa47bd881b0a9a16740fc89350f1e3e42068c06b1b7a01bc764850b01b23c0ca1e810f0fd2135c40d80d081d3) (q (ReplayFast.packedGroup 6 0x3912896c163225946169b08866a307123c8bfc72b06fd45e61b681baa2e30db4180516789be3bea8accefb0e7a3baa8aac0ad03b5190e31382850c85324e1608c92a267145497646a389921a8c9dd51278c46190a890c18124f9237645488dca22f22544538684a21344248034e9f9d3e21a2884c86921ff174c74f50fd86724ad287bc86921eb162432350e987f60f242194c3f8c4e30fa86ac5d31f71431e8ac8132a163174c14b9160a15f0d641e78318a143219c18880a523c542660cf82b09897178c6255097833201f2849c33703b5420e0c1814aa0f703cc1a15071853644ca753c1b31d4d40860ce85549fcf0aec7f0d00710d220c47efc627051609d27dcc62322c1211628588449eaf4a3487b92c09ddb0ffc16b4c938502324a625c62b18953a9e0aa9108976712d45d94e9f8b123a6a063c4b903a2031c0a64e9b850a3f82732c2bb2651209641286449cab16248d84e458c464c72429c8531175335e24c943a994f0a5c3138ca6995310542c981f8994f44846384c9f8a36156a63dc2c1050a31ea64dc5890c89326628791e1122d325e0f28836992710341b682eb276220d2644c16909be4762640c51b029131ee44390f7164d31d62908fe698e3174c14b864098db4abc2474c67a0564d9c9944c638c560b048ff4c59852e36f459390f71fd931460f28b2698970b043324c4787f610ca621c18108f530de20a82ec9863146c93f4c2f8b2a307e20881f8983700e4022846891a3234460d816502e63a7a60dc8d11c8a393260cc57b08bd302e7da84610be5074e02081d2979b10ac1f04bb9808645a25dbc2cd013d2ed6022902b038645a25d9c6f50dee011422f4b45829e05ac0b28e9b1eae433c7384adb95b605dc0b98e5495b73bb40b88e5893df137c9a391f892f7426403c41c7859a071c04c4809a3f220248e0443b9f621afc7e9425f822e450a12ec97b23f1017602e9329059a0b2c81584b5087a00e403680271926450c834811b25223c8412cc6f508bd017699482cd205612d4399803904be097412c805d08ba116c35980ff1f71096612e825f26520b34165902b096a10f4399803900da41a47538f2108be1bd421d825893cb05b48ec4997893e4cda3b6c50f0f8d14b6283862b25110eae01985128603143c0d9813680770c34184814a802700ec6058305002609f403a87e30f8a00b43f58831060632a47e042ff897204ee0e8809a802700ec0098c0a827305fc0de876d018f004404d4047852a479c7f44013808e12bc34186970d32004c63d83050606031c981809b035a06f40e38785027204ec14c815f177201d209dc6991936326464f8c751ea904e661b8c511896311c14c8c74818f004c182802d0f921f9c7324013808e124c2578699060a0c0c00985a90ec2065c2ab855909ae141428d84450f9621847e887c5005a026c0d6813b052a30c2009c0c70d3212bc02390210025031e34c84af008e031c009412f87020ffc81240c786060c0414a909314de0eec538401385fe2ecc8388c1b02fa06f4056809b13de001400980431fbe04442138212808f14b4810852d008e031c24984af00da0c0c1808697025e01cc3f5885102720a6462183ab081e31b209cc0730fc63f4418282ff06062ed45e686590e921d6c49e848f0a0a146c09c8c36825f1a6406380470d2e10dc2968493095e2edc0978c2f18b231b428d829902e2103c4cb8c63183104be0638bb7029e1a640238697086e1a0c2968493095e01b40b58165186e307c5e68f55193e146c8678659082a123c64d90830ee22792023c0c70d3204bc0238adb00e61fac4288303168a316414c93f30d2e31b25a2c0730fd621446218c9695b705dc6538c58808f1a640638c710d32011c3498c88818f41ec2498699190214b41818301052a031c8498cd718ce05b456d83c107a62d1256dc30306022b6c1dd8adc98cf1a4c6334cd78d26335a849c4930cb22f363108bcca11b149490b50818072269a83dc69918f6408691087eb10460a0c8104e658d32326403a4c818ec219643108bcd18f5306e60d8e65190141c6618907119012f361818283179a4882837c4770912196264cc283051a31c2631c06d1ad60614a14412f993232046318299188604bc03a50678972072404f4ff98bc645fa5ccc77117313f9e056814c9fbf01b41a18f1f008202ac23e80229f5b1a9c35a85da9e3f3c7c8f44f218dee03fc1a14cb987b204fc1f04ca9857609ca653c16b02da3262650c4970ec2065c43f4c9d8946459a12cc03900da096402e93809927044c8a14c758ee22a0a62dc0f30245312615293de988b055c9364c3f8516471a61dd02b1f59201613f88048d0f0b24343492382c2248a615c4a527b52df625193c2871f2df41c74c2382b24e5a607c28323f52f3e2338fe6978f1694a234bc5850a4f625e1c0272681278614290e88e33126c4f0455d894215721f7c3ef0e31287625493c88bcf17fc2f34a178b564e2a498c49926b1234e24a80828e030d2438042d389760b4a42cc1c123151a560ae91828d0b17fc46945eb89324c4a0d3c3c5034d11963d890ba84e31b8c50b41098dee287207bc809088d00ee01d869901ee00bc1388683199103de2f58bc6807700ec34c85eb0212322201dc3050d2a00ec13e80750fd61f8c41887c5006e03dc9958cc9060606ee31582788077) (ReplayFast.packedGroup 6 0x1adc3b2516982ca51a282dc50f02b60db4315828727e24452117c311045d3c5e15390969de3189c145911e9dab0a2c11644438a56110a75cc8bf10c6111a751c28f27b53a568ab81329d23174c80388690b122f0e313828b0c81017602e93f705de4fe20e9c4b903a51cce26f8507269101765e1873300ba36f25efc28b26792f0e5e18bde99730a2c9724bdf8d3201746dd4bc38ba60a2c7dc4b6597be2f741a14b638a5a218244bc80b112e15b24bcc5cf12f11ac6358821e910f2194224425f9b4605546c3405d851201749fc888705e6097a443c69922ca517434c805d0d3a4d0c9fc82cb0576459439990430b521a7c2fb82f505de0bcc0948bc3110e21ac3f68079029e3b5410e85cf20522d8c581860116c92f0e416883110ca1fac8e68ed500f115460ac8eb880bb0a248b2805d0d321ccc9fc82bb0d3a3c5c2a89373197201e43f587e710623a522a8c28921124fe4166855122aa1ccc8b282bb0d3a1a6478b805d095e3a8c0e68e910072053c778816d1786336466d91689d4732e4748d26d00f132e60b694288aa30a2474842b79972068a02ec2891d220174257869f09224fe416682cb21121ccc15b819d255a03cc08d905b0f02154428a859b0b02426c2aa4551895e4ab484480f31d220adc0ce869927f20b348b281db0a3600ec6639290856f1ccc8b293f90d323a44257869f09220b34165908900e201b415b92ad01e6046c82d837b0f0230c475181db0a2a166c2c0897b146e512c2a852ad9d224fe417991429d2b21944434e918d321a749fc82bb22ca1ccc78b946d1d2a4ef4748526d8fc61f9c93692ac99df33b46778342a2d75194a09916aa78b06f49e247678d561d9a726c4310b560872724ce4902be05dc7264fa98ee22b0a443d1cd110e3ea278bc2891e2251d478b4c6998d231ac1a14f17910e3c5aa3ac8292399459e8b38e56968b05b45a25473918e198aa38c0f303b54ef69de91cca8df1d84976546d82ca01e43f58831110e3e32a34c2a328d151ae3ac92eca8d3188c3d5475f8e9a1d7a82dc6af20b515462a8871f091e1d94a33c6a90c6d519623f847322d643642ac54638b9e492a956cfa91f4214b47cb4ebd826e11bc13c4ea3a55a3af40b58ea2a8c300bc7ec545f879e038aa2ece8104ba3de291ad3e1051248d29fed26d0fcd4d4e26f8f78a39700dc8e551ff8b4608627add1651e01230e24893530b361f8c43088c29de33bc40b581771e113bc6778816d1eb51ffe8fc8867201a1ffc26f8809014a47fc0d693fd018925de01f846312ed516e19e832b0245030e1128a6e816702cc275404f8452000402780c2a30346047805459a2ca3a02a2ac863017b02f42225447807e118c4d35337835e4cda9f0c699288d2f469f08bd108d14d4e255859b26a509361a8802f049940d628a81912069514639c90f8a88f4594401c69d1f0d0fc63159334849b0934048808f01d60fc4401543b894a28228a5c59b229550a60a98ecea32f06bc8cb5425a2ca3d42a0dc18b02960efc506517b830645eaa04c4632835500e129822ca7cf105c38486db0ab5226e6b58c311136327a9efc1651d054f6e1b6933aa7b31cdc20883aea79303cc08f476f8ede44f43c98795157d441e4589106a5cb174c9728fdea63b0a4498e53c582fa084a9e1c527091d47ce296817723e54ef64148886a3cf128c8f38c9ca7771cc44bd53b18e6e449a5cdc77117354e5e2e991d8a497492c8c64c4f989a313c1a145378a6e4b429c5c4a50f8d4e1639a91269f930a447e450f5a1ea1faa7e4c5d31f91187e2ee861e88e311c49c0d00d0a794dde35b8762a35746ac8fc4bd597aa2f4c1a153678e624d862d484910ab14d6e311863e941300bc50453598b5212440c88558a6ab0c1c18483d6a6a714549aa534f8c464d3a87bc5d321ee401a9a7c73702e242429a5c5d322c14d1e0b88078a68308740798218a67b188c88f533786da464299ac2c923d747ac03a531d85760b1e1638074a093045c8244c4982ee312298bc5d30c894c4e1b6815f276247ca982c7e510c6230a97ec16d22714be60a981b3195144e639a913892f7154c2ac84d7029e25ea976c51b03161562971c02701fb00e49fc80fd2111327e0c28c9ea4ef12442cd92769f93188c7e450dd8b3e437296fd17325b343fc3f550cf830a433a95ac5cf1f0d4ab60af81531de14a563118fbe8a23142c28852898b9225e2640c17f190149fe26f850726a545560559154a4fb05cc39a90908edb12743b6527b84aa47220fec41503f907ee2c9841503f5407680e91729cc339840ac8ea8a4df065c2ab4ed59d22056476a526d90ca4732935c5d3235f142c8d75265808a12d422e9249a652091c63350cba51621824b2c965219502be05784e684ef0db413b522da3fe4d2c8e0507da0fa191a90bce8110123b1a908d1f9111e47fa4b2c005001206f40bd8964a2c3189c8b0520d8136004406e8357042547fe28584df02ba14e28c5c29b0a16462a8fec29b0e7a191a8fdc2c123ef18ac8cd51e98b9e09fc96c51e78a1e21d445f51e3a89a401a3d2c7a505b5478611d8264a3b70fe416b510582aa041c1889104a3b3111c8b8d03b0c89443631187ba914705548b8910d1d4d205640a88a2a3a7188c24f87c6a38f188c24f8874a33f174c14b824f25b1465608391f909be05a4956518b8e7a))))) (q (q (q (ReplayFast.packedGroup 6 0xe45da81ad03fe3f4c5cd46bf8d7e2d625cdc4930922125429b8b9b1eea3cac73d8f791d820a748bb4b9b892a1244249853709d2130435f86890f0a2e6c65a817309be28fa65ace7d1cea3a0465a8e828d7f417435f4fb7892213a426084930d3a3eda4d3c49109d2130424984950576269c7e9c69b1f6f41740948b590d7f04a45c48b250d7e2e3a5accb251eed269e29b810f821e3d8c7958e2724024882087c10f134e3e02087c507134e3cc47c78e81052a163c0b99353021d269e15185d3249639d47428de323624de445845379b6e36fc6da8d611b76141ca60873509be14da02dc261023a045c2498491092a11dc23982bb0496016c11d82f323c21a6c34489a705ba0fe420284070432161c0a78b9b16b236dc6ab8dbd1b6a36ec28384a525b932d624f850725b92e6e2748f3503523cac7968f330b1e2e6a5acc29527e9269e23984ef976a0b5a130c4c10926124424a806704760bcc2778b5904c21a2416e90890072269c0e18fb7068631f465a8c27198a2fac14a85d324953ede63f8ccd198e2fb46bcc5d31abb0a547dc4b598982019c5ac89a7007235725acc4c100ce13bc179823b16b20b526aec23b09de0bcc16a4b598982019c1798493092212549a19089035a478409482b306be08740a78d5d05122d645c4c5d325691bd617991108d7f137c73f44ef87f2101410d425b8d763ec208ac11504b6501433882ef05b110ee3c5879117110b7e7be84df1d0906a679584df1cc5045612d846308e600fc22d940508ee0b7c08a833906520fe4202840707fe06a410685870ce23ec435d93310d3a0b620d4c46308e600fc22d94470926124424a847700c6086c00485ad0b46053427e81a90d561adc18f94b6822b0b7c12d9405048e118c08a81ff00ce0bcc33882dc822b0b7c2319405022a019c26184ef0c1a478208ad405048e1bd42318473007e116ca238491092a11dc08a820d1f6e3f4c21d8587060e0c24a4e8b9707b206a216fc25b280a118c239803f08b61afc34e868f048e0b7c2f9833907f2101435d91ff09f91afea02867105b1096ea0282470dea118c239803f08b6434c8448bb5038613f435d86bf1fa6019c12d93309acf173c9bf4887910e01e26b2d1d7089135760948d650b9e2d646ae8dc31af220246b34d5d852e364c6ae87ff1ad935966e88dc11aee49ac6b251e185e64782929c2bf25de4f92126c24d24a5532e28d81850aa919de33b824728ed53263f6930ea4771d5491d527f82ea49faa63c2c505d50b1e14e82bf058d25ae290806f087a25aa13dcfcd04f552e61569388a28b0b0414194b9082a4512810c59b204153160c3885ea987066481e53d385fe074406392fd80863bb404f51fb89564f4a8c1c6db0e15445e0e88586a0470a74a1e87eb0fd2162480691a708de4bf264bc285057e469c64b824295cf40ac9ae8577276d13fe2cd851503a601b49fc86750cda160427f932695cb10dc5394ae386fe1cb48c14323892e0c8a56fc27f23f516c63079022871f1bb42d89116870f2b7c1c78ae715c60e1c5724ae787320e3457354c18b1e36d207ac0f301ea026a6b7cda11abe05746b754bf8f162aaaa5ec76f1585471631785be819f03e409e80cf238942768b791cc90ab3d2c42a8f1d0d32509242ac8551e9e42747a884930d064d742638f531c2a12a44cf8f44a13b21544ab8f4e90ab1a7434986890d363c747a88f531eaa188c14e873520bd1de628a8779213a21525dad025080a026a26ac4b5176903ee26a80fb016952ee36d8708a9730a0ca1e4833906609e2a5bc76307b152d602284b508b952ce4058134a9630c2418681bd02f20512a4ec52106120c34a4e40c394a6030c53e54af8ec249baa56c25304a22f22a55c25314c547a612891e8a9530a0c1f854a783264dbaa52c62d092e4c9a591c2511645528e0b0924ea94305ec1b8549f84a208b28f5c28923d552760e0814ca93709445ea50eb9fda0b04454d0eb05d120fe454883ea9330acc536549185825242a4bc2c119c952561608cdca927094465552efa5de0b92a48c2bf1829523e24b819d0ec214542ad548d804a1c62a45c40d123146ce01b91b2994f0afc6535489849e296aa43c2bf27ca52167e68fdea907041c5104a97952e2a741c88aaaa903093c5ec547fa5de41c28d4c2bf14a90c2e035802506160c3421e91a8818f148406346d1831651fa20ec6d1083931160528c44a8ff146c01d51f3851a47caa3ec1531a2904ee02284b5027551ee3dd87e2a8f3094c02c530189fa1adc98054778b7217ca992c7e5264951d60ce855aa8e751cc4394f1780523c5a8dac49903124aec28d8009028e052c20091b4a51f07440504887910e1f9a29fc7350b2a14fc9478892a5af12e496b546f892e51baa36c2891b0551a61438f54912f06cc48b850f112d191e0b3831105421cdc32351f586d647d2a32c36b029951760d9917696fb231c5be41bb814a0db43e4882d037550a64189179850e45e2841c0ad210544e6285815722714bee019849f25f5507612991c8a8271cf47aa540b8e6a4d6a9f8c033200e45bc7ec53db8546492a991c5e304a6172c991940a90a70a9c0c388d28c8f4f6442986469fcf0a9c7e380051fce3f029dec1ad22ed4d2632b8558a5cb16dc31b86a70bad316e030832b18b54ab6315941ca523263c11289a2a4db) (ReplayFast.packedGroup 6 0x421626f8e4a93ef35844fb8db49577298453d8223157535be021809a81a315941fa80d095f71b246b74af788fa50aa576cafb15da2bda6b7c7911add3d7e78e82851ea13a865238a490f162912724c8f107dd2bee3cb878d15f537467af8dd11b2e0a6c6d14d6f8df614d61f183ee847b053c29a823c97631e5c7be4baf851a4c4a57cc05d08d12bb63c58af881a7034ca104a3b88ea12142aa455195da28ec72481730aa128ee5768d6e8e13188c3844569946e28ec1ca8a46872715a454f8393150115a61d4839714e103be2b480ee84bf2ebc12f8d76975f2ebc75d816b1d412ebe0af81531ddd2eb65d68eef1d76055c7ac4bad975a3a840b18f06975b05bc0aa8ecc97431e443cb8bb095db2bb45d08d5902c6358a5d0c15b21092bb60b88e4895d71e2c5984ae995d22bac3c88aec95eb2ebc5d6878d174114d629a853315692bce57a8af30ad22be257ac5650ac62bd2165c0432741026602182cb01314f962988f4aa78708f4520852f147d08f65238ab70a622b0206bc0d705320a9479f40d79b2a0a6c6e540cd81ae033211cc23d047119e6997845e849b1294471920b00e61f9c3ee87e31faa0932339c67505ad162e244858b0ce619e420385a10f01224ea648892a76b1cd487c538d808a12a49c69328a6ff06d4a1d53799fae498a918d23124c54dc634b8f50a6d7166c28a81c920ce50cc61d9343972e49da998c51511854c7e0da89a6847308e401152cd8e4a1dfa191c4970a2a1d541918559258f135c0a7909e910f174c443529589be4db283fc23b05b9401683f92949e2f01b425d90048fff05743ff4d498ef610142c34501a056026c020850091d3515c74e88e91be535161b193e688af115c79c824f1a89115e12882531a51042601488c502124b1c98f87370e7a4cc422b8fc704fa0db499d882d1f861a7c34e82f71ee63e64a0485cb2806352222bc029258e042498f873d118a4d0c9988fc704fa50b49518f17259a1cdc34f868f1c6e3e7c0d784a108ad4d0e9638109263e1cf439b88c500ba4d0c34f868f0d3a35247cf93231f314d0e9638109263e1cf439b8029118a3f1c34f82ef26523dca99ad15726754cc69638109263e1cf4462849528623b02139cfcd04e54a8631592a0a63f00a495188c502123c5c89f869f1f1d115e3158456a59b456478052c780524a8c78b8f51021223147a5873523671a7c7aa513585920472891c43d08d142ce28592fa9e2315dc8ad46b58d761ad429346458c4e42843224ae38ba6173c7884ac98b2a164c7ba461d8042087c35d86b50b7a4f0a25ec4af22463f02190c43d0641115e16491b2864312a424741098052231478b92a306421a7c3b441018212008c22b81010a01049e026812686432ac41908acd126e1254a188f1700d612f489a8ae3153d0c865588f1706422a6c30e8f1700523f1c9518ac905ee29a2564c3212165187630e861514d20894564513580523f1c17c8aab0d3e125403f94311e2e50b455884c515821e747aa8ea5070a07cc54d80d3146542ce54d822502522b22421c1991085428641988ba927f50b478247499066224a1d1c7490c961d6c49f43a18956168c0e481d3013e0e841d190e480d301a42ae4fcf894a05b489a4b7f82a642cc3f193b896af489c7e793a696930a2c7e54b478dc2411201ec86300791bae24a86ea910f0a8c44349af89be26ba42ac4d1099e052a421c49b055a210a2c2c163074f47e426f90a087471adc28e88550b0d0e862c185850a3e21521cfc39f07420ea41d18b7e87430e7c5ab83a7168d0e7e1cf83a107362d22098c35902613f767ee8faa9d4b0db47524b95860e0d641a147a3868a1e8c5ca513fa27e3d4439a8f4aa27f1cdc89f52c386560cf409352af8fb60152698c24f04a234c2738c16d02ca39c221dc793087548ee24b923a883b0e4420e50e9840243a2605c247181513565d984d4a0af129c82b4fe38b3e3f8a953c27f1fd949e605692a6a3f712448fd4625833a50d22e8c5d10c490dbe037927886070c0c1b7520189124aba5bec62b259a0eaa439c3ab0bc62df443951ff8e4a123a2bcc57901b2027a8ebc17b26c91f3e3e787dea363093c410517da80a00943069408a26b4b1c3f18072a15706f48154fe38a2a44da7e9c4bb013a0b4c78f4fb7849e0152791cfe326f932d631192d324b52e6e311937096b30b148554b2389ae4c7a4d3c4a725851efe89a87f48e130a4499a46bf842a08641b08124827312bc09c44438b92188c0f2886310ea110c9ad461f8e6a504a2ecc4df02e64dac8c64473a11200e43df426187ae0f843918380823b50648be85e30c46127c3324115a4163a02087cdbb1eae36e202dc261023a130408a849308ee11cc02d810f0bb21a6c34489a70e121afc7da861e8d7f1aec35a86be934f1aac35386bfa76a21542c045d9821e016c130811709820454249849108ee11cc35f90290bb21e9c35593b50b011afe094905d09d21afa42ac675080e1e0229bc2a31e45043e02d8261023a045c26081150926124424a84730576269c59194450a6e491c85d87090d3a043c3539343211200e45da81ff040a0acc144838107be4e4442a4b2389221304249869b0d3e1a2c0948b8916b23cac5918f7696b304a42748b8f0352137c65a49a780b61244130811709d2130408a849308e63edc4d393432112)) (q (ReplayFast.packedGroup 6 0x1af42fc86b9061212f45fd8be717ba0b040638a8f0f0e2fc42f18a930ee218265fa869b17fd12f61998c670c4e0cc416b8327066a0c248b987e3293252541608c4f018e32bc47f9496861b047419880c306660b5c63386b90d7a18dc1858c7d00da0c9c19a8491097a141428d830d189a2d9461e8b8122e50c36185811d0662030c19982d7095e027c35c86bd0c6e01b424884bd0c12146c19a851503b614140d68fc1000a319c63e8307061a183410280dd17d6428c613460d8c4e183415993548c1b0c2418382b5070e2f947a68c9522e61db43f146098662146c19a851503b606b41848307032e151c0c88201056a4e445f28f4d187245dc610430b823a01b406186bd0d720ccc198849506160b5c31b84bd0c12047406183330a0a319c63e860d10572f644158bca8c1b0474061833318ce183463e482b893e4b6a306d1a31945182608e833101860ccc16b8fc1000a4d94257809f064e125404090e90d721af431b806d097a319c63e830b0d5a0cd45eb8ced195a0b04315849f105621bc45f83ab0cce339c34d8cf1193a33840e485150aea31a43b1935d0876105430b8b6c86170ccc19881e485bb2e8457a41e585ae4fe208ec1e505ba04742e98c8c823b0794603811d179200bc0618c9105ba323431184a71622024497987f0823b030c58880c303ca324416e8c8d0c46301c25383310d720474645869b0f02182463b94050bc2199445f85d30615182679a8c8d0c46441c3118309061a3f5443d91d3012a327428281ad190a0534a198c330a16320a185c62325e504766488c8d0bf61acca02811d18ed0b760f280c306660cc416e86b90d5a0c9c34986970d66322c3c08f350e0e2c4445d41e586660cc406182dd0d721ab41938335061607942fd94911516182467786970f021c1c45d8cf28c13030c18581e529220ccc19882dd151a2a2c1858609280a07942fd860d0662030c35c8cad0d2e1e04658949315f92a2e061860d06160794a488a8a951b178c5474a8b86660cc416e86390bf61af435685d704a2172c5864609861607942fd860d06660cc406182dd0d721ab419386091516304c5e0869704aa1e043838c1716222c4c5468b0f098a1e445854a8b8616079430683330662030c16e8a8b04aa2c4452a4a8b8c120c2c0f285fb06660cc406182dd0d721ab41938bd917ae0b1434b87810e0e2f6c45dca8d098a209e5458a910f222a4a304c30b03ca030c306833306620b742e580c30c7217ec35686bd0bae2a7ca488b0c8617303406183330d7a17e435986930bc21824185882719da0afc5fc84a7283d209e061882717f6174c45d460981861acc34985e10c122f645eb8827858a129c311866518a222fa304c0c30c1a2a1c35983310d260cd4199832719de1824a4082d483cb030c1998331064e0cd441381e50d3633a46088bd5058a129c0178a9f285d2a1e017824f1589079606181e518221a4c6098c7b182907960619491104e030c0f28bd917a61a4c63d8bd683cb209c0618a870d260794a1b4a87805e030c6748a9f158923860618cca83cb00bc19886b90f020ccc1938335106e20d40f28fd5233202340488cef19e606b423684a5234e3394a198cdc904f501441380c316220cc419982dd08ce2a1a413c0c319d2304465592a710621fdc86d43b1904e23841d848bb818622ec1f88cec9623524464882c9180d183619383330c1a0992546cb73167e2dd432985fd16e11836061860d0c261a6c3498a8c958b0b14253942e951b0ccc1938263280a0cc435c878104960b7419a8ac5151a33bc60a8abf195d2a3654685d318262c446565069806e50ba562cc91191a174c546cac5151a1984565460d8c1a1aca74dc7eb10624a9a601c8b1202e4a9a5c0d1d30fc52c4601b84a1058a50ba3a0c5330e812bf6061833306620b0495382d715fa2c4c80b8657106a2c443c782e681871a0c061868906660c9c5c094210d1e09ac35686bd0bae339c6468255256a298a5c0c68f01861a245c08327066609ac35e86ad0bae52b45c1c5cb14c52e06193833301861a2413586bd0d5a322c54f85d705ab174c53140c381861a3c63e40c39702021c17086890666030c19883270d06099416a91a90616524c1288abf19cd2e0606186890d061a2c93393f71706305c6098c1105c21af435685d5170217240c983c9154e10546014b83864e1ab4345870727ee499c34182e1004a01ac9029333170600e4874867519e241a448c893b0f2624ca45dce9b11761fb48b940c38d12030c3478683191a322c92a8be281871a0c0614c09a2622e363ed87e52441030e35686890d7a17541708333064e0c1c13282b3018529965338a650bfa298a5c0cc17181217245c04b83a7f20aec7ab8cbe965309445944b818d721ab4198832706120c1c1c18737086a1d945c68b81070a2e0aa10c68317ad2a7e127833306620c9c19a949a95372a6c1c28a9e957f0afca4291ee8f172afc560878b1585399e75781591ccd504e6e582851b292ec62978bb0866f0cdc13254118a42420a9fac78b14d535d61fc82f5087135661fe878291a323446ac8d751ac605446c25065897235ba3fdcfd50ff5325e3138c969ab335648328d5a9ab305a40ab8d589adb05746b653e7851236d2246c48d28214f0e1448958a74306dc9164bb9867e2ee2989ccf504a6365a11ec23d2785) (ReplayFast.packedGroup 6 0x3d545f293610b52106c5f1811701ba0f1c8244be591fa2f9474281731ef92fbe16f892097cb003421f801f022e503a5f1c485087e13a427586e126c1106e2428475083505c647e803b8706121400f843d02e2057c0bb8be517c63b2c0a381ad00763dcc01b84a117ce3cd48b286991f392f9e14c91bb00e900ee00f848502be3b2c0a5803b08ea4d842d487230aaa1b8466a893c97cb05dc0af848508ea006c00a847d268a31547688c5326c20e8c8b28ed897c7121423a801f1c6e37b46fc85a924f23eea1cfc39f146d2f7e355926c8ee705f40e0877297bb0b2404a4bdb8aa6036c2ac40af81c202bc06e496b89fa25ac8724bd9805e477a5ebc25511c52dd6283858f279d2b6e56d8b7502d605bc0b38d6297ab137c8c2918897a74d448c447b38f661aca5e6cf5505323cd25e5c25518552f26141900297831294a434bbd853a0b1480e4ba9a6f23faa59fc6570f5e1da22d5c3650b55236e59f8d6d1b251d0636287110e810fee1fd820108650bee1af82fb11b52b6e56d8b751ab605d46c24ba18f420b6a5bacba11ce22dd46d04ba195b636025c9c5210972445a5c5cf2f1c56017469e44cf899e139a5c0c3fb07f2027a3dad21f0ad915362a687b520e9177e2a785de878304fc20083c096fb0ef41ae4b7b8a2a156236dc6db0d652de612a9306966747fc5c949f793ee0164599488391060282365c6cb017641ac38043c386ae0f0c21a4b77a17a311a5bac16902de357a5b9c2a727ed2c8e27184e522152276724889c93374fe411d899a92f3163c9d0490384fa4fdc9e146c7814a1b1a35ec47f08ee131a2d5c23b08090eae35e844882b316ac481405982b205cc02c8ec080b74d7402d93f880b3459402c42498a0a4d8202cc15900b21a4c7634059849205940ac8e9d00b2345476390430d061a647628ebf1d92267c755424980b205940ac8e9d049237cc68a904300ba3afc7638ec51d561a0c764830d84a225e2124c5a904920c343498d1684931a4c6fa41c78bee41741248fc080b305940ac8e9d02e2053c59f8b731d6e2dd46208df31d8e4dac76180591d561a3c34f81c70d3a3b247658ebf1d8a0bb631187710946178ca3983aa80b312442d49173053a1fac3f390330fba219402c82551d8a1a2476484450c46128c591405985da016420592f496eb12442d4804d0ec232849b085190d3237cc7618eab26ba1a0c34b93af049e3b243bf8ecb0ee229aa5b9c159005e17e4764868f13ae3aaa5b8d15f18d91d363b087590d41071e34c85a9008a135499481c7085e0bbc10e835b284a0f5c5e6874d07012dae14a91b096cb2ea45d5879917152cfe0ac81731d812cce73d81611c952c76196832903bd030606083129627517c06f4b118622093c9c347438e861d3c49e475d8e961d7449e453d90ce4034434858902ea1cf429e846f0c7d0c76371831c961f09fc6314b0d849e1fba585c71f21b123662bd93ca87cf0f9c46c4b0987020f6a096c51502592bf639a8a3295eb43249cf8ac5800a0bbc8124abd8a42051a54fc73520fa4ed2549c6991ea21a743478f4f17be3d4a548c295151f0afc9224a87852e2a1a546cffb254d2a2e31391e291f748540de817908fe23ea470d375274d22eea5987f09153062c98448858bc62af243dcc051766317228ec4ab0a3a123a191c59d064521765da81da8bdf00bc49c445d857e3d5a024c0490bde1172415c8a9254d1fbe017937d0fde3fda091c0f102451c1e313828f228d1af691188688d730a0c7f640ef8d9203bc44286fe8d670d8c3834405880a41ea086c3d310b903b6076810c86bb04fc1bc431f8dba0d7418f46ad8db641121e0c3c125c118360cf936e8c13041c51645d78c56127c3d443f18c46129c3d4433185160c9e2e98627200e4e5c800886907224f5a134c28907e108263b88896823b082404d40c3818609a4193811d19190c9e134832701861a4c64540c384fe030a193c0c305120c9c13480c304fe0a1c63943278bae0cc4a538326866309a4061827f17c50c9e2fd83270bae1a5c19886b90d061e0413480c304fa0ccc16b86b304ca0c24183843907b21944304860d1621182618386090446089c584460d8bf6175c34186b304d20c9c19982650d5a1a5c383833105ae4fe4a568a648baf09a4061811d04fe3232134c0c30d3209a42eb828b17f1175e14480c284d3047434e86990d5a1af42eb80c304fa0ccc19393f704d21a7c38383310d721a3c3c086b317ae339c6788253164a173c59984c5166e1e44595411d8516030e08e80c28c130c9c3568707161a2dac5bc8b7b16ee1e4c3008cea8bf348947e691ec83cb406403a40c381861a64662411da1aa2382061c11d01860794665411d823a17e4994430b85ae027a0f2c11d01860ccc19881e518fa0c2c3498327066609ac54f86970c120cc435c80c306161a5c3c08afd18f918266758cb124f62f6a2fcc3330662030c16b44bd963a2ce43c787990f362ea2185c30b19890c3625793f908ce016c263430b823a0cc4061833305ae0c2c63e8c67061a12f42fc8609292a5262304c50b023a0cc4061833305ae4fe43138c7d105631f4061917320be1fac39a88311fda32bc679890b0d3633a22fcc11d0662030c19982d727f22ef45fd8be717de127c2858e4516fa1cd430444bd8186047463e830b06620ccc16b8c67061a))) (q (q (ReplayFast.packedGroup 6 0x1de23ccc2a5269d1c0e84092e28df705bc6174231852608c2307c937044b006c11286e50042003400a801f12661e5c8924223844626244c0822712fd0896112870d123910760db8e9c872f10744aa8397132510761d4839512b5089648c8225126d093630b890e844b107400d879b0dca079c3078225049a2812307c61713d108964c388cd04490936307824c8dcb131448e467f8cfe276236cc6f30e3a030c49e46cf8dc210fc27343bb8dc61c8c1dd87648cff19fc5088793141519fe3ce87951435089611289c68c27184c094441d883a006a33ec4410db21772312c07f05691866154892e8aa3154447e411d802a11f408e46158dc213b22f2c441087a19c47da4223a522088411189c885b7102416d441d8f3224ca1e7c32b20710c9e379871d12790bee4d485fd13450b7e243847d05f60d7c6ba867c85531794482424d88820c9a114c5c11791034e0da925e8037034c91a8f3501a6006c141890883ef3fec75140e586da3af205cc4fb1249006e05c8dbf0452121423a801f003607dc26b941b0452006c0fb84d705be1214006801f2106060c1db80e483ef09f43e5401b8036186413e87cb123a135c0fb8d190c2a119c79a92371dad07de00d824d055209f403a87e70fba08a4006801f25ee4efc72881031625006e13e80750fce219489482a902a6186413e80750fd2206c11486250cfe006c1c1848508ea005423e809b11fa24840d683d5079e0f241de8553126e244448c89150b1a1b3c1a2841d03ee23b441e908e803702e400d81a311f919fe05c801b0a52068c16f89608c4b2484006801f04522c4c3128229090a11d4220843f1efa3354668875f28e9189613e80750552054c30c87e9103608a4312852f11fa0f5449b462582a6040c00a847d124e07da30cc43d1eda48d479a8e3104fa2a3a154c01b0c32006c11482a91e6a09f403a87e710ca1fac41891cd254e3c5433f8f1a85530aa430cd1651e31185611482a900ba45946a945e58c0224ca2dac03724610c9e36c85da845308a479a827d0d1e1a6434e80b9246a37546eb933d1bb108a600d82e1086e3d5448c840d1e09034e6df80b980360c9c05c891908ea0034040807f2546510205cc32701a6006c21e85b504fa0aac1568f351eaa103477c8d230c2a00cc12783110452207441187c50fbe21a402b80b9088916d623a800d01010c9e19385b5003611d4006808100fe510448c45b581a6006c1938f350b6a3d54206861905363c622dac00d0bca425c2da46199e6a103478c8d230c2a174c58845e5864e11d415894c30b6b0c9c79a80d3003600348848f191d2e354c8ca8f9d033e4d92193c475001a020413e82a71eaa0c9c7c740d381a63d5423a94c324ce067c46140d3a7ee499c00d85e51e6a5104a4593f701a61a4c933801b0bca3cd422086151e2a0c442da85db0dca2442069d26700364fdc2f294411e6a034ca458615927e397a069d26700364fdc2f294411e6a185406981291e2a3f7420689da81a7499c9fb85e51e6a006ca2083110706003400a846700c601940698613137e272420685d31e3118562fd81290b6b02dc12885cf0b6a42bc4c445e5a7ee09f4933800d02124a8c17b8015001a2f3c1c1806101a618542f283271d2d18561938faa8bcb04a42dac3110b9e27222d8c5b113260e944e945b1871a0e444d6453188ea003404083c900fd0f1e488892d044a2412126c43d1ed905c62f1892e803705c400d92470b62185c30c89eb138208944c14171849a05c423a847d2246131a00dc24d00360f1c6df85fb126616d446f889f0a6200840068015003e4492298c1e30b3214c429786930d3a1a247c78f351f220a749ee45b58d921bea00dc625087a05c4126801b03c6279c4f884690bf618544fa85b50c3626122dac43d1eda10fc1a9870311aa237c420889f0b32165c2af849d088a13ec43089ed10da23fc2b1856108a225cc4fc85b5046a10242f2865b0f09185650792470c2a26144e1822513e518960b88d42849b05c46a185a90b46189400d81e3001a007c1268203040e037c5f7424d9efa005423e809b090a007c6678cd31f0a38c46df824d029e05840a38eca8c4b16a400d942d17dd006e00d83a71b7d00ee0c993648037135c0b8843f087a3db46a18033003613a4273803b029e063c5d8403b888a21ac3f0800d003e438491f401b99a23354243848508ea006c23e85a90076065c3128be28077135c222886b0fda334466a8487090a11d4220801b08fa3d549638be326c200ec272914f00f20a947c74bb19eaa111443587ed27450e9e006942d219213a20b8c3a70b5205c423a800d1b7e3df403f942d23ae083c742841b8ffe3b2a1d3c171074e36fca1690fb09d10e9e23a8171090a00346df913700fe50b48eb81931efa053c7428ecb074e3d521e3c4d7090a44dca1682de82e30f1c0b8841b031e230e2748bee883705c4006801508360834262806288370f1c0b8814f08ea003400a847d098e119c20d94430042003400a801f246a2f3403c87e710ca11148928937176224ca20dc3c70ed241d434c8bcd12110f1e0b8814f002a11f42d4817f032e06441e3809b260601740d68bcd1d0a3b2c8bb8f84878f3d5421e92351e6a2f3403c87e310da38c47b684850042003400a801f006e12849d58be7118644942b18f8482e31214006801f02e2) (ReplayFast.packedGroup 6 0x47449440c180be1b8c36f86a5206e110421e823f01861e948188b970cb60e0c29883cd07961d749e189a5131e26344aa89a305f60d2411b80c1107e22f202fc0d100be003400a821700ca078430b8932842b174c79841e183c2183c34b867b087a1a2c110833703c2183c34b821484433c9479785e31e65078602f800d002a085c032860f04ae24ba068c05f001a005410b80650c1e095c34b89370f12013433d86c501a207841198f31044218442e98a1284431a5c345822084af110421e860b0d1617c2119c353046a18041d88256844310f422085f11e5e180430194151425034602f860f0d2e241406882210df2183c20587c30466017c171890d0bca085c010801f001a0054892893700c2512c492892f0dd201942428475087e505449683c7119e24842a9826a81a31be43078919069a17ec34880d10c1d0d3602f860f0df2110421e868b0be21864307868b0d2e0cde7c38c7b1f1109ae29784c91ef232cc2e890b08443017c0068015042e131403240d18f1224cc49b86c500be24141a986fd11aa23c433d8021001a005400f87ad0f8224ec89280d1120207c41f7891504d6242411083a907060e9447e83fb06ae2442110c7110d8a0d4c37e88d710fa08847de8741122224840d388fc84d711d400683b316fa1892112c5cf0ba63d0a10bc937044a1a6c891891c842b017c48285ff055219f449641f18abe1584281892483c3017c48241718aca2402076c5851d8d017e49b86e500bd035e87280ff0b0d017e06b82250d2e186c33d80ed02e2089406b81e112e6017c34b861b0cf607c415982250d2e240c48441f186be14c419b843283c3017c112868b0d2e186c125843d1dfe3c0c77a92891e0105c61128789088210f411f892f123223e41af87bd0f5a09ac1a68933127608ec1aa86ff0e220f8c48640ed81ae017c112868b0c36110421e823f081625cc21e8eff1e0605c477a40d788ea11f4263861b127d017e23a847d098e186c21e80d700be11a206bc1e308fa089434586970c36110421e823f0cf6121400a80ed06be1ef43d68423085a0d341cb809b0b0e41fc29980d71e9a07c450189fb0aca25d206bc67b0c3611f4076835f090a08943d683970b0e14cc3458423002a026c83f821501ae1a5c3de834d085a078c220843d047e078410b812907ed085e1a68225085a0d7c0f181f1042e069c1ca83a705690e562d8898e83c311d4006827d0a6e0e540409413128a07844e643978cf603b41af8225085a035c1f987ad090e121439787bd08ea11f434586970c36110421e823f0186003421f801f07f601fc2ac839721821b0491f8550872f0d7c112842d07f60d3421181e30a060ad41cb91111ebe3d344ce81e11281140e21f843d01fe140a1f9c485003e05341fd814a81af0894076842d0846035c1bd43e387c60fca299c43f087a13ea06bc67b044a03b421680d70f5a1ef434b861b088210f411f800d087e1a9c2ea853323ae166427d82b513fe28044ce89fd0bfa37422ccc48508fa07042c34533844a03b4211842d204d0fde4ff8a0313f628044dc89fd12ea19842fe85651f45035e30d82250d2e03b43de834d08461a2c33d911101ad0d3622086c30d8a1b342ea8a1481af11f4242822501da1eb42788581085a1ef41af81e30d2e110421e823f0cf610fc0f88f4d042e035c1fb86a704da4d642754217890a11d42a98f750e7a3e0206bc2250d2e121423e80ed0f5a13c42c0867b088210f411f81e306be1ef421681f11e9a00348eb80d7129107c60f0894f0ac2252a0f0c1f1044a1e240f088d511be23c444f8217140e28444dd871107e5085e11287890ac2158c2cc897d0a660fec4b441f19436158450541e186aa1bfa076c1e3044a1a2c22080c30cf610fc00a821b03c21f0c379840901da157c9818777038241fc36086c3070208943c48217069a24cc37f88df113e165c49440ed8cf6089434581e303c21f0c10d895b124a11d423e84c70d2e186c22091f126421a9c2ea81f1042e0d3407686c50d9a28521a6c355069a277a076c1e3042e08943c480ed0dfe24ca076c1e3087a237c3e980ed07cf01342344217928e25344a2894307160f9a0f8c23b0ce507860f1847508fa131c11287890c36030c33d8487090a110421f843d0de20d9c10b87a70aa607c439786c10d861b740f08339178e43943d189210042003400a801f1276260489241e188ea11f4263912304360874112869703c252840be890312930abc48447a3940625244ea89ed138a02fc1ce87a2930315842978f7483c3121421f801508fa10f413291e1067a4094872858103c107c610d821d080204fc1c0836703e10fce33083f292e700840068015003e246489281f311f125869e189088c37186c48e495b887e10f488c493f80be448a33dc9370d3e0892119c441087a08cc11a890d0cf624ba07ec4892635016e02d80fc927b078c5a24673880e19ca2cec05d133509de140827682b3065c0ac40c18daa030228ec43f0a3904b62ce812c924f0d1c847447380ba34ba02dc47300b5207628a881c81a31e34068454d87aa1532476c4af26892366248914a919b2a4c78e47b38dae1eca461c4d311b1012625980488f4b0ff43d242258e62089227fc4af09fd06ee14381ba9083046490645d18c46174241ec28b237d11e623c9200903b124481047798b3a)) (q (ReplayFast.packedGroup 6 0x3e6a299c03709da14c63e6846f27dd14be896888880ff009424d8719034a01fa281d2cf10c113b60ad80a506da1f244069114866f00dc19b448f9d124d7c6884487a3f2481c430448588321fc223ec1af06da055475e447b82f648a223ac86123f111361298f228883216c798433b896e0cea21fc51f069d10f625c928e8677147c31a834e83af0d0419d81d72189108e0838d6087cb0f948f7441990163fec75e43fb8b7e457a1fbc3b11e6a104478e4123804a01ac96484b9118a00e487882d722220cac120812300c10fce86890f1259624d21f7c49900d60fae28a84b9069d0f9613f82bf1ff90f8e39e90d6878f1bb4377844c878306041dcc0ad24f20d5a1dac10726fd0ece86d82c528fd0ec6206914c875f0a4c1888739075d0ea60ad8e9c801b00345b843a7801a2cca1d2c00d16150e6e00691bc824700340914239801a08e2078c00d01e1033600680cc872f003478b4101801a04021cac00d24b10e2600694a4870b003438f4373801a4c9a1b7c00d0e410d5e006836e86ab00347f94353801a19aa1a7c00d091d032e00680ca80470034011434d82c23a721a4c28118c50d1e1438fca868b10648ae422f8c4e0a1c1174337a6ea4822139c2bf06da09cc920432789be14e218dc2bf05020db418d431d8c560b04140850b23350c6e13991ee862746e48c8430986da02948634307a3d23c52182d1e91ddd0bee396837e845f209411742f18c56142c1b688330bad0aa61539388847f08fc2234271850e08ba12bc2851e0108fe8b79256846f0b04127827f105508ce26f8af0844705e423d4221860a1f1210dcf2b021236d210bc50b216907c60cd85eb0a36078605680292242051c93c81df163a03cc91f831b01b905c63c78793159904c624b889b0ec2327a08ec00d0e525294452410b801a45248ff878281df09446a740d596c22d7c2ff8b0081a7201c03c40d182da034a060d3531d0102e669f805f9e02041c7404021868e1b2a00fc2c52489006e968903b18e1005638b83e506e5003648e84c501822464010800d002a007c892801b00be08fc3ce8220803702e402f810b0a9e2484220843f00361d443a280d112220d1406a8385122a0c241e090530d82240449d86f70de22494077893281ab017c05c87450ea21d6406a410b8172017c242847511fa155437082a900361d643a280d112220e6c06ac0c3042d034602f80b90e8a1d443ac80c1088210fc18386c1065e0c74068897301aa153c10e8c6081ab28ec0c88c6081a3121423a827120e502e602f800d08ea0354040807f07aa1214010843f002a11f400f843d224a195c59f826b12661e243d0811d122203440858723078223542ef89010b0e412c49083b90171047606a805f08ea003403f808104d61e8449d80c112320f5459f89330f12195c010801f002a44943718271023a1dac47c89210e1e0bc418740d580be035409886d705521ebc00d41318042007c0068015224a030448c89330f3a1a7c00d40d58466006c11b817100be1ebc3d0825703c204c4060805f090a10fc23e80d10782086c2c380d51f6224cc49d890112420c4c49240d18042003400a801f224a24cc49d891501a2244429a810a8263017c1e9813083c30bec12b823300be05c40f883d300be1b8c00d87a10f5e030c220843f1432078419787430d824f0c38789a912fe26c44d089a305e20ed20f8c2fb00be11040f8822286270d3c07741e18882078217dc05f02e20f54836411d81b60472178c3eb11aa23c40688774846703041788919046624a2178c05f0dae0aa2135c3d520e908de1358237055308fc4944237803608dc02f87af126508de135817100be08dc00d82a901860bc40a78731088210fc3ab874718ae2f846358283289d0bc6135823700360aa4061805f12920bc462b8d7f1e3a1d0c1528ee485e30a0c5f08d810e860b7e14d8f00846f1be411b42a980be05c4060897301aa09c449489190f12017c1a781eb124224449ce89010d92235c1e0883b122a0e1418980b703560f543ab896084d7017c36b826b126624a400d80c10f3a2462135c17104d6017c371891084d7017c3a981ab0dae24cc05b805f0e9e1d4c3c486df0d860304085834911ae20ec15c831304d6268c1cc89da84d7089c48442578182246211bc0c100be1b6433f417182e2030c010801f001a00548928237047e006c02f8485088210fc23e8747064e430449d80d1197508fe060891900be1e5436c893a846f030448c805f0ea61b5c00d82338f3a24ca0b8c05f090a007c95e8170842f008400f800d002a449402f8485088210fc23e83270d8224ec86080d11e9905c60b880c100be00840068015003e086491e8915123223f489283890d9e4f944904171883223f2060c05f0f6e017c06180c10dc20c9c0b8893a81ab035410b40c18182248210bc6e1023b10fc2a784ec8183030402f811d042e1e92110c6d71265085e32d805f0e3a1bcc1258441087e030c33786c1125e1b7c36b86e3055224b449989110d0a2374380411d823a24ea0f8c6df03c319442ee411d823a05c60b886e5125105c600d805f0f2224cc3d98617123904763db805e81a307c40b840c1920a030402f87a512761edc81b801b126624743c884c512510306482805f088210f4061823f0f6e40dc16f801b12660344060832681a324ec57b879105e2) (q (ReplayFast.packedGroup 6 0x137c0ba880683d3137c0f4491585162d6a488c331119924360c4855892131cdc6df4907858e3b72482c03927c612e40ea90252222316c16b49039cc63cb482d8eaa868f3c944788f6684e30d1c4b182709203143c68a48fd8a420d3a47cc677069d23c6128827f21d51fbe12a87ee91bf0afc1608e2e8f7b0afc3de48db91b63a0a46ec25521d515960c4851b0ac9210604d8005108111e624b806b096214541a7862f087e06542cf923b01fa430423c48db820e3c0a1bacf7b24163a0a111c3750445233e01580228833174c32343b98a3606141dc427986da06bc20c87f125fe000474a82789197459467c41bf8c4e4b3c0df48bb893601ac25c843f03a253140639287013d1dee3bd8ba0914b43f437c447780520604a18807d08ee0782307c4990a36062495d860f0ab1228e0838a30913f0b34996489b9de236e2447c25305420c443d74889a13a51e21f1c62707c521fe90d8f8682e305c47aa40db81b613a223cc4f508f121f60cb904090ef06bc3434003a62a000a051c28b014507de97f81f70fe1200688294291001217619e9092909f0704640483f87fe1d221f1c50b051e0f8a137c52911b609ba419ce671b2920ae4618825a492117a410c8b1209d205e3f2930e845f1cf42e5822e8e5706bc10b43278e560c9a3b7c3d706b608723a4c37b0e561dba1f1c74907c50f0629083c08e930db43a4472d8bc62e621bac37502210c9e396834e83d302942858157064e46248d781e9208d201e39e85d325a21f4c434846f19351f4e9a892d086e312e401c806d09364a9496490f106e201fc16b91112286090406547cd9ff64a9c6de47c5a59e1f8ca2947c1a14a11bc80847bd858238ea3dbc4cd0aa51ed69c1851916111ece0bd8ec4806b0a7401a8074899f40ec8fe40dfa47e133c06f47af8ba64e1a01ac7eb006a1f8a3d6c17325011e9e9e691888f4705cc39a918d24fa1fa423793808f43172437246158c2a1b849bb4115822a36ea20fc427083e0d0a3a1c45b281a1d0a3cec4df0c751e0e2e487828ea3128c56f46ff852a007a332cedd1a4e041c7314035a066231c7ea80348167062428d849910ee15643a880b2811f1074047463b8ba63a7c968401b8c46006a2f3d27f111e47e22efc79d263d16c625286fe8a7b1f8c3f4938b201a18ec4654501a2b61402272c24f0b61138e33b845e87eb188ca3d434b852e177a051cffb0006028c99d432589be14f48fc400d89ca138c0064035853a188c16284a71aba2ef47fb905721b6269c1a58665046a179c01a83f506491e763fc83f08f070a7487a91728bcb105416082830bca43b2072c28d01c91dde25392968eeb143c0d987b48d9b06d44af92690d991c9e03c852d0fc5156e966877f0e4e0d3a13bc29902be01e43f5883104ed13b625182878ee20b042ad404f86220a1c28784ed06da056c88a8811009e20322adc62b0ab64a9a333ce9b244108ae18893a51f8a08aa2add4070ccd05260be8148841f154c107855a8edf1c84813806f069d1b060ab86c08de7142c37945d582f61752077c24f01dd1bbe199876e823b41e408e46d58daa249a351c6ef0d450e8e06183a28ba31bb42e846458516191216ec58d05b91dbe19e8bb88ed7129c950458b8902162a1d0c8a107411d7632b89068eaf2e445c2879315651d3e2a98bdb109d1d1e3c6879716751d165538ac70f262b2a2b4d13d0ede52f43ce8ace87270e4c2b44435886a084a3a1c0fb004505c67658e850b0a3df2044c08902e252fc554474194d24fd4533473396722bac59644098812042a397caed148d10ee5b2843b174e1e3c5c342598dee09621ccc76f01110e361cc838d27590e6654a839915390e7654b8a9b07160e7454a422d84fe08b2118c5cf04611c8e0b483268e431cb41bd471f9aa2094479a471d84a63cba387c79b07163d52027c8230ffa013a365c70f1635058e0b1836d0d951c5e02284b3265240ac3388c188e23093c77145f5805206042fa470f965e1e3c59844118e721bec20881ad28ca0eb2380c50b21711bfe01780d08dfb0a547f446f990ba026a379c157035e12942c8861d1d4d08c611891888c3b206440b880b1faa425200cc0190c391ba61958432864f462444783268dcb137c5e946e384a20a5441046df8b1e1cca2d8c25119f905fe24b817f0b6108e611c82648dbb125c28d83968db3161478e45098a120e3a298c36d050e13b405285308d9f05d4207873921f24d341d746cd8b26307a360c4a1006e1b02299c0a506da0a1c29946cba8a24d349f9427384fe09ca364c437149d08c67ff82308147028c985441d836a1072362c1bd04451b0e20a859503f11b060d783128d734ff403b46919f5a1ad429386ab0bb51a0603780ad004519fe2c888a28cfb34c478e467b9b6a137c6b0466b84a64864223466182c23452277c4ef204918d627292828c4b4da4437443f8c6210fa27dc4d309f517fe2ff8e268c37350402e8e2e8c3322ec80446118a320d3a307c009257918063f1943c8bff017469c45f1814a0cda2f2cffb0d71177e601925a8bbb05dca2845d78d023e2a2ead0c90012126449885b18a3646da2ccc1890a361264a3785590c9e40b495e4565828e002495d40b381664af22a8c3a510fd153e0cf83708a73207c14b85cb293d14de1708383081a10dc58c447d850211f229ace89253e) (ReplayFast.packedGroup 6 0x181608386048be309ec2ccc2c50cb634bc2cc8d1484f7349c75588cd220a1fec3bb41bb8202078c32d917d08ce499c9f6869d23f6053c47481d904f60b140dd427b918a398c7968f250be23aaa001c27b012206b400187f084f70624343827b04fa0dac66b800926110fe61fc86e88b33103416c85988c0b00bc127921c84f7129c31582c904f6024a2ccc38303c606bc5268b77150909c6311829b223d06ee16c8a4c820309c40dd81011c1208dc68441019c560094035865b27ee040413e8e091c3a123e2e785e304a2181434688ac837709c40dd848f1a7a2c34797448f91e2123c253849900d6349ca0e825318564c1c7928f2d035e166c25885991d55123e1a3848f161a34fa1a3d21b1a4d06ee138806b0cb6009430394b927ee4fb408088c504fa0d1c7b38f4f1d8a06ec73f4347894e1b1c162825120d20d1a363c9411cc51a3640f8fe88c0f09c4933909927ed0aa6162824f2332103414992ee84e31a6413889311c5a38542188e2a84e309c408489310ace2a4c1548a93021210c42c145d5924a343a2c1ce811d8e4a6469f4567926204248da42a99a7a39fc4008ec484e3126401282a90102231413e8a931712159c1388e7e8acf4cf44928e808a730b247fa8b488a67169ca35425984b2355c29987cc84f323c467e415582aa09e2299cd570d3a33e490d8db884b309646ab85330d26364429c8dbb0aa32afc6d44539a80a17842538b0e8a6736e4268c8f11b21123e12882c5052e14e212cc2591aad11362cd8b7a84b7096c7d9443185424cf2080c4a912ee5014231940d23f6040212cc69d094e36e416482591b5250142f0869912b24ab212cd13512a5092604a8efb04b2025412484311c4e1134a16849524ce45f423394a1029e1bac7958e7b1ec63dd43638ec088631a7412c42499b6a025612c809504910e962cd88d9074a2dea17cc2df2761092634e82491bfd0b6e46c8b7b0dc2411416d42498cb6092476e82c50d1909262338d1f161a3b720e2ca8d0fe1025612c8095091e1a4c32d8195038a0be41248e0918f638b2124c431161a06549cf827d049234fa218c65b032a071417c939f04fa4d9400483490b523494158843126120efc486443184923cfc75981b70ed509262538623200e4e5c430873104921f1a17cd42d0b52065449882f90baa45ac0ca84990862393410c93411c0e40fa247c48f04b10b6e49f8582838b0d2428a869b0d260b6c0e2448f812a1a744a24479832e1d849b043498952118488142db8b524d8416d87a5043105fe3e893190eb613ac268817e812b43ec6ab904321f636a423386930d3a47ec34d90fb1b2236ec6db8dbf058a188c64e88bf118223248e388710ff24eac2b3809484b309641a48efa888f018ca0680ca869309641a48db51eee50b422389431c4e113669c8b0d1e55111e223844d1a6a387c3f78f26889b3cac4cf8e26888f50b4447434984b23ddc22393f724ce064c32d942d0e8609642268f6304fa096424f85e308f2267c1a48e1688f30964496933d1e75113693381930cb650b43a1935f089a39dc70f8f4712063dc2226d35f27ee09f49338193092a5284a16804d267a38d42478f510a663b3a223cdb504b3096477f84471b0611e42f58109089a23c46fd444d91e209f468d85cf089911e623c8dff1dba1fbc68f447985c21542223ceff1b0623144b7844711e224ea223c8c512de111c9fb827d08f23bd44cf933d1c0511e6462896f10fa3b6a223c8c512de0b849af887d12650966223819521f6181c133939f04fa01ac2d484910cb6248412c892f0952030c86a893708f21a5c32b855b0aae0b643de890f14aa209c127871e926f35345868e38925f43ec49b846902522974557824f0ba6353212cc607285a030c12c893710fa3ca2490c8f10c0e50b40618259126e24bc4994607a85a0b8498680c304b2181a223c447124225166ab87cd8cb633e46c891990f9a1fc2223cdb91aae129c34c869f1b76111c2e48197128924866ab90430cb6248229cc2e90a7220da4a2c623202a21a443085890f8e4d6c2829366896312c428a834e875709442e783aa8e87125403584a9004a00fc23194a10e85250e4848efb111f1a647bb8e7b1a723de499e888f04fa3d2c0c988d2921300949fb82f72811240e2e582708aa33b7434c8eff1cae24c468f8f01111e233212cc4910952196c82190c9273e16a4002825905f2154430684791212240a2a8c27d21aa3cc217cc5a9032a4e7c035849112624c3434f85d505f2087410c9341207e381c2a88fe2921301bc28d83a30fa1111e6dd85c9088e21a42c4935b1212367a1bec72906fa43724a0c9251e3924fe16d8580925b24ec34c8e0b1e7206a44969418927724d434c8edd126f125c87d939f032a16a423486bd269124d634c8d90925b21bc2e7892c92673c943038ef490fb21f479786071dfd21f643e8edd125f43ec9cf827d267a5074695487d9262181c43e8f00925b218c224487da67a4c8c13e93f705423472303d0fb08d2181a3e7c5c91d7106ee01b81ba8c0f440c0ca85a912621a7c8b5405784a6172c02b87cf0c0d07162cd849109561454a198581038a426c872887d17be49da494c2c123d5240e4818f1c924f09a478149258b9e09c2490cda91b72472c6de490d8932243248ecca71dcd243628d890c9233174c5e148078542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x459405184b70d1e09ac02488451a4e34e44388d1f0c321baa438cc970d16350a422c0a304d601241a040a384d6012469980a304d6343a051c26b014634e469d84df0d1623846a140a3806e12dc256826b009234ec0518d1f2206186634484688147498c3f8880b122e34540c480a28a7b02940a881af0c3112de1358cf8890f189c148927c84d709aca2c826b009248d425b84871ed23c9434489571ecd121e91a86d9246a121c998853d22e60a743f38865202a1a243458f771f16137c3d1453da4163caa243d235090e2a4479581a91e5a05cc29e4487890e053c02c851b120e4d8439888c08a7b40bc99c85070a7912de024826b246a12dc7b48feb0fd616247928689251a3d9a25bc26b246a12dc36cca911e6112de0b28487a4a21a245488f2e88bb2a4479a426b8d1e09ac74086891cc6117473f426b80921a3c25b826b1ef23cc42438f6884d7012443886890d1e12dc135890d0db21a2c933814f092a211477a8f6d1ece528439a8ebf0a161e82422c4a1178a12540128eff294200ec76288451e9d1b6624a80251dba528401d86d91d5509ae9fb827d24ce053c344890d09be13a4345826b12422adc39a8bc51f15248679a8735257222442c4904c921b1a24795845d1eed21c63478d911b761a243c1c45d1b7112de34784b70f061a2487d87459dfe3c045e28edc896f021c0f1878324ce4fdc9f6819f096e076447481e30d1651043a247839b7636443448bc51b711d161fb8a4e8093012469f88710092174c91a8d270d121b8c69e46698ba62aba024c871246a01249958b891e621b8c7c3404990e248d42318049280a4cac33490430e8a398c73f8e7b0f061cd43458e848e8b174c09482a324963ddc795825114c6490c132868b0cde0d9c3a28f7c8cd34cac2e98871246a19a473186e31cfd19a699585d310e248d40948669121a40bc5e28f768cd319a448345f5892217d248ac1b5195119a62e98165092224aca0284630966131c52185430cd121c64908d3f1242343c496892110e234e427485d309be201c69789150c76349a48ac69d054e04a448a48718ba60cc4693868910e234f2198c931066234ba496ccf9124324946dd8921124b08344b749218d1e4cac2e98d9110e236e21d4c167075121c61288870921b398c7978edd035205942e48d6492071a2422e8d3c91fb173c594481f8a2a0ddc1a993c0886b230c26984fd1f620cb419c8434841b0094933881f041a287217dd17f05f60d3a470c73516e923260d680e49183189c148905e916f00bc5c68054915b1aac8d6437389220dca447c491096121f60c7933e90e30a5c76a8963234915c64298e9c888f12542b88463088d12de2cd806b0712145425b849924ce25bc0cf88278d160d4c1ab858117be133493b47bda4ce066c4b746c980de146c1a741df83be1ef216dc4ab0926145434b859b05b504c628d806f069e18d409843b185c229442d383b10d91207e23191c28a67124429948058d1610da2b8c49500d62874a0289770ae219a6334832087770b841dd40e3a052243c07147cd85c21a1c15a87cd0d160ec23e6c68b15c91ef624884ad0771123615f81b5094a024c1aac9670fe101460178050810b06640148495010a499c0569411157a0d541b583b7035a18cc06e92c3043e123401682bf25d22782368c4952985111e2568447098d0d06344846923f5077e256851b0da2077c1a087cc80a3093c402805087770ad43438a7286ef124446c8b4708990d5e2cd8515223650ca1a0c59b2181077e24884ad00de146c0c280ad1ad630c493c835703be0ddc5dd834116461ef40708c9f0b4e0eea3e6c59b092212b403787cc8ff7172c14594028fdf22dc80691388d830db436047d1818228b21e0c4b707811f3619d87bd8a3601bc59194ca8beb0dcc33494048b6b0a442da44478d1616ba0f0c4910771051e807943c807f499c014806b22fa12a4231803f088d037e2fa8181118a210c24d926701be12ac3d240df815a060401481e101be4ecc5dd814684b745f412d47a590860f02390c4ab11f9051e0c080ad028e1c84621476f85b228920f2c28303c91dae8468320809701bc02586808e8728ac2628a2e8e3f174ca05463fa5e21fc497f40c982d2188c39a92b9112222342c487fd270a18fc11380c88ddf064c15388d284b7118c01f8977280a502412d80628dd3174c96882a122e11afe0c992c4816350b42d181c10a4205ec05886be874b12ac1d2468d884e1dba1b8d35f06e107860c081e0811f129404740e582be03921d7c40f075d13fe24884fe8d0f0b846d24655893e312a303c32b0ddd1816249916c872f124c1cb439589260e52208c16f08210ebe0ba83ae8a6f078c29b43a38caa0e8a078c3850ec5012e078804a8b33129c31185988a73129c29c45f1859247da2f5ccfb1b5a4c8c6e54599a89a4b4213dc1ad1ad610720ddc2a500f1000e1248259020206ec13d856700062c342b3800318f61a4c69f40038312129c693802f0592000a154c40d05260b9213dc1bb020209ec2f5827d0552166442185f1150e21dc76345f190ee34522ccc2a902122c342cc42a98bd609f408488771d5509ee13d819f12620aa46878b0d1cc50aa615486051a2a07160d781c5134d0aa66938eab014a054485688e109ae2364796427b8d3a09ec6878e6f0552398a13dc27b0be2) (ReplayFast.packedGroup 6 0x52e042804b0092021c0a581b71b223cc476e8d271e5a01ac06f8843118a06d4017895f094a181475588cd04361fc43fa850502ae0c4c2c8888b1036505c29d41b7809602140a58689009204246c18cf91b6e36e41298c2a829701f449a8dba810b4594025804902960214a169447037502160a581b7010a07da135c24f04a234f2042c2e1010a1a2413582a505871ebc68f42a5850a0afc31381af0882240a135cd150bde3b12042c049010e11dc0248495010a0f020fbc1b7029606ee67c85ef0d1236e20dbc04b00fa052c025932b0f05052e02480d1285a2302068c0d10d1e1a241a38f2e81a3012c3478d9100fb1ef42234057a59e1cd4410404b80ae06dc02b804b15221a0c02592351e6101de15f91ea80af4594025c049009650b4246804b009250b42a888c08097012c02b8077036e034493081f680ef015c02580771dea3afc9dc87eb10620a448d292351e4901de03e9261246a2a44755405780ae012c1ca80771ed248d436c4077809601f40438049011e015c29080ad009601dc7b1816d261e1fac3f488511036052c7a282a5082244720a5d1f5282101de0258057010e01240478a910092148403b8037094223340b582a50376497c3f581ad10a231d41b588450e7a0eb40f587c080ef45ec0d6814a80af01dc02b80d18d063c0202bc0770096034402b808711d240243f887e5277207de3418ec681a301dc0258049010e023c06881b78d063da2068c683006e12847c080d11ef1023e03784ad03be124428d862d069d01de0258077036e3bf477a8037246a3b749108fd7011d06de043807711d2012c02b814ba0124c943f84077809601dc03ed235120d01de02582c70096012431c808703be01f4466816b054a01dc3f187e91faa403413581b51fca40247b1407d809218e404381df009601f40a5868f1e49052e0b684a10296141414892cf0c01052e01b84a122f606b492f407d9eea16d47b1404b809601f4024814b021206dc7808ef51dba3a74421831b1dd506de0a58049118a012c03e81f7009217141618f631d7e3d140d78157036d0b0e3418ec71ef21b047a841f7809204247988f2504363aac421850b02ae0b54466414b80fa1232025c07d06aa01240438395009636ea03ec04903ee042403e8ef5157e3b7203ec08700920d540fb804b118a01f402488c5157e3d8c64b911c80fb01240848f2504363aac25080370585012e24a802900d6060405685210e420f04933807d029618cc1db80dd2586087c02541f79b061a3c6c881f71b6a325c3458dbe83ef1a3c6c88da9006e12846c1863906aa012404381df1ae6402c3fb8285057e07dc81982431b3e36fc3bc881c86ab13241aa8049010e15741e38f011dfa037c4218e9d04e63baa1e3c3c70092021c2e2847708fa3d147b28f630de63afa23ec08711d201242e290090fe2202c7fd85d11e9a11f476145d1809217143418f791ea219fc76345c590860664933885b1a7d1576347835509920f1c02480871e623b74792821b01be210c75586c1119913261aa848d8d0636ea1aac68f06aa3d9477a848d1e490d563478355078e012455f803709423b74796821b24c6189c3fc9192878f231402443559b6e36a401b8d830d1e36441aa92628587189c31f422192ae00dc250829d22e61f2c80192450fc61b4c2e282c310da08841e393ab0aba132445e85d1114e417c3e387151129160e12a88b6869b05b41a64565913a165a272c4e52625121631c82b327a911067fe808c85ab06bc250868b0c3a1bec79a41b7857e0a041b690df090a024a058c36d0c890126341804880af3d945bf8ebe80a304a416a404980a23a04344805700a2012401780b10b463e1c0db8dbb241648d47bc8f310a2a124412a9305255d06de024868900a2015c0588f870b4600bc026806b092a1bac34784691e62095402a87db10c647e440f8f7881630144024802f23020144024804d1b763c042c192ab1ef2159c220405780a23a0434480510092015c0588dbb1f022d5c7c38ec7241648d47bc8f31092216a498c84d717b102c67c084a51f0e1a3c798825526fa4c1c3ed81ad036e218c76391f90aca3de202bcf01076a3e02028c05100921a2490d8e7e80a345943448057009201340288871121a17bc2e488c101621a3c3458eab1e6a142c0ae87350dc9243626f8db901621a2c76283371f1521c62d1804d10e217bc460806b092a1bac34784691e56207e0ca881e91831a3c6c848718b4636e47bb806b092a1bac0ca881f08d10146344804900a2405443587e128c21a3c3d7405180923bfc083868f00a23cba422d2351e550cde285815d0e6a1f4a02bc3371cfa0cdc02b8049108a21c428384a5151521c647b8e86908b0cdc024869d005e2f0473147a3853a1e8a19bc33700921a243478f2d0bde3dfa19bd165066d1ebe76e85ef1dfd0cde0248057066e1eba2f3c5e711990cde28384a5066d1ebe01787af17823caa3d7c2e10f5e36d437789108f5f0ed477d46198e6a1e8225bc507066f140c8fc426ba46a3cb202bd1650092467c02b41fb820e06d44af926903f5028e25080a5274e06dc19b87f128aa282202bc04904d61a3c796802f009a364405185a9032a1a24345939f17123cbc0948f3504fa099c12987af21ee2b6459580bb0f2e015a135ce631ac224c448840a3876a3b72024c26b1a7e)) (q (ReplayFast.packedGroup 6 0x3b721bfc36b0d323b721b5c221294e1a6436343478bf608842948f691e020834a168d3f09d203045868f310dde1a7c0948b890ed23e3c89f8b9c844742a411142698f8e21d447a88bf04d108861b58007068e00c46de8dbb094e188c1648c3f051608821bac50b253a44e21b5c007068e00c46de82131b750d5626f801a868f00c400383470d2636e21a3c007068e1a642684347800e36f218dc0311b7909d63118c9c84d3198c2fe879e80d34b4c03442238b924d6a000c50b0c46129c31f83f10002204c8cb42218a56466a109d2d110522d22049c2bf050210349bd406985424c5a023c44310dd007e0bd935708f5001e1348031000d005e83186c2800f088c0038f6b002e024c00f80471f121a4c2308f8d0d3647ec7c890231ef5011e1098255005e005c049801f23be238c26b814f02da23647bd4007800e08840234007802e084c9308093003e4cc42508cc9000e3e347bd8ec909264c3c0b687210fda493c84f806911c618843d484d909ba1422109c0931a81005e0498d410126007c00b8e831e06084c79982751ef6124481a84d705061f2a13ac093003e005c7418f0311e63b240b08f3304ea3e343498bd71f1109d6799824b8ba62daa049d235012507969588034812700c404982691e65024ea54824b03ca124c018828324422a4415f87eb0fc63dac4188fd5288e25dc78192eb1f0609d427c84f508da18844b58093035e3b22125c031002e3a0ca548e6283cb00c418d824a80ef00c474140358a0e13da00fc269006a00c47c184a5003e011e1098f32803f0afc0f24017802e011c018801f1fd61fac41892251a81011e018801f008e1f9c3ee9460808f00c47f5801e802f00c41a38017008e1a7434d8f33003e3fac3f4881b02ca3e0c48a8f90802f01dc00b80470d3a007c3498feb0fd616241a380071e663e34447862118e10d1e023869d0d260c6a023c047003e0594151cb89249d011e00f81650d3209a479980471f1101de134801f05463dec00b84630952007c4bb8fcf1f0613e427a930f0fce219426f92d11f1a124c34c896b1e66188403b433b80de1daa18dc70929523cc2189c45908b508262c98208803f007c49342d582e6480a163c0311e050aa62488552802f00c400b801f1dea3c0c37f8edd23961a7477f42a59f0e4a7c7b442a39ef61cac7644017854648d4792923505463fac3f18fd5003e005c01b8ba9054a4adc7a042a5a66209a400f8017016e0dd2151c2bf1fd61f8c7ea8fdb003e005ca548f6a82ff1dc457740bd80623cca00fc17f003e48d401880bd04973ccc1638f8c845f00c47c440bd894e02f416281f7a46a4594798417f803e00bc0bf80310d32275c79940bda25e4e3c3f887e510c602f4039417f8bf2007a081d3210f8500d60188d40803f007c8b28d3f0d3200d2048c6250a2500d601a801f1a4d00d6a5481f6803f07dc11782a3006a05fc2338d79058a129c05b82952442266400f87e30fce092c7b48fd50ffa019c821809102063de406087ac854705fc79886231e620a4410a919d0c821eac79588b500b212442d4931910ca247a01ac17f006a2d6479885c9226a3c9482193db1e5500d67c38f2f198232f401a417f82fe52a49ff8f2a82ff124c05b90430b521a4c15182a902fe0a92154c49309561454860884b12f61d741d142a580b20a947928f6512e23afa152c059006e0a947978f2d1d56144c2dd9226854b497486d42a38b52124c01887611942065c97694af0d2e156402c890f08fe122c2ad872f08ba3db2117c1f727c24734a00886883ef00c40fb822384463cca115c5cf053e08aa111c0310427459434c8f8c83ef00c49058d4100623dec8218a911ed5075e1e791da837f0a8c8024099837a026447d81790856088c10941b7877a031c0d1414b89724f4a071c4b5008a2284994902b0d6a230c33c40d1882a103439f408f8e3a349a02bc50700ad023669c8d0f045e34f2042c1d9076101f659c8b3d165e1b6c3ca8b1e80970a2c0df4049830e499a018c683009602140248017288e50b46dd8d3f0d123e1c91a85831e61005e341807d011a005c0428f011ef24c3c3f387dd0d1200c2046c68300fa021478080171ef24c3c3f5882300961a3c798932b0dfa3e1a00bc08d00fa0214248859b0a2a1a2400b93050fb61a0c018cd3f1f0e48d49be82551e61005e0438049011e012c259851503ae166c3448071004e25dca0285f50d1e1a2c34184f50bda005c0188f31018619bc7c78f010f9a1d7c07188b313b90236042807d011a03443418f011a7e3e042d88f7881a301f40428049010e023c3418f011f022dfc763408d8d06012c042846300fa12cc02480871e023e045bf8fcf1d8e023c7bc407d810a012c25980490d12052c03e80d105c212340358495118a0cec0db87a510862014046885b1a3d02360fb82a504aa4df43ef87d920663f5415481af057e0232154ceb7057e0aa2152c37f05c23454697840d06da099c1358b1483ef34f47628bad1e9e00bc0d7840d057e0a0412781bba1be494a0dbc0850d1201f443f8d3e82971a240428049010e052c03e81b70376037c42188c511d207dc68f8efd1dfe12945bc41f783ee0a9490d8f7f1d8a1bcc7a742a59eee2f2c7ba41f79a76345469786f31a7106ee7808d3f1f022f2c7c341b79b0633e46db8bcb1b7101f6025807d0919) (ReplayFast.packedGroup 6 0x8c610680df010a00c4000823104e61a741528f7b1a724fdc13e933c854b00047bb4273876a071212cc1b5020e1efc4af4231806200047bd808500023cac5438231010a00046948259263d08c606f8085124a08c412cc7f11ff62d22118c1b500024c7c5ee8f2681271034049422f9d3a0ea48ee42218c46178c3e786628423144c2e491ce838b000473d803101b63a0a05ec18903b2293a049c2c5287d021611081e30422071406f8001000e021c30688c50062024c2c685a70b36000c7a98e831f063e440b381b50d9a35049af93ed010a02f2049c0df042208bc0c48031038a183411081e30002001c04380031ea608c49af87bd017a024c7b542318062071406f82110c1a000404380070006231411081e30d320312117c03101be084446281c50c1a08840f18001000e021c933924d0c1e000c0624221842200040038087000608440e280df0c1a23140188f031ea64c342d481951e66183c16d8ec904e63e0a108c211038a037c0008007010e34e49fb935f291a00c413e8f2b1e963dec9538249202e103441a94c6842300c410881c500022c3434c8f2a842300047bd420d800208340188f7a841b021c0008007049107160008007010e3de401880031f19037e003808704b20c6a06dc001010e001c00140c59e0635047a98e831d9223ac79940b982020922048c56116a901fe31185d31d1a3e9439a87a6808f03c41c29466807f041c062403781fa06ec2c04001806e088424a8001008e00c403f8d41007e50c4a618f6b1d921b047a9407f8062000403f8f8d0442011c084820d1e6501fe1108047000200c403f8ec9006e078c04380de80ff00041108047021200c4799824f005e00dc0ab81af012201fc7a94091806e06bc0008221008e04240188f3310863e3414b8627057e110203fc40d0121011e0188001006e011c6a08e83020e078c090852909d2137c516404780020884933804700fe02e4549803126be3a0c4038f8c817308840009267008e01fc4928037017a00c47b580931ea501fe0c380311d91011e1108925000200dc28580770a7a00c47b54001806e078c1108529008e04ac03f81090002499c5b981a48003011c01b8001017214a41108047006e01fc0848e81018242b469f40b98d3201fe01b804702ae129c110800100fe02e47988d27005e1ddc62287f11cc6202c4219337119902e602381c5006d01fe11093f704fa00dc43b804780fe011c7558221092a50c4023807f006e078c06d8d270cca02e206dc07f008e08849fb892504fa4a6c79240b9806e011c32d81e3010e013409082d905922892023c69900fe00dc0f182210a5208bc1088f310212214c7408047119a0c4411880b90242287c51380db0fa108c611089090d3a3da48e58f86842308841088231119a01241524231842208c411042a59a4e00bc29c4231892a50c44038e628423088442988cd0e7a0842117c07f04423aac76381091c96391c43485890e3e1a7c765407f810e196c17082d90c560b141108b0d045e01fc47882138d2634f203fc08705c20b6411084950a5201fca1884e9124a2a2426f821280ff00dc0f182210a5201fc1f2803f1d7d08be17084950a5208bc9fb92670562530c0c384e9210a2a22117cc7b1a7d035e35b851f0376035c2c041bb8a3e1c941a7416f8d7618dc28e4091857e0a040dd40699d023e341528d3e808f05bc0b48e6e806f01a401b8eff008e1a4c7804069812201a41108047092a1a4c1178ec702f6007c0418f8104fa141c25385f0845f011c03480910d260884a16852901823a0427484a70cb6021c285815d014a0b242a48f510dde1afa109c3e51ce9024603484a70cb60884a168047006e14a40438f871cfe529c7a7817509d21a6426f8f2f058a0b6418e87b315c101a601b822f0062011c3498f8c808f00dc018804700d23e24110942d00ee00c40488f330dde201c7a94091806202446a0820d849e0afc65c4091844250b403b8031092a528434d84671d923e4437589791f0501a663d80470c46129c110942d092a0244466873d100e01a437485070a16421400f8e7c81230884a1685290dde06a41094047844214a41638047075a3b7472b9167100e1664775850b0ae1011e16384a70442125429492dd0036142c8b394311d3900de048820d094200dc1188047058d08c6110942d006e12842258031092a011c03b823124ce52840c98ec90b0a3d4a118c639044250b403b84df0a5213a42e485fb08d204a45c74047808e144a106c0910062088424a8231285a08347b58e750c4617243d3919d0e7a09f41aa8f44841b0884a16820d05860d1c110942d006212542e485ef1e66398c99e832504fa23341aac19301050d1e0188d411a4e0d5468742c384420834a1686390a521bbc549869f0ed20b0c4038d0e858718e42fd81290ba61cf4150825316ce0bdc59a4231812217ec1108529058e3bd425386230b9208c472b896f0f4e347c8ac87af235615c2118c091006217ec1108109007e0b0a048c091046200c434c91e91e6508c604880311f1902461108231006e0d1c780942d01223a021a3c221068e50b44cf836a868f00dc11080911cae267c1d64231868e196c110837f161a08c477a8d1f076300fc4924231961a0884a5382311a5e08347a24231844250b458682310baa083473a437f84420dfc1d6d42d0212))) (q (q (ReplayFast.packedGroup 6 0xde02580bd006e196c1d88273061a1a4c1044037817a012c02680c9006e196c1d882d9055a1a4c34b8657086e0fdc0bd81810e720b045b74181841a0c3412d417b857e0c3416140c98d2602e629480710171012e05e81f1254e405c41a82c104fa093c1728347055a1034162401b8ba60d2c00d403f849e041c96a803e803702f4084801b020206042e9804b048e201c0f4837f10a60eca025c01b0202012c429817b020e137c40380c9236505ee02588530ba604240808623079e1cf415091d88097174c084801b0202012c0f483108097042400d810107e6041c26f80c90d3e116200dc3470332040424a801f00361bbc02588071c8e2d8c7a6404b892a066400d86ef003e50b40808411079e174c25185070e7a012a00dc495033205ec041827d003e50b4080801b0822174c25185071969006e24a801f0202137c00d84a3096d006e00d82a483330664a168311020231ec0cc8807033506660808c7b0332142c1aa810907e2057426f87d30e6a1a7c1b5419b919a1bbc05e4199876a3a740cc86ef100e0ef20ccce9d285a0fca080c101030207c411b80bc820300bc03882490d3a04020c0d3f704fa0134311819b014606042e9919d06210606026819b0146499c32d83b10332060408483ad058a116c05e849f2315066e933865b076201c4294819b03120924080846723f6133e31183ad0622037c22d849f193113260cc926689670a1446e44a7921e03a493b44a5892215541e682a8894317242679014891f224c4f2448d867e1ac21fcc3f923b50fae03683ea89170a0c46e447da2ae1a5223dc62721421c1a000c0010c3511de0008b8a88db000443d445d80024e6222dc0011be511660008df8888f000468641b9800206e2221c0011c1d11060008e02885700046f6441d800237a2208c0011bc90fce0008dda87e300046ee43e58002377a1e7c0011bc10f1e0008e228783000470d43bd800237c21dbc0011bed0ed60008dee8767000468243ad800238721bfc0011a0d0dae0008e0486ab00046fd4347800237fa192c0011aad0c760008de6863700046f543118002378a16dc0011c210b260008e42858f000471742c580023852161c0011c250afe0008e18854b000470642878002342a13dc0011c4109ce0008dfc84b700047124259800238fa123c0011a0508c60008e2a845f000471d420d800238f2104c0011c0107ee0008e4083e3000468440e5975e49d407241c58ee2128c2c98896836b004400280dc835f0a54919415589b213743eb40df800238a206dc0011c5903160008e3080b7028c02d80bd8002382202dcc7f095e440c061805b0e06009405e82151e62364476e91691cc502f600080c30e0612449ae85a71e6a12bc88191fb27f2196c349944517163b747318f2d0946082475586c90c9219dc2ce8b24814700dc79580010bfd024e00080370bfe34a2018c493007212bc5da93f9004a167416b83f300620182043c283091d0216844803924ce00940ff859d00c100de63d8d39006e02144788f96810b021432d82e127f200e42578bb505ae091ca0282bb0d2e23c432d8f6f1f32127c315828723d63e4c6e090d306e1021600088f11c6500f61608a6c806f000401b86931c6900de69c869308ce336466d805b004a199c6e14031a862516a017c0011c4d001e2309264800700dc1a74001810a000400380df00060834017821b1e5639ec34f8f7d0ba6191c549885316e63b0494c8d38805f0004001808500623dec0178a871a7100be0008003005e3d2c10680311ef6037c9fb804904fa21dc760402f80060834042803100023dec16284a7005e3dd406f829b076641c40498f63106a06b40d78fd51d8244bc98889251a71000e0008007010e000c01e407788ce131a01ec0df093201ac0178085006218e47c1803d1e660424498869f00ee1a7446683a51f223e240ca85cb0c8e3c0a01ec085052e0b84018802f1f0612ac06f849900d614541a78621007a066c0ca8189033e3c0c7648f53018a24947b584a102a900f60428297006200bc7c184ab01be12640358515069e188422688d90e62135c2e9917125a100be252803d014600bc05e80df285a036c13d91750fe61f747db40db814602f4042803100022a1c7bd40bd81be00f40038001043600c408480db1e65028e01e8001000e028c10d80df033604249338d26814700f406f80290abe02140188001285a028c933825b033606647b18f7b1df60ecc7a540a381be00f42af8085006200040438d391a8209cc0f889010bbd00f606f8231007a169c05180b38a6602ca051c2310002001c0438003017a00f406f808500623ccc76480a31ed6249434d8d410bde3e22051c50f0462037c0e280310a7a0b1c87d80a31a8102f634f803d81be08c405e8567007a24c40e280850062000400380871526000c0b38ec91f220c4415093a922564f6201ec0850c4e00f420e80df046202f449881c5094a08bc77540bd854a00c479982bf036a00f411880df038a157c0428087058610dc1fb8259017a07ec93384191a5d0b0e15f823101be07140cf926700623e440fd8d40857f00f40428031123909660da803d0462037c0e2855f0062021c7aa8167017a09649338d54854b036c118403d854a08c406f81950b521294042803d200d0a9611880df21f6078c139c0310002001c04382491a81) (ReplayFast.packedGroup 6 0x2b640ad800f1eae3e3a119c653282908ae02c89aa82fb3a14062813912ca23b42748f7d1b7e306c0b9823282e33a14062825302e23b2c4b2817d1b7e08ac7aa4171825612f46df8193032a05c225ec14f13550aa6039915122a506060c0879b0f2a2cf20c7c4af00da0e8c15441118b52429a045c427031e044404585ad0439022e21384af031e044418a93c5043a03840da826d204a4e6c04544b7895e440a1b9c06d06e6126e33693290681100e14286270fde469a1fac29d07ea50f2063c0c703a22e4c201809f20ca0b5a19ec33d008213ba242c0c70e522e4a23ec5e3174909a63b88623094614a4283858f0e6a2eac1349061174511ee0ea8bb688af15b42b7850509e2138c5e8443b892a12bc0e880c7298a20fc04f442d892a530c0148109227510ae24885150b3625ea01ec78103aa00f220fcac30823131455943f3895e15e21a5c0db00360b1a155c36d08f50566248936b027212bc03680c3020602741698159055650b486690e3000a002c09481ad03863f04338866d0b7e0d3c282851705ca2ecc61a8c8718f2323c60e849d10790b960cb85a9083e1d7c1a5821c82b34e7c1f94103832e12442d486a10e9a0564899842d0a321af4172810304310fce0cb84851e610aae15582b2877b39846c743b3843a0f2c2ab42e5832e1c3410e90292892285a155c2ab0b5212449ae869d05c90d2e0cb85a926c21ed4937430598022fcc5f48bf705da2efa172c2ef26522be2161cda319ee3d446d393231b390aae19282a5a2ca036a139c04d024104f619584ee8217099c79a808f0979025e87e80970df213bc09e8241004501ae203810a801f00dc24d863900d6003c3188085054a3d34257838504e6196415593710d061a4c78e8f5523d20eca139c273001d0a96318849b055a1d2c32c82738d263eb2042c4b9087d003e34c8037001e183448d88c5010a009401c868321f6241415f4085801e00dc30684af0d2e3d540428273219a438c9cf91030b52065400286830d264ebc99086571f8213bc33e855703ae0caca5d84bc84e71a4c3418037001e183433e8267095e1a5c21b80851e9a3c747aa891b118a126c035824704e60d3c15f8005008a010c02093650616151c2a183290d96047c2c982a505c90afe25788a51f8109ce33e82671e3a3d5421b82730242131493282e5054a0fdc58c42738912192c25e890f0aa5021601b860d118a12bc24d806b07120fbca11859b0a2a47ec34b86930c964ebc2a980031eaa10dc33e86ad187615fc25e400f806e0214316800f0d2609cc15f82c30d2e0e82161c6991e3a0c141618f5d11e23d62161c6990cfa099c52e8697098a3d5421b834a84e7003c1398084857f19349fb42739e9a18b41398f5d0d2e3d5427686991e3909ce3168272854b3bcc1868eee84e73d3446685070ea23d4a123d3210f0e00f6203809e801f00dc042862d0902529c9b78719030e00147e0800f0df21a6487e400f810a120401b8719000a026c9b781871f82003c5da948d1086529c317862d0abe00f4349932f09d2117c2bb857f0d32319c88886490d2e0cac845820b01de15a479a40ef84d629645358a6514be299c57d8a60807b021424080370e32001404d81ad26de061c7e0800f176a523442194a7055a18bc3168489093601ac7da82470d3213bc888864906564f2434b86930c960e9c6ba83d9063e09cc01e80ef054a105416184bc854b3a64a418d5484e73cf41398ee6848f00dc38c80051f8202149b78187001e1a6401b8719000a3f04317862d1f6a120404d81ad176a4dbc0c3948d1086529c1568489093601ac277911106564f2432486970d26192c1d38d7507b20c7c12382a504e6022415f42c3898a2c6215fc2bf1d26202476b42bf857e093c53242bf861a34da139cf3504e6165459284c508750a960d6803d0549091e0518457048e520c3a08e8a810b00dc24d806b095e0d3c15f851d0a460b0c34c80851e950c4e0228824810b3c747a684d30d761aac01b84af0d2e1a0c34987671eaa02143bf82670cfa176c2c783b3077a131418981c70e0a2c921dec7330d661b2a1d9c4ed1ec10c2e277804103b60c2a161c037095e529c38c80050df20cf434c84af0d0613ba15fc49b00d600dc257834f0d060b0c15f8f4a85871a4c24d806b006e12bc1a78683010a0b0c34c8037057e3c7425783b3008a20ac81543b3a3d23d22172cee91a5a520c7364085806e12bc868926726be00e4878808506e2050445242c3893601ac01b84af069e1a0c15f869904ce19f416186971eaa0b9421b834b1de63474a0e8eee86970fdc2ca8b1a85cb00dc4b283a10a4d0b0e01b849b00d612bc1a78683057e1a6416189650b46149a161c49b00d600dc257834f0d2e3d542b9867d04ce16bc2ba809b013e419400282d726ca3f1c194854d04161d0215fc037095e126ca46936f0e32061c0028527013615d42bd935d0d321a4c0cd8468854b3a744048e5284e739a44048eb084b73cf47938f39283a34a2124c0a31a8d00f60d68e9d007a091e6908f071e16507477b419b806e12bc412403d901247a472d4037806e1a0c16340378d3200dc05e865b05b209fc01e419980d601b4192418196421e3458f417b885607a422c404b86da11f48bc4037817a00dc0f1807100960922064d1f90639012e01b942d254e20b443291f90621)) (q (ReplayFast.packedGroup 6 0x33ec2728d0107561dc459e87970e6505ae0b5808d06fe33dc01ac6830d32349c133803482d705ac0f842498d0635020b5c16b011a092434c8cf4849305ac04691e919f905ae140824902d50a0634c8d2682d71a0c68f816b053e1ae4140424985c2099c3418035806a09220a2c4af0d06053c33081bd11da027c6b780111dda0512124c697092601b400f84af0ab6350414a8d3d04a2173c8e68b03160e22bc43286490cba197c42b834e806b1a5c6938295003e1a0c34982c1059235040d6803505aa092201ac66100f21ae43f18d4b1aa221e4251803485ab349c34986830c9a0a5416082c90386124c03684af069e007c28b84b708d213f418942c99a8212bc04d8c0f0cc2092460d84b6858312bc09c81bd11da092404f8d6f0022097477681450d8a053c35c8d128503303c6a7414782da051c29d427780da12bc1a74219811a33e20efc77108f9069e1ca93d283371d240e783ff013d042e03c8baf0fd61f8c15d88311fa2232404f408d80e2066c34c8d3f021607c40d3808d1fce077a046c331070618e40464213895e2bd20efc4731e3902ce01b81df0165023669c8d3f011a34ba0e4c4af0d2e003c1c1801f273e440c0ca86930d06195c2349361086a0c4a0e0c24d0e5d069e170810a833733e4085cd27221234fc0078d27221234fc14092b304250236465873d011a22442c4810b0c86349a085c08d111a21940848e471a1d0236294810b1a4e042434e808c821707c424a84af0e7a01b414d810b0c8622c48968d150e42259469d8fe51a3d042e31090b081df04b42948493003e11b434c81a7008a03bc0dc8d1f021610f415d801f03363b72085c493021606e62318ae6821714a4077801f1a3e3b74085910f0576066e0cd8283203d066e00f8d82821706b400f8e9d1dba042c1a68d828217095400f87011b0503be022806d0926021425c85fb003e157c1b8800f033622ec93293292056099c1c184f508aa319c09785770af615fc1fc833306562f4434b86490c961934917820b2726042c37380ee834f007c77a4149897201b4022902b0aee15d422f947717a104b634c8037064a007c1a380bd058e1a5c8a280c4823b00dc4ae8324803f04740dc81c9003e00dc91b8324823b007c0e480c98d2608c200fc12d039202f40e480c911e6007c1928149034e070414e811d0392086426f924b0f46172410641c1819221640a481c9003e0c94479811d034e0a7418882c7046205cc80241498392032400f83250292036a00fc495003d052606488f3039205240e08311023a072426f87a3018907060e48859058d052614e811d0cb6188c624869b0b46148425581c10b0e23cc08e81c90e5205243b9927d079d03260e4845b03920324a168325034e45cc3f388650fd6162480a823103921a2459382c681d71a2411840c98392036c08e850b0392078c2af8219014a2f14064832522e60a7461190a30fce0fb43fe84df252a0b543d180eb102a165a064c11d02ba142c0e4801b019208be34482c6819308bc06484df0d16219c106900d231d08660e4831083970aac22d41499eaa1ca40a441b9825a072405e412d8d32072491a83250d1e0d2a08ec11d037207240e58325093204b401b869f21e5072e0e5811d03921a7c05e41cb8396072406d91730fce21943f585890372072422284d724ee1cc45cd82c70d1604720e5c697023906e60e4802e823b072401781c90a2a167c08e8199064a00dc89b8499032a1564370939f095650b41d283cb0432072c1d390450b0104768b2811c81d703ac0dc41dd892212ac28a81dd0005083e24884ab0a2a000c23081dd81ae05bc1d0411d8392047406d41a78392036a08ecca1023a213c2558699092207240d381dd04ee0e2421f82c905b60f0414183b70f020db41fe820e84ef32840e482c503921a64650811d109e069c341828d05920b6c1db840f06da272c83b899083bb069c650811d109e1a640e4943303ba1a0c1e082c905b60edc207896d06da08044e541dd834e328408e884f0b3e1a6428a849103920e2416482db07820a0c1db836d02be083c1c88d4515d1047624884ab023a1d242009432834f328425586990922072432d82d9034e10fc13b81dd023a0df40e0943284ef12ac2488515034e0d3c650859f0d32430478e8f5505060b0413b8b4107461a4c2268b43094e0e443cb879b16d909de327842a83bb213c34c81c903ba09dc22c41dd851a213c25584910a2a1a640e4865b05b2069c1a781dd06da057c107839126c2193c56e4391892212ac28a820128660ff41d3420f8a2a167c25590c1041e2d3c5a5879b07462d4a107c49109561454326834e83bb072422d41a79942167c34c84910a2a072403784bd058a0a3426981dd076a0b0420784d1131626dc843820f089a26f40d3839113650776146869906da13444c889cf09b2272c32b81dc89b31e6c84389d089a7278c83c943289a30b0420789b520aa26da25ec06f08b23d5413bc2771e69101e14e93bb20bd0e86872835706721e02165cbdf0f6d08ae0cb868c83930e840e485a5097222840e990670456352420390e684570724165906704561a7c16b423386be2e549c9422b8d160e820bed0131e0905c612985fb009a031474284af0b9e05c40be8ecb045636fc24a93650906020c00281ad204a202415d8f7d096e0bbc79a82670466) (q (ReplayFast.packedGroup 6 0x35fc6c482711b0d00be00d800109220fac31084b9003e00bc03b88c5056a2d4c1c286370b6e2b8c5a8402f8036166c8fd869b041d002e017806f001502567a8911f1ddd01de72d911f1cb901be000837300db000400d85f509fd016e00f80379dfe2f14780400b801600dc77e405380020a34085403780021a3c3448683006e3f0415d80531e9a2ebc02d8eae80a71a0c344868f00a6016e14191e926963e82029c159000100de00084bb22061a2460d400b8d1e1a0c0058dcb1b2a1a243138285223e3722005c00100163b84344815921e5002e000809d092200dc34491a121920b4c87981290186070c002800b1f8219c433685bf04ee145c1728cdf178a338a01bcf0f04ae4d2a017cf75003e3bea00dc06d0003006c06480008037000401b83250b9e1a6437180bc8003006c06d800122ca0c92000c02f118a0002024c4630069006e152832501b60124118801b045d0126152832501b6012447b80348093000424a804927ee0b14a18827d039501262648001800200bc029807700921a0c096805280930254029801f00921a7c345806f063a0fc420e83e50636016c00d8199064901be03780490d161a7c04a80db058e02f400d81bf06490126188809500a602cc02480b90e6a036a024c06f231221ac3f680db00a6007c06287350c3e05ec024807306490316220873506d502ce037801f0166082422087a10b9211bc3d340b388ba02ca05cc20d0b9207ea059c06f0166165410681fb0f4e11bc3d040b380de2f5202dc14f02da016a04ac053003e02e419280950d121a7434d869304b2110c220914503f5025604a869b0189025605c832501660c4404a806f09be14fa05cc689050102ce08e8052812b014c03bc01f02420c4400084e9068e137c304803480df053c0b9805ba4ce0c92029c05301be0c4402d806f01b600dc03b406f8622137c0374077a4160c92037c68b11c2031202dc001005e037c02d83110d3201ba02dc0df00b60c44037c2c701b6137c00d832502e6076a02dc0df062200dc1928173058e024c05e4053805e0006000869900a50006029868f00020a942948095058d014e05e800100a6016c06d806f068e01dc16380df0b52124431191730fc6128c3e38505050d01be02980db0d122f14118405b80a60c9406d800100a6016c00d82c70d1211748b0405b84fa016c0378325273e0a5c220406f8506016e13e835508864e7c148832480a702f401b8325050600dc19280750fce219434982d480030c440f180770002048402982c7006a041c248852901be016c192816525ee0eb403984a90fc61f9c7e88865122e116c03780b301b64054118869b018a156c3cc8771058a062c56a40b38d3202f446f876e80b700dc08080da80a7000401a810703c6048403b80df00a60764474845b0a1e054448b8ad3101a1ff485a8325033e44141624053895a00d408384910d9218b406d805b064a0594a2987e70fba014a02dc1e300b603142c9874280b7169c059400180ee000406f805b01b603ac1929235017103ae9f6868908b608c448b85c901ed02e605e816500e61fac2c4928d01d5016e06f84ad03c6124401b862d064a1b24474927308b50006000805b006e0c9416380bd0d2e0cca02dc0770172016c192917d27da0b1c26780da80b714a400080b908ce016c0b280730fd616241638b2701b502e605c82d9064906fe16380db0462066614e9004817302e41634001809a1a740cc8325017200020ccc69d02ca1a64170804d01b611dc0df82c680b7013402d82da823b007c1a34077803e0d1c2cd84ab0922090c0cc8325006e09ec225811d00ee499c05c819f058e0c8e2cd851509561244413411d8a2a124425582430332047413d844b064a00dc2cd868b06a616041ab8377033e0b2a13dc243064a166c2558491064609ec198811c84f7249403b827a86631a24118832384860c9401b80db04860c9400d8323023a0ec41e343238d1e2f1405e424386220cc4191869d0d261a6c7f587eb206602f406d80c5053a237c121432386220cc416c82c70d320c8c05e83338bca0312198c3110d061a2416cc16508ba493a029c053005a4efc7f583ad0fce1ee443282d5a39a08c2073c49d08a2039c22284db071d0b2609486490d220d3a160c6d70e150a7e35d86a909d50a1e3118406823b0a0408e82c71f920c9208ec0db0d2600d408e823085030b1c00d803701b509d65da836f1f8105e62578275296206f40bc88411fa509e67e982d3013a022a13ac4af0d8a23b40de92fc83b7141c25186232326443423887ed10c201e431e8448828710040a181da84931a9ca3341f18b361a6c0ee4035806a07c469f42198ee2128c257806d008a40ac994869d035a0aec22b889904e907c68b2821882d70c9c1c04145893e0dd2088c63104ed024e1418726806b1a4c01a408d82da303a01ac21903e200d412480930d32349c607816d028a347a01ac2490d32349c046827903e205ac24985a7095e1d5434c8d27006a347c0888493091215640a78c0e82d71a6469381f1095e00d468f849304320444325816b09da23c46078d4b029e11320b5c8f11aa10446364947d181d00d6249801f02d6044428286991a4e1a0c01a82870ea2111a01ac49302d6044423f869904ce1a0c69385a9295e135c28c8761003e023434b84b7048e093401a8cfd19fe) (ReplayFast.packedGroup 6 0x45d980c30d561adc35d85f30c6e52d4260833a82430004022930108bd047e000869d095e181c24886c928ee159c09c80f7017a1e1434c81210246042c08f813b22ca36e209dc00100ba00d417691651b0636a42c982192969048e7c08f011f1a1dc42c9841e82433e3c8b28dbe823f45946db411d800201040e6809a8223000424985250221041e25181e521f103de00084af059a073c04f40db9006000406d80c3020e25940de80f72282042e8b28dbc820f036c05e82e11dfa45946c1810910a6179c72b40f78002259405e916517da36dc04c852d08ea358206dc0011df63de44b291651b6902ce6078f8880f7000400f8e570166358424a843b1c9601a41f5807b1cfe01b401a80db1d0603dc0b7869925ca3a041298b8281ef00d473f8e6301ee12cc74040f79926003a06dc0010166358421d806900da125424d83ea80db000400f805d00da048a03dc0010166358421d806900f647ea059c001003e395c03880b31cfe01ec8fd86930d3639ec0a58e811d0a05b42ca885f0e6a392c28591d4816702cc73191650d323a02059c001003e395c059803526e6392c9dc87eb0b12036c9468e8081b7000400f8e57016600d49b98e4b27721fac46384930d0606e474186551ce902ce12a80b31d02036c73a91c90d063a0a06dc001003e30a4612902b027606b472583e9213e493c2e185cd0a2242e2059c001053a242c80f8e651ce901ee30b846708c201ec0598e7a816b02f406d40b38002118473a801f1cae1a6c3448693098a12147428e831d02392c311814480f7006c00081d309721454248859b06821a6c00180d7007a3a14349909b0ad21294017406980d21a2c08e8107003e01ec74e8e571e023c148b3833680f701a4345811d020e007c05a807b01661e7474240b59d023b1c0f48689171102ce201815080f71a3c07b406980f61a7403d869f003e047408380691d3a395c77f8f011e0a142c0ae861880d3000403d811d0252017434f84b90c0e041c24a806920562b9c99481ad029205340b7859505de2aea034c12908d219a4034407b8002047408381d3092a12e400f80b3016a04f40d2811f006a01ec0908fc7000a4f8c8128bb509de06b4888832b0215048600f811f024200d41ea83c902ae05640cc823711b506665198a29082a1cd47804159846e3e420abc1210cca3cd457e8f30823f000400f8025120901ee000869b092a16849ae801f009a4ebc03d941515c60564531407b8002013424a85a126ba505403d824f01ed01ee00084950b424d749d7869b03a6007c530811f00f650e208fc001097207545c08a4b03d6296a03dc01b14c60b5c19f832b048a047c1b78a2100f607cc5298a5b078a089c52b413d800212e49b29267000a00d49f19025176a13bc0d691110656042c34d800109724d9400290250576499c01a811d020e007c07d874501ee055c1278a348217047400f814d0872042c07b84152911047600d8001092a12e400f8697001e04741c181a50d3210dc17d9365073a001409e4107820e066405186891ef506660bd801f1df639ec7b193f11ef105ee000849508c22b9a083c001092a007c08381b9006a048477d8e7b1ef204a42e988a2820f00047bb8107006a01749fc82bb1ef23d5c7954107803e05ec77b8e771ee2041c80a886b0fc251e20bdc01f02f61a3c0cc81a18b9208fa0ccc5351e1105ee0198f7912723caa0b4c001092a05a20b7c00105e60bdc9fd8fc082d34d94562808282b3094c38841518e6a3a74725859502d2174c5ea414d9efa3a147c7926b1d95042e77d8f011e0a3c0c8b3810b0e3d052e00f814a827b1a0c09e83188297068c096c0bd018a036a08ec0010926007c45d800f0706069432b8082821722d443292d082033de45c491ae81f73f8476340f780023cac73181a91e6208540b4888703d2364421d8eaa81d710ec00040df80024dcc00f80351b0636d48ca8d6081b7052c00040c983a64392062c001018a1484064866d04ed032600080bd018a0b4426186731725031600081d10972027a05ec69f000202e425c81d1013e0b3c34c80bd0986121205ec001003607442908011029a010402284b904ee0c9c05990e50b1502e617f8000812b04ec000406f803e0d3403c87e710ca401c780405b803e3d6c0378699000212441f58621003e3c0c4948edc805f000400d81d323f6166c24884b90a2a118434d800305964392003c00b005e000400d849107d6166c25c801f000e025405c84d71dd6067422683850eb218dc0ee85b9296a083c02d8d7f12a23b9205cc00109220fac310801f24ee207446c87311b023d440a7829121210256000849101660fac124801f09d649dc46c8095034102ce00d86b702dd0256000801b09220fac2cd84b9070a1d6431b80fd03ba16f407d81b9008a233a03bc0010036166c24884b90a2a01da003c0010036166c24884b90a2a2314003819f00ef11341bb87590005001e000801f118a12441f586211ea23c740598285000e0252017c01b000212441f58621003e3a7425c800b07060bec03b802f016e0ea4059902b265206b415d83088167006c000849107d6166c25c80d703ba18dc0b7829f06ae1dec93b402f803e00bc03bc28f05be3b92017c36d070601dc398802e80ef000400d849107d618842cd8515003e25ec03b800703e101de03b88c51b16))))) (q (q (q (ReplayFast.packedGroup 6 0x400d805d06521a740458f79092212bc02b8ec700820b842d484b718363f0415d82ef02d62ebc11588cc80bb0004257808b1ef21a7c7c7849100ba1a3c34e809908d2440c8fd935d0af2048a04cc0010d1e1a7c7c78cc70186011426a932925ae0364091408b80ae0104045834d249e1a745c4408b8002030c04c808b085e10842578607198e3c7a04cc0571d8d022e3ff801f1f02000425786070d1e038c29480c3008251646638f8d1e3e022c8f98a9280ff057c1b69335026d012e52080bd143d01063478699009601046dd404b800201fc020805702121a6404c801f04261bbc7478ed31f4e3e540258f5081331a64084807f0082015c04c893100d23e0204cc699021201fc02080571ea20264034801b00021a640848495095e1a7c0b481330b360fbc28a92770492411400140998002015c02e80351d1e3b4c7d388011e1d01fe34c800100fe042402084af00ae3e3404c809b000a00b47e382a71ea23b1c2988e80813306b403f809900020424020805d006a015c7b48ec71d0200cc052905b0f923d4440689310dde245c8e08efa8133000403f81090082015c34e902b265206b415d8f8d01f63a04080905b12623d4203fc9530083000403f8639095e1a740208495042605a407b8203038602c4263404180fe1a7434f868f003e015c31380411bb235f46e78dd521964052020c04100fe1a3c31382bb0d3a007c02b8ef11aee374c8f38dc88083000403f80e30d3a1a7c31c868f0186007c257860700ba3f04994809f0022001402081ad024204f407482f71f8e042c06d8f1f172a184c6b3809905420b0c43e814b029e065c0a6811f0e6a163c08380f11ba5052e10e83e1098a16a430a867b171d04f600084af013e4ca434e869f00fe038c34780c3003e181c02e842f04023c7c0b4810a81d30bf413e934a81b70004090932900fe1a7434f86390d1e017401a813d043a053c0ab90b7058603a403f868f003e1a7439b80db0296188c89381511161055e000807f26521a3c00f869d095e027c0d6814d023e1cd406d8a9f020e42fa09ec07f0d1e007c34e85a9029a047c39a80db02964cf46dc411f8d3a1a3c08f8dc082430004257809f26523f0403f801f01c61a3c34f87850d3a030c303805d040e07fc102816902163c7c1b48c1b22062acc0a6875729821e3406d410b860a2ff2071c001095e227a058c0010d1e007c257805700ba306c2348fc101c602c4090827681d303a46ea40db9b9a088c6e4407f80fe015c34e868f027a055c06d810b0296188c251877102a2218480a8d871aee164c3ba414b80ae35ec6e98db10a1e405424e850282171a7c03f8dbe81b700040ab813d02961244347869d0d3e030c03f84af0c0e015c022902b26522ed437c814905763c847d785e128ee09dc282810b1bb2188c06d410b8002052c25786070d1e04f402b80452056030c0a48bb51e42055c03f810b0b26360a085c001276e124402e82190215055e03f813d1b6d0546000805700ba00d40a881571ae20bb46bd41578eda4a2c6d841519b9235dc3b68dae827b000400d869f0296166c24884af0d1e145400191fb08f61a7403f805700ba0b84234813d26520bbc0b5810b1b724cf4111828f0e6223343a783d882971a7c03f8dbf00fe1a746da8151029636e20a8c07f0d1e042a0a6c0010d1e1a7434f805700ba00d46be8dd91baa371c8598db282971cd411141338036000425783850a8e1d9412482768163000460585b90d6a09da03fc6270516447c02b80b11d3a01fc498869d0d3e042475d8e4f08323b5a058c00100fe24c407b81ad095e05a40a7868f0d3a1a7c02e8035021223dc145814b102204cc7498e730ba61cdc0584133814a04cc1b690d51ec1052e2c4891880ff000407b81ad095e05a40a7868f0d3a1a7c084805700ba00d403481a5054e3f1c0028fc105763f7c416882f1f862194407900d0ff6052c03f8e871e0e245c7c9407f80fe47049da8e928297393c7238ecc82930cb4938414580361e1c39286108287125c098413d80020bd4994413b80020cb419c81cd1105047e000805d006a45946e293231b5501fe03f8fa281ef0004257809b013e00141778fc681e345942e4822317aa35a2074cdb32646376206dc4a3230d02f60f98a3c80af1a7c02b40999b9a17ac6e440578d1e000434c84af00ba00d4061869d023e03a40f181bd2156036c04f82bb00ae3e3c7c88f6d0c463fe202bc0010d32078c06d90ab12ca02f402e8035027a026402b8f751f0236dc2438e7c80af015c7c688731ed1015e078849d05da3dec02b8dbc81e33d8c6d484871ce903a6000801b023e1a7405e84af023a1a6430382e101d20114815932905ea0bbc09d84fd08be4edc605867709821aa413b80f10282050c1ee8393119903a600080bd023e1a7434c805d006a03a47c28f8b1f1e3e447be8f6d0a0e4bea074c0010d3a12bc30385f7017a047c2d780e91dfa3e0c7bf8f6515922212074c0bd023e16bc34e80f70f0a03a477f8f8915923ea2074c0010d3a12bc30385f7017a047c2d780f70f0a1a640748f011f1a3da456481de81d302f434e811f0b5e03dc3c280e91ed609a47b140e9800212bc08e8607018603dc02e80350d3202f434e813d0686047c2d7878505da3dec2c7873515821da407484250ad104f66618cc7194a32ec1768ccc8277) (ReplayFast.packedGroup 6 0x2150c6dd00010a6e02083f6842b010410a42258082089214cc01b074d0a5e02083c2852b2e04000428f80360e6a146c8ed0001033600d80cc85170e5c000428580360e8a140d38d000109ee00d832084eb010479a4139827200020d4c041035103d607a800084e352d4000426b976a0002134d3e30001099e0208eec83a7074c0004265a7d20002131d285000109765d9800084b30104633800084af24f4000425592360002124c483000109164b2800084874d74000423ba652000211bd3eb000108c60209440845f15ac000422b80824eba113c01b0709088e8158000813b0274000421990be000210bd0250001084e02086a081430284000420f80823aba106c0411d5108260208d98840f010479d420380823d0a0fec0411e6107ee0208f3683f3010479641eb80823b820f4c0411d6107960208c7e83b7010479e41d98082364a0eac0411dbd074600d834e8197006c06541cf8082394a0e6c0411cc5072e0208e6a838f010416b41c380823aca0dfc0411d5906f60208eb48373010475541b3808210ca0d2c041086d0666020843882df0104157416980820ac20adc041057105660208f2482af010413241518082098a01cc0390001008e00d8022813f027c000409b813600020a6cfc10001052e0e88000828f06f4000413d8386000209dc0411b3504de0208d7e826701046cb4131896a0002091c4af000101160228000824305940fe411f80823cca08cc0411e55042e2b0856481930004064850082130a748b98d5d0fd63e4472a8f7a820f01046c18f030cce3b72080cecb1e0a3df410b8dbe81f701046c840f7800206d406e9155013503c60e38000811f010404740e9852a294a071c0012136074c3ea40db8082363206cc3690809031e000801b095e09d205ec00100820cf2021c001008608ec7e040b394fa294c53f86030061029e00080410732029c3a0406b80360004204806b013d029e5c0942681330104133408b8846360a03fc0411db901e6000905d1f8101b602090fd0275017602082b280a301bc77d403180020104045805d1b7201e40ca805100fe4fdc03682b10d0600c203fc041011601746dc8079032a3bfc4628e7f1e5e00d4133826b11c901e60008041011601746dc88c51cfe014448d8ec51e9e056c797926704ce09ac51a4051808201746dc808b09223cbc306854f1f0e099c135805080bb0104797805d1dfe007c7bf80790d061a5c7c484ed1f1501e6000804100ba3bfc00f8f7f011604e4762850f1e5e0a547c385d300f23e242518cb480f301040008f8700ba3bfc00f8f7f011604e4762850f013206442d48f2f052a12bc6618cbf1fa60464420821d035a109c03f8f4e80bb010400080991e5e0a5404580a71efe433c762815300f21fac02e90ff1f0d0176000804100363cbc14a80990116029c7bf90cf1d8a054c03c87eb1062330c65f805d07123d3c8bc8f88814f45947c380010082029c7c48f2f0132022c24884af198632fc0988ec502a6303a053c001008202647978295011612442578cc3197e45947c381311d8a054c03c87e910364be42eb409980823cbc14a8e7f01323e1c96c80748133010400d8f2f052a022c04c8eff02ca029c762945d1efe0e2405940a7808200040458f2f0dba02ca04cc001003601040458491095e3cbc00f86971efe1a0c7c5855b1f121dc404c826704d629aa04cc0410002022c09c8ec5003e3dfc7978295277a4222045c041014a3bfc7bb8f2f011636e40538f89013245147c540998082029c7c480a51dfe3ddc04c8f7f1e5e022c6dc83f50d2e3e1a053c041011636e479780a51dfe3ddc3418f8720461a2c7c5409981323e1c0538041014a3bfc79780991f0e1a5c7c58f77011645146dc4099808200040528eff1eee022c6dc8f2f095e0a74811943d1f161fac3f185a110621a2c7c480c71d8a142c8e98f6726520aec960408b9eee02f404580eb00d21b447a780411f0e3cbc14d80eb05563b12045c4951efe022ca188e7f014a3bfc7bb85910a0e02f47c385d30e45022e0528eff1eee164405e8f87092a3b1404581b3207a026205ec0bd0d2e3e2a05ec04100023cbc0078293095e029477f840d1eee1ce40588f7f01d63b14877912d109902c60208f2f09da029e3418f88814b01040008f771e5e007c7bf80a71b722594a168ec51cfe02947c3800f0d2e1b3c7c540a780823ddc79780a705060104000801f1efe1a5c7c5858f0a0e330c2ec8e7f02f23b140b080790fc61a0c2968f88814f01040008f77014e3d3c6618cbf1e5e3e1c14e80b11f1209e412e8e7e81630104797801f1efe02a688687e322e5029e0208001095e330c0bb80a71cfe05e40298ec4814f01047978299003e3dfc9a387e9201a17747c5869724fe3e1a052cf77285a39fc0ae80a51e9e01040008f2f053612bc297927e814b0104a168e7f1eee3cbc0c9926709d2099c13584df15ad022e0208f7719823b147978eff036616440458db907c63d3c3688099a45a39fa045c5910366142c0a7829d26c6205c0a3892311721fac3f188190e76029c054883103f24b04967933b08260af49e885c70605010634c804080bb000424b83eb0c6a523a02bc001003612d49db94b5265240ac46188f88083015c8b280408007000400d84af0b36145400140578082015c763869d00ba3c040a982a280bb)) (q (ReplayFast.packedGroup 6 0xc346de40df85763d5c07d40a7824603ec05380df0072085c15d86830d12043a06fc0a7098a1a0c14086891b7636a40d08030814f169c6df859b1b6e36f43b882d3082101de01c80270136085c03285ab006901b60918beb17da029c09c82a10286360c6b080df00da01dc8f28134814f12440918beb17da35cc05385a90a82169c2cd8d8303a20a2c6df8db70c6a36f40e28d60814f029c0788d82814f078c2488693024a00c4129812317da1a0c02b8697007a09346df80a70a8a0a12092c04900ad03c6091801f0b521a0c08280f081bf0a840f180fb1b3e10340b380950b36152c2d38db71b7a36fc0d282d302fd01de13280c501be062c03b404d809a0492015c04d00550266026815080c7013404c403580c600d2032c06500690186030803480cf019c01a4113822600d208dc11b0069070e2338034822f045c01a4025804a00d2013c027006900e601c8034837f0ca411941bb8b36077203ec78900f906de31c82f880371a0c00d40478902011a0d8c1b70355066e00f82b481d303a4052415f855202920aec5290181056688980a4802302b4008403d807a0aaa06cc6f101b101e6305807880071244001406d866a01b20a9c19b056504ee24580a4826f128405240d78956035a00ac38b002904d609882ce80c700e4031406580720192030c03900c104ce25590c0823f097465240ff86be0662045c05f12ae022a052c0ff006602941388461023e1924094411f806602941388461026600cc052827108c200c401980a504e2013411594aa81ff00cc11180b7014b02941538032816f011409180b681d719b407540a5806608ec15d80450f72047c111812308be230c14580a51fc2080a052c1230066011408f845f009a1ee4052822301fe13f4461828b026a22b404c94aa826b00cc02287b9044904ce2e78030823f00cc338823a820b0b5c11140f182461a0c12e818f059e02f48f2409582461a0c12e851b012a04740c791e5059d03ae11d8223008a048c33880b784e2117c26088c304f5029611d80a50ce20a9413884c104f50296336823a811f08ec248866d056100f60dd803c806702dc052813300523f1c13e849529862334a18808f0066086c0ac81b905e2047a05bc0a502661a0c21640a5806603ea047c0330266231407d4033826600cc0f1813b006602dc34b8275003e048c249806b011e013407584690d06047c07881590e5a0292075c693016f023c0198159023207940fe849d0a0e00040dc81610f89023e019804d058a11a43498033058a01340fe84690d123f2408f403382b2023c29480b7006601fc09b81b902a64ee4828909f249e1f8c3f386d31fa221b43ee8fef277e03ac1a8810509e6265c227845308d61bb411a8685114e22ac440884709c206c42658134826f023c09180c303ee07940a1405382be014a047c1370232056403f804d261e1f9c3ee8fef0d26023a09bc11900fe05b410a924e826702dc0e640eb9fa21b4c24e876d0602113c2d9871b0d4502de075813302b204dc05b81fb003e075497b806903b104ee0fc801f00fd04de099804d03f247ec09b84690d2607f209bc13303f247ec0268639068207c4234413382b204dc0ae82750d2e04ec34d868b026504ee075811902ba09d409d869702461a6c09c868b00b2040c46681bf00a6070a0dfc059052205d61129232827704dc0ba4133826604ec991820882bb04dc0ae8174837b04cc07881df027505d607d92f700fd05760ae80eb009a11a4162811882bb1e2409b849d0abe03ac09180fb02324bdc248807f0b5204e434482b900d61a4c0dc8059023e07f43cc8623119a47740cb8af2826f00cc075813700fe3f643ed880b10c6245c08c81b904aa183480381fc826f03ac09b81190d121a4c9cf827d042a07f47dc811e826f00c424e803301d6013409b815d02ea081c10881da82eb040c15e415d8392096a09bc683048a013409b8207037e40542878502826f11a416240eb82ba05d40ae81590a5202dc90592a9026e07ac034c0eb00d1057600f81f902b208341228507003e137c019849d088a4744430815d0dbe27bc13a85630ac21a5c345880903861a6c0de822103d1083690580fa82eb47e4433900d191201fa0aec0b704de05740ba820d041e003c24e8507259e070a117c4a3045d0b5e46182ce85ab12440ce8759089908de23082368383065c0e0926e848f048c14582c6834f12ac0d3418183021b2a055c123048e1c9429282768023004405582a28593145427d407ba2e6406c61b404180f639f2003c041000d006e00d832282f3006c1644001800201040bc42d387e60002168c0410616000204bc0410002006c04b42bf80820afc0004247848e0002167c041062600020b5c01b02d5066e0cd8000807b00f400042cd808220ca165c04107790b1e02084ef0001096e020825a84ef09dc00041038082040a13cc27900010b1625b8000825f04bc00042c387d6000215ec04121e5072600080410391021600d80850001063e0c7800083bb006c0ee41f1803607c20d3c041034e000206bc01b01ad06ee00d81ba808f006c02342b98a020002072c0e50001075e02081d6836f06dc00042b5808210d2159c01b05f50ac600d84b08473006c020823884df010413742af8082490a155c01b0ab50a9e02092490001003600d800c854b1c5c00042a38df2) (ReplayFast.packedGroup 6 0x48c01a803904d6041434186f500020b1401a8039009201e42d4868302460b1c19f81050482024434b81c3014e082c248826b027205ac00f80c1001a013c1cc93951eaa4e4c18c922b032201ba006c03b00020b1401a81c3001a0944018400d8186000424885a9006a1a0c00c816f295e00e409182c7067e065c162804900f204141208653238a003404886970386029c105801f04d6030409c82750062070416682cb00b6077c0de80590395016e2e782dc8077000416280350072012403c85a90d06048c163833f020a090404886970386029c105801904d6124400f80c100b605bc01d94af04ea01f43a387328123030c091875b0c9619441fd828480b71244091803904d604e40b585a90d2e007c162804905720414060804f03024e547c2946901222c04582870f15fd013e2488123007209ac09c816b020a1a0c05386970136080410281d726c201841ef906f004e416201dc03500020b1408285a90d0600e409182c704820cfc248826b027205ac00c804900f20aec061827d0ca605bc32b91c5032e11e4a57915f09ae1b9c05e83da806b000401a8693058a03c41f34035814a002403681c700ea1fac3f390330fba093c02a4001806a00040364035809e0022000ce91009e00ec0008ec7006a1704a514001998e09140008114809f00d42e08093009e0a3402d802d0cd5013e00f80350d26124c0274093806a124c349801f00720a34027c12302f100660918039013609ac082802500324d9201dce911ef200ec34180b4807700ec7608e911ef2124c00f8f75012636d40c6800f009e39ea049c119045200d201dce911ef200d42e0828d008a00e47b1823f00b500d601a8e91003e048c049803b0072026c14681ad018a1a4c01885cf0d0602d405881cd235e06e2058c0930076007c748803500720a34091809b035a031434980310b9e124c3c4806b09d203b4058806d13ee06ba076c4df235e2e7c76186830ee23b22062cf811ef23a04763858f245900ee01a80930f1213a4748801f0246029401d8f79092601ac02d824f0f1217ec2e78063166e1a0c0768f7a8077029401d8e81018a02c60208245001e392c14981628077029400f84df0076163c7c086930062018c47e403b89be029400f81230076026c14681ad245a3b1c76185070d9e4db4007806c807700b400280a523f2275c908886900da2144122803b075e3ada049c0351d22024c2e780b103fa3de47408251231221a4411822c816300d404985fb09d21a5c74282751efa05c426f803911fa0a3402182af0835024e74880310d261a6c7c74035806a024c07780a5016103be01a8093285a0316036923700b502c60918039020a009c08b826b00c21a0c37a4035a85a01b4748801f198e079465d811f0d2e0a0c9078cd5256600d40e180b081270004a16806d1d22007c06181231f0207f47bc8ec702c2014c0498f5104f23e3205ac0a31ef500d60138117006901be013811700c20384021835902ad01561748055057600b40a6405b8d2600c2028c06d00a2007c02d8efa80a3029491087e70fba0a0c02880b500de1a4c018925701dd014634180c500a105762af80c50015014600f80a50506016c028414588c2483c77a40bb953202ec516413d8926193c13b40ed9efa1dc47ba40eb801201b2048cb4f01222d32060c6750289019637a8064809b2e2453140198dea07fc03040099d22002400c82bd118a05a47e38025038e09cc02f8a2280333de424a8019031a3a040048019048a03b47a840199e020064026849500120304a18827300be13a43e840c1814a3d447c08ec70cfe3de2026c42d00d100660048495004a05a40404009892a048c36880090072009404d93650076067c0c3806910ba0a8c00c828e80130294127815d1ef2057400481930da2029409181c7033e4d94002809b029a0aec0e485a9027a03ac34480a7009a087405ec40b05ce4b9c41b400983261b4424a84d70182067c0419365001200140e880bd0d120724075c2c501d60f9a05ec14d11b2048c05e80a7009a0a8c2d483b283a328341df88a8839309cc02f8a208327010c03181231ef2067c9b280050d120b1a0aec15d0da23c040c98245049206b490b415d8da2078c294815d09d209cc02f8a2c838f09f49e18fc7004a09fc05241c58072046c06341bb89220b0c2cd80d7037618dc3ac82d5053e49da075c34901d6040a0dfc28300d906ce11b803083433c6c11b8ef881f30d6404c40f3865a03e4079823900c105fe0d58adb146d036e197809d0072009c08d809b00c2036c0ad8359037e0d741cf40eb81d608ea0b3c11d013a0d0a0a8c1b306f64e4a0a3c1230072026c0a38143a8b61314033408f8582460c93b402f8a2a166c0998491058618d40c7401b803e12ac0e981270656006c022808f058d006e8fd801b07ce1a4c017410f86c2049a053c32b0652071a036c0a71b7601b46da812301f62fac5f6810f0286070c03b879d1ac1050e0a881431b79054607d80a718f636ea0a1c10f014e36ec07d8237234636a2087c0a7113636ea082c1230072085a06fd1e90061029e07d86930d0600c44788dbc80db03ec0368dbb014e00c43448c58814f01b46dd88f701bd01b606f8491014e090c0918bed0d261a0c1f3806d020a063a06fc491014e090c09180fb007201240e182171b5200c406f8dbb0d06))) (q (q (ReplayFast.packedGroup 6 0x2ab4555878d1549015e02b8ad10f362b0a02bc78f0f2a2b02022c003001a08644688a49147a1e3c523403d8056048c3c48231052a069401d8035052e0f2c1b18361007a015c022805880bf0ab40044059800613a43c485af0e5e1e2c11e8ac922ce02ec72c405780061e24015803d024600ec1b181a5079608c410c8ea100ae01a446840578f1200ac0918035034a0f2c01d836306c200f4022c08500f2029201ec03d0042125400dc01b00b900f6001812300760d840d283cb052a0a5c11885af1ab201ac136849501c201b411e8e7b1df6059451c403784160da41b38060805700ac541803714e61e5453d84c514e900de0158a830016048c3c4803b06c629d453f8791098a29ea015c1230f1200ac016c02100d500ae2608a748043048c01e877d053219d42be809e8037048c249868300790036001801f0361001e1e681a4800700ac006800b0186006c0a78007005a01640108057033e06740c5806d00e61f9c3ee87fd006e3e3c66a8e851d9601f414e891328ba08dc23084d71f0a000c033927709ea1d7a01bc0070056016400d8057033e01b401b829d049e01ea01bc059000e1054015801b029e015c0cf806d00e61fa440d87e70ffa1f740c5819d005a048c005800d00be00dc7408ec7277e07d42c989131ed206b47c084d7008a02849a1943280af003402c8057005a002c0d2800705360eea010c031000e00b4041829b00560164010828302b1020e01580590036053c005800d033e0674018808b02be01b202cc0a5005500b601680570036053c015806d02be0162016c02b014a015c015801b029e01b403987e710ca1f8c7e887eb1062048c0068083030a0674141869b0062094c80a80d31d8e3d4401680e48107015c005802b0036053c03680730fce2194006805f202a016634d8030800f001c010c05700d9001e003802b0036053c038807300a200843f140078056029400d814f001600340c4818500da0a0c03987e30fce21b443280070f96400c3698f0100b2020c77a8e5718be1274073850d0f89020e015800b014a006c0c4806d0506048c24886c90c42447c02c8f03046e3bfa03ec17d277e3db2033c5e904e100de7408f0102423e3a010c00b005600340528e9d006e3c0477e86270eda4a2c77a82371e05006e2488123001600ac006802104e603d4462812706560ca41b2806700fa006c0e383b9146e294c16882530d12097a03ec067004200ac005812301ea049c1b2835b06520cac08783d7005602942488123001a071c0b58a7314a61b241718a6d0cda099a033c0210056002c13988c500cd008603e802080b30164003402180560294248800d0106008404786871445023e015800b014a1244041800d00da0a0c51b809322c63c02010c49101060084015806d014a093c074804301f1008601584910106024403680a5011e28dc1c18a6f049e03a4021809900c60d9c2fd802114fd024e01580a50246002c0f681ef14e629ec2d38035049e294a048ca23011f00340e3407d80ae019e006805c80af0034004402b801600ac01c812304d6041406181c30d120b1c37a833f00ce01dca2d402f84821a04a2d402b8056169c2cd8039024609ac04d8105092200342628091042619b4364402b820a00e4091826b09220034004812500560ae4060805d038e29ec53c8a830ac200c48f481f88057124400681c700120b0c06b866d014e1bd40dd8637011e056c2db80b2803329ec51181f314e50036349807d003201b4006813b00610036341807d0d26003400c806d006600c46048f6a801b1a4c02b809504ba0114006807d00321a0c0618135057e00bc015407d801a01f2042c02700c101f624b807d0d26049203ec0390d06030c24b80850ec2048c34b810504d60b1c03e86f5067e51bc3648a0d0c6a050a042c0850d2e06940d3851b00721a0c24b8123020a01bc08880ab04ee091c13581e1014e19343258043028e0e647aa831902a1021601c869700fb1a0c091807c80331a0c24b81230d2e1a4c3068255010a00e400c812500fb026c15f807d000502163068255092e048c0a986930d2e003c0528063049e024c0d2808507ce14dc58b8b19081e3a92042c60d04aa048c462800f0d06125c022825d0476088c09a82a704d60afc05388c3016e021418c82850c9a0542049c60d0d261a5c341939f032a0b1432b9361033604d41f34091a8e205248f0806680fb048c37b8f1105920324266818e805704c4022822304761a0c24b88c3050a09642ac85530482033c015802280af125c262805680df1a4c037810480f3093c3a0406f814e082a02dcf15283a3be2003c4910a5201c402d806f0586145402881330072090c05c815d0092001c06b8697031e038c07e406f80163bf202dc00b0b363bf202cc491001648843f585890506449c39886230f96135c3f1928b00b23a742d38a0d1e0a06dc7754059850e128c949404f8246053404d802526ca025c079828b02820a8a01dc295033100d614a80fe801700ec0068035020a071c000813903c614a4005804f0246007c1628049057200e413584910182070c2d4941500ba2e245af8b5d0ac22da2027c025219100ee0068001058a00d40e182130f12040c01c804900f2048c00f82b904d6124408280c10b5204e40f180310012071c0b586f502b650545c480d516d22d440858b5c801b) (ReplayFast.packedGroup 6 0x8600a8021014a00a4031824f0d2e04a402640298d360052010c0150d36048c01c800d004e041400a802d005200bc0308021019500be091803904d6041434586f4805b0c5401680850086055a016c12300720414066802184820082014c003005a048c01c826b001a009c08286d1002a030c00081e3081602bc08d80290d2e01741304029804e00e4340848d005100b6006802702461a9418b802d015a060c08e81c501b900b60068317002a1d4c353812300721b44205812f07b21a5c02e4029807209ac0b3802e804b05b40ba401980063de200ac005001a000413a829b0da2003c6df92210fce2194002800304ea004c90791cd1eda00c434982371f1e174c08440138052030c0918066801f001466a400d80261a6c018800d0002003c00a8423111100564ae800e801b000400780a5081a0032007c00103c600e40168015001e002200ac0130d2e071c0918039002600040f18025000600040f180150346234402e8a36802b0014001801909d2048c01c809b0002078c095805d14ee288c53f81a903da0c3c2068a3711aa235c0d5813f109220ec53880150daa2a041e98a6e8033048c01c809b020a004c061800103c600d4001831f09d200040f1840b038e01745378a7703521034511801903da02fc3d88a37056e39ba01ad45b01b100be01c826b058e1bd40178060805b000c0918039002600040f1840b00d2168405c81a311a2012c012d45b00431a2c1634013800a000413a840d004a001400080131f0a01c4010803904d202e40d68041000600140f181008043000400980170082001413a930f0fce1ff43ee816d09be00fa00bc003000a3df2009c003000a000400980171f3a001496f8274802f001413a89af261e3a5c3f587e3053a44342c48e99002e3efc47f8e93046e39e200bc0050c4e3a5a009c00504ea000431c8013004226bc98785910a0e123c61687e30fd24f1c26e900d0d06005c74c87130c52055447380d080430014001827500023a2c7f587eb10460a0c3498fe91f31005e0028c890f763a62000c0030002005c1c18021004b0034036402180fe00940108145005201fa010c02500fe00b40388021020d00b603f8025050601d43f1887900e20144016803100ea1f9c43290151e0100b6001800509261a0c121858d0d2e3c3478d8f8500b6141c1174025800a030c091807f004a0a0c01a8693006e1a0c016869718de3c5403b94631cbd00de002869300921a0c34b8f1b1e2a021c77c40359e02009498e8104805b000c0518f0a804b005c0368495004a017c040401780fe005c00dc0051e09005e00d8016805348dc0184021a4421f9c3ee82371fe23bd200dc0031dd61a5c345869b00363c2478584311e0d006e7758f01026e3c4c62480ea802f000c2058eeb002e03ac010817700e200e4091826b0136041416f815b00360b1c37a8241132a00e40138085019a1a040658379070d006e001840b1dd6005c075807102b600a40108177020a0aec09182df00e61fac4188345013a00e4135811d00364afc634402980063bac00b80eb004205dc03882df13290086001840b1dd6005c07580710072048c13580c305be028c6328f0b02b6014c74e816702fe006e001811d00720274013868101b6440410f4017800a1a4c34b8306801f1a4c027400d801e0022002c789001a071c341800500de002c0028017020900163c4800d038e124c01080050016048c052801b014a0034002800b04fa00b4014946d082a1e240e3849300422a8402b402980063f1c0148068805b02943c4800d038e124c01080050016048c016801b806a006c03c402d80061e2400681c709260084002800b00b1005e002800d02461e240e384930d060084053803b0111001e00185ae800b000c005800d024600149f380070072026c0d6946d005a00dc0b6801700e500de002806c805b001407d82890019001e002800d037e0292002c003024600340e38493044e002c13e87891f8e234c0078005000e04341c1814d24260e32015c0030146076a010c1230059006e1b1803a801b000c000800300561e2401e800d00be41d4001804500d21e2424a8021003600a401b8047011100de09187890072041401b809b00f60192023c4c50f12079c0528ab115661e3c1278b188037017c3c4801a808b000c24a805f02461e242d7806b0037006c02b400d805600340b7401b800641d2006c003007a00ac006804504ca006c028806d11de029420a883880371e2400d80470d06017203dc3990aea130c3368276808f1e2401b8027008e01941cc4037804e030c09186f1006e019e0e1807680cb048c01c826b020a13140324047824600e404d878900ce15d409e80030186048c03d8077097e011c13b407b80061a94357876280cf030c09187890cae084c0e180772186090a022c00d008a000c3c485af024615a402b86d72176491c20b83d5077e0cb407081b505462154273402380460904163404582461e2403d400d808a1e240918067001a01ea033c04502461e24033807b80d6124c02e406780060864468800309d228f451f81a9082a459a022c00309d21e2402283d507a2019c2d7855f043201044688a39147a292423287931489019e001878900ce06a48b384150ad228f455290bb03de28a2033c00309d22ae45518795156901160018789008a01662d7805780ae)) (q (ReplayFast.packedGroup 4 0x6e0038020801b001408240078072001601980a5000e00a4002869b0035001600686390052002400f869b000e112c024800b0046003403680a90009001e014800d0496078c0368461092a05ec34d8007048500a60068639005203aa011c04f00da0294011802980520032011c69b009e01440218023006e08dc333803480a3112c019c00d233e00ca027c00d0c720022006c00d014a1a4c06f401d82460072002c0050341000e002800302010136091811c8097000c8b34049800a3e12023c003014501160018ada8087001413a4041824609aa01fc0c304c500f600188ee8077000c65b4001800229ca01bc003000a371a01ac00500063e7a017c0031e1100b600181d480570014742402580020baa011c00500063dca010c123013500660028dbe802b002c00d400d81d60034225920f006500367b4800d036607f4075800b00323e340468f00801b25740754001802a1a5c0048001002a00b434d800d081a1a5c036868b00564f0c012401d803a03dc91f92388023009c08981c4801b005434b8021119a003400a802d024600e404d8027020a00040f1868b001205a40178011004500be00181e30abe01b40a5825705064572016c001002a0084052840d014a1a6c34b9371001201b4014c0310506094c05291730fd61f9c81987dd00a9) (q (ReplayFast.packedGroup 3 0x1c01d8001005a012c31d802e8003002c006801b002600240078003008a4f7c01f84290001001e0028015000e009c340848d0023005400d8007000a002c00f8019004e1a040568011018e021499f801c802f00840098017004601cc3f590330049008e00781c7001e004c10a92328037013400a4019825a0056001869b0062005c2e78014802f0a2400940158026002c01e9232802701b4004c009001f1a5c001c003001e1a4c01891e90085003e00480188007000c00a400180ba071c00040038046006c00780710016005c0158003135e052c024400f800a010c0078012804706b400d40218576003200fc0070081) (ReplayFast.packedGroup 1 0x4c0058017029e00040b6800318c20042001c013001e002c00b800102e605b402581cf0c763972000c005001e002c00b814f008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31219 : (runProg 6 (evenMask 217) (s31219,get4 s31219 0) p31219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h36 h38 h44 h72 h82 h85 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s31219 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z806,Z4640,Z806,Z806⟩,⟨(R u91 Z1591 91),Z6100,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2656,Z7078,Z2656,Z2656⟩⟩,⟨⟨(R Z296 u72 72),Z3708,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u21 Z1097 21),(R (R Z4811 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1896 101),Z6469,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2887 120),(R (R Z7275 u44 44) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3984 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5320,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2221 u108 108),Z6730,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3076 u44 44),(R (R Z7471 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z702,Z4264,Z702,Z702⟩,⟨(R Z1499 u85 85),Z5641,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2429,Z6935,Z2429,Z2429⟩,⟨Z3259,(R (R Z7824 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z894 18),(R (R Z4735 u8 8) u72 72),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1640,Z6190,Z1640,Z1640⟩,⟨Z2700,Z7141,Z2700,Z2700⟩⟩,⟨⟨Z352,Z3763,Z352,Z352⟩,⟨(R u18 Z1113 18),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u37 Z1971 37),(R (R Z6573 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2907 120),Z7303,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4016 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1358 u82 82),Z5372,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u101 Z2317 101),Z6787,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3137 121),Z7638,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z718,Z4344,Z718,Z718⟩,⟨Z1516,Z5840,Z1516,Z1516⟩,⟨(R u104 Z2469 104),Z6986,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R u120 Z3292 120),Z7843,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z973 91),(R (R Z4761 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6266 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7171,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z478,Z3821,Z478,Z478⟩,⟨(R u21 Z1152 21),(R (R Z4887 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u120 (R u104 Z2049 104) 120),(R (R Z6639 u44 44) u108 108),(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u121 Z2945 121),(R (R Z7377 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z648,Z4064,Z648,Z648⟩,⟨(R u91 Z1392 91),Z5424,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,(R (R Z6867 u44 44) u108 108),Z2356,Z2356⟩,⟨Z3181,Z7680,Z3181,Z3181⟩⟩,⟨⟨Z754,(R Z4432 u36 36),Z754,Z754⟩,⟨Z1536,Z5958,Z1536,Z1536⟩,⟨Z2541,Z7023,Z2541,Z2541⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3632,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1035,(R (R Z4792 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u104 Z1850 104),(R (R Z6324 u44 44) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2824,Z7229,Z2824,Z2824⟩⟩,⟨⟨Z508,Z3864,Z508,Z508⟩,⟨Z1201,Z5106,Z1201,Z1201⟩,⟨(R Z2140 u44 44),Z6678,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2978 121),Z7429,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z680,Z4156,Z680,Z680⟩,⟨(R u91 Z1426 91),Z5489,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R (R Z6910 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3204,Z7728,Z3204,Z3204⟩⟩,⟨⟨Z776,Z4546,Z776,Z776⟩,⟨Z1552,Z6044,Z1552,Z1552⟩,⟨Z2594,Z7042,Z2594,Z2594⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z813,Z4662,Z813,Z813⟩,⟨(R u91 Z1598 91),Z6126,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u120 Z2674 120),(R (R Z7111 u44 44) u108 108),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z317,Z3742,Z317,Z317⟩,⟨(R u21 (R u18 Z1101 18) 21),(R (R Z4817 u8 8) u72 72),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u101 Z1901 101),Z6477,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7280,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z3992 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5327,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2284 37),(R (R Z6741 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3101 u108 108),Z7476,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z706,Z4292,Z706,Z706⟩,⟨Z1503,Z5736,Z1503,Z1503⟩,⟨Z2433,Z6943,Z2433,Z2433⟩,⟨Z3264,(R (R Z7828 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 (R (R Z904 u2 2) u17 17) 18),(R (R Z4740 u8 8) u72 72),(R u18 (R (R Z904 u2 2) u17 17) 18),(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,⟨Z1645,(R (R Z6207 u44 44) u108 108),Z1645,Z1645⟩,⟨(R u37 Z2712 37),(R (R Z7153 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3789,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1136,(R (R Z4856 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6585,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2932 121),Z7334,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4024 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1379 91),Z5384,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,Z6823,Z2329,Z2329⟩,⟨(R u121 Z3144 121),Z7656,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z722,Z4360,Z722,Z722⟩,⟨Z1520,Z5851,Z1520,Z1520⟩,⟨(R u104 Z2476 104),(R (R Z7002 u44 44) u108 108),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3297,Z7849,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z982 91),(R (R Z4767 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z6277,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R u120 Z2780 120),Z7177,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R Z485 u2 2),Z3825,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u21 Z1164 21),(R (R Z4892 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u57 Z2067 57),(R (R Z6645 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2949 57),(R (R Z7381 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z668,Z4092,Z668,Z668⟩,⟨(R u27 Z1398 27),Z5441,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,Z6873,Z2367,Z2367⟩,⟨Z3192,Z7701,Z3192,Z3192⟩⟩,⟨⟨Z759,Z4448,Z759,Z759⟩,⟨Z1540,Z5982,Z1540,Z1540⟩,⟨(R u34 Z2553 34),Z7027,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3321⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3639,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1039 u82 82),(R (R Z4797 u8 8) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6338,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u120 Z2833 120),Z7234,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨(R (R Z1224 u8 8) u56 56),Z5131,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6694,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7435,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z684,Z4188,Z684,Z684⟩,⟨(R u91 Z1430 91),Z5498,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,Z6915,Z2401,Z2401⟩,⟨Z3208,(R (R Z7779 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z784,(R Z4564 u36 36),Z784,Z784⟩,⟨(R u27 Z1559 27),Z6068,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2623,Z7050,Z2623,Z2623⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3447,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z822,Z4672,Z822,Z822⟩,⟨Z1622,Z6154,Z1622,Z1622⟩,⟨(R u120 Z2685 120),Z7116,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3747,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1105 21),(R (R Z4823 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6486,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 Z2896 120),Z7287,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z592,(R (R Z4000 u8 8) u72 72),Z592,Z592⟩,⟨(R u18 Z1324 18),Z5338,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u37 Z2294 37),Z6758,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3106 57),Z7483,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z710,Z4322,Z710,Z710⟩,⟨Z1507,(R Z5771 u36 36),Z1507,Z1507⟩,⟨Z2439,(R (R Z6975 u44 44) u108 108),Z2439,Z2439⟩,⟨Z3270,(R (R Z7832 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3524,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 (R Z909 u2 2) 18),(R (R Z4745 u8 8) u72 72),(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨Z1652,Z6245,Z1652,Z1652⟩,⟨(R u101 Z2734 101),(R (R Z7157 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3810,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1995 101),Z6598,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2936 121),Z7339,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z630,(R (R Z4038 u8 8) u72 72),Z630,Z630⟩,⟨(R u91 Z1383 91),Z5402,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2342,Z6835,Z2342,Z2342⟩,⟨Z3158,(R (R Z7670 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z727,Z4368,Z727,Z727⟩,⟨Z1527,Z5862,Z1527,Z1527⟩,⟨(R u57 Z2490 57),Z7007,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3302⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3603,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u18 Z1002 18),(R (R Z4777 u8 8) u72 72),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6289,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u120 Z2790 120),Z7187,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z496,Z3840,Z496,Z496⟩,⟨Z1193,(R (R Z4903 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u121 Z2100 121),(R (R Z6650 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),Z7387,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z672,Z4122,Z672,Z672⟩,⟨(R u27 Z1402 27),Z5448,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2375,Z6880,Z2375,Z2375⟩,⟨Z3196,(R (R Z7715 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z765,Z4506,Z765,Z765⟩,⟨Z1544,Z6009,Z1544,Z1544⟩,⟨(R u34 Z2558 34),Z7031,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3327⟩⟩,⟨⟨⟨Z247,Z3645,Z247,Z247⟩,⟨(R u21 Z1046 21),(R (R Z4801 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6449,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u120 Z2839 120),Z7242,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3881,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1232,(R Z5148 u36 36),Z1232,Z1232⟩,⟨Z2170,Z6706,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7441,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z688,Z4210,Z688,Z688⟩,⟨(R u21 Z1467 21),(R Z5545 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2409,Z6923,Z2409,Z2409⟩,⟨Z3219,Z7784,Z3219,Z3219⟩⟩,⟨⟨Z793,Z4596,Z793,Z793⟩,⟨(R u27 Z1570 27),Z6082,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2641,Z7057,Z2641,Z2641⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3470,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z827 u72 72),Z4726,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1629,Z6173,Z1629,Z1629⟩,⟨(R u120 Z2691 120),Z7124,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3754,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1109,(R (R Z4829 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1940 101),Z6509,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7292,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z603,(R (R Z4008 u8 8) u72 72),Z603,Z603⟩,⟨(R Z1354 u82 82),(R Z5363 u36 36),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u101 Z2310 101),Z6778,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),Z7487,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z714,Z4334,Z714,Z714⟩,⟨Z1511,(R Z5782 u36 36),Z1511,Z1511⟩,⟨(R (R Z2461 u40 40) u44 44),Z6979,(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨Z3277,Z7839,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z964 91),(R (R Z4755 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,Z6250,Z1657,Z1657⟩,⟨Z2753,Z7167,Z2753,Z2753⟩⟩,⟨⟨Z463,Z3816,Z463,Z463⟩,⟨(R Z1147 u82 82),(R (R Z4875 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1999 101),(R (R Z6633 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2941 121),Z7347,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4046 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1388 91),Z5415,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2351 u38 38),(R (R Z6863 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3174,Z7674,Z3174,Z3174⟩⟩,⟨⟨Z749,Z4392,Z749,Z749⟩,⟨Z1532,(R (R Z5926 u44 44) u108 108),Z1532,Z1532⟩,⟨(R u121 Z2525 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3306⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3615,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1021,(R (R Z4787 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1812,Z6305,Z1812,Z1812⟩,⟨Z2804,Z7196,Z2804,Z2804⟩⟩,⟨⟨Z501,Z3860,Z501,Z501⟩,⟨(R Z1197 u85 85),Z5082,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u34 Z2122 34),Z6662,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2974 121),Z7396,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z676,Z4142,Z676,Z676⟩,⟨(R u91 Z1422 91),(R Z5467 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2379,Z6901,Z2379,Z2379⟩,⟨Z3200,Z7719,Z3200,Z3200⟩⟩,⟨⟨Z772,Z4528,Z772,Z772⟩,⟨Z1548,Z6022,Z1548,Z1548⟩,⟨(R (R Z2590 u82 82) u98 98),Z7036,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3351⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3665,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z4805 u8 8) u72 72),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u101 Z1892 101),Z6460,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2847,Z7264,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3976 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u120 Z1242 120),Z5177,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2214,(R (R Z6724 u44 44) u108 108),Z2214,Z2214⟩,⟨Z3052,Z7460,Z3052,Z3052⟩⟩,⟨⟨Z698,Z4246,Z698,Z698⟩,⟨(R Z1494 u85 85),Z5574,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2418,Z6929,Z2418,Z2418⟩,⟨Z3245,(R (R Z7820 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨(R Z801 u8 8),Z4620,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1584 91),Z6090,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2646,Z7067,Z2646,Z2646⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3432,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z807,Z4648,Z807,Z807⟩,⟨(R u91 Z1592 91),Z6110,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,Z7079,Z2662,Z2662⟩⟩,⟨⟨(R Z297 u72 72),Z3713,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 Z1098 21),(R (R Z4812 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1897 101),Z6470,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z7276 u44 44) u108 108),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z565,(R (R Z3986 u8 8) u72 72),Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5321,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,Z6731,Z2222,Z2222⟩,⟨(R Z3077 u44 44),(R (R Z7472 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z703,(R Z4276 u36 36),Z703,Z703⟩,⟨Z1500,Z5696,Z1500,Z1500⟩,⟨Z2430,(R (R Z6939 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3260,(R (R Z7825 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z896 18),(R (R Z4736 u8 8) u72 72),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1642,Z6197,Z1642,Z1642⟩,⟨(R u37 Z2703 37),Z7143,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z406,Z3764,Z406,Z406⟩,⟨(R u18 Z1114 18),(R (R Z4850 u8 8) u72 72),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u37 Z1972 37),(R (R Z6574 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2929 57),Z7304,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4018 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1365 27),(R Z5376 u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2320 101),Z6792,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3138 121),Z7640,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z719,Z4348,Z719,Z719⟩,⟨Z1517,Z5842,Z1517,Z1517⟩,⟨(R u104 Z2470 104),Z6988,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3293,Z7844,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z977 91),(R (R Z4762 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R Z6267 u44 44) u108 108),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7172,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z480 u2 2),Z3822,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1154,(R (R Z4888 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u120 (R u104 Z2051 104) 120),(R (R Z6640 u44 44) u108 108),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨Z2946,(R (R Z7378 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z660,Z4068,Z660,Z660⟩,⟨(R u91 Z1393 91),Z5429,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2359,(R (R Z6868 u44 44) u108 108),Z2359,Z2359⟩,⟨Z3186,Z7682,Z3186,Z3186⟩⟩,⟨⟨Z755,Z4436,Z755,Z755⟩,⟨Z1537,Z5965,Z1537,Z1537⟩,⟨(R u34 Z2544 34),Z7024,(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3313⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3633,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1036 u82 82),(R (R Z4793 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u104 Z1851 104),Z6325,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2827 u56 56),(R (R Z7231 u44 44) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z509,Z3866,Z509,Z509⟩,⟨Z1206,Z5115,Z1206,Z1206⟩,⟨Z2150,Z6680,Z2150,Z2150⟩,⟨(R u121 Z2979 121),Z7430,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z681,Z4162,Z681,Z681⟩,⟨(R u91 Z1427 91),Z5494,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,Z6911,Z2389,Z2389⟩,⟨Z3205,(R (R Z7776 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z777,Z4550,Z777,Z777⟩,⟨Z1553,Z6054,Z1553,Z1553⟩,⟨Z2600,(R (R Z7046 u44 44) u108 108),Z2600,Z2600⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z815,Z4664,Z815,Z815⟩,⟨Z1606,(R (R Z6141 u44 44) u108 108),Z1606,Z1606⟩,⟨(R u120 Z2679 120),Z7112,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z319,Z3743,Z319,Z319⟩,⟨(R u21 (R u18 Z1102 18) 21),(R (R Z4819 u8 8) u72 72),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u101 Z1902 101),Z6478,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7282,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z3994 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5333,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2285 37),Z6743,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3102 u108 108),Z7477,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z707,Z4314,Z707,Z707⟩,⟨Z1504,Z5737,Z1504,Z1504⟩,⟨Z2434,Z6944,Z2434,Z2434⟩,⟨Z3265,(R (R Z7829 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3519,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u18 (R Z905 u17 17) 18),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1646,Z6217,Z1646,Z1646⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7154 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3792,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1137,(R (R Z4857 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6586,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2933 121),(R (R Z7336 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,(R (R Z4026 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1380 91),Z5397,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2335,Z6826,Z2335,Z2335⟩,⟨(R u121 Z3149 121),(R (R Z7667 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z723,Z4362,Z723,Z723⟩,⟨Z1521,Z5852,Z1521,Z1521⟩,⟨Z2477,Z7003,Z2477,Z2477⟩,⟨(R u120 Z3298 120),Z7850,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨Z139,Z3591,Z139,Z139⟩,⟨Z989,(R (R Z4768 u8 8) u72 72),Z989,Z989⟩,⟨Z1765,Z6285,Z1765,Z1765⟩,⟨(R u120 Z2781 120),(R (R Z7181 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z486,Z3830,Z486,Z486⟩,⟨Z1180,(R (R Z4893 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u57 Z2074 57),(R (R Z6646 u44 44) u108 108),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2950 57),(R (R Z7382 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z669,Z4096,Z669,Z669⟩,⟨(R u27 Z1399 27),Z5443,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,Z6874,Z2368,Z2368⟩,⟨Z3193,(R (R Z7712 u44 44) u108 108),Z3193,Z3193⟩⟩,⟨⟨Z760,Z4470,Z760,Z760⟩,⟨Z1541,Z5994,Z1541,Z1541⟩,⟨(R u18 Z2554 18),Z7028,(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3322⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3641,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1040,(R (R Z4798 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1879 37),Z6340,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2834 120),Z7236,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3875,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5135,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6698,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7437 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z685,Z4194,Z685,Z685⟩,⟨Z1447,Z5536,Z1447,Z1447⟩,⟨Z2404,Z6917,Z2404,Z2404⟩,⟨Z3209,(R (R Z7780 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z787,(R Z4568 u36 36),Z787,Z787⟩,⟨(R u27 Z1560 27),(R (R Z6074 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2626,Z7051,Z2626,Z2626⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3449,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z824 u72 72),Z4676,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1623,Z6158,Z1623,Z1623⟩,⟨(R u120 Z2686 120),Z7119,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3749,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u18 Z1106 18),(R (R Z4825 u8 8) u72 72),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6497,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7289,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z593,(R (R Z4002 u8 8) u72 72),Z593,Z593⟩,⟨Z1330,Z5339,Z1330,Z1330⟩,⟨(R u37 Z2296 37),Z6760,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3110 57),Z7484,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z711,Z4324,Z711,Z711⟩,⟨Z1508,(R Z5774 u36 36),Z1508,Z1508⟩,⟨Z2445,Z6976,Z2445,Z2445⟩,⟨Z3271,Z7833,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z941 27),(R (R Z4749 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,Z6246,Z1653,Z1653⟩,⟨(R u101 Z2738 101),Z7159,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3811,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1996 101),(R (R Z6629 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2938 121),Z7340,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4040 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1384 91),Z5405,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,(R (R Z6849 u44 44) u108 108),Z2345,Z2345⟩,⟨Z3170,(R (R Z7671 u44 44) u108 108),Z3170,Z3170⟩⟩,⟨⟨Z728,Z4370,Z728,Z728⟩,⟨Z1528,Z5906,Z1528,Z1528⟩,⟨(R u57 Z2493 57),Z7008,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3303⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3604,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u18 Z1005 18),(R (R Z4784 u8 8) u72 72),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6290,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u120 Z2792 120),Z7190,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z497,Z3854,Z497,Z497⟩,⟨Z1194,Z4904,Z1194,Z1194⟩,⟨(R u121 Z2102 121),(R (R Z6651 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2954 57),Z7389,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z673,Z4130,Z673,Z673⟩,⟨(R u27 Z1403 27),Z5452,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2376,Z6882,Z2376,Z2376⟩,⟨Z3197,(R (R Z7716 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z768,Z4508,Z768,Z768⟩,⟨Z1545,Z6014,Z1545,Z1545⟩,⟨(R u34 (R u18 Z2560 18) 34),Z7032,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,Z3337⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3649,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z4802 u8 8) u72 72),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u101 Z1889 101),Z6450,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2840 120),Z7244,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3886,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u120 Z1234 120),Z5165,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z2193 u44 44),Z6710,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7442,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z689,Z4220,Z689,Z689⟩,⟨Z1470,(R Z5546 u36 36),Z1470,Z1470⟩,⟨Z2411,(R (R Z6925 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3233,Z7786,Z3233,Z3233⟩⟩,⟨⟨Z796,Z4600,Z796,Z796⟩,⟨(R u27 Z1571 27),Z6084,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2642,(R (R Z7061 u44 44) u108 108),Z2642,Z2642⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3472,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z828 u72 72),Z4728,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1630,Z6185,Z1630,Z1630⟩,⟨(R u120 Z2692 120),Z7126,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R Z348 u72 72),Z3756,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1110,(R (R Z4836 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1941 101),Z6513,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7296,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z605,(R (R (R Z4010 u8 8) u36 36) u72 72),Z605,Z605⟩,⟨(R Z1355 u82 82),Z5366,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u101 Z2311 101),Z6781,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3123 57),Z7488,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z715,Z4338,Z715,Z715⟩,⟨Z1512,Z5801,Z1512,Z1512⟩,⟨(R u104 Z2463 104),Z6980,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3280,Z7840,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z967 91),(R (R Z4756 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,Z6257,Z1658,Z1658⟩,⟨Z2758,Z7168,Z2758,Z2758⟩⟩,⟨⟨Z471,Z3817,Z471,Z471⟩,⟨Z1148,(R (R Z4883 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z2000 101),(R (R Z6636 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2942 121),Z7349,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4048 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1389 91),Z5416,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2353 u38 38),(R (R Z6864 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3175,Z7675,Z3175,Z3175⟩⟩,⟨⟨Z751,Z4396,Z751,Z751⟩,⟨Z1533,Z5938,Z1533,Z1533⟩,⟨(R u121 Z2529 121),(R (R Z7019 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u120 Z3307 120)⟩⟩,⟨⟨⟨Z175,Z3616,Z175,Z175⟩,⟨Z1025,(R (R Z4788 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1813,Z6313,Z1813,Z1813⟩,⟨Z2806,Z7198,Z2806,Z2806⟩⟩,⟨⟨Z504,Z3861,Z504,Z504⟩,⟨(R Z1198 u85 85),Z5089,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u34 Z2126 34),Z6664,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2975 121),Z7425,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z677,Z4144,Z677,Z677⟩,⟨(R u91 Z1423 91),Z5475,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2380,Z6902,Z2380,Z2380⟩,⟨Z3201,Z7720,Z3201,Z3201⟩⟩,⟨⟨Z773,Z4532,Z773,Z773⟩,⟨Z1549,Z6026,Z1549,Z1549⟩,⟨(R (R Z2591 u82 82) u98 98),Z7037,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3352⟩⟩,⟨⟨⟨Z290,Z3666,Z290,Z290⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z4806 u8 8) u72 72),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u101 Z1893 101),(R (R Z6465 u44 44) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2850,(R (R Z7272 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3978 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u120 Z1245 120),Z5191,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2217 u108 108),Z6726,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3073 u44 44),(R (R Z7468 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z699,Z4250,Z699,Z699⟩,⟨(R Z1495 u85 85),Z5576,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2421,Z6930,Z2421,Z2421⟩,⟨Z3247,(R (R Z7821 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨(R Z802 u8 8),Z4624,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1585 91),Z6094,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2647,Z7070,Z2647,Z2647⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,Z4652,Z809,Z809⟩,⟨(R u91 Z1596 91),Z6112,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7081,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨Z298,Z3716,Z298,Z298⟩,⟨(R u21 Z1099 21),(R (R Z4815 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1898 101),Z6474,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2889 120),(R (R Z7277 u44 44) u108 108),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z570,(R (R Z3988 u8 8) u72 72),Z570,Z570⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5325,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2276,Z6732,Z2276,Z2276⟩,⟨(R Z3099 u108 108),(R (R Z7473 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z704,Z4280,Z704,Z704⟩,⟨Z1501,(R Z5710 u36 36),Z1501,Z1501⟩,⟨Z2431,Z6940,Z2431,Z2431⟩,⟨Z3262,(R (R Z7826 u44 44) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z898 18),(R (R Z4737 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1643,(R (R Z6205 u44 44) u108 108),Z1643,Z1643⟩,⟨(R u37 Z2708 37),Z7144,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3784,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1115,(R (R Z4852 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1973 37),(R (R Z6576 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2930 121),Z7306,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4020 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1377 27),(R Z5377 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),Z6820,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3142 121),(R (R Z7653 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z720,Z4352,Z720,Z720⟩,⟨Z1518,Z5846,Z1518,Z1518⟩,⟨Z2471,Z6989,Z2471,Z2471⟩,⟨Z3294,Z7845,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3577,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z979 91),(R (R Z4765 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z6269,(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z7173,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z481 u2 2),Z3823,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1158,(R (R Z4889 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u120 (R u104 Z2054 104) 120),(R (R Z6642 u44 44) u108 108),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u57 Z2947 57),(R (R Z7379 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z665,Z4076,Z665,Z665⟩,⟨(R u27 Z1395 27),Z5431,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2361,Z6870,Z2361,Z2361⟩,⟨Z3187,(R (R Z7698 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z757,Z4440,Z757,Z757⟩,⟨Z1538,Z5969,Z1538,Z1538⟩,⟨(R u34 Z2547 34),Z7025,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3317⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3635,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1037 u82 82),(R (R Z4794 u8 8) u72 72),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1854,Z6328,Z1854,Z1854⟩,⟨(R Z2829 u56 56),Z7232,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z510,Z3868,Z510,Z510⟩,⟨(R Z1222 u8 8),Z5116,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2162,Z6682,Z2162,Z2162⟩,⟨(R u121 Z2981 121),Z7431,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z682,Z4178,Z682,Z682⟩,⟨(R u91 Z1428 91),Z5496,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,Z6913,Z2392,Z2392⟩,⟨Z3206,(R (R Z7777 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z780,Z4552,Z780,Z780⟩,⟨(R u27 Z1554 27),Z6058,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2616,Z7048,Z2616,Z2616⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z816,Z4666,Z816,Z816⟩,⟨Z1620,(R (R Z6142 u44 44) u108 108),Z1620,Z1620⟩,⟨(R u120 Z2680 120),Z7113,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3745,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1103 21),(R (R Z4820 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1903 101),Z6482,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2894 120),Z7283,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z3996 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5334,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2290 37),Z6746,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3103 u108 108),Z7478,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z708,Z4316,Z708,Z708⟩,⟨Z1505,Z5741,Z1505,Z1505⟩,⟨Z2435,Z6971,Z2435,Z2435⟩,⟨Z3267,(R (R Z7830 u44 44) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨(R u18 (R (R Z906 u2 2) u17 17) 18),(R (R Z4742 u8 8) u72 72),(R u18 (R (R Z906 u2 2) u17 17) 18),(R u18 (R (R Z906 u2 2) u17 17) 18)⟩,⟨Z1648,Z6231,Z1648,Z1648⟩,⟨(R u101 Z2729 101),(R (R Z7155 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3794,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1141,(R (R Z4858 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6590,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2934 121),Z7337,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z621,(R (R Z4028 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1381 91),Z5400,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2336,Z6830,Z2336,Z2336⟩,⟨(R u121 Z3150 121),(R (R Z7668 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨Z1524,Z5860,Z1524,Z1524⟩,⟨(R u104 Z2481 104),Z7004,(R u104 Z2481 104),(R u104 Z2481 104)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z141,Z3598,Z141,Z141⟩,⟨(R u18 Z992 18),(R (R Z4770 u8 8) u72 72),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6286,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u120 Z2783 120),Z7182,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z488,Z3833,Z488,Z488⟩,⟨Z1182,(R (R Z4901 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u121 Z2093 121),(R (R Z6648 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),Z7384,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z670,Z4112,Z670,Z670⟩,⟨(R u27 Z1400 27),Z5446,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,Z6878,Z2371,Z2371⟩,⟨Z3194,(R (R Z7713 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z761,Z4484,Z761,Z761⟩,⟨Z1542,(R (R Z6001 u44 44) u108 108),Z1542,Z1542⟩,⟨(R u34 Z2555 34),Z7029,(R u34 Z2555 34),(R u34 Z2555 34)⟩,Z3325⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3642,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1041 u82 82),(R (R Z4799 u8 8) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1880 37),Z6345,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2836 120),Z7239,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3876,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5137,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2168 u98 98),Z6702,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7438,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z686,Z4198,Z686,Z686⟩,⟨(R u21 Z1455 21),Z5539,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2406,Z6920,Z2406,Z2406⟩,⟨Z3210,(R (R Z7781 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z789,Z4592,Z789,Z789⟩,⟨(R u27 Z1565 27),(R (R Z6076 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2632,Z7052,Z2632,Z2632⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z825 u72 72),Z4684,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1626,Z6162,Z1626,Z1626⟩,⟨Z2687,(R (R Z7121 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R Z326 u5 5),Z3750,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u18 Z1107 18),(R (R Z4826 u8 8) u72 72),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6498,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 Z2898 120),Z7290,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z596,(R (R Z4004 u8 8) u72 72),Z596,Z596⟩,⟨Z1345,Z5352,Z1345,Z1345⟩,⟨(R u101 Z2304 101),(R (R Z6772 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3111 57),Z7485,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z712,Z4326,Z712,Z712⟩,⟨Z1509,(R Z5776 u36 36),Z1509,Z1509⟩,⟨Z2451,Z6977,Z2451,Z2451⟩,⟨Z3274,Z7834,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3545,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z945 27),(R (R Z4752 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,Z6248,Z1654,Z1654⟩,⟨(R u101 Z2740 101),Z7160,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z455,Z3813,Z455,Z455⟩,⟨(R Z1145 u85 85),(R (R Z4869 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1997 101),(R (R Z6630 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2939 121),Z7341,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4042 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1385 91),Z5406,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2348,Z6850,Z2348,Z2348⟩,⟨Z3172,(R (R Z7672 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z733,Z4374,Z733,Z733⟩,⟨Z1529,Z5910,Z1529,Z1529⟩,⟨(R u57 Z2499 57),(R (R Z7016 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3613,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1008,(R (R Z4785 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1799,Z6292,Z1799,Z1799⟩,⟨(R u120 Z2793 120),Z7191,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z498,Z3858,Z498,Z498⟩,⟨(R Z1195 u85 85),Z4920,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2106 121),(R (R Z6652 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2956 57),Z7392,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z674,Z4132,Z674,Z674⟩,⟨(R u27 Z1404 27),Z5453,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2377,Z6883,Z2377,Z2377⟩,⟨Z3198,(R (R Z7717 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z770,Z4524,Z770,Z770⟩,⟨Z1546,Z6016,Z1546,Z1546⟩,⟨(R Z2588 u98 98),Z7033,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3339⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3661,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u101 Z1890 101),Z6457,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2841 120),(R (R Z7258 u44 44) u108 108),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3887,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u120 Z1236 120),Z5171,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2207,Z6719,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7454 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z690,Z4224,Z690,Z690⟩,⟨Z1476,(R Z5548 u36 36),Z1476,Z1476⟩,⟨Z2412,Z6926,Z2412,Z2412⟩,⟨Z3234,(R (R Z7818 u44 44) u108 108),Z3234,Z3234⟩⟩,⟨⟨(R Z798 u8 8),Z4612,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1572 27),Z6086,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2644,Z7065,Z2644,Z2644⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z829 u72 72),Z4730,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1631,Z6188,Z1631,Z1631⟩,⟨Z2693,(R (R Z7138 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨(R Z349 u72 72),Z3758,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1111,(R (R Z4838 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1969 37),Z6517,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R (R Z7300 u44 44) u108 108),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z608,(R (R (R Z4012 u8 8) u36 36) u72 72),Z608,Z608⟩,⟨Z1356,Z5370,Z1356,Z1356⟩,⟨(R u101 Z2313 101),Z6782,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),(R (R Z7636 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z716,Z4340,Z716,Z716⟩,⟨Z1513,Z5805,Z1513,Z1513⟩,⟨Z2464,Z6983,Z2464,Z2464⟩,⟨Z3283,Z7841,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z970 91),(R (R Z4757 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6258,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2771,Z7169,Z2771,Z2771⟩⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,⟨(R u21 Z1149 21),(R (R Z4884 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u120 (R u104 Z2043 104) 120),(R (R Z6637 u44 44) u108 108),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2943 121),Z7350,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z645,Z4054,Z645,Z645⟩,⟨(R u91 Z1390 91),Z5417,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),(R (R Z6865 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3178,Z7676,Z3178,Z3178⟩⟩,⟨⟨Z752,Z4414,Z752,Z752⟩,⟨Z1534,Z5954,Z1534,Z1534⟩,⟨(R u121 Z2532 121),(R (R Z7020 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨Z183,Z3619,Z183,Z183⟩,⟨Z1032,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1032,Z1032⟩,⟨Z1814,Z6316,Z1814,Z1814⟩,⟨Z2817,Z7199,Z2817,Z2817⟩⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,⟨Z1199,Z5090,Z1199,Z1199⟩,⟨(R u34 Z2134 34),Z6666,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2976 121),(R (R Z7427 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z678,Z4146,Z678,Z678⟩,⟨(R u91 Z1424 91),Z5482,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2381,Z6905,Z2381,Z2381⟩,⟨Z3202,Z7721,Z3202,Z3202⟩⟩,⟨⟨Z774,Z4542,Z774,Z774⟩,⟨Z1550,Z6038,Z1550,Z1550⟩,⟨(R (R Z2592 u82 82) u98 98),Z7038,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3353⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3668,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1095,(R (R Z4807 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1894 101),(R (R Z6466 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2858,(R (R Z7273 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3980 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1248 u72 72),Z5313,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2219 u108 108),Z6727,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3074,(R (R Z7469 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z700,Z4252,Z700,Z700⟩,⟨Z1496,Z5587,Z1496,Z1496⟩,⟨Z2424,Z6931,Z2424,Z2424⟩,⟨Z3257,(R (R Z7822 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R Z803 u8 8),Z4628,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),Z6096,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,Z7073,Z2649,Z2649⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z810,Z4656,Z810,Z810⟩,⟨(R u91 Z1597 91),Z6122,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7107,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨Z300,Z3718,Z300,Z300⟩,⟨(R u21 (R u18 Z1100 18) 21),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u101 Z1899 101),Z6476,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2890 120),Z7279,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z576,(R (R Z3990 u8 8) u72 72),Z576,Z576⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5326,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2278 37),Z6737,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3100,Z7475,Z3100,Z3100⟩⟩,⟨⟨Z705,Z4288,Z705,Z705⟩,⟨Z1502,Z5735,Z1502,Z1502⟩,⟨Z2432,Z6942,Z2432,Z2432⟩,⟨Z3263,(R (R Z7827 u44 44) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3515,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z901 18),(R (R Z4738 u8 8) u72 72),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1644,(R (R Z6206 u44 44) u108 108),Z1644,Z1644⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7152 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3786,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1135,(R (R Z4853 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1974 37),Z6577,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2931 121),Z7332,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4022 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1378 91),(R Z5379 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,(R (R Z6822 u44 44) u108 108),Z2325,Z2325⟩,⟨(R u121 Z3143 121),Z7654,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z721,Z4358,Z721,Z721⟩,⟨Z1519,Z5850,Z1519,Z1519⟩,⟨(R u104 Z2475 104),Z6990,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R u120 Z3295 120),Z7846,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z980 91),(R (R Z4766 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z6273,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7176,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z484 u2 2),Z3824,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u21 Z1160 21),(R (R Z4891 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u104 (R Z2059 u72 72) 104),(R (R Z6644 u44 44) u108 108),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u57 Z2948 57),(R (R Z7380 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z666,Z4080,Z666,Z666⟩,⟨(R u27 Z1397 27),Z5432,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2365,Z6872,Z2365,Z2365⟩,⟨Z3188,Z7699,Z3188,Z3188⟩⟩,⟨⟨Z758,Z4444,Z758,Z758⟩,⟨Z1539,Z5981,Z1539,Z1539⟩,⟨(R u18 Z2548 18),Z7026,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3319⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3637,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1038 u82 82),(R (R Z4796 u8 8) u72 72),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u104 Z1863 104),Z6333,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2830 u56 56),Z7233,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z511,Z3873,Z511,Z511⟩,⟨(R Z1223 u56 56),Z5127,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6690,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2982 121),Z7432,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z683,Z4182,Z683,Z683⟩,⟨(R u91 Z1429 91),Z5497,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2395,Z6914,Z2395,Z2395⟩,⟨Z3207,(R (R Z7778 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z783,(R Z4556 u36 36),Z783,Z783⟩,⟨(R u27 Z1558 27),Z6066,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2618,Z7049,Z2618,Z2618⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3446,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z819,Z4670,Z819,Z819⟩,⟨Z1621,(R (R Z6143 u44 44) u108 108),Z1621,Z1621⟩,⟨(R u120 Z2684 120),Z7115,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3746,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1104 21),(R (R Z4821 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1904 101),Z6484,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7284,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z3998 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1307,Z5337,Z1307,Z1307⟩,⟨(R u37 Z2291 37),(R (R Z6757 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3105,Z7480,Z3105,Z3105⟩⟩,⟨⟨Z709,Z4320,Z709,Z709⟩,⟨Z1506,(R Z5755 u36 36),Z1506,Z1506⟩,⟨Z2438,Z6973,Z2438,Z2438⟩,⟨Z3268,(R (R Z7831 u44 44) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3522,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 (R (R Z908 u2 2) u17 17) 18),(R (R Z4744 u8 8) u72 72),(R u18 (R (R Z908 u2 2) u17 17) 18),(R u18 (R (R Z908 u2 2) u17 17) 18)⟩,⟨Z1649,Z6233,Z1649,Z1649⟩,⟨(R u101 Z2732 101),(R (R Z7156 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3799,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6594,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2935 121),Z7338,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z624,(R (R Z4032 u8 8) u72 72),Z624,Z624⟩,⟨(R u91 Z1382 91),Z5401,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2341,(R (R Z6832 u44 44) u108 108),Z2341,Z2341⟩,⟨Z3155,(R (R Z7669 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z726,Z4366,Z726,Z726⟩,⟨Z1526,Z5861,Z1526,Z1526⟩,⟨(R Z2484 u108 108),Z7005,(R Z2484 u108 108),(R Z2484 u108 108)⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨Z149,Z3602,Z149,Z149⟩,⟨(R u18 Z1001 18),(R (R Z4773 u8 8) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6288,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2788,Z7184,Z2788,Z2788⟩⟩,⟨⟨Z492,Z3835,Z492,Z492⟩,⟨Z1184,(R (R Z4902 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u121 Z2096 121),(R (R Z6649 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2952 57),Z7385,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z671,Z4120,Z671,Z671⟩,⟨(R u27 Z1401 27),Z5447,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,Z6879,Z2374,Z2374⟩,⟨Z3195,(R (R Z7714 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z764,Z4486,Z764,Z764⟩,⟨Z1543,Z6005,Z1543,Z1543⟩,⟨(R u34 (R u18 Z2557 18) 34),Z7030,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,Z3326⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3644,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1044 21),(R (R Z4800 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1885 37),Z6348,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2837 120),(R (R Z7241 u44 44) u108 108),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3880,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u120 Z1231 120),Z5147,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6704,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7440,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z687,Z4206,Z687,Z687⟩,⟨(R u21 Z1461 21),Z5540,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2407,Z6921,Z2407,Z2407⟩,⟨Z3211,Z7783,Z3211,Z3211⟩⟩,⟨⟨Z790,Z4594,Z790,Z790⟩,⟨(R u27 Z1566 27),Z6078,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2639,Z7056,Z2639,Z2639⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3469,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z826,Z4722,Z826,Z826⟩,⟨Z1628,Z6166,Z1628,Z1628⟩,⟨(R u120 Z2690 120),Z7122,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z343,Z3752,Z343,Z343⟩,⟨(R u18 Z1108 18),(R (R Z4827 u8 8) u72 72),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1939 101),(R (R Z6505 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7291,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z602,(R (R Z4006 u8 8) u72 72),Z602,Z602⟩,⟨Z1352,(R Z5353 u36 36),Z1352,Z1352⟩,⟨(R u101 Z2307 101),Z6776,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3112 57),Z7486,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z713,Z4328,Z713,Z713⟩,⟨Z1510,(R Z5780 u36 36),Z1510,Z1510⟩,⟨(R (R Z2460 u40 40) u44 44),Z6978,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3276,Z7837,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z954 27),(R (R Z4753 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1656,Z6249,Z1656,Z1656⟩,⟨(R Z2748 u85 85),Z7162,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z459,Z3814,Z459,Z459⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4874 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1998 101),(R (R Z6632 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2940 121),(R (R Z7346 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4044 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1387 91),Z5407,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),Z6855,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3173,Z7673,Z3173,Z3173⟩⟩,⟨⟨Z739,Z4378,Z739,Z739⟩,⟨Z1531,Z5918,Z1531,Z1531⟩,⟨(R u121 Z2519 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3614,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨Z1014,(R (R Z4786 u8 8) u72 72),Z1014,Z1014⟩,⟨Z1811,Z6304,Z1811,Z1811⟩,⟨(R u120 Z2794 120),(R (R Z7195 u44 44) u108 108),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z499,Z3859,Z499,Z499⟩,⟨(R Z1196 u85 85),Z5079,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2117,Z6657,Z2117,Z2117⟩,⟨(R u121 Z2973 121),Z7394,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z675,Z4134,Z675,Z675⟩,⟨(R u91 Z1421 91),Z5462,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2378,(R (R Z6894 u44 44) u108 108),Z2378,Z2378⟩,⟨Z3199,Z7718,Z3199,Z3199⟩⟩,⟨⟨Z771,Z4526,Z771,Z771⟩,⟨Z1547,Z6018,Z1547,Z1547⟩,⟨(R Z2589 u82 82),Z7035,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3341⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3663,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4804 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1891 101),Z6458,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2845,Z7259,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3974 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u120 Z1240 120),Z5175,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2211,Z6720,Z2211,Z2211⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7455,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z691,Z4242,Z691,Z691⟩,⟨Z1483,Z5572,Z1483,Z1483⟩,⟨Z2415,Z6928,Z2415,Z2415⟩,⟨Z3240,(R (R Z7819 u44 44) u108 108),Z3240,Z3240⟩⟩,⟨⟨(R Z799 u8 8),Z4614,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1580 91),Z6088,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2645,Z7066,Z2645,Z2645⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z878 u82 82) u85 85),(R (R Z4733 u8 8) u72 72),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1635,Z6189,Z1635,Z1635⟩,⟨Z2697,Z7139,Z2697,Z2697⟩⟩,⟨⟨(R Z350 u72 72),Z3762,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u18 Z1112 18),(R (R Z4847 u8 8) u72 72),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u37 Z1970 37),Z6525,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z7301,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨Z612,(R (R Z4014 u8 8) u72 72),Z612,Z612⟩,⟨(R Z1357 u82 82),Z5371,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u101 Z2316 101),(R (R Z6786 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),Z7637,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z717,Z4342,Z717,Z717⟩,⟨Z1514,Z5806,Z1514,Z1514⟩,⟨Z2465,(R (R Z6985 u44 44) u108 108),Z2465,Z2465⟩,⟨(R Z3285 u56 56),Z7842,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3568,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z971 91),(R (R Z4759 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6265 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7170,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,⟨(R u21 Z1151 21),(R (R Z4886 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u104 Z2048 104),(R (R Z6638 u44 44) u108 108),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2944 121),(R (R Z7363 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z647,Z4062,Z647,Z647⟩,⟨(R u91 Z1391 91),(R Z5421 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2355 u38 38),(R (R Z6866 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3180,Z7679,Z3180,Z3180⟩⟩,⟨⟨Z753,Z4428,Z753,Z753⟩,⟨Z1535,Z5956,Z1535,Z1535⟩,⟨Z2537,(R (R Z7021 u44 44) u108 108),Z2537,Z2537⟩,Z3309⟩⟩,⟨⟨⟨Z187,Z3620,Z187,Z187⟩,⟨Z1034,(R (R Z4790 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1817,(R (R Z6321 u44 44) u108 108),Z1817,Z1817⟩,⟨Z2823,Z7201,Z2823,Z2823⟩⟩,⟨⟨Z507,Z3863,Z507,Z507⟩,⟨(R Z1200 u85 85),Z5091,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u34 Z2135 34),Z6676,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2977 121),Z7428,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z679,Z4154,Z679,Z679⟩,⟨(R u91 Z1425 91),Z5488,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,Z6906,Z2382,Z2382⟩,⟨Z3203,Z7727,Z3203,Z3203⟩⟩,⟨⟨Z775,Z4544,Z775,Z775⟩,⟨Z1551,Z6040,Z1551,Z1551⟩,⟨(R (R Z2593 u82 82) u98 98),Z7041,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3357⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3670,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u21 (R u18 Z1096 18) 21),(R (R Z4810 u8 8) u72 72),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u101 Z1895 101),(R (R Z6468 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2886 120),(R (R Z7274 u44 44) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3982 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1254,Z5316,Z1254,Z1254⟩,⟨(R Z2220 u108 108),Z6729,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3075 u44 44),(R (R Z7470 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z701,Z4256,Z701,Z701⟩,⟨(R Z1498 u85 85),Z5606,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2427,Z6934,Z2427,Z2427⟩,⟨Z3258,(R (R Z7823 u44 44) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z804,Z4632,Z804,Z804⟩,⟨(R u91 Z1590 91),Z6098,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,(R (R Z7075 u44 44) u108 108),Z2651,Z2651⟩,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31219 ok31219)
