import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s30779 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359023) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 8412616101106624823320) (lf 15503581351) (lf 15503581351)) (node (lf 15570903238) (lf 140748226822176) (lf 15570903238) (lf 15570903238)) (node (lf 1117020816129196200) (lf 5906235428) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3288604687) (lf 3342701) (lf 3288604687) (lf 3288604687)) (node (lf 1071961176731410598) (lf 7896107278036934131756) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 134155184283858) (lf 130857722298476) (lf 134155184283858) (lf 134155184283858)) (node (lf 13577380158383141290032) (lf 999920069864292432) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 10404224882845128286226) (lf 878304192522305566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825639465) (lf 655411) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218709) (lf 5903624714399380570126) (lf 139103322218709) (lf 139103322218709)) (lf 8523833451)) (node (node (lf 87421577519247) (lf 1008913531397734458) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114341567) (lf 96766418878476) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 990873288056700948) (lf 6913040483) (lf 6913040483)) (lf 141304359002305))) (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 7181131823) (lf 9150395794262824747036) (lf 7181131823) (lf 7181131823)) (node (lf 1794187) (lf 120958090969136) (lf 1794187) (lf 1794187)) (node (lf 8389500973) (lf 1062946276330995760) (lf 8389500973) (lf 8389500973))) (node (node (lf 46731190542357) (lf 3506553) (lf 46731190542357) (lf 46731190542357)) (node (lf 532529) (lf 9371954894725486215220) (lf 532529) (lf 532529)) (node (lf 9076798001593970114710) (lf 5903651734897633214476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1728691)) (node (node (lf 2214830107) (lf 900827139132686376) (lf 2214830107) (lf 2214830107)) (node (lf 12416524441) (lf 98415686582284) (lf 12416524441) (lf 12416524441)) (node (lf 52232909938719) (lf 8191147080333092323342) (lf 52232909938719) (lf 52232909938719)) (lf 8389501021)) (node (node (lf 53328528793625) (lf 963880284506996808) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744801) (lf 9530015758) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008067021611234) (lf 1071941381092048922) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 3260747) (lf 2617368583) (lf 2617368583)) (node (lf 3288703013) (lf 9371954881531346681884) (lf 3288703013) (lf 3288703013)) (node (lf 15906480269) (lf 13288276038) (lf 15906480269) (lf 15906480269)) (node (lf 7449927727) (lf 8781695110963702595632) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822230220957683957892) (lf 878304192119652376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639445) (lf 9298113886230101524552) (lf 3825639445) (lf 3825639445)) (node (lf 103971162662587912732344344) (lf 891789696731217932) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16712114357)) (node (node (lf 6241361941) (lf 1008913530458210348) (lf 6241361941) (lf 6241361941)) (node (lf 3959857197) (lf 12013043748) (lf 3959857197) (lf 3959857197)) (node (lf 1843297) (lf 8781650056275731136526) (lf 1843297) (lf 1843297)) (lf 115457138711704186634747966)) (node (node (lf 106113677893785) (lf 1026938375871692886) (lf 106113677893785) (lf 106113677893785)) (node (lf 1859779) (lf 9932767252) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394278) (lf 792721501253402656) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277077))) (node (node (node (lf 774704907278172292) (lf 3244383) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719375) (lf 9150485872852442087464) (lf 3288719375) (lf 3288719375)) (node (lf 794705) (lf 15570108504) (lf 794705) (lf 794705)) (node (lf 8657952817) (lf 1153049056546455620) (lf 8657952817) (lf 8657952817))) (node (node (lf 1253401) (lf 878307490923020316) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 9932529684) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 1062926485121695756) (lf 14967070875) (lf 14967070875)) (lf 2039929)) (node (node (lf 990879889489035404) (lf 1144021519413788718) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11658630516849915559964) (lf 127555362160720) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 70925010280529) (lf 792714904183635988) (lf 70925010280529) (lf 70925010280529)) (lf 8658083965)) (node (node (lf 55528894308389) (lf 1135043458626453624) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 122056126218266) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047028777) (lf 1071944679627030560) (lf 7047028777) (lf 7047028777)) (lf 3178789)))) (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 10920940892388331929636) (lf 9371657643955939688476) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 745551) (lf 655396) (lf 745551) (lf 745551)) (node (lf 893035) (lf 129749620490276) (lf 893035) (lf 893035))) (node (node (lf 5436088333) (lf 3482023) (lf 5436088333) (lf 5436088333)) (node (lf 1071961176664227982) (lf 9150548925446248644652) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184283796) (lf 5903597691702104670220) (lf 134155184283796) (lf 134155184283796)) (node (lf 2023669) (lf 1153042459476590672) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426501148690) (lf 963877533244899358) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543129) (lf 1466456) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 6493947546356924235790) (lf 139103053717661) (lf 139103053717661)) (lf 16980599003)) (node (node (lf 122608365592731) (lf 1135014320964337722) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 9395961868) (lf 12819226783) (lf 12819226783)) (node (lf 8634112179769926238370) (lf 8191075029336124031002) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224751841))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966965354530) (lf 7379535384781250838556) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5436448837) (lf 130853695766576) (lf 5436448837) (lf 5436448837)) (node (lf 139104127590573) (lf 8191246178216592326704) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980732527781374738436) (lf 3375485) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766697) (lf 7822320309438543102010) (lf 106114751766697) (lf 106114751766697)) (node (lf 48934106603545) (lf 8191048000041778364428) (lf 48934106603545) (lf 48934106603545)) (lf 8121131109)) (node (node (lf 51129237069845) (lf 1026927928699289640) (lf 51129237069845) (lf 51129237069845)) (node (lf 516155) (lf 1153057303689166860) (lf 516155) (lf 516155)) (node (lf 105785658228184424664121374) (lf 78070694838286) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139105067180253)) (node (node (lf 4362346525) (lf 1035937878545055816) (lf 4362346525) (lf 4362346525)) (node (lf 141300197630113) (lf 120955809267726) (lf 141300197630113) (lf 141300197630113)) (node (lf 134156258181349) (lf 1044919782925271066) (lf 134156258181349) (lf 134156258181349)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 3020201997) (lf 9371783745845017919518) (lf 3020201997) (lf 3020201997)) (node (lf 5436465167) (lf 129755660517446) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452463) (lf 120952453726276) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838675991) (lf 963877532842246168) (lf 5838675991) (lf 5838675991)) (node (lf 134702591025301) (lf 9150548940839411433544) (lf 134702591025301) (lf 134702591025301)) (node (lf 8255152219) (lf 1152998479011020812) (lf 8255152219) (lf 8255152219)) (lf 16443547861)) (node (node (lf 121506840682651) (lf 1144021519279570988) (lf 121506840682651) (lf 121506840682651)) (node (lf 8389091373) (lf 135801497747504) (lf 8389091373) (lf 8389091373)) (node (lf 53332690051105) (lf 693635711844433940) (lf 53332690051105) (lf 53332690051105)) (lf 141304358985951)) (node (node (lf 864779649745649816) (lf 1026943873429831776) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 97926681079912863791333380) (lf 127553281785876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274597) (lf 87966836359200) (lf 7047274597) (lf 7047274597)) (lf 3408153))) (node (node (node (lf 7527046286980775231620) (lf 3514795) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243471) (lf 7379508371979579588652) (lf 4228243471) (lf 4228243471)) (node (lf 14430134419) (lf 122060555403356) (lf 14430134419) (lf 14430134419)) (node (lf 7315726385) (lf 1153030364848586822) (lf 7315726385) (lf 7315726385))) (node (node (lf 10330573028832560988180) (lf 963877533110681628) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2023609) (lf 16577151002) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 999876089399083020) (lf 1810525) (lf 1810525)) (lf 113643491687329514818043960)) (node (node (lf 52229017165839) (lf 954870335466537012) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564735) (lf 135805658841168) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 81369229721620) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 8658083937)) (node (node (lf 88255274414894044026257412) (lf 7379400274593406222360) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 140747824168986) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608659625) (lf 8191345248612301635616) (lf 128108608659625) (lf 128108608659625)) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 128105521225897) (lf 6862963500321660567580) (lf 128105521225897) (lf 128105521225897)) (node (lf 876635) (lf 15570108452) (lf 876635) (lf 876635)) (node (lf 16846266603) (lf 1153049056546455588) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (node (lf 4362477615) (lf 7822257255745224917044) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038939215151126) (lf 8117206980551277395980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007219) (lf 1071984262045827152) (lf 2007219) (lf 2007219))) (node (node (lf 6862900449933387776138) (lf 1116999920575774750) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639513) (lf 15839158380) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344028) (lf 720654011073822734) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114816699)) (node (node (lf 8191210140627843104918) (lf 963877535526600768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 129751768203276) (lf 1581121) (lf 1581121)) (node (lf 59930430971941) (lf 792718202181648410) (lf 59930430971941) (lf 59930430971941)) (lf 1157564759124410592))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 3288702989) (lf 9371810766343270563868) (lf 3288702989) (lf 3288702989)) (node (lf 6241755205) (lf 720964) (lf 6241755205) (lf 6241755205)) (node (lf 1135037413930598572) (lf 999895880608383024) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516339658901) (lf 3441023) (lf 99516339658901) (lf 99516339658901)) (node (lf 105564995944616) (lf 8412616123096857378880) (lf 105564995944616) (lf 105564995944616)) (node (lf 66526426882073) (lf 720652910756888588) (lf 66526426882073) (lf 66526426882073)) (lf 8389566549)) (node (node (lf 18143888187405) (lf 1144021519011135528) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454618) (lf 98416223518740) (lf 104466155454618) (lf 104466155454618)) (node (lf 140202699612375) (lf 891790796914212878) (lf 140202699612375) (lf 140202699612375)) (lf 139104664527069)) (node (node (lf 53330676293657) (lf 963886881576763476) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231053472) (lf 130851414065166) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407277777123) (lf 8191345245313766752282) (lf 131407277777123) (lf 131407277777123)) (lf 3293453))) (node (node (node (lf 891803995751956615) (lf 3277145) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 130304007577741) (lf 6862963506918730334248) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 14764703824) (lf 7449862223) (lf 7449862223)) (node (lf 139654017630382) (lf 130849266335812) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10268893319) (lf 1135014318682636312) (lf 10268893319) (lf 10268893319)) (node (lf 1098979476296319124) (lf 9372081019704308629600) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6107586587) (lf 792710506137124876) (lf 6107586587) (lf 6107586587)) (lf 991351)) (node (node (lf 88521223348365) (lf 900827139535339566) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389140533) (lf 16576544836) (lf 8389140533) (lf 8389140533)) (node (lf 53332689952801) (lf 720657309608706068) (lf 53332689952801) (lf 53332689952801)) (lf 140204578824415)) (node (node (lf 1008911880453062808) (lf 1144037463741677664) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 98531217821735768226848834) (lf 87971265249306) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274569) (lf 1062937480237973536) (lf 7047274569) (lf 7047274569)) (lf 3522841))) (node (node (node (lf 783713206178758790) (lf 3359079) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524477583) (lf 9297969755648862617644) (lf 97318524477583) (lf 97318524477583)) (node (lf 51133264076869) (lf 140752253354076) (lf 51133264076869) (lf 51133264076869)) (node (lf 8657903697) (lf 8781695123058330501190) (lf 8657903697) (lf 8657903697))) (node (node (lf 101715631349909) (lf 1116999920441557020) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564839) (lf 1466404) (lf 1564839) (lf 1564839)) (node (lf 53332555767837) (lf 1152998479011381260) (lf 53332555767837) (lf 53332555767837)) (lf 141303956185273)) (node (node (lf 88521357615247) (lf 1035935128759353396) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523358271) (lf 1153049059969204328) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212065) (lf 891794095449096212) (lf 123710025212065) (lf 123710025212065)) (lf 70926889590849)) (node (node (lf 2751782919) (lf 8264916047727113371672) (lf 2751782919) (lf 2751782919)) (node (lf 48933703852101) (lf 108862389141536) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835899593) (lf 8781713116566119088160) (lf 136904835899593) (lf 136904835899593)) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 1204359) (lf 1204359)) (node (lf 127555698237606) (lf 6862999529118679597084) (lf 127555698237606) (lf 127555698237606)) (node (lf 1925325) (lf 11811717168) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 96762929381424) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (node (lf 401453) (lf 9371810779537410097204) (lf 401453) (lf 401453)) (node (lf 1108007568553951430) (lf 5682263784414951669772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056403) (lf 9445732885811436437596) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539877081226) (lf 878297596123529256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 806222408020246540) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 792711604306575374) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 1318945) (lf 1116999922857476160) (lf 1318945) (lf 1318945)) (node (lf 70922862469153) (lf 84671925010446) (lf 70922862469153) (lf 70922862469153)) (node (lf 107598678076773038304280644) (lf 8781442897289941483546) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 1157563659344150720))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 7315234853) (lf 9150485866255372320796) (lf 7315234853) (lf 7315234853)) (node (lf 6241755149) (lf 15838576708) (lf 6241755149) (lf 6241755149)) (node (lf 1957999) (lf 990888681219489840) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 878288798956634136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 9298276011418640646208) (lf 1482931) (lf 1482931)) (node (lf 66526963769417) (lf 8707583855704349605900) (lf 66526963769417) (lf 66526963769417)) (lf 7852433461)) (node (node (lf 51129505521677) (lf 878307491996762156) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362559541) (lf 98417028759584) (lf 4362559541) (lf 4362559541)) (node (lf 1008928926708973726) (lf 999877188910710798) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 1139548161054703836)) (node (node (lf 123705863954589) (lf 1117009268907638868) (lf 123705863954589) (lf 123705863954589)) (node (lf 565315) (lf 9932406804) (lf 565315) (lf 565315)) (node (lf 128108608413863) (lf 792721498568949792) (lf 128108608413863) (lf 128108608413863)) (lf 3326223))) (node (node (node (lf 1155085) (lf 3293533) (lf 1155085) (lf 1155085)) (node (lf 129754184654988) (lf 7379508369780556333096) (lf 129754184654988) (lf 129754184654988)) (node (lf 663631) (lf 15972810832) (lf 663631) (lf 663631)) (node (lf 7449976881) (lf 1044956066809086020) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671546503) (lf 878296495806578716) (lf 10671546503) (lf 10671546503)) (node (lf 516135) (lf 9396215820) (lf 516135) (lf 516135)) (node (lf 16846135515) (lf 8781442889593360089100) (lf 16846135515) (lf 16846135515)) (lf 2040055)) (node (node (lf 720662262378037388) (lf 1026927929101942830) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3557138461) (lf 135805658841156) (lf 3557138461) (lf 3557138461)) (node (lf 53332555800609) (lf 792714901499183124) (lf 53332555800609) (lf 53332555800609)) (lf 9445881521099733975230)) (node (node (lf 15235080355) (lf 1144039662764933220) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575462789314) (lf 108861986488346) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258153) (lf 990879885126402080) (lf 7047258153) (lf 7047258153)) (lf 3277083))) (node (node (node (lf 783713206178758790) (lf 3178861) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221903) (lf 9297996777246626889772) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135043605) (lf 140752387571806) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380159482921549904) (lf 122052099637328) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 101165808427158) (lf 878296495940796446) (lf 101165808427158) (lf 101165808427158)) (node (lf 2023591) (lf 16577331248) (lf 2023591) (lf 2023591)) (node (lf 105181121531399715726917660) (lf 8781695091172493295628) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 1121531563521933496)) (node (node (lf 122606352326807) (lf 878307492936286266) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341855) (lf 81373255860236) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095008) (lf 1044916484390387732) (lf 123709958095008) (lf 123709958095008)) (lf 8658034753)) (node (node (lf 15503532199) (lf 7379535382582227583000) (lf 15503532199) (lf 15503532199)) (node (lf 15570903238) (lf 122056528871456) (lf 15570903238) (lf 15570903238)) (node (lf 1117020816129425608) (lf 1062946276330831908) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244331))))) (node (node (node (node (node (lf 155655) (lf 3440943) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 9298059816646293913624) (lf 1384489) (lf 1384489)) (node (lf 1900745) (lf 11811553316) (lf 1900745) (lf 1900745)) (node (lf 1117020815994978472) (lf 120952453726244) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5436088335) (lf 3285391) (lf 5436088335) (lf 5436088335)) (node (lf 1071953480082833550) (lf 7896161321232462676012) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 120960574963860) (lf 140753327095916) (lf 120960574963860) (lf 120960574963860)) (node (lf 1007733) (lf 1044956066809086032) (lf 1007733) (lf 1007733))) (node (node (lf 10404368998033204142098) (lf 878307491057238046) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639449) (lf 1466448) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 6493920524759159963662) (lf 123709890928797) (lf 123709890928797)) (lf 8523833403)) (node (node (lf 122606218076311) (lf 1026927929907249210) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325103) (lf 9395798028) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 720660607338283034) (lf 15504023779) (lf 15504023779)) (lf 141304358969569))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 1342104577880981538) (lf 9297969746852769595420) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925259) (lf 122057602613296) (lf 1925259) (lf 1925259)) (node (lf 110016824868412175078228012) (lf 1071953475719954480) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46732801155093) (lf 3539321) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 7379562422871689527354) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287348821) (lf 6493947545257412608012) (lf 53332287348821) (lf 53332287348821)) (lf 9224480056518695862450)) (node (node (lf 51129505521691) (lf 954870334661230632) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622825) (lf 135799081926668) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 8560081961807954444302) (lf 69825364418591) (lf 69825364418591)) (lf 114852675792889672658419804)) (node (node (lf 4362346527) (lf 1008916277022687304) (lf 4362346527) (lf 4362346527)) (node (lf 106115288670369) (lf 108861181181966) (lf 106115288670369) (lf 106115288670369)) (node (lf 129757943210210) (lf 891797393983979546) (lf 129757943210210) (lf 129757943210210)) (lf 3326211))) (node (node (node (lf 4764852231) (lf 3293515) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416805) (lf 6862945487022662680606) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465223) (lf 120959567364166) (lf 5436465223) (lf 5436465223)) (node (lf 8523735087) (lf 8781713125362212110384) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957885309060) (lf 878307490654584856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 8265105225299742343240) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 76971182948364) (lf 1794139) (lf 1794139)) (lf 16980549861)) (node (node (lf 6241361933) (lf 1026927928967725100) (lf 6241361933) (lf 6241361933)) (node (lf 3959857181) (lf 12013142052) (lf 3959857181) (lf 3959857181)) (node (lf 53332690051161) (lf 8781695092272004923406) (lf 53332690051161) (lf 53332690051161)) (lf 115457138711704186634616894)) (node (node (lf 123705863938201) (lf 1117010368419266646) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042054213) (lf 9932832788) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 8560081971703559094304) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293461))) (node (node (node (lf 918820095354028164) (lf 3277151) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7449485359) (lf 9150620980841263448104) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 15838576728) (lf 5839167571) (lf 5839167571)) (node (lf 7449747505) (lf 999907975236288582) (lf 7449747505) (lf 7449747505))) (node (node (lf 48930482233365) (lf 900805696709787676) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564857) (lf 12013699092) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 9445624755439914237964) (lf 14698569883) (lf 14698569883)) (lf 113643749955258445950943320)) (node (node (lf 1302559) (lf 878304193998700596) (lf 1302559) (lf 1302559)) (node (lf 11658900736126495326236) (lf 135805256138832) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 53332287299617) (lf 8117360107336654782484) (lf 53332287299617) (lf 53332287299617)) (lf 8658083961)) (node (node (lf 55528894341157) (lf 1144050657881211000) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 127553684439066) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1153009474127659040) (lf 66527500509225) (lf 66527500509225)) (lf 3227941)))) (node (node (node (node (lf 548899) (lf 3359031) (lf 548899) (lf 548899)) (node (lf 10920940896786848227366) (lf 6862945485923151052828) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 876623) (lf 720932) (lf 876623) (lf 876623)) (node (lf 909419) (lf 130849266335780) (lf 909419) (lf 909419))) (node (node (lf 5436219405) (lf 3539313) (lf 5436219405) (lf 5436219405)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 6493893502061884063756) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 1071978764487606352) (lf 2056437) (lf 2056437))) (node (node (lf 87421711769747) (lf 1008913529518686238) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120705081) (lf 14765416540) (lf 8120705081) (lf 8120705081)) (node (lf 139103053652125) (lf 693632413309550606) (lf 139103053652125) (lf 139103053652125)) (lf 16980598971)) (node (node (lf 122606218043535) (lf 1144021520219095098) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 120955675049996) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 792718200034066458) (lf 1876069) (lf 1876069)) (lf 141304224751809))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 9297996768450533867548) (lf 1417261) (lf 1417261)) (node (lf 6241787981) (lf 140749300564016) (lf 6241787981) (lf 6241787981)) (node (lf 130307497500845) (lf 8560181059691454447664) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980840616371656237074) (lf 3416479) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 97318457409704) (lf 8265042167208377647162) (lf 97318457409704) (lf 97318457409704)) (node (lf 53332287348809) (lf 9445426597056309575692) (lf 53332287348809) (lf 53332287348809)) (lf 8121131093)) (node (node (lf 1946378253) (lf 1035935127954047016) (lf 1946378253) (lf 1946378253)) (node (lf 4228341787) (lf 806241099852414990) (lf 4228341787) (lf 4228341787)) (node (lf 140202833862871) (lf 1044913185855406094) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719085)) (node (node (lf 6509830173) (lf 1117002671837872200) (lf 6509830173) (lf 6509830173)) (node (lf 869299194036617376) (lf 122055320911886) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 1062934181703188506) (lf 1892455) (lf 1892455)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 7315234853) (lf 8265006123018195828766) (lf 7315234853) (lf 7315234853)) (node (lf 6375989319) (lf 130855172161606) (lf 6375989319) (lf 6375989319)) (node (lf 139654017663206) (lf 122052099571780) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5838659603) (lf 1008913529116033048) (lf 5838659603) (lf 5838659603)) (node (lf 101167217918100) (lf 9298185943824139583560) (lf 101167217918100) (lf 101167217918100)) (node (lf 6241869851) (lf 792710504794947596) (lf 6241869851) (lf 6241869851)) (lf 16443547829)) (node (node (lf 86322065875085) (lf 878300895061114926) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389091357) (lf 98418102501424) (lf 8389091357) (lf 8389091357)) (node (lf 53332690018385) (lf 8117261028144852451348) (lf 53332690018385) (lf 53332690018385)) (lf 141304358887647)) (node (node (lf 1008894837821505688) (lf 1035951072684589152) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 97926681115943859833552900) (lf 129752305074196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500755045) (lf 990879885126303776) (lf 66527500755045) (lf 66527500755045)) (lf 3424537))) (node (node (node (lf 1171471) (lf 3539297) (lf 1171471) (lf 1171471)) (node (lf 7449600047) (lf 7822230229749414133804) (lf 7449600047) (lf 7449600047)) (node (lf 8043744303020015894674) (lf 127558113624156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657936465) (lf 1153030364848652358) (lf 8657936465) (lf 8657936465))) (node (node (lf 10330573028833030774806) (lf 1008913529384468508) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564851) (lf 12013797408) (lf 1564851) (lf 1564851)) (node (lf 53332555817045) (lf 1044912086343876620) (lf 53332555817045) (lf 53332555817045)) (lf 113643749955258445145505848)) (node (node (lf 52228882915343) (lf 963877534721294388) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 120958292295768) (lf 4362592315) (lf 4362592315)) (node (lf 106390194929471084095537184) (lf 990873288056537108) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8658083905)) (node (node (lf 88255274414894044227608580) (lf 6641602569237720039448) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 48933703852103) (lf 10737713184) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835915977) (lf 8781641058972081029152) (lf 136904835915977) (lf 136904835915977)) (lf 3375401)))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 1335429) (lf 1335429)) (node (lf 101166882300070) (lf 7084324429206577840156) (lf 101166882300070) (lf 101166882300070)) (node (lf 12175328519692063703106) (lf 15838576676) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 16040943843) (lf 1153051255569743908) (lf 16040943843) (lf 16040943843))) (node (node (lf 82814444134824463330082835) (lf 3539315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362477615) (lf 8412553066105004310580) (lf 4362477615) (lf 4362477615)) (node (lf 103367511405016791359471638) (lf 8190993956846249820172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056439) (lf 1071986461069115472) (lf 2056439) (lf 2056439))) (node (node (lf 8043492070650799079562) (lf 1135014319085289502) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 16577822828) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811278492) (lf 8560009904213916385294) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16846250171)) (node (node (lf 8191210140627843104910) (lf 1008913531800387648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362477601) (lf 130851279847436) (lf 4362477601) (lf 4362477601)) (node (lf 57731139018789) (lf 8117360110635189665818) (lf 57731139018789) (lf 57731139018789)) (lf 1157564759124410560))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 7315267629) (lf 7822320292945868685340) (lf 7315267629) (lf 7315267629)) (node (lf 7315497029) (lf 14764703812) (lf 7315497029) (lf 7315497029)) (node (lf 1067481769849749676) (lf 1044931877553176624) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525703317) (lf 3473791) (lf 117108525703317) (lf 117108525703317)) (node (lf 434227) (lf 9150593972437638709312) (lf 434227) (lf 434227)) (node (lf 66526963769429) (lf 720652911562194956) (lf 66526963769429) (lf 66526963769429)) (lf 8389566517)) (node (node (lf 2214830101) (lf 810742495423397932) (lf 2214830101) (lf 2214830101)) (node (lf 137451705688242) (lf 990890334245060628) (lf 137451705688242) (lf 137451705688242)) (node (lf 122610245099679) (lf 891790797451083790) (lf 122610245099679) (lf 122610245099679)) (lf 1153060609606975724)) (node (node (lf 6510092321) (lf 1008922877850550356) (lf 6510092321) (lf 6510092321)) (node (lf 9445602264933327044768) (lf 140747018862606) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608643271) (lf 9445723842328297963546) (lf 128108608643271) (lf 128108608643271)) (lf 3326221))) (node (node (node (lf 1155211) (lf 3178845) (lf 1155211) (lf 1155211)) (node (lf 11812577420) (lf 7379472340983537303592) (lf 11812577420) (lf 11812577420)) (node (lf 6375989263) (lf 14898937936) (lf 6375989263) (lf 6375989263)) (node (lf 7449976937) (lf 140746078945348) (lf 7449976937) (lf 7449976937))) (node (node (lf 14429659287) (lf 1144021517937393688) (lf 14429659287) (lf 14429659287)) (node (lf 134152566751380) (lf 9372081032898448162936) (lf 134152566751380) (lf 134152566751380)) (node (lf 8255135771) (lf 8117360102938608271372) (lf 8255135771) (lf 8255135771)) (lf 1040503)) (node (node (lf 121506840682645) (lf 954870335063883822) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362444829) (lf 127555362160708) (lf 4362444829) (lf 4362444829)) (node (lf 70925010329633) (lf 8117288049742616723476) (lf 70925010329633) (lf 70925010329633)) (lf 140203773386943)) (node (node (lf 303139) (lf 1035953271707844708) (lf 303139) (lf 303139)) (node (lf 98530627489893313900199942) (lf 10335059994) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274537) (lf 891800692518862880) (lf 7047274537) (lf 7047274537)) (lf 3162395))) (node (node (node (lf 86871016292486) (lf 3408231) (lf 86871016292486) (lf 86871016292486)) (node (lf 131403519221927) (lf 7084387488397454164012) (lf 131403519221927) (lf 131403519221927)) (node (lf 51133264076821) (lf 127558247841886) (lf 51133264076821) (lf 51133264076821)) (node (lf 8657903665) (lf 8781713137456840015942) (lf 8657903665) (lf 8657903665))) (node (node (lf 828750302635278484) (lf 1135014318951071772) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564823) (lf 974884) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 990868890010189836) (lf 68725718556701) (lf 68725718556701)) (lf 1153058410315284712)) (node (node (lf 105014166282395) (lf 1116999922052169780) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341807) (lf 1153057309863182440) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490593) (lf 81369766690836) (lf 141302345490593) (lf 141302345490593)) (lf 8658067553)) (node (node (lf 6912548903) (lf 9150359763266782461976) (lf 6912548903) (lf 6912548903)) (node (lf 57729796874309) (lf 10738073632) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 96761587040292) (lf 136904835899561) (lf 136904835899561)) (lf 3522857)))) (node (node (node (node (lf 1597575) (lf 3326269) (lf 1597575) (lf 1597575)) (node (lf 127555698294953) (lf 7084360458003596869660) (lf 127555698294953) (lf 127555698294953)) (node (lf 1794243) (lf 108863462883376) (lf 1794243) (lf 1794243)) (node (lf 7315742821) (lf 990888681219326000) (lf 7315742821) (lf 7315742821))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 4362477609) (lf 7822320306140008218676) (lf 4362477609) (lf 4362477609)) (node (lf 1108007568553951382) (lf 5903624713299868942348) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056371) (lf 9445795936206219739228) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 878300894658461736) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 1112477078286237708) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 792711605111881742) (lf 69825498701911) (lf 69825498701911)) (lf 70926889492573)) (node (node (lf 2214846493) (lf 1135014321366990912) (lf 2214846493) (lf 2214846493)) (node (lf 96718788228421268019740704) (lf 87970459942926) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 107598678076773038304280612) (lf 84667764604954) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162371))) (node (node (node (lf 9933258885) (lf 3162443) (lf 9933258885) (lf 9933258885)) (node (lf 368653) (lf 9298059818845317169180) (lf 368653) (lf 368653)) (node (lf 7315496973) (lf 15972810820) (lf 7315496973) (lf 7315496973)) (node (lf 7449960551) (lf 8781641067768174051376) (lf 7449960551) (lf 7449960551))) (node (node (lf 7822122132367603810436) (lf 878294296514854936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1532083) (lf 9372062987713613070400) (lf 1532083) (lf 1532083)) (node (lf 66526963769369) (lf 8781370831999322030092) (lf 66526963769369) (lf 66526963769369)) (lf 16980582645)) (node (node (lf 6241394717) (lf 900827139401121836) (lf 6241394717) (lf 6241394717)) (node (lf 4362559533) (lf 135800424103968) (lf 4362559533) (lf 4362559533)) (node (lf 1144037465621479582) (lf 1044913185855504398) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 1153060609204256988)) (node (node (lf 106113677910169) (lf 1135023667417153620) (lf 106113677910169) (lf 106113677910169)) (node (lf 581699) (lf 96766955749396) (lf 581699) (lf 581699)) (node (lf 131407143526599) (lf 87966299226144) (lf 131407143526599) (lf 131407143526599)) (lf 3522835))) (node (node (node (lf 3020136461) (lf 3342685) (lf 3020136461) (lf 3020136461)) (node (lf 15839109260) (lf 7379535391378320605224) (lf 15839109260) (lf 15839109260)) (node (lf 663629) (lf 17180917840) (lf 663629) (lf 663629)) (node (lf 8657952873) (lf 1044957166320730180) (lf 8657952873) (lf 8657952873))) (node (node (lf 14429708439) (lf 878297595318222876) (lf 14429708439) (lf 14429708439)) (node (lf 516119) (lf 16577036300) (lf 516119) (lf 516119)) (node (lf 14832853147) (lf 76971183210508) (lf 14832853147) (lf 14832853147)) (lf 2089207)) (node (node (lf 990879889489084564) (lf 1035935128356700206) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389042221) (lf 108863664291910) (lf 8389042221) (lf 8389042221)) (node (lf 70925010313297) (lf 81369229459476) (lf 70925010313297) (lf 70925010313297)) (lf 9445881518900173848766)) (node (node (lf 124256760676515) (lf 1117019164512288870) (lf 124256760676515) (lf 124256760676515)) (node (lf 963880284776317062) (lf 10335420442) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500738601) (lf 999887084515360800) (lf 66527500738601) (lf 66527500738601)) (lf 3293467))) (node (node (node (lf 2214715405) (lf 3244397) (lf 2214715405) (lf 2214715405)) (node (lf 131403384938639) (lf 9298023798844391161900) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 129757942218856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577380159482921549872) (lf 129749620555856) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 101165808427156) (lf 878297595452440606) (lf 101165808427156) (lf 101165808427156)) (node (lf 9076653869361316282518) (lf 1466436) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105181121517887267174711324) (lf 9445795892225754628108) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 1153058410315186360)) (node (node (lf 105014166282383) (lf 900827140340645946) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575611) (lf 84671790792716) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564941984) (lf 1062930883168305172) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8657838145)) (node (node (lf 11745419427) (lf 7379562404179991855128) (lf 11745419427) (lf 11745419427)) (node (lf 1646790) (lf 127554087092256) (lf 1646790) (lf 1646790)) (node (lf 1117020816129425576) (lf 1071953475719790628) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260715))))) (node (node (node (node (node (lf 286727) (lf 3522863) (lf 286727) (lf 286727)) (node (lf 57727649128485) (lf 8265096191712208519192) (lf 57727649128485) (lf 57727649128485)) (node (lf 647245) (lf 557092) (lf 647245) (lf 647245)) (node (lf 1925227) (lf 122052099571748) (lf 1925227) (lf 1925227))) (node (node (lf 5436219407) (lf 3441009) (lf 5436219407) (lf 5436219407)) (node (lf 1071961176731410574) (lf 8265096202707324796972) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 134154714497172) (lf 140753461313646) (lf 134154714497172) (lf 134154714497172)) (node (lf 1007715) (lf 1062970465587003472) (lf 1007715) (lf 1007715))) (node (node (lf 10404369013426501156891) (lf 900827138461597726) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639541) (lf 974928) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218701) (lf 666610815545278478) (lf 139103322218701) (lf 139103322218701)) (lf 17114833147)) (node (node (lf 105014032031887) (lf 1035935129162006586) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 108861046964236) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 720660608143589402) (lf 15772475619) (lf 15772475619)) (lf 141304358969537))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 1342130966160048162) (lf 9371756723147742019612) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1053962173263921290) (lf 127555160834096) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 139104127639725) (lf 891809488611885104) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 9298023806540972556346) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603593) (lf 693631313797922828) (lf 48934106603593) (lf 48934106603593)) (lf 2007157)) (node (node (lf 15944730714125) (lf 963877533915988008) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622809) (lf 1112510063635562508) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 8707655914397899292686) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224768237)) (node (node (lf 6509830175) (lf 1008916280780783688) (lf 6509830175) (lf 6509830175)) (node (lf 141300197695665) (lf 9530114062) (lf 141300197695665) (lf 141300197695665)) (node (lf 134155989721314) (lf 990876586591518746) (lf 134155989721314) (lf 134155989721314)) (lf 3514795))) (node (node (node (lf 4764917767) (lf 3342667) (lf 4764917767) (lf 4764917767)) (node (lf 3288702989) (lf 6862963501421172195358) (lf 3288702989) (lf 3288702989)) (node (lf 6376005711) (lf 122059079008326) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 1153030364848504900) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080579607) (lf 900827138058944536) (lf 2080579607) (lf 2080579607)) (node (lf 3557072917) (lf 8412679177889687191624) (lf 3557072917) (lf 3557072917)) (node (lf 6376104027) (lf 1062926485121433612) (lf 6376104027) (lf 6376104027)) (lf 16980549845)) (node (node (lf 88521223397525) (lf 1116999921515298860) (lf 88521223397525) (lf 88521223397525)) (node (lf 8389091381) (lf 140754065293348) (lf 8389091381) (lf 8389091381)) (node (lf 53332690051153) (lf 8781713106670514438158) (lf 53332690051153) (lf 53332690051153)) (lf 115457138711701987074490430)) (node (node (lf 123708011454621) (lf 1135024766928781398) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681115943860034904130) (lf 120956211920916) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870067985174806694) (lf 8781442900588476366880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326229))) (node (node (node (lf 918828891447050372) (lf 3318163) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026184060943) (lf 6862999537914772619308) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 15972810840) (lf 14430150867) (lf 14430150867)) (node (lf 8657936489) (lf 1062958370958999622) (lf 8657936489) (lf 8657936489))) (node (node (lf 10330573015638421454868) (lf 900827138327379996) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1515687) (lf 9933086740) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 76971720179724) (lf 16846119067) (lf 16846119067)) (lf 113643749955258445950943288)) (node (node (lf 18144022454287) (lf 878307492533633076) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658900732827557789724) (lf 129754385449040) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 70925010280481) (lf 8560081965106489327636) (lf 70925010280481) (lf 70925010280481)) (lf 70927023808609)) (node (node (lf 88253503491431971867082756) (lf 1144052856904466556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453701) (lf 129752707727386) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835916005) (lf 999887084515426336) (lf 136904835916005) (lf 136904835916005)) (lf 3260709)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920940896786848227364) (lf 7379454319987958022172) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 745539) (lf 14764703780) (lf 745539) (lf 745539)) (node (lf 16040960235) (lf 130849266401316) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219425) (lf 3359091) (lf 5436219425) (lf 5436219425)) (node (lf 3288719401) (lf 9371954890327439704108) (lf 3288719401) (lf 3288719401)) (node (lf 52232775721031) (lf 639588117464072204) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 1153043558988234832) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 1026927928028200990) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 16577691740) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344076) (lf 8117261024846317568014) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114816747)) (node (node (lf 122608365592719) (lf 900827140743299136) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 122055186694156) (lf 17114325151) (lf 17114325151)) (node (lf 55531981545509) (lf 84667764342810) (lf 55531981545509) (lf 55531981545509)) (lf 141304224555201))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (node (lf 3288703013) (lf 7379562406379015110684) (lf 3288703013) (lf 3288703013)) (node (lf 7315529805) (lf 13288128580) (lf 7315529805) (lf 7315529805)) (node (lf 139104127393965) (lf 96762929479728) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83418980840616371454885892) (lf 3359103) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105564995961004) (lf 9371954898024021098554) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769431) (lf 720652908609404940) (lf 66526963769431) (lf 66526963769431)) (lf 8121131061)) (node (node (lf 51129237069837) (lf 1116999921246863400) (lf 51129237069837) (lf 51129237069837)) (node (lf 483355) (lf 98415820800014) (lf 483355) (lf 483355)) (node (lf 123710025162911) (lf 1062927584633323534) (lf 123710025162911) (lf 123710025162911)) (lf 141304224719069)) (node (node (lf 4362346521) (lf 1135017070347386952) (lf 4362346521) (lf 4362346521)) (node (lf 1153027620231119024) (lf 127552879132686) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616135) (lf 1071941381092147226) (lf 61029942616135) (lf 61029942616135)) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3539287) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 9371954882630858309662) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 140750776959046) (lf 7449731143) (lf 7449731143)) (node (lf 131407344877742) (lf 127550328799300) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5838725143) (lf 1035935126880305176) (lf 5838725143) (lf 5838725143)) (node (lf 134152768102578) (lf 9150620998433449492552) (lf 134152768102578) (lf 134152768102578)) (node (lf 6376087635) (lf 7305703363693911605260) (lf 6376087635) (lf 6376087635)) (lf 16443416757)) (node (node (lf 121506572230805) (lf 878304193596047406) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362510381) (lf 135801497845808) (lf 4362510381) (lf 4362510381)) (node (lf 70925010329689) (lf 6493974571253223391252) (lf 70925010329689) (lf 70925010329689)) (lf 141304358887615)) (node (node (lf 1008911880453079196) (lf 1117015865977405536) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 130851816718356) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 999887084515262496) (lf 57731273498665) (lf 57731273498665)) (lf 3473689))) (node (node (node (lf 3154370575) (lf 3375461) (lf 3154370575) (lf 3154370575)) (node (lf 7449468943) (lf 8264952087519248678956) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 129757136912476) (lf 1744981) (lf 1744981)) (node (lf 8657936433) (lf 8707863110767084290118) (lf 8657936433) (lf 8657936433))) (node (node (lf 10330573028833030774804) (lf 1026927927893983260) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1466535) (lf 16577200160) (lf 1466535) (lf 1466535)) (node (lf 68725718605853) (lf 1062926485121794060) (lf 68725718605853) (lf 68725718605853)) (lf 141303956283625)) (node (node (lf 86441664369572614550765582) (lf 1008913530995081268) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592303) (lf 135805658841176) (lf 4362592303) (lf 4362592303)) (node (lf 106390194929471083827036192) (lf 1044916484390289428) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 70927023611969)) (node (node (lf 1368103) (lf 7822194189957278826520) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 96767761055776) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915945) (lf 9445723845626832846880) (lf 136904835915945) (lf 136904835915945)) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 1597573) (lf 1597573)) (node (lf 1044936280432255142) (lf 8412490002516081475612) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1679555) (lf 15972810788) (lf 1679555) (lf 1679555)) (node (lf 16846282987) (lf 891809487940780080) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 401455) (lf 9297996781644673400884) (lf 401455) (lf 401455)) (node (lf 122609976631495) (lf 8559928838321111941132) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 999920069864292440) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539944263818) (lf 1144021518340046878) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622761) (lf 15973376110) (lf 12416622761) (lf 12416622761)) (node (lf 9298154428528259072156) (lf 792711602964299790) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16846119099)) (node (node (lf 8191210140627843072142) (lf 1026927930309902400) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8657575985) (lf 140746884644876) (lf 8657575985) (lf 8657575985)) (node (lf 59930162274341) (lf 8191147086930162090010) (lf 59930162274341) (lf 59930162274341)) (lf 1157564759124213952))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 368677) (lf 8265042150715703230492) (lf 368677) (lf 368677)) (node (lf 5167947789) (lf 14898937924) (lf 5167947789) (lf 5167947789)) (node (lf 1135037413930401964) (lf 1062946276331094064) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (node (lf 483379) (lf 9298167925027583557696) (lf 483379) (lf 483379)) (node (lf 53332287332377) (lf 8117288045344570212364) (lf 53332287332377) (lf 53332287332377)) (lf 7852564565)) (node (node (lf 51129505521685) (lf 878300894926897196) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126004372998078618) (lf 1112519960179884058) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 8191246159524894654478) (lf 140202699579551) (lf 140202699579551)) (lf 1153060609606975708)) (node (node (lf 88521357631641) (lf 1026937276360065108) (lf 88521357631641) (lf 88521357631641)) (node (lf 1153027619828400288) (lf 84672327663636) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407277777095) (lf 9445732849527552720922) (lf 131407277777095) (lf 131407277777095)) (lf 3162383))) (node (node (node (lf 1171595) (lf 3244381) (lf 1171595) (lf 1171595)) (node (lf 15839133869) (lf 6862972514117985091624) (lf 15839133869) (lf 15839133869)) (node (lf 7449731087) (lf 15570108496) (lf 7449731087) (lf 7449731087)) (node (lf 8657952877) (lf 129749620555844) (lf 8657952877) (lf 8657952877))) (node (node (lf 10671546515) (lf 878288799225069596) (lf 10671546515) (lf 10671546515)) (node (lf 466983) (lf 9395658764) (lf 466983) (lf 466983)) (node (lf 14967087323) (lf 8191147079233580695564) (lf 14967087323) (lf 14967087323)) (lf 974951)) (node (node (lf 121506840682637) (lf 963877534318641198) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140525) (lf 135805256138820) (lf 8389140525) (lf 8389140525)) (node (lf 53332555800657) (lf 8707583860102396117012) (lf 53332555800657) (lf 53332555800657)) (lf 9445881521099734106334)) (node (node (lf 319523) (lf 1117018065000661092) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 96767358402586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 891800693055733792) (lf 66527500754985) (lf 66527500754985)) (lf 3195163))) (node (node (node (lf 95667109314694) (lf 3424615) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015240155279) (lf 7379535393577343860780) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972254741) (lf 129757271130206) (lf 48933972254741) (lf 48933972254741)) (node (lf 7047094321) (lf 9445795924111591833670) (lf 7047094321) (lf 7047094321))) (node (node (lf 87971199107220) (lf 1144021518205829148) (lf 87971199107220) (lf 87971199107220)) (node (lf 2023615) (lf 2023460) (lf 2023615) (lf 2023615)) (node (lf 105181121531399715726983244) (lf 8191345237617185357836) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 9445854497302812360888)) (node (node (lf 122606352326811) (lf 1135014320561684532) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341883) (lf 1153057310131617900) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474209) (lf 990873288056635412) (lf 141302345474209) (lf 141302345474209)) (lf 8658067521)) (node (node (lf 6912598055) (lf 7379508360984463310872) (lf 6912598055) (lf 6912598055)) (node (lf 57730333745221) (lf 10738139168) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474212521) (lf 96762392346660) (lf 128108474212521) (lf 128108474212521)) (lf 3162411)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 3959808045) (lf 7379508363183486566428) (lf 3959808045) (lf 3959808045)) (node (lf 1925315) (lf 11811815472) (lf 1925315) (lf 1925315)) (node (lf 8389501029) (lf 999895880608284720) (lf 8389501029) (lf 8389501029))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 4362477609) (lf 7896107282434980642868) (lf 4362477609) (lf 4362477609)) (node (lf 1108003719927611542) (lf 666609716033650700) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 8781713156148537688168) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 878304193193394216) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 806241099718197260) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 792711605648752654) (lf 53332690001951) (lf 53332690001951)) (lf 8658067565)) (node (node (lf 2214846489) (lf 1144021520621748288) (lf 2214846489) (lf 2214846489)) (node (lf 106115691323553) (lf 9529753614) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307766132963) (lf 990876586591420442) (lf 130307766132963) (lf 130307766132963)) (lf 3227907))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (node (lf 892973) (lf 9298113862040845713436) (lf 892973) (lf 892973)) (node (lf 15906611405) (lf 17180917828) (lf 15906611405) (lf 15906611405)) (node (lf 8523735147) (lf 8781650074967428808752) (lf 8523735147) (lf 8523735147))) (node (node (lf 7822230220957885309074) (lf 878297595049787416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466531) (lf 9372081002112122585152) (lf 1466531) (lf 1466531)) (node (lf 66526426767385) (lf 792710503452672012) (lf 66526426767385) (lf 66526426767385)) (lf 16712114405)) (node (node (lf 1946329101) (lf 954870334929666092) (lf 1946329101) (lf 1946329101)) (node (lf 4362559517) (lf 1112510064977739808) (lf 4362559517) (lf 4362559517)) (node (lf 1144037465621446814) (lf 1062927584633421838) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 2089087)) (node (node (lf 123705863954585) (lf 1144030866671910996) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 9932668948) (lf 1630403) (lf 1630403)) (node (lf 131407143297191) (lf 792721499911225376) (lf 131407143297191) (lf 131407143297191)) (lf 3178773))) (node (node (node (lf 9887797121271134789636) (lf 3162463) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 129754184654988) (lf 8412616109902717845544) (lf 129754184654988) (lf 129754184654988)) (node (lf 6510223433) (lf 14764703832) (lf 6510223433) (lf 6510223433)) (node (lf 7449944145) (lf 1062977062656868420) (lf 7449944145) (lf 7449944145))) (node (node (lf 14429642887) (lf 878300893853155356) (lf 14429642887) (lf 14429642887)) (node (lf 319511) (lf 12013649934) (lf 319511) (lf 319511)) (node (lf 14967070931) (lf 990868890010025996) (lf 14967070931) (lf 14967070931)) (lf 2023655)) (node (node (lf 990879889489084556) (lf 1116999921649516590) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8389042205) (lf 12013207632) (lf 8389042205) (lf 8389042205)) (node (lf 53332555735073) (lf 792714902841458708) (lf 53332555735073) (lf 53332555735073)) (lf 9408965512754617893054)) (node (node (lf 29140078370853) (lf 1135033563021803622) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035937878814244998) (lf 10335485978) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032777) (lf 1044923081460154400) (lf 8121032777) (lf 8121032777)) (lf 3326235))) (node (node (node (lf 3288457229) (lf 3260781) (lf 3288457229) (lf 3288457229)) (node (lf 131404458745999) (lf 9371810775139363586092) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785941) (lf 130857453863016) (lf 121510330785941) (lf 121510330785941)) (node (lf 13577299093589848621104) (lf 130849266401360) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1269787) (lf 878300893987373086) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 2023492) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715324264476) (lf 9445804899425009385484) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 2056315)) (node (node (lf 122606352326799) (lf 954870335869190202) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575599) (lf 87970325725196) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668512) (lf 1071938082557263892) (lf 140752589668512) (lf 140752589668512)) (lf 141304359002361)) (node (node (lf 15503515811) (lf 7822320290746845429784) (lf 15503515811) (lf 15503515811)) (node (lf 15570903238) (lf 129753110380576) (lf 15570903238) (lf 15570903238)) (node (lf 1049465172316979368) (lf 5369266212) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309867))))) (node (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582308) (lf 9371954879332323426328) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 745549) (lf 13288128548) (lf 745549) (lf 745549)) (node (lf 7449976939) (lf 127550328799268) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288604685) (lf 3457393) (lf 3288604685) (lf 3288604685)) (node (lf 8781505959783715618958) (lf 9150539918246993887276) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269653364884) (lf 5460875833932270125068) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111830139851395718072385586) (lf 1071977664975962192) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426366930962) (lf 954870333990141982) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362543145) (lf 2023504) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 8117234003248553295886) (lf 139103322218653) (lf 139103322218653)) (lf 16980599019)) (node (node (lf 122606218076303) (lf 1116999922454822970) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 9395896332) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 8117288053041151606810) (lf 15504007331) (lf 15504007331)) (lf 141304358772929))) (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 1342130966965370924) (lf 7084387479601361141788) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1679437) (lf 129754184122416) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 891809489148756016) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783081) (lf 9371810782835944980538) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426882133) (lf 8117261023746805940236) (lf 66526426882133) (lf 66526426882133)) (lf 8389599349)) (node (node (lf 1946378261) (lf 1008913530189774888) (lf 1946378261) (lf 1946378261)) (node (lf 1531963) (lf 1112519959240359948) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 8781442890692871716878) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224768221)) (node (node (lf 2214830105) (lf 1026930679290298440) (lf 2214830105) (lf 2214830105)) (node (lf 141300197695649) (lf 9530179598) (lf 141300197695649) (lf 141300197695649)) (node (lf 134156258156770) (lf 999883785980477466) (lf 134156258156770) (lf 134156258156770)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 7315267629) (lf 9371720695450234617886) (lf 7315267629) (lf 7315267629)) (node (lf 7449747535) (lf 127556637229126) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 5906235460) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1677910023) (lf 954870333587488792) (lf 1677910023) (lf 1677910023)) (node (lf 93091568007182266614972436) (lf 8486466154184659615816) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6241869907) (lf 1071933684510392332) (lf 6241869907) (lf 6241869907)) (lf 16980549813)) (node (node (lf 88521223397517) (lf 1135014320024813612) (lf 88521223397517) (lf 88521223397517)) (node (lf 3959791645) (lf 98418102403120) (lf 3959791645) (lf 3959791645)) (node (lf 70925010329693) (lf 6493947549655459119124) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985967)) (node (node (lf 123708011454617) (lf 1144031966183538774) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926090784102505085681668) (lf 122055723565076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 87966299488288) (lf 1908841) (lf 1908841)) (lf 3375385))) (node (node (node (lf 918828892453707914) (lf 3490145) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7449468967) (lf 7084360466799689891884) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 17180917848) (lf 14698602707) (lf 14698602707)) (node (lf 7315726417) (lf 1071965570347958342) (lf 7315726417) (lf 7315726417))) (node (node (lf 84628054252200188107210772) (lf 954870333855924252) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1515671) (lf 12013748250) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 990868890010124300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 113643749955258445950812216)) (node (node (lf 52229017165851) (lf 900827139937992756) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658900736126092673052) (lf 130853897093200) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 70925010214945) (lf 8781442893991406600212) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808577)) (node (node (lf 88255274378863047984037892) (lf 6641530511643681980440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 130852219371546) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608659657) (lf 1062937480238137376) (lf 128108608659657) (lf 128108608659657)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 6641602571436743295004) (lf 128104984289447) (lf 128104984289447)) (node (lf 876611) (lf 14898937892) (lf 876611) (lf 876611)) (node (lf 15906726115) (lf 1153042459476590628) (lf 15906726115) (lf 15906726115))) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 3288719401) (lf 7084387492795500675124) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038939215151174) (lf 639588118269378572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007251) (lf 1062977062656868432) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 1035935127282958366) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639529) (lf 14899634270) (lf 8120639529) (lf 8120639529)) (node (lf 8265136760400524181660) (lf 6493974567954688507918) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 17114816731)) (node (node (lf 8191075032088930599054) (lf 954870336271843392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9371810785588751483038) (lf 127552744914956) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930430971973) (lf 792718201376342042) (lf 59930430971973) (lf 59930430971973)) (lf 141303956119745))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 401453) (lf 9298023790048298139676) (lf 401453) (lf 401453)) (node (lf 5436448781) (lf 655428) (lf 5436448781) (lf 5436448781)) (node (lf 1135037413930598604) (lf 990888681219424304) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 83418980840616371656237060) (lf 3383707) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105564995961000) (lf 9372080998813587701818) (lf 105564995961000) (lf 105564995961000)) (node (lf 53332287348761) (lf 6493974566855176880140) (lf 53332287348761) (lf 53332287348761)) (lf 8389566565)) (node (node (lf 6241361947) (lf 1135014319756378152) (lf 6241361947) (lf 6241361947)) (node (lf 1007675) (lf 98416223453204) (lf 1007675) (lf 1007675)) (node (lf 140202833862815) (lf 1071934784022282254) (lf 140202833862815) (lf 140202833862815)) (lf 141304224653533)) (node (node (lf 6509830169) (lf 1144024269602144328) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620231119008) (lf 129751902421006) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108203214782563847118798886) (lf 1153006175592775706) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260685))) (node (node (node (lf 13356032135) (lf 3211609) (lf 13356032135) (lf 13356032135)) (node (lf 7315234829) (lf 9372080983420424912926) (lf 7315234829) (lf 7315234829)) (node (lf 5302181903) (lf 720976) (lf 5302181903) (lf 5302181903)) (node (lf 139654017663150) (lf 129749620490308) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10671562903) (lf 1116999920173121560) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319124) (lf 9372063005305799114848) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376087579) (lf 792710505600253964) (lf 6376087579) (lf 6376087579)) (lf 9298276040562678857908)) (node (node (lf 121506572230797) (lf 878307492130979886) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362510365) (lf 12013142084) (lf 4362510365) (lf 4362510365)) (node (lf 70925010329681) (lf 720657308803399700) (lf 70925010329681) (lf 70925010329681)) (lf 141304358756543)) (node (node (lf 1008911880453079192) (lf 1135030264486920288) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 56630687899719) (lf 140747421515796) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032807) (lf 1044923081460056096) (lf 8121032807) (lf 8121032807)) (lf 3490073))) (node (node (node (lf 9961593105864873598982) (lf 3391845) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 91277957943850287122137102) (lf 9150395803058917769260) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 46734814781461) (lf 130856648556636) (lf 46734814781461) (lf 46734814781461)) (node (lf 7315529777) (lf 8781650087062056714310) (lf 7315529777) (lf 7315529777))) (node (node (lf 88520954929301) (lf 1035935127148740636) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466519) (lf 417828) (lf 1466519) (lf 1466519)) (node (lf 53332555767885) (lf 1071933684510752780) (lf 53332555767885) (lf 53332555767885)) (lf 136905641238713)) (node (node (lf 88521357615255) (lf 1026927929504596020) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592287) (lf 1112519964609069148) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 1071938082557165588) (lf 141302345490653) (lf 141302345490653)) (lf 8658067577)) (node (node (lf 3154452519) (lf 7895981166252251250712) (lf 3154452519) (lf 3154452519)) (node (lf 57730333745223) (lf 10737975328) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608430249) (lf 9445732852826087604256) (lf 128108608430249) (lf 128108608430249)) (lf 3424553)))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 1138823) (lf 1138823)) (node (lf 127555161366694) (lf 7822203199355556839452) (lf 127555161366694) (lf 127555161366694)) (node (lf 1794253) (lf 17180917796) (lf 1794253) (lf 1794253)) (node (lf 1126030764565946594) (lf 96762392510512) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 9298023803242437673012) (lf 4362477613) (lf 4362477613)) (node (lf 122609976533143) (lf 8707502790911056789516) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 8781650099156684619868) (lf 2056419) (lf 2056419))) (node (node (lf 8043618171440365453450) (lf 878296496611885096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 17181335680) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976408625308) (lf 78070694576142) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9372081034554964132026)) (node (node (lf 8191210140077751713934) (lf 1035935129564659776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575969) (lf 81373390077966) (lf 8657575969) (lf 8657575969)) (node (lf 64328208785445) (lf 8560081968405024210970) (lf 64328208785445) (lf 64328208785445)) (lf 1157564758855778496))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 3020201997) (lf 8412616103305648078876) (lf 3020201997) (lf 3020201997)) (node (lf 7315628109) (lf 15570108484) (lf 7315628109) (lf 7315628109)) (node (lf 1135037413527748780) (lf 1071953475720052784) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136348821) (lf 878287699444989976) (lf 117110136348821) (lf 117110136348821)) (node (lf 417811) (lf 9371954901322555981888) (lf 417811) (lf 417811)) (node (lf 66526426865689) (lf 8560009903114404757516) (lf 66526426865689) (lf 66526426865689)) (lf 7852564533)) (node (node (lf 2214830093) (lf 878304193461829676) (lf 2214830093) (lf 2214830093)) (node (lf 137451504287898) (lf 1112485875721568288) (lf 137451504287898) (lf 137451504287898)) (node (lf 1144037465621479638) (lf 78071231807502) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 1153060609606910172)) (node (node (lf 106113677910173) (lf 1035944475614822484) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 87970862596116) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 9445804907121590779930) (lf 131407277777063) (lf 131407277777063)) (lf 3244303))) (node (node (node (lf 1269899) (lf 3277149) (lf 1269899) (lf 1269899)) (node (lf 129754184654988) (lf 7379481348182792060968) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436465225) (lf 15838576720) (lf 5436465225) (lf 5436465225)) (node (lf 7449976913) (lf 140746079010884) (lf 7449976913) (lf 7449976913))) (node (node (lf 14429642899) (lf 878294296783290396) (lf 14429642899) (lf 14429642899)) (node (lf 466967) (lf 12013633548) (lf 466967) (lf 466967)) (node (lf 14832853203) (lf 8707655913298387664908) (lf 14832853203) (lf 14832853203)) (lf 974935)) (node (node (lf 121506572181645) (lf 1008913530592428078) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140509) (lf 135805524607044) (lf 8389140509) (lf 8389140509)) (node (lf 70925010313305) (lf 8781370836397368541204) (lf 70925010313305) (lf 70925010313305)) (lf 9445881521099734106302)) (node (node (lf 811043) (lf 1135032463510175844) (lf 811043) (lf 811043)) (node (lf 127008023060679) (lf 10335322138) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121032805) (lf 87966836457504) (lf 8121032805) (lf 8121032805)) (lf 3244315))) (node (node (node (lf 95668115988618) (lf 3539303) (lf 95668115988618) (lf 95668115988618)) (node (lf 131404458762415) (lf 8264979109117012951084) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995510293) (lf 130856782774366) (lf 51132995510293) (lf 51132995510293)) (node (lf 8657707057) (lf 120952453791824) (lf 8657707057) (lf 8657707057))) (node (node (lf 101165338640532) (lf 878294296917508126) (lf 101165338640532) (lf 101165338640532)) (node (lf 1368215) (lf 12013928496) (lf 1368215) (lf 1368215)) (node (lf 105180088500219139439820828) (lf 9445732841830971326476) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 1153058410315284664)) (node (node (lf 88521357582479) (lf 1144021519816441908) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341871) (lf 78074720927756) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668572) (lf 999880487445594132) (lf 140752589668572) (lf 140752589668572)) (lf 8658034785)) (node (node (lf 11745435815) (lf 9150395792063801491480) (lf 11745435815) (lf 11745435815)) (node (lf 57730333810761) (lf 120957017227296) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835670185) (lf 990888681219162148) (lf 136904835670185) (lf 136904835670185)) (lf 3195179)))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 7181033507) (lf 7822230220953321111580) (lf 7181033507) (lf 7181033507)) (node (lf 1925339) (lf 11811881008) (lf 1925339) (lf 1925339)) (node (lf 7315693613) (lf 1044931877553078320) (lf 7315693613) (lf 7315693613))) (node (node (lf 29139004497941) (lf 3473785) (lf 29139004497941) (lf 29139004497941)) (node (lf 401449) (lf 8412616116499787612212) (lf 401449) (lf 401449)) (node (lf 1108007568553853078) (lf 8117234002149041668108) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859763) (lf 9445795942803289505896) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 878307491728326696) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 1112485874379390988) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 8117360104038119899150) (lf 69825498701855) (lf 69825498701855)) (lf 8658067549)) (node (node (lf 35736342749209) (lf 954873085252239432) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744817) (lf 96766553096206) (lf 141300197744817) (lf 141300197744817)) (node (lf 134706081112293) (lf 1044919782925172762) (lf 134706081112293) (lf 134706081112293)) (lf 3293443))) (node (node (node (lf 1543626759) (lf 3244363) (lf 1543626759) (lf 1543626759)) (node (lf 7315234829) (lf 9371909845535072895004) (lf 7315234829) (lf 7315234829)) (node (lf 14832738445) (lf 13288210502) (lf 14832738445) (lf 14832738445)) (node (lf 8523735143) (lf 8707908134668730171440) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822230218758660702340) (lf 878300893584719896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466515) (lf 8265096218100487585864) (lf 1466515) (lf 1466515)) (node (lf 103972048137830297584173128) (lf 76970377641996) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 16712114389)) (node (node (lf 51129237020685) (lf 1008900880973979692) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389140539) (lf 1112511164489383968) (lf 8389140539) (lf 8389140539)) (node (lf 1144036915530088606) (lf 1071934784022380558) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023726687)) (node (node (lf 123708011454623) (lf 1008923977362178134) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 108861583835156) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394310) (lf 792721500716531744) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227925))) (node (node (node (lf 95118293049477) (lf 3211615) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 8486403086197690269736) (lf 1433647) (lf 1433647)) (node (lf 663625) (lf 14898937944) (lf 663625) (lf 663625)) (node (lf 8657952849) (lf 1071984262045827140) (lf 8657952849) (lf 8657952849))) (node (node (lf 7895918115861830975622) (lf 878304192388087836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 16577052686) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 1044912086343778316) (lf 16846151899) (lf 16846151899)) (lf 2023639)) (node (node (lf 990878240020267148) (lf 1135014320159031342) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8388976669) (lf 120958292295760) (lf 8388976669) (lf 8388976669)) (node (lf 70925010313249) (lf 792714903646765076) (lf 70925010313249) (lf 70925010313249)) (lf 2105473)) (node (node (lf 55528357437477) (lf 1144040762276560998) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 120956614574106) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121032745) (lf 1062937480238071840) (lf 8121032745) (lf 8121032745)) (lf 3440927))) (node (node (node (lf 5435940877) (lf 3309933) (lf 5435940877) (lf 5435940877)) (node (lf 855780697969049742) (lf 7822320301741961707564) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134705007206549) (lf 140753058660456) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577380159482652917808) (lf 140746079010896) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 32437673631771) (lf 837756401438113822) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543157) (lf 13289021510) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218715) (lf 5682263785514463297550) (lf 139103322218715) (lf 139103322218715)) (lf 8523849851)) (node (node (lf 122608365609119) (lf 963877535123947578) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575583) (lf 9395535884) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652128) (lf 1153002877057892372) (lf 140752589652128) (lf 140752589652128)) (lf 141304359002337)) (node (node (lf 11745419399) (lf 8265042148516679974936) (lf 11745419399) (lf 11745419399)) (node (lf 15570903238) (lf 130852622024736) (lf 15570903238) (lf 15570903238)) (node (lf 9150634525732254580904) (lf 108857020432420) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326251))))))
set_option maxRecDepth 524288 in
private def p30779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac6c34ee78db23b9a7f6c2bb06690cce15d8332893b119423f849d05de1a8c7e383c108493fae02a8073008e15cc3a58fc50a7a13747f4c6df093921d644e88749fcf07340e5831d07593f9612f8224911f223c3434fe3865a3f5e2048fd69fc31c846284fdf803201ca7eec107000e08a2776c0531dd93f6626a8053064e0cb46c281871fb13f6e0908ca49fb3053c08a4fd786c6041475c88129fab110c62b4fd38896314a7e8c32d17b53e8609081331a913e762268443167637847ca8163030e062c6c28f9d1aa2049c7d04fcd8e963f327e7c55909ed3f363ca8791063e0eac0c6827d0a76107c3274ef1819e3bc27e5c1f705013d7636f8f5c8f7f22543df47d38fa63f2645288269ee313547b84f5b8dbe3d6a7e3c6150c261a8a7e2c17d1efd3f0e02a80769f833e6419687fb1f7f1f640824fbd9efa0bec37887989cdf211c73384511cc5211e22384451cdd1f263e488469eff15cc7bf4fbb8ea614ea7dcc74b0c9d3ede3ca853b0f2e1c247dac6bb0e713ece38583329f630f043514faf865a0d8a7d6c31d07553eae1968f9906c61fd445288129f53151c27c4fa786360eb27ccc40b1f313e961c582809f473b7c43c4fa188123d8a7cfcdd30242368a40bc883102d1ece40e87b29f3b1d2c26a843f02ae15bc287853708fa12727cdc0551f12003c0394f99865a089a7cbc4d50a753e5626a874b0ade14ea7c9c6c50e653e4609d84f89f1f015c7c6c0951df13e2e04a84e102253e2621f80551f0f05540314f858dbe1b6c29b4f8388323e062da864c8ddf1bbc35147d991061f627bfc74b0a753df61d083a705f53a5615f82bd005137966f285550ac637a26f2ce950aba37927bdc17d0a71007600e8011088201a27bcc17702f60bea7bbc1f31d4121fe432887e9eeb035c24d4f2f8db60e1c79747598db61d62166c2bb05990b3e15c80b1062e0b3a198c2bb06613dce17382e3032d3dc62b88512908b21142094331870a0cc237bc6d90ded3bae36c8eea9e7b0e041d648ad9e7a22b2760c6d91d813dbe1928ec09edb207c7b5c8af11593da636c83230de93d9e267816b02053d960e283b09ec702440814829914e20a27b0c1031ebf3ae43d54eeb8bee3baa7aec0db1eb7119424e4f598f66207441847b7906e22543db4f57871209fa7aac07f17413d4e03f8e4c9c5738cc71583e51c3d3d460fc85c281e70bcc0794f4f8b3a1a8a794c6d906463ca27a6c6d90be61bd27a5c38b0c99212e36886ab1d6a1ba479e884a9e9305046534ead870e3ab27a3c6db0e0a1d527a2c2b906261b1c1674f3d915e225a444c30f0da23cf23f8c8890fe13ab602b82bb1d593d0e410889b913a226a7a0c6c30e69200e03688029e7f03ac3d288a085a70ae41694f3785763cda79ec20b0dd23cee3f88889113d3ce615c8313059d3c8e403889883270224791418f831e0bcc0c94f1b871a3c6a6c4c32d1b11208e36387348f4f1e9c41147cb913a1f2a79bc37b06613c6e02b805501b63c6a79ac09d01cd223636c86bd1e620b9437a47c991561f223d4c7a9111a1a1a799cf0b0f8d3cc62c185c2900f22ac4034f2f8e221d62405c7a910160b7a796c8210fdf22743f74871915e21c2795c7cb113a2082794c6bb0de9221e44488869e4f2ffc0448b928f9b0c3410580eb0fe222243e64f258e0a1a8a791c07f17353c8660e8f1f98360f9460c47cf8e0a1cd206fc0df05f51e963d287ce9e3b30241f28c049e3714d40cb4f1985761b6c38886a29e2f0ae416642d185720b4278ac2370472335a788cdf9047e32f2787c05500a63c3c78a808b1e213c5602a8053173e3c4e03f8b809e2302145bb4f0f80aa014c5d28f0d970e01f460e4f0b915e212a784c7050ead3c1e11f8c569e0b30fc781c07f17450a165c38b8307ca2e12141c28305e20a12780cefd01513bfe4f984b313d93bf641687c191061f0277dc46509093be626d81128e7705cc0b7811705760ccc34982fa85970ae416547378e761a2c39b4ee985761c2c19b4ee58db21af477445a985760cc22d1c6c50e710ed636c8ee481f7168c34685a881eb03ec17380f487630ed417183b09def1e1c1c087589deb0544779c0530072018a778c31d037603e2777c3a5073e0bea43dc87b105722544154eed887e00e40ab80628df70c7c37d484f9052229c427480384de0b7c401889d10190f761de83dc9dd70c8c37d448986360c840e7448389061a3c244421b8d161a642404217842e0b9410d4ee986461be205ac0b509093b9e19286fa9dcb0c9437c4ee380aa01d2770c6bd0de53b7e45287f49dbb0ee43d58827078e11b402e811b0a293b6e18983ae9db31ebc76bc88310ad3b561dc84330b2a00dc1e44ed38d861a8a3d0c7a10ff93b4630684249d9f00dc1dc83c903d23b3641787e790ca1f9a765c4dd0d453b2639886a29d8f0e2417d47f7914e1fda762c4e108493b0e305826304493b0635d86f69d7f00dc102859303cd3af618e83b2906722944194ebb8fea22943d54eb3871a1c1475947b5914a1ed275cc8a50fa53ade3d687e3912a1f8a433c86910cd3ad623184908ad713c40d5856a9d671b6c297877f0eb13ac636e81f905f53abe1c38ead8e220cd2755c6db0c923aa610085c49d4f17242c0859a9d4b084410782fa9d4701341f04ea18b0216ba371c6d10dc527de17f830913ed) (ReplayFast.packedGroup 6 0x3de40398fc3008e09d417d501180e6011c17d500f8e3213ea806c4650935402e3ec8412a013162c31950078c1a18ca802c4c509ed3f562628fd4a00720cc41350018a4e218c41c4fdb8d8a1cd27decfdb1ff53dfe7bf874b1f793ff63a585369ff70244094810281ab035406c80289ff305cc08b8333103a1a647fbc68b090a14527fac155087e019a7f5c03900c13f8e36484869fb71f4c7504fd983a608921ecc5b507b13f562a184f6801b21143ff800d044a00f412f80789fa713147e6cfc104493f1e42984f69f831ffc4224fbd883e192a7dbc25b05613ece0a288a69f571a647f44f9f84da08927c6c7151f8609d41994f77899604127b0c3a9055d3b7609f802d00b93ad62708f7e9d4311dc1e54ca79d72132c08180090f7522be26588ab8122041a453c0950225229613c8ee2913b03bc07882fa912b09e47e145218a421eea449c04b00f122462da83dc911f012c03948838576329a437c4351db91cee02b873a90d300b47b0484b894e212a432c6d51eed21761168f14816b1b3405a48478daa3a822d7c6d50b5d0f1e1dc83c687970ee41e543c587720f121e4c3b90791123e36b848e89231b5c24847438dae3ad2373c6d10dcd1bae36886ea8dcb1b4437246e98da21ba2249c6d709251b4e36987428e8b1b4c3a247418da61d021e8c3bb07a10f561dd83d4858f0acc16343d387760f4a412c1451f19207615d8fb2893b12742218846812720940494805904a20123f9c8250fe51f4641287d08f4722743d1400d903a003240dc81d10351ffe40e87fe8fd320743f447dd903a1f723e2c81d0f891ee640e87b8901f229c407484990d22122428c8ab111d210e455886e900322bc400481990ca2062420c88310a11e7644a879c906f225441b47bb914a1eea3cdc8a50f3520fe452885c8d0f224c343483d91221a1a209c841082520ee41f8412901f20f4209480d9086104a3ddc83b08250b7e40782de8f47203416f40938f76024a006c7a300191e7e3cf800c8f3b1e74006479b8f3600327bac14700c6105c0894f6f8db23dba7a8c6dd1ea13d362348f749e131b6c7844f3186463d32446c5e511193be636e8f309def1b6c77b4ee180ae3be2754c6d91dc11bee36c86fa822b015c08a411180ae044208bc057022d046602b811887c30ef41f043d9877a0f6203cc05500f13a8e1de8ea28eab1b6c3aa49f7861627da19bc2bb066d1d7636d875c8eaf1b6c3ab411380ae044a235c3bf08d5019e029806680d3014c034406180a6018237cc6d90df11bd636c86f48de71b64379475b8db61d6a2e1c6dd0b85171636e8ea88b831b742e245bf8dba16fa2c4c6dd0b810f7e1de83de87b70ef41ed42bd878216220edc2bd03b501ce02a807280cb014c032406380a6018a24cc6df0931128636f84a089371b7c24d449f8dbe127a772c5f31dc9218e44188629ec304940488f6100b91ff626c87fc9f1b01547c6407180aa05c477c81cd003202641ce83a300e23e6613882fa9ef713542b88f7a9f1709e43264f87873a09dc1574e7580a610fc7c34e738e4213e2737c2931cdb10247e0407580aa012413d80749b0b1b0c39c4b6786260c7405c440583020bea03bc077080a3f4c03b8405187d1ff626b86a2893b39bc225844d1d15101622184450cde39b203bc49d00aa10140be8073008e012403b84590ffa3fac2b98e73089a2d9c7498b691efa19a47488fb70ae63df40e7874f0e920bec7de8489064a1ce434686c31d5217ea3fec17d1f2a3e2a202c405093b39d42218fd50cda316a202c49d08b2101408d8cf51fed101622c822f093a10140b181871b0a0e4c7cf84091f560cb408287db10ca1ff414a8f989f5736943908daa9b0b3fe46c24f9f852a3fd26c2c4091fc636141498fc0880b3f1c7cf8459045e127402a828b0812101403b807304be00647e685410542314462b87211f5613e45ed885909c20464432832710320d8a7e6c05500e6003c00c807704fa1d2c7e6853b082e138426f80631f6a168c0ad83ab063a0c4c05f4fc788b23f1c0438b869f8f11645f94f9f88b23e2e7cf8e72893b015414584d50ade11647fd874b1f2a3f3429b81870e5a1c9c7c5811b093a3e7421f8063002a10927cecf9d026e3f6a7ceccb3025636127c5c56f1ff60a2c7e687191f2a061c0b18459045e3e2c7fe8f9d1fc63f1c5ed4f9d88160a4c1c98fd91f3a089c7ffc7a10fb53ff638c82a11fc60a540438fab19493fee7c584591f3d204616f882510213e7e2268c589f1711642b7828b1ce63e541178fcd02c6061c38c8f9f1f153ed63ca8fb50f2d3f8e7f18d848fab229c3ea4ff99bbe1c846ec4ff79fee04bc09d8d849fef37640908da49feb3eac5ed4ff386360eaa7f8c6030c02160c2e24fef8dda1e627efc3fb0bf93f1e1c98fd11fad127636f84190236143c232849d1f8e3e8459c4f8b9ba6368c1c98fe29ceb3e2c73286771ce93e2e336866f1cd139ce7c58e65088e39ca7c5c6590cde399a67ac05509c2061c67a4d0d877e109267fcd0d025e050467f4d0d9a0e049c6864eaf80ae3e2a6d8c2bb1d5d215e42b8883105933d67ef8112995336c467a812f195136c609581431b613e360b88f8c9f931c3c3ac47f59f921fd26c3c0bf02bd329e7d98512866b0aec1c283349943328409b81210276329a650cd87028604bc6504d87996a)) (q (ReplayFast.packedGroup 6 0x395673d8fef1ca9452e1de842493cf0b144f3513780960f6a7f7c3f118c53d7e18e83ae9e47034c7f44ccd83be07841b340f3863a03cc1d74b4b9e460b1a533c44f226d29860488f66942714bc1c6875a86a70d4c1ac8347151d28465088a5f141e0ce45094a5f94220cf41a18a668bbb177453085cf14bd29ce048802d020e3d7c02e4a658b6a193413f804b09360f82508ca1114ca0d3c5394a7ba296333253cc72d1fdd29c65a58a7b14e20ce453c4b4b969629cc1a28a6696970cfc1a88a649657033442540138026018a58ed14f185d2c6658c8b1c83d7081416281ea963b2d2c595807f16392c6658c807d01162cb258ccb21010a2c62646ccdb010a32328b1c59d0ff9446e06b80289e1b446c692cf131e19335e2dd83e0992f349466b8c97010a33b2692d1631c6a01fc6925163811601f469e5161848a09246fc515f974245760428c18a2b7010c227806ea2b316ec7514f13810a3c4a8abc07d1a51428601a9124959b107c20b862e94c71ab485045e1913622122eec5df0ba62b322e8c5d10bba178453151558dba1b6c3255153809a0f728a8c3eb18c10fbe8a7915107de313a8a8cc3f229f0fb41fb8c40a29b179c77c514b99aa123466851498c0e111c3dd5147898a1114407451780860f52288c511082e145a8a2c70b0669450e76b84fca283045c87b8112a27f20fc413513d8642086289dc1491dc144e6246913780860f4a89ac8af015a0d1427d51338e4213ea7fdc4cb1ff544c62398fd4a25f215c27d481b9036216a896c7dd10b544ae19688450ffe089a894c7ab00b9449e1e3885709ed3fe67fc8112a24b10a41e351238c1208a2763c3071d8d448626290dca12b110484a511f8d161bda31bc6a90dc518c631884190c6d178e1f28c4e897b178c25e88889e5b1c1477bc52b1ded21ae075856d0fa221aa74ac4e1022907ee0148e9503f60bea763c20b1e5a0e6a384c69b0d26080476347078e0e1c2421240f9864a03e288ec3770e81172e2e58846a2372ddc5cf808b1749446613e817b1f85445e1318226a22b1314215880ca22710fc0aa850ea2231ab43744fed86f63fb2887c1c5075d44360258ee2a2171bfc3a051098d161a3c295849b05e61d62883c4a70e85441625986e6859f1b1c1675103818a12dc880c0a301cd0cd60868334a1ff183431a50fd8e0a1d627d4c4c51f5143ee26a8424a1f31d2c32850f1871a1d7286fc14721bd20263f88808a12f425c453459b840e43c42cd50f7870a2072038c14900e143d626a8538a1e7107c31950f190861fb2877c41f0a1d43b60238eeea1d715bc7fe50e98072055c03450e789c243960a588a6a1c70ccc08c50e182aa417a86fc175039543762098ed709e9436e0a28175114d436636c85faa09f18dc3198707209d435e11b81d300ba1e743d650d582fa01ca869c4c5212543460be81cca19f1cbc2ba8513219b107c31750cb84be3f0a440c3a905611fa63f48880a1931cbc28650c7903a04620f3c1d303cd40ee306827900ea40ec31950c582fa2252861c0370b263afc76683c8a18318343274eaf830e3aba85fc6cb1e2d42f68058106a13f00dc84f50bb9d9a079a85cc203055540fe226903ea16f3e640c5c18b00e542d62c186a2a16700dc2ca83caa16318243dd50af8072052c03150ad8c12203a855c74b0c95429621890a5078d42a621f814f00c5429e2188477203e429642b9004a1471c6c2af84fca1430c14372509fa04e3b3475f50678fea0f22203c091006a419c84687bd080e3ae4081509d88660f1a84dc5130a1e1b1438386a2a133024483a47118e220e1c3ab5097870a045a80fc035203d42561288064a1273b5c2094fcf88e23f3a437cedf10dd213e06d849e89830f1c42784c0a123133c847c4510f753e660398f991dc5423623a90671dfa0f1a829d05300b91f163e2885aa1170e0c19950899242176c4d5427b84f609f417d508788fa4142842c18b031a0bea7ccc3891f31420e2348fe8a103058c03950058a92401283fc14d20fb025408b507b884a045c3898332a0f3025c83bc49508d541d60b384cf020541ce30582249093011c02482fa880b0614202483d822e061440e44d189a2134c23d8849107941c608c906f870e1c44199484d90161fac105481190222132836c3bd1da1419e23a9066a0d7013c17d5069812202a2833c0e30151419621e873108fe1452831c60d1d8b015c7625035a06a1a8a830c7a10f3d417e220825100cd0f7e2dc83dea0bb08dc02e50378d8240da82dc16b10d1220e4418116a0b302e436680baa0af1c2c19a50558aea144a829cf5907914146308904f8c1e1a8a826c0b901761b3478b504b8d960b4a824c83710a9411e24683d2a08b08dc7cfc60b03a63e7a764c43d084a144c3088ec8a0871ff4351861108494106407885ea07f182c407503d8b121a7424d503b9df2193281cc60d1f0140de18c86f6a06b025c23540c389160f4a05ec0c3002202f2819c4e30d4540c644a827900ea05ec0bb8f791d4a0e8c157502f90e6210c2cd502d887a18bc686c7310e521ff468686a29f6705c47d9502b870620727b1c1251ec5407e218901ea05311d41e3502787d24082812c43d20471cbc31750218b260f2280fc477078d40763cc879720371c143ae5019870e1c443ae4f4f8b3e3d3a80bc5830b1140563be8734a027) (ReplayFast.packedGroup 6 0x4a2e26d85149bab0f941f892791c4e02346ea528988e242ca943c87f0c454a160b384cf0a4d4a0e267900b21314a0609a84772009045626d8114a4f349e41f1804b07ba16e48c8920b911e482c886527fa086097c886527ba4f649f662a83e9187d49ee1f983e5188d49e692583f324f20234612521f887e487a93ccbf307e62fea913c60d244d46a626d91a8a0ff136c83f527784ea3f0c1bf82aca4eb04dc0a18dd8a4e70584919815ca4e33b6402e418b808e062a937c019023149b636d86df02fa14fa935c417083e18d2809d01305ee49a60248f98a4cf012c44781771f31499636e86df00960f82931c171022949860a1813d1aa53fde095813d1769026e0b8882509b6052477081150032026c92d8333103a3fda92fc13d08ea497602e8f59078d487621a803102560cb490e805ca4b709d40bd8078a4b3132c2628be08fa7407c3e98ffa9d2f111c2228e9696d7111c2218c4a96670e8c10882b096632ccc23b847116612cce599847516d5495e22184451889036613c92372232183432780d9055a1a6c1d48758a4ab407c7ac8edca4a72ffc32f8c00a4a30f945f84def8a8a156c6f7524f8b2641ce0e990baa087074c83948a7887a410a41ec095107a229a926c4cf0f75492e62783f518a949266298c59211f1314305908ea48f132c2628da6a48b133c0b38104a4870afc15d81169d3315442b38e98a48301cc0c08f9890031fac400826ea47f050c02e523d830e01ca91dc14902e246cc7705239907e1492819c4e5206546a602a8f8f029a46a291bc17d1f8548d67f4853ea467025408c523186f62072917c68b0d2e1692808cf792021036613c860d1f16229432782ab055a3f0c06c838d06363ac2916c6df01b60bea86cc6dd21b148ae2fa82b0a4530c4c8e552278b6a3e2a907c2ab055a0c6c10c520d8d861692850c475214146b60678f98a17700dc85d41eb806607aa86bc02f21ad3ef601a8fbca11b00d48464a5f845e46b21a9c35314bd416e267905a94e7049453950cf887a433a881c303220544562229114880f047420351e5806a483a8d7c43324193f562188fd482df132c0b751518ae646ba89cc76f23c91036005840ca21f113c89c45e387da45422eec3e70bc517462e885dca20b0c4c88750278d56441215bc037204d024e15b80929d4300d4750514986fe4522076c4a301d9211e2e488468a2f113c28b51cf86ea473a8c7c6ad231d42ce21990b2a2230c1488840f981a603e276ec4391db93ad60ba8eb4915f04a445748658b9a2192874c43f21d148963c48f6ea447034c7ad4f4d8dbe3d32798c6bd1e6148863058228a43f136c8a5521d8f62182c8ca521b89b60524289521990f2188a90bc4c50a4d45f623883e722f9485636585a09e973d2c32552138b3e1a8a908c5710a1d483e15b82b308ee02b27c7c14d1f1d429e09a90a69ec73d8c23a87d7105645f2906c4752165482e1c48280a4130c9437b520789963f3e2188fcea40b11cc27b52038fc61fe27eac4711fa9480627f8424a3ff3a9415851fd898a13e27d8c3bf1f61420601e9080a0f7004400a8ee1030a41ea84cc11d213147ee05289f4a3f3052c7575069823a41a285cc25f217147de1dd84c508961eea86dc4e121b542ee85d83c8a3eb045408c809502c147ce2328498a3e31314847514983763d7a034c44100d142f6196860b217939ce2a2914910a639ca823c09502211476225904681db1474076484783ea190442351ef8d52176c8f6c30f0dc947ae18785df0dd547a631c8740a39b0dd48e651e781b6065a8f2c6a70bbe1b928f1c31323c31b1c78b51df8f160c7c76051dd897641ae356906aa3b7141c39b51d98c861dac381911ca3af015c029832d16f5475637f86d2a3a70e0c32742278d761f3a083cedf1d72089c1118411000e041a8e8c309116a1e9c1cd4f2b9e56039275bceb703d1473e38186d2a39b1c0c28f86d2a3931b048e451cb86fe0eba168c31905a1472618c86f8a38f0c643608f169e731b3405b8f38a38b3dac3f551c3847e470621d805ca37f074c76751bd8d8e0b428ddc07f174d46e61de83bf1e4546de18f87851e7946d60b88f752367006403951b18d7e0ed28d7c74f02fe14ea8d6c4cb065a05bc7ff91169d87074c76151ab89960cb40b7800722fd46a60c2809520f5445e3059116a34f1c9c35151a582c63f0a8d1c17d1f35468618b82ca9ba302346e851478856451a0cfc101033e0d828cfc41d0051467613c910ca337160c2df51998f424112207c0e10a82073a206c40d0012103c0b7832d232f1f6c8cac7a1045105be196812f020d026604c816f0225464e18a82caa323012c44850f3882e43ca8c7c305058d463662b918b81062eba8c4c60d087a43ec7e48424a30f182411e832d082620343ec87a1020e46160039122a307132c0918102a30304ec2a48e73898a10dc739517f9d723b7c082822302c6432a8bec43500620f1a8bdc3c710ae13d28bcc37d050145de03981cf008e01247be517581b6126a8b9c171111d11ae2708495013611aa8b8c17d111d45be42a910190560f12864c4d50ade432216bc303220103b6066874281cb03b416b80e4a0d70c1437343df809e0f7a026c04d20d545b6103916b9e761ba223dc46308f545a61c08f5ea2cf0dfc0c882e7075d45962ed88889cab395462b83f11871))) (q (q (ReplayFast.packedGroup 6 0x4b8c02e531998123b7c82253178b2a00c421a83b9262e4c348595317905e209c418887f0f761ecc31184ed00b94c568cc882ea5cb15cc2ba8c5918a64b946285313a08a316292fc23f26260f8c5838b03253246d62da925f22a646d47525313806230242ca8ed5105e1f9c3d086091fb2079c12f82031ec14c465d28d3780fe34cc03f8d37040610d45ce824d257134de1d4807f173a3b5441782af0f424aaa699c3f1174d34c66998d3707ce34c2699c3f107ca34ca987c81d20de1e52986c471189d4c2e0188435247e45f2984c7190c124b9a91fc8310f6648fa983c5951daa20bc3f387a125560abc945c20303cd497e2da88910c02454c02786f105f646d613b874d0ca1439630186010b06169a12bc32d0256041c8944247979a11dc6374125829a4a2a030c247184e091c60f8061047e497c12b91b5048e01841f8843500622eec8509255106230843d9923b024a017212bc061047e018412391b5257e0fc421a803100b2300c76a8657105e209c4188c290f4220cc3d9805d0236439457c8af7223201d444e901118360fec12b800f007a3dfc28e930684af306c57c807515ee446480882e721aa308c24f8257091a2a02983c17d1845497e8da8061048e4afa8dac247183939be21a803124bd091e1238c57048e302494d91b51daa39bc41751b587c646d28fec54923f94c16193907ea6070cb408353018896209a268c4cb09a104560a48114a26711dc2629132a4c7052426d9262a49b133c5ed444b8896493297fc08717e5399e7338e90a5fb19643348e90a5f70ae405f4e078b2a163c7034e6787d2399a97cc6c30b4d04960928bd4a57f02245f647c9865a04ac082447b81ce1f2423d521786260bea905c5932175091e045806180c2091c9058e5518b2196460e520b848e0f8c03091b5a532012c448924a9f7b132c7de4dd5a21a08049054247848e01846ea92f917b63f5e90b91b4848f375497c8247001e00e403080731782058c3e98c511f1309547fa424780c2375497c8247111e4bec7c48c1d08660ee403b929f18a139be6048037257d091e6ea92fb25f2018460e817d02c610cc7c483b9048e314c62884cf025e1c8419691871cde3f5a97dc06118ad40a601a9028812f025c2404fbb8ae213547dd52f980c22e1a97bc0071f99192632485fa80c301841f88c1f0cde3952976c527225a3fea96fd01f10ae149a96ac163111d485e007817100e53dfe039801901720c4c0e44527899611dc09484f680c3375497680610a4e4b7c337852780c232043318c2680c301846138527001e3b8c601825f2549149e60f91b51f122f5461084cb0aaa11c47bf804b1836110c21483b90a4d3dfe238855508520ee486a8c23088a149e30487bb21ba209c30e83c480c319bc6318061001e00e486a8073179631d40b18171214211142a58be5104e133c41f92d50a4d01866318f891efe31d4030803d00964bdc62488350a3901867bf8c75088a318c7c48c6d0aaa01cc0b1806110be485c96ac48b25aa12346244f7f9f1205f48b890d5189200f422192f7106a0f542d586771efe320a97bcc6318da11c44149125006e304a29ec6df0db614f297ac2630c16074c7e640619052407c5e5803902a2095403052f3885241ce2c9822d20e54bc61f88b88a5db4bb45c052ef8e4204bc27c52ed8cde2e42975c7811e1144ee0b8913aa5c7046c97152e98996461a950c37d075941068f080bc9bab375482092a0a5cf10cc1e4887b90f6188a27ac72109e94b9630391f0a5c71c6428852e18bce0f82407c607089a203a834c47520d14a8662b8c1d254200dc60452938c124a4a96dc853258f3ae40b752a1a5423022961c3810eb5206e40d8366a083375496192c725b6410496fc657185146ae09791aaa0834b6c963904118063b5441787a121cb4aac8865041a58e410496d44c1891a1302820cbed1836110c21483b90c12307c1fd85630cd630ac8728c23091a13048208bbb17aa3bb40a58c210af228d609d8a34a1cb307c3048bed07724b7c610847125c2439494952e1983e2fb45dd848301ea038c4fe52df89aa3bb42b78ffd1776122c2605143a28620b2872c4c325be308426590e4a5bf015421f81571d5e2f54196812111ca28a421292dd8e260cda872d0e517a94b6e9638c26a5b3059c96bc4cf0a514b561ed92d387c216d420152d18b7a0f82967c121065a4912966c40307b94b2e0b18528a58f023496352c98a8a2fe2963c66f17f94b162da83e0a1cb061c872507d829641f2817c581205e16ba961cb81011a2df2960c3bd07f14a869508ed4a573074c95c52bf8b2a090a95ec187111d410626790412509130607184c0a577024408e908ca307000475c9182a573165485d52b786fe0eaa95ac74b0ade1e5a959cf3b0dc938a622184451c51130601a847509814ac612a8064a55f00dc81052ad865a29d2955c25f25454aa6002851ca54f033c17d52a59daa20bc3d092a38c1208e47ec52a18b2a090c417529f89964a760979186a4f3199c32b8e409d3b198c33a8e9c9bcb15446f242438486182493c51b3830e46cc08c529b8cb2316293cc7a10fce079c1478fd89bab49e46ea92998bba30fa94bc60903ce1fa63f48622a52b1efc40a52938e424372948d0932301434e8699180a51f47dc42991809f8f47dc2628549026a11dc7e3528d829e) (ReplayFast.packedGroup 6 0x16cc1eb8b030e52108420f902c8e5310f483285150e5240d291fc07f097d1026204840b1fb948460e9921c897f12fc5d64d0b89aa054c90844bf897e2e9a56fc4350062050c9388a818e3e3ea2420c43d20fe3e3c1c288409473059c685484186662074308862e897f4cac983823b173612fc21a8031175211c439dd23f078d12fe5d28153086a00c456f8add0e760f1c413882d106220cc42087b300ba28e41fd8f0508862a042ce859f0ffa04ac5cc90db20fe3e3c04c8bab070a152c2468ea5097e4cd41e84a8182a610f48678bb30256197c5cc8bb120fe3e3c3068385103a18ba51cc43d02562e6402b90db20fe136c8368bb12032197c5d983a90e5e15d43ca473b95ba2b7c0a9843d086a00c4236933907f63c14221873b0b1616742cf83c90ffa20c428785150f6615c4314805d175604ac2468b991502026424f473b88da054c21a80311f6e180c2fc820f042216ac39d8b990256017451c87ab094e20cc1e8533995ba2b7c0a9843d086a00c499c858b0b3a167c1e487fd1062143c3d9857500ba2ecc095865f17322ec402b906ca673054c21e8fb7219e2ecc99d85fb041e08445ce81d30e762e6490e8bb10c1a4ce4803473b82a6025439d533b8b6a197c5d853398b6a1934866c2a30bf53ede0a990cf087a4ce40788f6f219a3eda99cd1c701794cde20f85149a83111c6a053358b561b8430053338792400c88753118e3e13f2983c11f26224c1a998c095028a02e2997c2010bf54cb611b8beaa65702245d253298e4a1a8a993c07f17e54c6611b92aaa62301fc62b5309846e2e72983c11f175d4c1641985ab260300f41ea52fb8702193a919c27324654ae615f92faa4bf1b7436c8600a46709dc17d51ada35a01ca90bc13902622f1287bcea505553ede76086f70d7e1452092cf8f20fe43dc0924e07830e48ca54fc2b9242d047e54f817b17e608fc08f8c0896e74c145ed411f806210d476a882f10621e843d9805d023e04e40988bdb18a22f0483f832703a6448a5b8c25f20852a7e0448a9f047e05ec21a8b7116e6080c95c8bea96e709e430c805926212dc60bd865717fd2d0e1969123000e0402558c789206d2a7e5588a9e962f02246004af580fe2eca558c17b03252a7e0bd87f5974a199603d8bf28a2301fc5ce417b8a2205ec8868c410cc905ee0bd86650d37497c925417b8a22097c332861900621a6c101823f0fea2a7c5a1817a953f1654951920303cd1fd613c861902f6195c58a417b87c60844138817b111e310234dc51104ea09c433283e30c321a6c620917124ca223c89b817709361a3c35090e50de2404234dc66515ea117c62d46658d3614443fa889502e209e491b910d0cca0ea411f8031086a0ee43049307153e381c6c68dff1c0a4c041e44a9f8cce3042332c51115ea1fd411f869b04f244341fe88a5001e006403a88950c3200c421a80fb18ce0f2441887b300ba19941578ab104320c541a78a9e8ccb046c7db8b710cce199234dc5110fea08fc13c910d00ea225430c80310d360ea47b0821116e64c1c578469b8a221fd413c923722322bd434d86150eb2194436e8b1720612dce1fd817a8feb1fd411f8af5006232141d4930718292dc61d483a316e22dcc7bc47f58fea186402c93090752096c156417b82f605dc7bc8eb10d121a5436c85a70bf14c2657a865718b54a661fd8600a253423c0a19128a52f095c573528b87f63fc23fac25f047e1fd432b8c088feb3b543fa904295eb19ac57a9318a4bf0fcc1f88c60a2db0c3c8b6504d8b2a4b9a57acaf507c614448269109a3223102826caf50caa3d6662c83f118c931062ee929907e23102708c3f118bd1a6e13c92372232455434d864e95eb08fc288861900620164708827915ea165476a882f0fce096c7ac4fb7874606ec8264f59a5160aaa34dd0310d361d6257acaf515e240c2708c6550cd63162633c5950b1e384243fcc6707ce313238dc4351dba3d647504511a6121444925925e8a23497c99393091812165411f83e30a2200c421a8c5b2532182438d87b110fe1c74311471b8b6a454c1ec8b0318b62c1c30c805900ba046c38d8fb704063a942f99297073a09dc7a587750ee61dbc3288613156644242d34fb79f6e224238dc5b522a62c0c62d8b070bfa17e410182111d4a1bdc760929704ee3d2c35f871b1f06107c28a8c50a64f4c2462c93090a22195462d5325905a1f0405745ff8b4e17fa991c07f17594c861f891baa63f013424b83e0a63b12dc374531b80fe3152332c13d0cca35fa98cc66518a94c5e36d8650a62b16542c78c109f6f3e1c7db83a300991cee26d873b1f1d4aae03f8c08a4bf08fc288925f00fe316c60485950062182438e92e6a4bf1444018925f1a2e165476a882f0fce1e8402c8d172516345c30c92ab2623096c155530980fe144492fc66b176534de36c86db0f2d144669b925f18aa14441fa8c4ea5cb4b940e84511a4be34dc62a8511047e163c0188435236348fc1e44511847e31542c78031086a0f2441887b307520174628811b0aea074498491b10a214b9606781cca5c714440e891b1a3621e62944c667175935ce23884771ae5497e69b9311047e497c21a83b918124b8c2ba92e5189e31444139288a5c7497c62c8c09262a42cc604925f18b2181c22a931718a21654018843508da4c6443c87ab0c46)) (q (ReplayFast.packedGroup 6 0x22a409a855d08ee449c09a901f105a1f048f284c70822209c419882f0f42429c23b81d314ee00d422682670c8209ac1ea83d10006011436b908d015a0b0c24848a993ea023c2608ffb07ca15444548c6c94ef08d411248a9846a27d4128808f07ca0f3431c8ccd058a0fec53445518852304c606844104a21574853806525be303c007923d17a5130604784c107d60f9461844c193ea10fc04784c1085210b490b8551177913464548116898327d404784c117722ef411a860b15c22b9421f844d077600dc32b8bcb04a2019c0a78bb5065a465c3fc87a1105620341e491250b16165c2c6863109a23ba4283856314ed13064fa843f1ff613042a8921780ce33d61288c388aa3046c0a78bd7099a3012260cffb13ea10fc047921700ce08ac1288c130266130417e8be4898333d463a85510982318a90bc9f51ff6023c0a783cd0c72333490b814f2492197c08d82c508c213345f28be917c2094411a856f14d949262a884c117ba11341dd92830c7a381a90bcbd32576302a84cc65717f9401632b8c389ff7195c047486f83a621ba047c08f18113f8693e8c2e878f4c941e343cb87961eb27e3c65d171d2dce27081870a7127fe0448bee93eb3f1c0478fe116e627d41e680f507f60f942148b791712158c07184c10cbe11d44ff8b8d172a27f42b784829fc32df45b9c08916e62fd27e3cc0917d602245bf4eaf8e5e18c2703c1672132133c99a4ccd85a61b2c8e382d305960c542fd868d05ca17025b9c3eb085e00bc2269041265a01743d887ab0f4220cc8cb9043065a2f4432083d507a200f42468b05a47a2fe2580c1d32546448c12f832724de01e24facc2f17de1ea60448b82811f27d461787a9011d22a6193919690df0244196879d0ff2465a41ec2351fc11ea622683bb17e6315c22082510c16019c032800f00722f043d48c5108623f1c629923d00e62f6c0b18ffa8f53046c0a78bdb099b08d417ec2c501220cb48cb819f8ff21fec3df87d9102e067c942408f985e023c17e84cc8e47061c9398eae899b2e1c5f98c51027210d482e87b10f561e841248435089a0eec31c92490c1648448cb87bb17b60c9c2618e06865f136c83f814d064e20f4437919685fb023c6178bf3170e10d409b824920ba1ec43d0921116e6465a047cc2f05fa00dc5e08b8718a210d423b8c51170e2fcc90b8bc102c20b1482e87ad0f5e1efc76b80ad200a023c0488c5317b613840c3811285fb30bc4fa8bc1170e10d45f98131006e11341dd824920ba1ec43d587ad0fce1e8440c882b056e182c0e9921d232e410c3dd8d0b17b60c9c197825f04ce165c2c682c503ca080c2618b01160a13a414582af23660e446298ccd099a1ea43f588a904161c8c7e182fd0ebe472a85cc1d30fce1e840f290b920854d2e262860b089a0eec7e6825f1dc527d64fa8c089fc30cb48cb49f5985e165401b89f50c0e0f34620934b1dda092c7f092e6a6970f34620811f170d41ee21f80552152136c0a7907a9ff7132c8058ffa93eb27d45f95347861e081a501c72109f927d69a389f5189e2f041e683fb0866177407a80e3006a40a423a92bb105a27f43e08483170e04cc4f480af029e0b146c649f59c8e177407a83cd13e927ee847885323f927e636382d293eb37f46b483fb01c60b144fa82d305960c4c34586c705c627ec1998a03067e27e29a4c3e717e94d1e2ee811f185d17769a385dd18614d1e1f38c2e9db304fc76e8ed922614a46262860925214d16095905d805e41729a1cfff115520461628aa085870b0c408463b8c760f429a0c09125094cfe2ec81e4a67b24d40f08942a50b00cc09982c5014d465e0e992209d6f133c093832d03a6182c11a91971155342e09e82c51d6e0172081c48d02ce4a14267812110be21843ea88371a16040a99dd23d02b52d0e11e8b429ce3024485e4e679cce0f941f98e708d2b1a542d253398782105420e8635241a18ca99ac7d510be14a2833c03720ce410a1e5c82b07954cae16281e8a63710a42188ce6a6330b147674d4b8256050c6a55313858a46fa986c52d09354c2675d90428bff1b6436e86890d2a17fa74cc55d1d314b5e2af8e80a47f04640af5041826e04f45db50358d3a16927dbc101020a001c293c4110451103e0368f768153407c4168ed70f8211dc3e980910a4e058c20780a89e0b01fc03d8d509a17000c28e41fb83f607fc17d44bf897e342c7828bc11cde313a782c07f172e39bc5d34d0ba6324c2239dc2e50e7513fe03f807b1bb912fe27f931b097d2a2e25b84b515151ff66eb930b1bb11f268228be68e770b8c14444ff89fe08ec91f8c51261a10d4018873a8e531aec39a4665812a051408b44ff897e13fc03f866489ff08ec98384bf087a10d401884ff0b1616742cf83c9105e209c41887a110661ecc03f8b03160e30243fe8fb7189e015c86d8c53221e3c14836931289ff054c11d9307097e10d40188841247e3edc3d6882b078e11b4394820f042240d415182a909fe2c0c5838d0a89ff3edc3d58eb9087a107c261862f09fe07345ed81630f91342e21e8031086a3edc3d6882b078e11b468587ab107e054c28785150a823ba4820889d037a0e3c6298bdb0e7a114c0b592d6a06b210421e815321e618c42878ee9208247840e38a109f6f10d4018805d02562f6a394d0d902a63edc2fd860307f6) (ReplayFast.packedGroup 6 0x2acc3b58ace98c31da43bd8aba962b1de43bb8763156d034606780d100e52c467168cd100fe3472587c60f05792c2e26a8ffd1eba3e5257fcee3071201ca571c43d0e5e43fa56ec6bf0ded2a4e3ee87ff1fb916ce1bd8716857f11b4056416f8b6601fc56e85b301162bdc57d85b3006210a40068af1046e074c0b78ae3057e4a5c573812b065a4d1412f87ab246e2c3c267917e9523012c1ee4a6b801e22922d9c5b315ad103e20788268b672bec0068a93152202142d98a930d221a842438b1115c60ae457b8af114d62c2a548c6a10d22003454985b3090e2a4457d4a6b84a208d4162847714d52a4615d82b915c62b745788b0b1fae0b1423b8ae7065a2a422d9c00d05760ae42d9815515e22b8c57382c5065a049c50c4a9380723bb40a88aea857f0aec15f8171028a04420b7c02d085e00340b7856315ce4a5c196825f14e648dc2678b0e82df00b4217800d16163b743d58eb902de2b9c5498171161e22544478b1515fe0eec24b416f961602440b74b098122074c3ce87d702dd103e75c840f020d2bae34886a105720afc24080c09527138415d82bf15252b96419851695c312142864ad9840a41ca56ac4411de9158e0a485629557183421e90fa952705d408c469f8c52169a006caeb011a003456e808315d508963f181e4801b2bdc549869f15d62c4484a844104a22bc4007803900ce229457d8ae30236003458a8429221a097c30581d3057608d417e822515ce1fec2cb85b31dae2c3c9408b0a95272bac0448ad68d3f2bc457d85950d3e1a4430c85a70472182415d82b915562c2c2d98eed15ce2b8c19682c515252aae57d8595006e1c844fa92e694f341848914a699d9e20bc3d08345224529160e98033265528be162823514d1280e1968a4493eb2bec1f88b088f5310f4836472387e24aea006cb15001a2bfa343c2790c1a19322d9c14f0ac5165e27091b28b1b28bc1a28a268ac7136c9214551806210d411d805d243a1eac00392c689a302ec18b80c0892f08ec894443b887210d4724432f887a413c398863084cf167c453410382060fc41fb8c36820730c41f98c6081f330d41f98c728013195c0478c3f04ce2e1c0048c2f049e04dc21d8b030096499408f8031065e0f8c02e913707ba1ebc6278497092a16cc2dc8ed70caa316c77780f918a211c42ac847c81f315bc53c91a702050026629824f026e10ec3038619185e0ee408f803107c601743d5800923e2194c5ed8c5101f23152004ceb92122002483a447d8276280a081c7990f2a1bc43a782fa81f33e3c0c0907f057606149328ea5029a012c89b83dd093616e4347847d0206439407c8319017913268068514898f16142c443d39d12152474642678cae099a197d24b023d099e5e08b87185e302413387ad105646bc6274267826200b48e14103880a0bec13a8078811f099c006808f0072425484c8bf2819715545fa408f801a023c5fe8b7d17e610bc133844d07760f345f7925117d64cb40658b7d00622fdc0a1805d0f621e843d5860b242244a48cb87bb17a22fe419384c30e45032e018843d24220cbc5e8408f801a2df45f983cd17de494408f400d801a099c0478039212a3bb422683bb0cae30e463684290276032c11a8c12819700e484a860b1dda31b40658be509960cb442290bd0ffe001c91040cb807242543058eed18da47e404a814b18ea3bcc88a8c13082e1e84268400d8aa20f34006828501120f340068093988230ba006c10313ea1ea408189f50112158c08189f51716157409d8b7f03a600dc5c589f50852099c04e844d01262b842c583c920ce209c320883326020032049c1d30c1600dc5c58ad915aa10a422683bb0406083c10890bb0b2e1634555883515ca00f41ea83d30c823f3411284c70992132c3fc86870f3a032c0494ae58c162b5c56d844d0776003485b86411fa62e32555c60b17162b5c56d83bb0fee40fc8a38aab2442130c2658b8d00320c9c5bd908524e6045a570c65f172a182c56b8adb089a0f347ef85ab001a00f4024804707aa3bbc41a82af0fee3f92006c44d07762aac41a885f07aa000c0068b8d247a2dec26590bc801b182c22683bb098a3f34006864325952aae30583bb207e451c2658b8d247a2dea4facb8718a230bc11d930b189d154604780891f8d040e04783cd0aa2023c08180890ac708d45bf4103811e022404781030cbe2e52081c267011e27d45c183cd16fe00dc214844d07f62e242b181030b160f2441787a1232e0c9c196907f16f5040e397843d108218bc96e8b7b065a040c555856f171929de2cf916293eb195c0448b9091530f9408f455181120a12266c2351fb113060b18f76892310d498d426b899e402c922426793ea023c1338ffb17fa09445f783e508522fac5db803303a618e416282351d9e162c85c863124a620bc397901f17ed099e04789f504ce3fec13584910cba30da248c4910cba2f22248c3e50cba10a42488c7b08820194033800f098231ac2ae90a725be31cc91e8be28983046c0a784cd17c51246115825118f60b0e2c9931284d719746084267811e27d42608ffb04ce3014619842b19ea30e422081d3242e0194007933b186a08d49a542679ff6130404789f50852099c5e58bb9088209440328067001e08d40e98bc52696056c91e8bc684cf023c1f284291ff613044fa80350aa2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f1a075c0c901d5124e086833085a31b0416840dd81ba446a074c0c908c6028c2498f3301d118f63868f470c6918ee11a919688171234208840b0a9618ec431863d0a4918ee1f5848d081620e431d4afb93ea2bea9b0c16f169d4d7e2d2862e9e0b140424049f593ea3c129aec60b089a2112578c23d14d127d65818af1047a27d4534524f8832018a534c1d30b2a18242198ed514d241328d3c237249d400e80191a6957b2ae45698abca6b706fc0394b6182de2d82966c04b25994d662b8817d1f2d4d5e3f988a323d93f26590808716713c160b78b028d431a841f04ad795ee2c0c0458ad69a0314c47e44b378c9a1d5a58fcb37163d321e6438c9b1e0a3402643d357190e020c64e53579e0a022468253558e2e3ec29a9c4150c6a169a973c19325cd4d460308f0c969b022c5ca4b37969a2cdc0458b3a963b485c93d8b1c9b97023466d4ca38252328a098d3511ad604c46e55351827204fc6a750e5837601ca864d0c921ca3072788cf111841467e0ef8c109e23022c6284b4d810e02245a644238846467a119c2331e214d3e1188f10964705ac8944b1f96362c7c0468b22a4d30be4934534d993e35d40458d629a1f0224045807f1a1d4d2e0248072a677227c3f8820a91c7238c4728028a66f190c88e533596fa43948648dbe8b0f18742c3867a9b87177c8f64d139b86344c04080851bb9344e69d808d1a25370e6e18d23010638ca996c0631e194cae220862e99ff4cac9968cff266a02146ba533599fe049c0428da4a65b358c0938d92a6574ca467f8085028204bc6a35329828204bc6a4532597520214628531b97b602145cc5313882e14ea980c07304fd0ffe1f083fea5a308ec12b4a9f83760dfc0c841ff86fa07fc54f4b3d809e4b421ffc5fb07fd13fe97f84ff16794bfe68984ff196d360e09b812b1b054bf697a8b8b025e2dea97ac14325e9143e20a841b0a1d4bd60958bdea2d707bc8b647f583de4d1c18786ab22d5064e0c987f4a5db023c5f852e796ee2e1c0418b7ca5bf106499b52cb82061a6c7264f498db21b6c3c84d4b86fa1b741008a9e9933352c7a48c99025e327a7a4c1271e91352e09e8d4aa57f16f41fe52bb877a171c1ff83ef134e17244d45089877a171c1fe83ef2112269a59ec08319d52c9659e8b1b02762c9259ec143026e2cf295bc37b0665455e3858fec9923334c0428c90991b4a5c646808b22ad4a5e6658e1700fe3462942d2831c46195c70b52838cde196472843d787ae3fa251ec721028211dc51e504987ce3f54824851ca14710dc851528188ee449a754cf4b21f9333621a83c8815310c405446f38de63aa435d862e902b183421f814f09b6094400e91410c690d8635485d70dc908960e9832d199a0d84146822510291c363868754a4fb18248ca43cb8b2a0f2a847c3b90862423a8d8c03123610a1e0fb82869da3015476840a9825202a2877c41921dd3bce34586991de61212828d27d20a21cac2cf8630a4fb18cc31a859f0b3a4ca2887d10f20063b526cfc32d1b3d213e296884ea4f31a7434b84e69f4718240e986231f4608a293bc3f525cd49be218847122de13f2826c037209949263459248a4cf1a743468480a4a3175c89cd1390dc9492e2e49220a4931a5c2d352438bda3d42910c63f1165487e459921d8c72171290bd27b186d484e32188b38e8219fc2c3c887116507f60fe858703b5481617882e30425216e549885aa3f7484c31751f1952621128f2c14700c546ce11c8f9e93d327a405091fa93d327a40518a1ca34f0f9c88743cb849a0f2a8c1c27d00f1458e7ff8222a2c321d444251398bc219fa74fc1ef051a082a730c31523c1319e74f8c671cc118de2eb8636a0370e2c80d50178bce405a547c35b06922a3a78ac48d15393c4678a8f10952b0cec1aa834d152944a621892ec879710d41e54e8d887a3a32391c4290e453b6621c8ed888970eec22550f78cde4bf2876c43125bd439604592fea193022c95f4e9d8cde3a7285ec66f24f142ee0db92b6a173015c90f4de5833237926f7c55d1bdd42de93292669f7b10c47de47b78ae21eda761c22d1d85425e04a909694231ae4508507989ba41e221dc42f08753eee0bf8fbaa1430fc485050b5801e42a2841c30f22713a862188ea081af035c8414b39801a2ce25b2c16f16c939ce2158e72a137107c84d509982ca42362ac84710862132c7e791272306214a203c165080d41d62158555240941ce0b584cf0a96299a3dbc4d522251d4e3db8516871f1d4c1ce838e84cf167413350618792215c27c504f914a011c13c927721ed3fae0a88feaa0772294025903aa07f229403a90eca01b08142189072a017192c7a58fc8815300d4054500185720c547bc4ffd828641727fdc73d0a4938766c78e1d02d634627f2c24f22c13f7657f82809ebb0df41c481ce95a71de45694ab98ec61dac3b08ab895a71dd45694d619c3238e423b8d608d430bbc350849a879700c41e5805c8c8f10c494044c78c8e08042634e8d8e5e415268eccd10ead33d626e84df083e1d2c87f86330c961cac85a4cd1887a4322666c32d020e204c1b04c6183fa161c2e14b15845a4bd2533c453091a40045334acf8bbe298a513c31f0d7a1e3c37b4a118606028c1634245848a09246f9435394220d4c5138a190676286a513c34d0682289a559cb1518c2) (ReplayFast.packedGroup 6 0x7143bc899a99c730d46028c33098a00bc21c927109f1334e20d80250236050c09591411b39333612b841b1292236449c876324e6472c18f894496871f543fb8b4293430c6c9bd44ab934212e425589c2934326ac25689a098ff106c8dc853e98e3171c1e08c71125617642ef89d3187a276a638c3c10b9e174c2e4892d187a24a2633c5cf0ba624b261ec6bd0b490a460fc85c084af0a4412b8c5b162f2c5c5ca42918522316a600c015212a0ec25bac97911c237941a18e6112c92d3636682d294d325941a2897890ff140c0598482852300541488c2b212a105400a83bd00ca08ac61e8c1710fe29a46414b45889624e41a0896488970cec19c8934852302346008257987a2d346158415002a0ef462d8e4504ae112c73a8065212a1cdc115829107fa03ec4d689a70e42319c2c98e1288972e5412b8c5b1c8a112c63f83bd078216fc1fe89a9189a16b4642444b98b62d34615801b114a2bd2148ce9b14d2383a12bcc5b1c8a105412b8ef50521095e2e38b4d1856316c7228257097e2e5212bc25700363b8c12f8b4d185601cc0bb8c5b1c8a2bec2258c7116ea4a945a24c7180363b8c13883c1077a22942e08aff1d4a3f7a225c257169a2bec61583c10b4e006c7718271114a01cc0bb8aff077a1a2435e8ea52515095e5a68c2b003622941de90d500e605c462d84291c8a005484a8257182e00dc5e7858b18e20f246558ce319ee33f4413860b089531c601b8429046e333441887b31b9e01725e7c01b1dc609c41e083bd114a170420e84150c660a8c7ef425784ae305a594c22b1665095e5a68c2b002a425400d8ee304be01cc0b888a518b610a401b8b2919fa36dc11b825696532d346158015212a006c771825f114a0ef486a849d00e605c40bb8c5b0852391457d83b7179e32ac5948cf703a6182c7cc84cf166608ac7e64bcf877a08dc5e7921102a60fec57388e4979f0edc305904324221e846d991151b692d360cc8415002a0ef49d28b4d19e2394c7348e751dea018c7448d7f19a636bc72b939a969b30f420a8c71169a3bd45e74c71a74a2e5404e8e45082a0a4600a8e7500c6051c6384225865a074c112829b05220794083c1070fc139ae28c84a09caf0f9c73f4e45877a39ac72283eb1cad39ae1f283f11cd54e960458c5aa7470ce44c453a1a06e02fa9cfc6ab0dc531c65e78be918e24e6e093939aa73b26cc25d89b8a73710c401a913489770efc1de84bb095a231c79189b09cef129c25b88c89bcb23844bc834b133515266f28e770a9239e29ccc66b0cbe390a510ca210ede288a2c6c58d14570ce41a88a2aa72f04f482e539580ae136c3d45075899604a483a539382ea3a52988c55b26214e4628680b70a25025e05e809701714e3e6378ba9114a3082930d261026e04ec0998c9ea71b3b8c786538ba5c63be432553898dba1b642e8538780fe2ea29c2c431225e3a829c1c78b107135ce6b98c50957f155455f538182061a6c6174dcf827a2f3a697c07b1b9d28ce71182611a5d27a65e4813d13d228ca9bfc65f18f9348e69184bf1a553cae17885c31e952b1e1848f2b07352b168e380be87af2b1477c8ac681a7034c1eb5213877210a44224cd39bc6051c67847c786421f1a399c7050d761df43994ca3827a328c669437786ee0a54909537d860a0d82930d2611936050465a52b38e161ce277fceff096a12ec543423f847e377a3b8c95f0ee22572880d2b3041920ee880883aa337179c8cd531d8d564c729a7c30d0d52176c9a7537b86fa0a9c1d95197854e465a9bcc1a500da344216bc4a901920b5a986c0db261936163148d84a6ef14242d1537585220db41cd4fad83823eb29b9c31b05520eaa9b8c31307554dbe1be82a507553d0e16a82d907363d0c8f7536986160e6c7a18360a2c3190442391610cfd4d9e02683e09e7f12ec79f934e9093212403c5365814a028445f534f89761ba2971c64b0402193a630cc610b860f0401452df8c1a192a54fc0cf153d469601b81e6846708cc42ed34f10ba3312430c545098a111413c8861234a14a2430c44510c220dc1ea803d11492ba62108ed095cf2b9c5ed47c783ee1f1a20fc41f25bd2b9e573808917a12b9e573814317bd2b9e08d8ae701162f549b2808b17aa2ba45f4857507521cbc9714ae98ce22f8a573d36717ba4da45eb811b15ce2ba48678be90b8e0fc425f903126db197c5f3536b8aea1e629b4d36526cf022c5ea5365a6ca2f92867ce8d14ee433a9b2c17b17ad4d8e59990b6a5e70b9c17181949d63033c1c68eb08843135c2108266a54f1b1424047258e4a1cac7d84ff3a40a3fca89ac091099611dc80f8827105a3ae43e08ed72269468622090ae9f271c1c7c95061886218d431987190b1641828bac53322e90a3e0f7828f268d45963549164816302c48d0500986fe0652779c4c508a2437242ac477077213dc42988550f7620ac30290091d410e1685480111dc2450408b8515070a3bcc199528189c2044a298c4670a62139a900c7850ead465e18d81f7042541968648b80883f107c8329086a2372bfc0c845bd809e16f41ee4f33840a0fcc979486b88624a02431c031025a132c8934577880644da23dc4a9019215f42bb819909d211ea282c505240120e618f86f48f8f0e24953445d8d7e48220d8c1af08ba21aa073c1b106e21db407386d31ed6)) (q (ReplayFast.packedGroup 6 0xefc36d870526c23d3a2ccc29302e632fc05e8257083a10541df891f0b32334c49c8db50db61c143198f4f168208b45a3459982e6247c14982570b3233346da459982e60a4c48f8e6112ca18a44ca86b7044e19cc30c825707820ef4755838b132e3c2487e85810c72166443688710b5e0b5416e8729199a2662394c519077e1ddc4c9852b1322212c4c783638d8a3c12149c173197e095c1498a331b650a4e0b9825706c6247a113c17304ae089c48f829306c71dd4497429384ae02f40b98227123e1ca436c89190d761dac1498931168e0d8a394c91f0ef224b22f6c6d9083a10541e080210e163434394422782e632fc05e82570bda337c519822716aa1d9a519c41d082a17cc3174767946609b41318d188bdb02f42f69205103917b612b80bd197e05cc3b385ed1cc202f412b8b7519c60e546f9877b082a00540318ef50372332c6ae4b7592ca253c4bc8b75052a37cc19682c51b1e052c6ae4ccd86463b025a2c2a1129d17b600d8079004a106c08c841d199a0e545a28d8f0bda0cb43268985129a19045194ccd803601e44a78903052a01b468c4b45872a363c1968779130d1d9e129824519a6333449c89451cc21d9c4a4906f168a24da695cd191c46363c136832d1299338e1ca83971b79337e20e84150c9a17a43174ccd883a105431a417382e60c6c05e8ccd0759334e20e84150be618ca666c0bd06360bc41094ccb858a25b20b9c1731262332c12b876323be24b20b9c173017a3cf20b9cccb197e095c1de82e905c20c7c4968763126205cc1fd86029997095c497841d082a18bc3b78773125a289c4934cbf8ce630da5aac01b1dc52d4e1e083bd132e3d4448f4b51a58226aa4f4c3c1077a274c7a88928904714ac24c4673817a19cc12b4771883a0f041de8f2a8ce719cc3388e168de71b6c1b1c7051f6109161228ccb048232fa113c771129d04c61fc8920817b04c405e8afb077a0f042df8257083a10540108363044e18cc816862f04a21bcc41185c918e2173c79489d4904708ac72f8c111cb2337c21c81430c821db6984905c8de7107420a8131017a089c317825707820ef42df89d30de6397c32f8e4c8de731c42eb8f2913b5089e12b8131017a089c99c436396aa196c5ac432593b61d8c4ef4227877a0f042df85a50c521af46d98ae105521c5c1138c711cbe09b4695422792ba1dbc4af40bd8262095c20e8415077a4554379876d16a62d44113938b02e6208c31a83831b661b2c364825107020ebc66f81c5038e0fe405e8b1d13d1089e5a881310de61db45a983bd083a455412b841b082a0f04010801b004a18cc816862f0456094472c91e118221c6466f8cd3087241743d887af10323b5c72b8fa9058a396c6b683250b860bc440e822706c6367c91e811902ea34bc695432584ae10747a5864d0c9620741528325044e2f3e3bb899896a304c4379876d16a610748aa8257082a0f041de82e50b8619347c5864b1a562b840b9863304a23d4c66f4ae1883a105431a82a51b65208e20e841507823ec4382935e8de7107420a86f28deb0b8434886f48edb095c3388c2e82e7107420a83c1004234343828f408263095c20e813116a2455432f8b58826300540988173212a336a0b9c13104ae05cc1288b82864b106c00a80250e0a41bc7ed8227017e03044c981c31b6d0b8e12b876d104505ce57d841d082a18d41df86331e9e1c1400a865f18764b7c2f286f700ca08d465f4131980a05cc098824905c60c9237bc41d082a0efc3198e450e0a3d3a192c2570782006c1de8193114a2bfc7718f090b8a391431490cc85c705cc20a8afb0782107401081311a1a10ec124802f00b2471c35d8fb10e161c146c1805d0f62206472b8227199a18a45e78192826305cc02c841d082a106c1df801b0c6a18bc2cf813105c60c94242857d0a2a056491e92e6864b106c20a83bf15c10b8e12b8015004a2b148e386f705c60c9405c814d0b5239a46ce4ac5a5ce36cc38bc01b054a3b8a098c2570262095c00a83bf004a15fc240838324122b121c1c9f9139a1dbc4e7413180b204c40b082d311e6237438f82c51ad505ce57d841d082a095c1df81730c5e3d3c1c1871691cb106c01281b5247d1c5e2c58249005e0ef46178c2d085e074c6858bbd0e2e054c83f83fb18622f5c1f5812b11c91c5e20e841b0e2e30cc0a1871f0ab6338c4c4875121b6197c1968da093f31dcc3bb89e08c7726943b989ac8707095c83783bd07f60e0c6168c3107d630ba1c1c9af0ec226b20b9c249005e105457d83c1083a0084686843b19a601743d888190f421c6420d802502e60c9c385906f103a0cdc1b2863b070645040a282c5218235ba0b9c249005e10ec669805d0f6220640b9871913f2395c11383631cd30cb45eb422784ae0ce43b587791316089c4c34e578e32095c1b3876b0ef225dc113897293f3095c41191e30edb471c3828db482e7334c38c824904ae106c0129141023205140dc817302ea43f45de82c506ce27e44b6876d12ed39164a487631289384e2af89929b6b36d4707c76b0ef2278a6f2c76312c1373e3b5877513c936de75992729b6b26743b189989b6736cc4cd876f133136ce3bc877513c136be3bc89cc9b3b095c4c4876f0eea261c4bc831f075d360e20d80250236045c6c14cf199e21dbc3ba88f1038a2662678c8f313c2) (ReplayFast.packedGroup 6 0x17ac62089ac89e701e498a8e8e81d303a4252c3bd07f50f3e0f089d882bf006c18e91ac81d313cc1e7884d01d2057c20a801500361294496831b26f60aa41ce44a5909a03a41e7825708ba12944d582030a06057c1558ac508be300438e8c568a070f041de8eab0c022c72279c0e902be0ec2252c76f13c50f3e074831f02be11741d7838106f640dc4bb834513150a4e14989291236078c48b439d80ca155a1afc1ef03e6256a074c29d04ae0d7c6c1829d073a2594359825701d226349608eeb0be2171c2f5891f132a265c18081e103e618742c0859b0cc240ba074c29d08ba267441189910632263c03c83c3094a265479886bd079e247c904830101d2230a23dc16b17a10e7681b8d8283870efc05b85031c1d057e14e825702be070c1afc7731325070e22e829d02be267435a83191046263c4c886b106be070c461839d0ae240dc4b28303014611ea1cec1c30632005401293a10632263c0e188c30952095c81b896501461c7c6c0435f82be0a7435a8319131e11744ce8823132201e420d8415002a006c01288e10a2a13cc1af903724123b9c0de896501821af42e3807300c602944ca8d07193e0f0c03e84bf1ac50d7e470898f002a009446180bb014212a46c0415f8d6a117420d841502be0c640e28515038a009400a81c701761054031841b037e044c64c82d111ea23746d8834511bd057e35a845d02be0bac1c0837b0df6262c360834512ed057e0af86b5063e0eb20afc257002a057c2d98155212a0d7a0afc25708ba289c1ce86b5063e057c88f920082bf1ad420e8415077a057c152864d111a18bc12d815e944f1dcc4e8435f8e3e1c74636415f8d6a0c7c22e841b004a471c513906f06be07040db811915ba106c20a8015004a057a1afc45d0d6a471c513906f06bd057e05f850d02bd289e4a4835b12ed1ad635a884d8ede095a1afc35f11b20d2c49b435f86be0d2446f47618236009420d81131e6d0b5616a8f0c8d6b0a744cc82570d6a11744f1825711e20e0c1ca8db10696261a35ac1c50705117612b845d0d691bee20e841b05ea0dec9aa46d5877e02d235fc3bd24f51ae63f88e9e8d6b1d8c3b089e088bb01e412b845d0d6a0c6436a9037109a25d435c86fb144e275c1e186bf135921363b082568d7f3bac2f586be8dab1d844dd46bf8e7a1074325807904ae1d844eb8975125e277418081e10c7e2194706887308ea201c16346b58ec21da44e7445d853a095c3b0899a853b095c14e873d1b9d0a761c882571b6638544f2825707820efc1de845d1e621af4446892f1e3227746d78307053a07cc4c486d50ba6208c90482b506d6271446880c91099117670a807904ae275c6d7831913761ad41e189ad25823bac2e385eb125e40dc4ee8307053a07cc4ba858103c2081c2cd8ce10fd50c6600a83bf004a117435f8add19a60c6465f4e19935e27641e189bc9c2b1dd412b4cd3877e140c6694e0f8d9a121a6dbc96d014a26ca04fd36512d2027c4634d2f9ada34ba6d7c7750ef6273a1cac41b004a045c1ca81129b431b141df84809b3f129c46191b9132136763bd89cc9b0736cc12b4d6f878248526b6c77b0ed627426b5c77b1b5d34be3b4899c90470efc1de88229a5b0f040ee81df12ea275c695c6cb0b4d338e067852f03293386438865510c9334e35f8480999b3c649d14ccb8782169a5a3c1a3168d32fe05c848496eb1b141df848496ab0ec438bc71725cd2d1e0368b9a968312c48b2407984ae01e43358c2e8def10741be92fa80f301e461c4673854a0194973463b8c3a250a2d9c415002a018a2abcee325cd0e562978f2e85c73384696807f1c9d0b5600d935a844f0c7c20e841b236e16cc1d6420d93b21d8c4ea417392e61d8c4bb407980f20a7c0b94209865a366a03cc41d082a0e5403c862e817b083416a820880f30e5405e8b49168e089c0b9841d082a0f040108d0d00f226546f981e105c62592149d33d03ba077c4b74079817a2d1c5a483b1082a0f0420e80211a1a095c14983ad07020dec03c4293863e0c4c1498df280f3107420d801b004a0eb4950837f0c9e01e408c8d2a872b02f45a48b470ce6387c12b8df3072a18a411a86f70be2155c49d43958c760e521e7c99b04ae0efc1de8db3111a1dcc3b08997132626741e78823132118ee05e8556872b095c1138673017a387c1ca8b55168218ea5aac0bd0ce6387c12b85f107062d0605e83b1082a005400d81bf038a01cc0319296872b26342f88db2844f19cc05e82570722089c1ca8e1f1682155c6d987750be226b22abce17077a155c70a4b41844e107420a862e8b33471c4ba455787d638621cac29b02e5089e05e82570b32089c15c86c7072a3ec43828e0e872b0e545a44227817a095c1138599017a095c20e8415078200846718395169237cc68682939c360efc70c855705264a9c00a83bf004a0ef405f80c11e46070c4e6939d0e53129c4df42939c32386c24182931ab9166605e8257083a10541e08015077e008401286d90d763b0481b8f6f05c2343424080bf072a386c70c8d5d1be60a4e23982c512d1089e1ca8b4682e70a4c0b985991d8240dc1708323123617b419c891c82e716641498227197e095c1e083bd0e5205cc75585fb205639843bc886d930e0ce44b94767838603d20b9c25702e636d2394c17304ae36d41498cbf0c32))) (q (q (ReplayFast.packedGroup 6 0x82c4a081ef054a255a3f9c7f31085219606790089087105400a83bd12122454230851b06ee39e47258e6311f60f9c25f82a500ca33a23f9c1a50fdb11845f944ad8b0e05b407487ed0f221b6c57d815f075212b44e684610fe625749bc8ef1122112b6145816d03be171c07486b723721fb43c885870db62bec0af83a90f2a07b40f78eef019e1fcc47d895712aa069423084ad1bad1fce0b680e90b0e0ea420a80150ce51fb62c387ed02d91e5618787948fdb03a43c391b90752106c20a801500363bc407a80730a7e4b9c2bc815700c51fae32089de8fbf18642d347a38db226e2300c351067e258a2c3c58703be05b407483bd07820abc3c98eab094a18023cac20b1e76420a35cc33f1309179645292e68b0f0a2c0b680e903be0abc35b86b90f06129436c8afb07820efc07486ed0d461bf42e3875f0dd226344d7830706e2161c4d481f30c7e082c8e287408b0f171c074875f07820ef42e285e50c72269c2c387408dd30ef404946b9878205b407481df0dda0efc3ca8f19077a0abc75586e9078205b407481df0dda0efc78c8979077a0abc75586f1068a1ae44b246e981d21bc41de833f06a2258c35cd0bf1fbd1ade1de83fb012624822edd06f0f25176622f83fb1241166630e8e928a57246c1a8891e83bf077c098c3bd163a04c20efc16d01d21d7c145841d082a0f041de852b0c32077c31785a504021a9458e83fd13560c3c8f6889f0fe2221c33d86390b7e26a40f9820a8a5705b40ef80fb077a2c741fe89a70c3a31ea110c06309260cfc4bd41df83be31c2100c3c11879077e0b680e9083a106c20a83c1002a0efc01283bd0dba170c2df82f705da0bc410080750c9e3ee47b08195055e1e1c3a387850d46422436480fb0a1a4254837907124e632842ef88f082db24bc11089d703be05b42ec8c1082db077c11089d702da278449781e1239225d20efc22113ae24bc1de852b128e077c1fd86b68a5708844eb816d13c224bc29581e10b3114ae11089d702da278449786b70b320a2c29587eb0fda21c442185da8d6f0ef44d68f1d180d176e35b83c1077e17ac4ee88471d4e21944af86550c7e0a9412b89e513361bb4666452b8b8e02f21b9c4a513590b7e00d83bd04be19047718e5f1cce4c1c67c422182da27841e086bd0442169215ac6350b4108860b689e1077a17c44d6809388be024a0b6c92f05160c3c0b682210ebe0ad44af81ef055e177c1d290bf12ea4cec56742b5844205b4497830f0dc20a2c1e083bd0bbe0ad415287931d5627740f9933b125e177c3af830f0dc20f041de86e50d4a4a642d242b5925e177c110875f02da0c3c145841d082a0f044a386351a5a4d4c3529100844305b4497830f0dc20a2c1e083bd04ae0a7422e899b13ca08841528eab07062b844a389dd0bbe07cc69693470fe6228c20e83c124924d4c77b86a50d92271437484a7137508864af845d13ca0884388898906e60ad414e899b07021d6c49781ef04ae0c3c36886e10706284c29585df1226271406686b905bd05b6497830f0da21b8414589d70bb633844af81ef19ea095c14e822108ba266c4f283810eb61c4428c8989056a0dcc1c18a130a56244c4e2806d019a2d043d182df109623443ef87f1137605b49a3887f0daa066c0f08a2099eb24bc670895f03de275c2ed8cf499c324bc4eb85db0dc20a2c1e083bd19c21d7c8f7889f110e341c0f681f313ba170475586390f2619ec152861f128d341e4eb892f0dc2176c6708cf58ebe47bc44f87f1061e0a2c1054ce193ae24bc1e083bd053a11744cd89e5054a3aac2fd919f128d20e601988388ee70bbc3b9471d82821c7237dc3810df5334e2a08d2e99971af466544bb896612ea515c34f145532fe33b939886430c84758428f8bbe0a3a547c3bb26b90d561aa8a8e95a71dac56944f381c613ca188c3112639327e0db922896171e348ed4b018d764e0a56ec46722e921be1c092ea81d31c6407442fd846a21ba08ec11d05f92b1611c8b0081e303c47bf4a27898a39ca4fcceb92355213620b8cf4878f00d41e348398492342a407c431224d125e21c84968ee70b9c98f471d886e44ca35ac41921351ac692f8ff08b67048c84c456f824642322b1c56f16151546095855088fb10dc23e4009833200222abc23b242113ce01a9068897b0eec40741eb848207aa038c56300e10886074892f053a266c31c841d082a0ef411086190c6a18bc152895f0c9a22344f0830f0bbe12f422f89ad229a179c95f44bd851619f444287ef1d3d08863588c5709e603a42ab895f00f20aac358822100362294973817b170d088611580e9125e07bc145829d133611744f2838100f216cc0e291051ebe41bc1d7897511a2262418f822113c2315c60486ad097a4132358c0e900362294279829d133601e412b866b08be4c1c5c885b3038a46345fe459b837e244a2abc01b114a03a414e899b00f2095c20a8015054a01942ab866b08be16069838b908aaf105400a806501d2251c03c858107c64c1c11e8cec89e703a414e899b04ae107420a8015139e27e427982a7054a251c31a806508c2155c35e85810be220e22c0c3bd135a3c1c1424557928e24bc4eb861f03be3822279c25701d2273c4fc841d0c9a140c20a83bd111a18bc279450387820ef492144f381d211841de888d13ae01e449785d909e6) (ReplayFast.packedGroup 6 0x16b40ef8c8d16220f9415a807f19aa29ec64884c506b50ad66458d211a3e45f4262848d2472209a0efc15f00363b8c07485730b5a15d420a801500c6051c77a81b91b62464c2ed81df00da387468482b51a3e4e6c68145ad877a306a289c15f00363b8c07f80e9076610741de87990a06193460d80e90f32140c16f815f083a105428982010c5e1d842d686671c851d8685e8e3e8a2710542fb8f0d22be3bd41f2919309db1e544b343b381d210741de8e251a360ecc3cc85030c9a38dc136895b0b5a38cc2f98a3312b2187471a43b3877a38940218e1701d20efc2a085730aea38b424c8e311c5e0f9c246904909da0d6e4aa806d14cd03fe00d8ee302be257c14a80ff053a266c1b683b306b60a744af8295083a346c03689130a261e64281864d0ec22772289c3bd1c4a15cc716884f0a2638c21adc1990ebe0ef422f8461135a273c3c183f913c2171c2fa835a8767266c14a815f168e244c1d98bec8a2712344e243b3835a06cc4688ce3139d03fe4af829500363b8c0af831b01fe1e1c4e784611a3601b448983ab02be106c20a8015036e23cc0318513199e050c71740ff8636257c14a801b1dc6057c20e841504ae0ecc07f89e10a063cc432689dd0c5e32fc3b0c6411c6d03fe12b895f052a1b841c181c5037e33c41ca89130ec201b44c480ff1a1112ee4c98957168e242a25ad39d097612dc25a89cc8977232c25d88ce92132b3c4648909118d2b3e5678909095e26ca567c9bf096a26c2510c41b077e0ef424c8fe901b614ea509c1f722f126ee1828b4b20d5251e1df83bd01b61282359c41b004a046485d81168d4f1acc3538972921312a425188ca90cb105400a8fad00c51fce322911c8fdf1fbc0d681af13251fbe46181b311951fb67ee82828b0f385c2ca8e3488bb38941f88e2686b70c2c1cd882111361b9435386a913ad0ad668c83e51a350a7614e80e91335083e074845d13c9057e0af83c1077a083c2e38f51056a161c1ad45f986a226621adc5c70d7e0d6c2e78b508b0f0ad41de83c102be083c2e38f51040249ec2e3835b0b924b044d3435ba58226a2171c97106a2265a16fc46113950ad61de83c102be083c2e38f51083a10549608b1d1352173c2e489ab134e0b7c35e82a305690b7e4d4841d0c9a1fb44a8420f82be0a2c1ad82df041e0b8c31082a9054617e42c3841d0c3a266c4af89090c9a1fb44ee458780f21d7c20e84150c5e275c4ca89590fde18e432685030bde161c4ea8865134d1fbe1e083bd0b82274c3f6c641187517e60af835b05c6188415182a905be083c14585f9083a275c4cd895f0b2a242432689dd0c8230522fcc35b05c618742c0c3bd07f631044d342e382be107420a835b0c5e006c3f68c3905c60aa41538ee325ce0ea4074894704762e42171c2e30fda057c16f8211041e107420a835b0c5e0ef44fa84a50bf21b64620858100362bfc8088bfd1722022462b42e38fda057c16f820f083a10541ad862f05160f0400d83bd0a0617042f78db3114a095c17192e70fe61e4c0cc8eab188226ac4a889a706da4da23f6c15f05be083c20e841506b618bc145801500ca0aa415187ef0fda30e23f7c41d082a18bc4eb899b12be242432687ef13b9242614e875f07820ef428185c10bde278431c89ad0d522196185884388be44e23f6c41d082a0d6c317801500ca057c15182a900c60b7c07487ed0c9a193c28185ef20de1e643f98351067e258c4bd898303860f0c4be47f39caa26323f6c15f002a105403282a9054610741ad862f0bb60b7c10783c1077a17043f689970fdf190464047ed877a0f040af82df041e170400a841500ca0aa4151841d06b618bc2ed80e90ebe006c771828b06da0d4419f86ed0f2641bc4c18987130a19048b0936901063512376c5f7238e18ee37489668bb703a44a78351067e252c4a691c70bb50b7e20e841506b618bc63d841d077a0f040af8f510c760a8c326801b1dc60aa41ad84150c5e1bb44eb89d3132a25643208d4300da243416f8415002a018c249833f13051bb61de83c102be3d4430e89dd12be190498a8e5e8c770d6c20e84150c5e31ec310c6210c76251a310c6210c3e275a1adc15f083a10541e083bd06b61d7c14e80e908ba266c4f282a9054e0e0431a86ed1ea21684326868b0ead1bb620e85e924922cda27fc4ff25fe34ec0448c9486b71bb40af83c1077a3b943f7835b0b4a1a941fc83bd07823d4490b89ab0fda26a21adc41d082a0ef431a8d6f1cba49ec96089ad06b624ea3f7c15f1dca1bb420e83c10bd217d437489ad135626a435387ed12764d4c365835b86b6259a3f6c28b05520a8c4c689510616190437285e10cf51bb60af83c10c321bb42fa85a70d961ba44d689670c4224ec154879586a22632376c61901f51abe31c910a8ce70c3416e81ef12ae25740d78f3e8b0f0f0435286af0d4e169c4ea41df92020d1447e416d883a105400a801b114a19cc327415f82da03a42c383a90d6e077c145815f095a1e3c3c385c701d21d7c1de83fb0dd226ac4d790830f2a1bfc44b81ed05b23dac8f486b0895b0ef41fd86e9134a23141bcc1af0fd9057e0b680e90b0e0ea435b81df0b8e1d7c20d83c1077e46e425686d90f1e1e14376853715f6057c35186fd10ca1fcc4e889bf12160de429191d511621fbc074878f0516471c4b6830106b6)) (q (ReplayFast.packedGroup 6 0xb640f683bd135e1abc3584383894a13b2068c35102be089c25c85f1041e0dcc35382570f321e4436d838101a2232c2308c1c81a3171c8f6889f0fe20c3c0af8af7063a219410581ed05f6034478643738be20dca107c5c70ebe36cc1c180e9041e25d44d6838110461ab42f389c513ba07cc2fa88d1096222222fac1c71d7917c60af83bd1e41176e1f28c1c8ba300c482944b981be057c20e84150c5e12e21a8c15f044e037c1a890891822107420a862f04aa0a4a2e5c0df053e24ba2d6c29f052a24622cdc29f11ad14ae295892e8b0f319c49585df13b5148e06f815f258217446124351850e1a2c1de92c1163a26b44b38351068a263495b897a850f0f042d2422787820a1c35e85a502be0a1c35e86d907820efc2918af70d46089c2f886e9135a259c1a8898d0f1e23cc60e452381be148c2f886e9053e2482291c29f0261089e113829c850f037c0af841d082a18bc14384b98972097431082931bf112e60af8015083a105431792b087f318744974287883a1054317815f04aa0a1a1adcc57010a2eba143c0df002a107420a862f00ca18841498e0901163312122c41d002a008400d8025077a4b8c630864a83bf0a7c150891e81ff006c3f640df83be18640af8415002a4ac407f80df232e057c14381df0c3209747868061048a12e218ac3c11a550a1e18a80ff03ee057c10941df883a1054143862f03be0c5485f41df882a107414380df01d20d6c31781df07f10a1e143835b01be03a4191831507f31e4c83783f8897324e41a88934850f03fc0fb815f04aa0a1a1fcc60114d10a1e20a801500ca0a1a1add19701fd0a1e64b806116ae2d9400d807300c23de47108dd11c9d08065fe8c6d18ea30e48538bca81bf03fc25c820101fe07dc0af841d077a037c325828706b5037e0af83bd01be0d6e79089ac81bf0ef41e080ff1d5627740af8af7083a08048aa8639082a4b042fa85f70c5e275c4f080df0ebe0d6c4cd8787139e11842c38df486b70c2c1b0889710e2172c16c9369035a068c46887c71225037e1c582570706208c06f428787820ef41ad40df83ee006c012829d13420c6c0e381bf01bd080607f815f083a10541e083bd0b8a2774100863f13ca0e2c14383f90c5e148c2ccc061250a3882291c15f0cc619640308e4e87f303fc25c815f077a148c4d685f507f1148e22f8c1c89730a848cb899a840303fc0fb815f04020a848bc899a8403057c61440ff82be107407f864f0522083c3af820103be12e44af89dd13ae279414a86430b924584720845f0bee26b225cc41d082a08040ef862f01fe193c148815f09720ad429189df12c2166c4ec452382be107407f864f052208040ef84150c5e12e415a85230c86390c30e8e3708be42f42fb89a68a47256c4ac863f0c6d12e620e84150c5e083c327801b1dc6057c3c784b90bb6255c4ad89590c7e11842cc44b9883a193c4e885ad12c1080607f820f083a193c148801b1dc6057c20a87930f22080431784b90a46277c4b089d9052a166e32086368a471d7c00d8ee30b36256c4ac85230c7e18746a28e43010237c22cdc6ff0b36274c14a86430c6f1874721459b8fe622c443a8645052a211c69389d500da173c4868377037e020c6e244b9841e1d7c20e864f12be27744eb89e5052a18fc2e491611a4e020c036859b1b89080620e80ff0c9e0a4400d8ee302be1e4425c895f13ba08044f044b981fe1e443af841d0c9e0a4400d8ee302be12e417583690df60dec1bf86cb0c6e1acc4ef820113c51ace14886b3121e0a5432186b980da349a359c64506361acc14a82011b320cb44c3463792c225744ad894b0c7e442c2f0c5cf115a298a25cc31b097225841d585238836105400a83bf004a0ef42b98575038a06fc24c806311b6044c47d89550a4632a225cc41d0c9e006c771831b05220a542f086410402349c03684b91221178614a89df0c86349c036890f097306fc1d54201852a19042e78e411a4e17d40368e3708be020c48281bf1b89077e2f9820081ff03fc1c0829d0e9a0e1c1c6801b1dc6057c15a81df129e257c19f894c83bf0a440ef806d1a4e19044ee86b9132d077e4898903067e240207fc6db02be10741e083bd01fe03a43af81df0f0e1e143ca86390c9a1d1c0fc85c30b8e17bc2f48cdf11e61b8c14a895712ba25444ac84b90c3a18dc2f086788dc703a43af83c1077e2bdc33f8e350d46221430e86a51136269c4e489d509721b8a479c45f08c226923cac0ff01d2077c3c387950eba406434582910bb6253418d83451e2e252a3cac29102be03fc07481df0f0e1e1436d801b1dc61d243ca895712ba256c23085cf131238dc69f808100fa37844798cee9313006c771815f083a10541e083bf14662cb468d8d3b0d4619644c48d3c94670c6c00d8ee302be213c32c807d146623cc1d54a33883a10541e083bf163233ac8fd8c969313167c31748f3882a00540318ef5028e464c7f6894b068a2532427c15f18391e5614885da8f0709b41318d1a8bb7006c771815f082a005414a85ad1396190471b8d2700fe020c0368cd91b8a242c0db80628b5b0a542308e3704da346a148c3c1077a0a420efc2b503be057c5f68c1d00363b8c289c083173d0ece0fc835b8bde170a15ac2951689077e07f80e90e7a006c771815f077e0ef41d985130a8215cc2ba8e290932) (q (ReplayFast.packedGroup 6 0x2844163828f119636dc4ab88eb06fa17140e0816d1f5908763b1877713a1034e35585df040611b41df878110de1bcc12b80790d861b1c3bb89c912da0f0c0f089a5182217ec324827b096a129c06989be841f08540fc829f15f6080c0138415002a006c4e68461041e1e0443786f300f21b0c363908913aa25cc1e181e1182237d432488a512ba345c25f806d198624440319149036e12b2107c215139a11840fc829f15f6080c01383c1077e278c3b48257041e1b7411085c7043a084c769860284430f041de82450b7d08760fc829f15f608544e689e30ed2095c013820308c2083c36e83c1077e171c2f389d504261a8c39686c712e607847018dfd08e23802109c3c1077a1bf43858377130e25741ba921e841f278c57d8027083a0f04325858713b618fc5b48e910e4a4be42fd41f9804e107420a83c1002a006c1de81f90ebe01e435b820f0dee084c15482a7114a0194327864d21fa3d442f485ef0b8e401c97387370b0231042b8893b097e23cc30f8cec84271bdc7d3420f8ebe009c437820f0426284c6f2846d0ebe083c10986e10836105400a821d00c63d941d881c122263bd425a82951ac1087600d825f2719084e370802710de0aa41538e452462379410e87631315083e0138415002a084c1548065041e0a9c148886f05be25844ad863f04410b7e148886f0442095632187ea841f01e44a28f290bee17cc1074221847608d46634215a3be009a109c291004e21bc18d801b25420eb4771837f23be276c4f1895d122218fc14a86b8841f250c1e1893a8417071c7af41f9804e095c3c0878d0f16082c2e381f91262249c496846109664e7c4508867041e06642b680e981d2147c47b420f804e095c3c6820b03f2249c3c5892d0966171c230878112621074107864b125618fc73e420f84ae1e34493878b125a12cc9cf889f110e11843c0893107820ef4107828b0cfe18e432185c51231083e12b878d124e11843c0893107820ef410785c5123216b43218e36841f095c3c689270f1624b4259939f113e221c230878108da107400a80250c721bdc327867f0532245c9b79371063a083c45d80bf035e028c6a841f9804e095c3c68781083a0c6c10a82130dba07e414885ef0dee193c47983ab063611b400a801b04fe01cc80881bb036e4ae45a7850f1661084e12b82150636009c20a801505be088478680650426095417c82ed0e4908861d080270f021074325822085c71c9412a42df84ae08547f9429d939227344b686a91375085620a801500360ea4154829c8417009c12b878d0f161e0420a80150036082c1d4839f042a4dcc14ec2a7073908561de83c1048a16fc49889270b0e24ac31f84611d21082e01382570f02082c1d38131077a0f0412285bf04ae0a7495d821505be38cc87b8e8e85bf3a743b04215804e186410a8b610e49085617c8214853b009c36182868443006c7e58ee284170ef41e080270f0209142df820b241a4aea105c01b1a262bfc1d5831b0261057e18781f30baa4d5c10540e98a32146c4a3892481bf02345f740d180c20d6a05ac51317d9009e06f829d01d21e64068815f077e0ef41fd80270d9a02d424084850dd223142ba8eed131a06b499a40e981be0a7407480d102be106c20a83bf0d82009c240848527223bb42ba9064804f037c14e80e901a2057c0138015003600941de83fb0dd226b44cf898d05be01cc110906505c60d5c47142e38372471c3cc4221882a005411042df81a210541de83fb0dd2057c00a82df1e1a018c05891c7118a12dc4d542df82be03a460f42d9931e06a44734227918e06b44c740df844e034418980e90572037c0af83c1077a0eac17886fb0dee1b2c36085c10bf6148a113c01b044e3b8c0af8f0d01a20c4c20a8ef5059509ee4e6916b12ad089e068831305b203a415c815f082a00541be83ab04f63c34031822700c909ee00d807302ee09ea16cc41d082a42fc317427b80c216645a4827a844f0344189815f003642ec0398f0d02be0344189837d0756071495080e9082a0f041de8ef505a21e441138eab0a4503a606880df02be107420a801b03be172c189829f053216b448b837d217e4dc4317892901d20fe448e834b0b3642ec039835a844f107420a80d1062642fc317815f06fa0eac06f8015003609640318ef521760b44997930081d3105400a85a923ca0962068c0d1053e037c06885cb041e0d742cd834503be057c20e801b123a16b41bd80e8841f0a7c48d40e9a0de124c039930125c60a0a068c4b906a2171c11380df02be0344497891b125a1a9c3b783050dca227c45088870f4a03a41ae834511ae24741bd8fad1176083c0ce849311ed083e1e0820f0d0218642d392490d920cd4491910311ed083e1de85d881d3037c29580d1844e03444f089730bf2089c0688351097217c44d585e713b6057c20e80e913c6192c31f8c2881d3089c06889e101d21e1c4e68461109d03462f884b906a2171c113815f07820ef4187820f04ae0dcc35391ed112e227c7b587f101a2082c0f781f305c60b643c38673183a3aac16f42d983da12e41a8822701be057c20e82d885c70f041de879305c6179c755895081a317c41b9838306a2171c187815f044e12e42f8820f06e61a9c8f6889f0fe2082c0f680d1112e3dac12b80df083a1e1c16cc2d90bce192c07f835e85b3) (ReplayFast.packedGroup 6 0x26020d5c02700421e3457d839f0752105400a80c500c606ac46c8461035e071412781c6835f034c06288e70042009c3c68781083600941de81af034a22dc46a81dda44614dc8a08a9e838f2cec3928dde8357106c20a8025035607142308f9d110649d20e2c461196500860108257038a08543b481ec838b008403c89f5004e071436286f304ae27443bb91df13c50716010807913ea095c069802713661da43bb89bd1372070635d86f2804303140698027004206dc4de88e707020e540e3896922ae0d0c4be41b7804e057e1df83628043095c3b1802702be008439b415f81a6009c28081dc804301e44fa80d3004e107420a83c10042057c28087a31a19057e03c89f5082a0054062806301a6009c20d802502be26e447392250bda02ec08b8c9882bf368401340c5804e00541df8025018a071403c89f5036e141c585815f180207048828f5f254e02fa0dbc1c500f227d412b81b7018a009c06989b30d8a1424379873713a230040e083af063e07b63b189cc838b06dc01380d3077e1e3410589b28383107420d84150782008417a837b06fe343493941b7836e07040fc41b7804e0efc105802701a606dc0f68256836f034c0e088c7035e083449e81b7018a009c59c8461167632cc392823e83831504062802701a60b3c1078969043a26f4122875f0f164e744dc846120d6071444b8f6b038109164de8541083600948a48f5f0a76241c1bd81a50a3e04646c4897c843b1e048b4420f8166083a106c0c5036e2d5406281b70e2e009c06281b7041a0eac17482e1040d083617a82eb040f1c9412c41f9803606dc0628027040e1e0443785e5076106de01383bf03f23bb495381b6840f0de446941b7802a10540328541018a009c06981b7043a1d7c3c5939d137211840e2837f03824dcc4588923113647aa0e2c73d0a82106c0e241f98a820314069802708363d141078969036e1cf410e875f0f164e744dc846120d6225c7b581c1038b241c29d81a50a3e376a0e0d14512fa473c28c851b128e26c20dbc0c5004e034c4de878104ae30043bb87331371031601380d3082a00540e281c1036e08341038ef51cea051c10789b3118e07e47a289690606241c06289b308361cf429d851f043a1d7c0d884611c963a046d3939b1aed08763b48256841f1b140b94207804e071406982071366142401380d31b4226ca103c1c5003606dc039802701a6106c1df81f90e7a14ec105807d920e11843b4851f04ae33a469c83a900fa38c20fcc0d3004e07e415c8f390d8e1bcc4de41f9804e08340db81c10332034c103875f0f021e2c469897703f2278c3e888a323b9081e0138207041b07040e283bf23be12d4105c6c50a121202103c257004e034c3bb846123be2d744dc89e30d8a1bca0fcc9bd122a234c3628173018a0c0c79a41ed8eca07768ef89b882e70efc284848681a7009c8ef80d282bf009c3c681c50a0e2c2c600816081a707b42e381f9053e009c069878d00f227d40b9815f03ba25cc1808207017a082c46740bd9422202405e420787820ef4178836906fa1bdc1bf838112ba170448881ef04aa01b4400820683bb057c01380d30f1a01e44fa846d0782006c1de86c70de6071c178837d15fe1bdc1bf895d0b82244412a806d1761071e7a2878d002a00948828edb038e02ea0afc02703f2034c3c681ed0b8e095c187876302be478c3c68977070243f47598f2d0a3208720afc02701a61e3412b876303f20a7c03c89f503da171c0b98203083a10541e083bd03ba1b0c2fd815f045618cc585820d1d560d6447a420d802a10541158065055608ca0afc5c70f1a080c0af838110de43f479686490a3208341058e76841b1aac88887f522da225c4aa82dd1e161d0a0afc25702be252488887f5113208346f241dd8f1a095c3b186ab00f227d40b986f302be44443fa81dd113237944a4820d900e0df41528a110bea234a0afc4b702bd0776379876307820efc8b681f306820c944c586dd0e161a8a0b9c78d04ae0f048f1820d041e1b0c2d386f30c5205cc0ee8e44841b0f044b981e103ba27544a286c30d3d07b60fc802701a61e3403c89f504ae080c580816d03da478c10686c3041e25cc0f089d4841f478c3c68257061e1d8c107838121fa3acc7968519043a07844868b2b1381087647e8b2b12d5083e1e78172841b0f0437985a502e6078410641ed804e07e410180d30f1a01e44fa8b01182205b61e083bf0b0e422436e82210d863c920afc8d3094e46e44e340d383f20a7c0138afb042a083c2ef830f0d56034c10e9101004e07e414f8afb042a083c069816d0442087435583c123c6483414f815f13a607844b8416d83f2083c3558027053e2bec10a80d3043a370c44f88870bbe0f040b684610d02186497c8215004e07e410785df053e2bec069821d0d5605b42308203061e44e431c84b307820ef42fd85c103da22220b6c1f9041e1aac013829f15f60854069821d1b86227c44388971ed6177c10183c113a205b4122827b051e272c31f87df0cf50a3e1e083bf077a1b748cd85c50d4623cc4ab86fd06ed09ee20e86390c9619fc2f388f2848b0f041df83bd21b217ec35186fd0e164cdc4c0895706ea47a42e2416d83f2083c3558027053e2bec10a80d3043a370c44c8807113e1fc4187820308da0f041de86c30d8e27242fd896d03c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72c0d981dd15f606ec12b802700421df40f181cf01de41bc47240ef877e0ef407784a107f623cc2558c4e83c7006c03992e683bb072c013805b05162bec37986c70d8606ec12b8021034e1c142d1877d0836005401280c1039a044c9308db117a223c447688df06564da20cbc1cb0366009c02d828b15f61bcc36386c30d4a06ec12b81a70e0a168c3be8015003600941c681dd0eba18e445281e30182065c9308c8711e223b446e82c108c249420cbc01b004e1c141c6875d114a008420d802525ca45040cb41e3802a00941de92e7036a02fc25a83fb11e635cc72341dd8396009c02d828b15f61bcc36386c30376095c0d387050b461df429a81dd03c605740c392e683c7005401281b502ea361a0eec519002a009406081dd24c205d464c41dd91e223b4474830b0bae4da416d884a8397009c02d828b15f61bcc36386c30d4a06ec12b80211a6e069c38285a30efa1c644c98999131e26544b284610bae0c149be84b32272225c44f88a10c723c2c44388670d02187c30d81c10a321d3c2b68199034a002427f8903039615ac47041cb95f605740b08183013a3a9430189bb1c8e0f8c82641c1877e0ef43ae90f105e6240c25080ed132106ee0108027033607040bb41a78042009c69b872480b7008401383bd01a6095c69b805b132611840d386190e4a2bdc9b08b5f16422d6c14c930b16b9069e02d8259034d016e01080d304ae34dc013805b0e4a06ae1508af680fb009c36186bb0d8e25bc4b982a126d1016e12c802101a6095c69b807d00b6009c1508af70e4a06ac36386f325661e5c16881450376250449b8461038b0cb46c841bb867608ec4c08461199d06ae150802101a6095c69b802715ee1c9403e819900b6112c0d586bb19964acc0e2893683570a8401082571a6e009c57b844b0e4a1e5c37986c3035607144a181bb06de4da20e2c34d10ba187c4b741bb926e451447c41b18d5625a20d7c37106d6262a05bc0b702e5027e1b8889711463dac3d386d307360a6c04f40d38042034c0bb41ab92e60d344a241779ad62f3c4c940d38ebe008401386bb0f9e066a03ec07d01a6008401381770de6066e6698d6d132505de57b800d16722d7c1cc8e1281a7095c0698021004e34dc0cd872502ee069c15081b308c236fa0d3c021046624e20cdcaf7001a3f220bbc02104ae34dc103802681d318e431f80e78b8a265a069c02113260a8483240c9928e25fa050c519128e0312043c339130101f602d8021004e1a9436286c30d761b1c03e87ef01920284043875f0e56058404e80d3036627244b6829d03c609744a040d3932a25944dd81e304ba24e2064c021133206cc4e6408784ae01f401386c50d7600843f780a10192157c71c808719e503260108397132502ee25a80a1a73a46e405d407d804e1aec03e80a10042095c0648779132503263bb82568143008412b8d9d133101f601386c70d761b1402d8015004a058405f80a100fa4e748dc80bb139a128c4e140bb89661ca2050c0270e561b1c0108965017624d414b8fe5195d01f66e4802702c21cac35d86c3004202844cc89d500fa02ec4a282971b7102ee395825881430274013872b0ebe1b0c35280211376097403e8943069a265203ec5951bcd016e0108027002a009403e87ef03a202843af805b0d4a1b1436186bb0d8e416439584b524c222dc47388ed11e223740518d4f1aaa16544dd405b8176008403e87ef03a22ce401386f301421d7c20d83c1077e009402d88e1116e23d406987250d464acc37e811717a2288418488f5083614dc47484af0192146c0738dcd03624e6c6f440d388361b7c7c28b3f0a3623a202dc0a1004201f43f781d11672009c58f83c1077e016a05dc0a1004201f43f781d11672009c1e083bf11d62c9402dc05b0d450286010807d0fde074459c802704ae02844c980bb0de635b205dc8eb0042074400a802520b24982050c2570ef6008403e81d10fde009c6d088c311c2005401280bb131e13c40508d5280fb01f401280270836450203ec02100fa328447088eb03664cd203ec0270042073482b841b002a009403e8c9915d646e46d080c10d8e1bcc29b8ca901a626044bf851b1315034e01080d3067a264a069c021067a03164c8851b1339027e074893080fb008447088eb0542009c8dc8da111d2239c2518c1e804301f4062801b15fe00840e2407d8042105400a80c500c6009c03e878d05aa0ec203ec021082a00540628063004e01f41d583b103360b84392906521924cd49a88dca80fb008420a8015018a018c0698027003605dc4d988e70a1e069c4de8461013e06ec63f807300f9027e00a802501763d1404f934d028632720d3c0c502ee143c06988e70042009c00d878121fa0eb47f390d502ea06bc67f41778042009c36281770f021bcc17083ac82ef006c0d590e50036069c0d58ee3004e008406281af075a107400a80250172072c15c81771a96192c0ee872505f20a020eec021038f01849428c38838b105400a932c835f00540128b668357008420a8015018a4cb20d3cb75004d066e17482f50755016e20d80250e161c9c08b8ca0804300841d48415002a03140318717004e00843c68afb07521e0420a8015018a018c069841b004a0ef40d588eb13662504362805b035e069c0cd88cb03ba242a0d7c3c1077e2c6c1a386a30e16) (ReplayFast.packedGroup 6 0x83401087ef1cc201f446589271302272414d80a11e86459203ec027002a105402d8063008a1b1c0698257010e077439c86fd05721bcc95981af062a0b3c10680210fde398405b80bb061201f404f897d136a248c9a780a08177230445d829b060e0e6c40f8f6b239a473c45c85190a36251c464407d804e005420a805b00c6011436380d304ae021c0ee87390dfa0ae437992b3035e0b3c10680210fde3984184809f204e02ec14d80a1158e01f44c340bb804e011415c86c70de6105400a805b00c60b3c10680210fde398449682d11dea11846eb40a186120efc1de829b07362b1c410881f013a1f2c7b591bd05a203ac8e782e71cd6270a043c0d3004e011415c86c70de6105400a805b00c60b3c10680210fde398405b8993010e230c4c7891f133a25e418680a11162226c3e5902701ca266403ec09d05a10116013801500b6008403e80c5133a1b6c07380c9008a42540bb82570e4a1d2c1768af701fe0ad2022c0c90a32008403e8027002a105402d806500c603144ce80e713321c146c289950db625944c9873726ee1ce43af874b131e02ec348906b112e227c450846110e23c2c44388670ada15a43f781a509de13ac48185351322118c883848f008a03b4077898d0786391a077c9951332175c340890300360f8c73e844d097a20d41ea85ab108e253c3e383fe81db00840ef87c7056903261df83bd0932008403e8015082a016c032802700c603144ce87051b0a2654073899901de1cdc2eb899308c21ce43489377131e1d7c36d89651322032444b889f11423c2c44387a5038203b431c89030cfe077c15a87c70fde0b5c46140ef804201f44b28027002a105402d8065018a26740738999060a1c146c2899513261864230817704ae175c1b081a7113e0bac443875d0c7219e2073c7050d764052062c02100fa264c013841b0e7a03bc0cd82570e56288429b80c501cd03be39e802100fa021c4bc89651326009c00a841500b6018c20d87370ebe0284458889b144214dc06280c90d16039e0108993004e005420a805b00c611840738173041e3bd43f78dda81cf00844c981971cf1032601387370ebe00849bb8739032e1aec835899881431c0c1ba873d239a1b4c0508902810f00844c98027002a105402d806300361c2c8a2902b00e6240c4a781a500da2e6c0a3833680fb01f44b680870192095c0ee802700421c2c0738fb48193009c00a805b0ebe1cdc0dd9095035501f63bd81b3004e005420a805b00c6095c0ee80c90e0a1ce403e82ff01ce0ce40138015082a016c032806304ae077438287390d4a36149bb877d03660a844c3897d130602ec23090270bae4da4450913906da219c31c894d0ada146480d40e780420e1c987407d804e01f41b7836b11fa45144b140c9804e03bc073868b0dfa1c2c0d7820d039627dc436820b112e3dac064833912ee1b4c8e685190a3623f44a3896a8193262c36985190a3e146c06489008397081c01380ef01ce1c2c0d786fd0366008420e821503960a2c0ef850303ee192c07f41cb85fe06bc0d983c1077a0e6c19c881f13163dac0e58740842b22fc0f682a123a1081e01380ef01ce1c2c0d786fd0366081c45f894b03da0c247b69374840f0bfc19c82071eda262c99b894c841b28846d0890884171b9c83586eb0d52171c143896e840f4dd44a58339129907e60fb80fe81cf095c0ee80e6836b0ce44c340ef84ae07740da80ee83bb005402d90950356069a0dac02704ae06cc01083c1077a1a2c37e870b035e1e5c0da82ff06720a844c5839b103e3dac99b8741129a072e31c863f0b8a26120dac1b312ee0a840f188b50f4e0e6c183891b0dda0ed2077c25701cf00847da405b8042009c20d8afb0376095c0d380ef1f6a1c2c073805b1326260419c896d067a06d4475405b88c2016a0dad273059e073a02dc41b004e2bec0dd82570042069c0778fb50e16039c29d805b0042009c5108da1039624240ee8197067a0ce40da84a312d20b3c47341b591d20b3c4b541979322128c4c740e7804e016c1458afb0376095c01081a7078203bc7da870b0dfa1e5c35d83bd032e06d44ce897908c20dd40fc85c706ee22cc910894f0c72039a0e5c549039507e64ce83c1044216844cb924b132906d602d80ef15f606ec12b8021034e009c7da870b032e06cc0da8461039607765108da112fe128c4be41b5867a0ce419d805b01de0a2c57d81bb04ae00840d380271f6a1bf43858197036606bc23081dd11ba06d445f83090736207c7b581ed92ee078e1e083bd266e1d044a586390c7e17144b841b5877a06d46e38dd30ffa32ca0eec0ef15f606ec12b8021238e1e5a0e5ce7b1c8e33940bd8dd6832f009c1458afb0376095c01087970d76264c4c081af032e0ce44b682d1013a0cf447582cf016e232c5638a211211065e0108993004e1fbc0d488eb059e0ce44b640ef80b62bec0dd82570042009c00d877d0de61b0c36381cb01de27344b689c906164df444b88a310e21e9c19c898120563b8c157895726ea211c0cc87ef13960c8425d40ef8396009c02d828b15f61bcc36181bb04ae069c38285a30efa06cc0778197137226d49b4836d06d6254c815897c81df072c0d9802715f61bcc36381bb04ae069c38285a30836005401281dd01de14e40f18161237202fa0f1c41b0a7200848dc81ce81df)) (q (ReplayFast.packedGroup 6 0x1b6418c9225111a1a8c325870b002a1dac4bb83391315005600a8025017e26744b2898f1186265c051863f179902760db8044810f078405e407d804e1b1c15c86f300b6095c0228021156236d202dc027008a01f404e86c7018a02dc15c805b010e0c2c20e877f0b56192c3af83c1076e00541df809f06e202ec1cd81a9035a029405086ab0dca225c44f8f6b110e18fc3a08745227219ec37e87030e02116422d80890d4609ac59386190e7242a459a40c58b560f042e385a5257502ee40f8f6b1042226c02d8371010e0c2c03e875f0dca1a0c31f8740813f027402d808706160114013877f0ebe0a8404f80bb11461e9c1cd81a9035a23d416788d28177021c03e8045004e1dfc2e7805b06161d7c37286ab02be26f204fc02700b601143bf836d035e40ac4b0409d810e01f402d8045004e1dfc3af809d12ee173c15083391316027c1b78915228a0d3c47a409f94c6228c3d3833913160c2c1cd834f034623d48a28914813b009c022809d0042077c145841d0efe01f42d5864b03f20ad204ec05b06e2021c03e875f013a027c2f080870d5a016c1b8830b004e011420e877f00fa16ac325875f082a005431f85cf22721d043a28a630d0a146444b88a3069e2bec43887a70b5e0e6c0f981f5033206b40d180890176018c45b88d711aa236c59387c68177011401385070af1027e02d8087061601f402280270efe1d7c4b185cf013e07b434186e511461e9c1cd81a9034623748a288fc813f0c2c45888b511361e9c372839b0d5606a40d6896911ba21fc45f409d80b60dc4043807d008a1d7c381833903c60c2c45888b511361e9c19c839b067a06b42e788dd117e1b9443f81b0810f016c02280270f12021c4b981b500b601140138789010e25cc17f877f13c60dc403e863f054216ac3af83c1077e0aec385902b12ba07d404e86a30d864aec4ea9161108e21dc3d388050736020c1374087808a009c3bf878913c601f431f805b05421d7c1e083bf05721b1c04389870e161a8c04ec2f50665021e1b887030e8222d43d3809f060e3984496407d80b60114013877f0f121d7c1e083bd00fa278c4ed82a106e208842e3809d0dfa1c2c109898708be0ce44d589730bde24b41838087013f0e6c19e81ad11e20b3c467409d808a009c3c4807d13b61b741e083bf013a25cc15c86c70d45027602280270f1201f44ed86dd00b60f041df8339130e0aec351902b00fa011401387890d86275402d82a113b61dfc4f18021083a193c4ae82910c860abc49681e11bf5021e40f8f6b23b21d0490e895c80fb016c02280270efe1d7c03e809d010e027c05b80bb018a25dc48d8371019225bc8f79369112e06a40d18f6b11ba23f40f691450e06258a064c5e70c75031636e8027078203143618afb0e4a169a062c75f14c6226440380bb013e02dc02d8045004e1e240108415002a180c1f180c500ca0ac4149918f1be632f41a6834f24aa23642838df6818b02dc02d875f06721ab41858027018a40ac48e898303c24402062c6dd004e00841578af705c502ee04f80b7008a009c3bf841d052217bc2f486390c9e016c185875f004e40ac05d896f12ce1aa442140bb86161ab419c913908be25ea05bc2a100b5027e02d82a1008a009c3bf805b0dba1b1c1e083bf05721a8c38581af06161d7c04f889711463dac3d3839b0dba1b1c1e083bf05721a8c38581af0dfa0ef40d481ad034602dc16788d3266e1d0490e88bc816f1bf447a88b711aa4cdc18b80cf0e12236a052c1c30daa22da050c021004e0b641678226813f009c36e86c707820efc15c86a30e4e1c9402d830b0ebe0d8437286ab0436169c4da408780fa016c1858045004e1dfc3af89df05420dc40438971013e0e6c410889b0dca1aac0af89b6813b01f402d830b008a009c3bf875f0442277c1508371010e25c4363809d11461e9c1cd809f835206b447782cf119902763af83c106c21b944e986ab0b4226dc3978da0810f0c2c53188a3069e0ce43d388ef130a0e6c8a281a3121d01f601383c10b8e175c2ef920d13d1016e02280270f1200844cc805b0b8e173c2ef8b5280b700843af8027008a1dfc4ce805b0f12266404f83c1077e0274351870b12f2021c458889b0e4e01f49cf83111b3d02760108045004e1dfc4ce878913321d7c36186c7132a25949be889710e23dac0438979013a265c423902b129d02763af8021008a009c3c489990d8e2594361899526fa226440386c5131e028448f81e11422463c461809d014a1d9c47040a1804e01143bf80210ebe26743c489990d8e2594361899526fa225c7b5808712f21074148902b0c9d027e15c82bb12ca25e418286ad010e22c444d8dc30dca171c2e78b52810f1c0c1ba83c1077a4cdc3a080e9129d016e0108045004e1dfc4ce841d0dba45544cb863f16b2016c5b78b6d0042009c238807d9b42263a02dc021008a009c3bf899d0dba265c31f86df132210748aa8789133214044c784a716d901160228afb03750116022802707820efc12b872d0e4e2bec35180211a6e095a022c021004e105400a805b00c6011415c86c7059e02dc73086f30fde08340698257010e077495981af00fa274446989bd12620c2414d839b158e208404e889b05a2409c4f1407d810e011415c80270d8e1bcc00a841500b6018c069825703ba4acc0d78315059e) (ReplayFast.packedGroup 6 0x4421f82b589b63fe2159c55b0a8a30ac75a8c22855710ac2148c32855305545ea905f17c90a9e0939186854308d460a41f3872608bc0f9429f81220cb40e98291053b1e7c2089194853700cc1484299980a164461c42978aba001a14acc6d017e31ba149cb0d18de40c45d44291824e02440e9832d0f3a1f5c455416582ca0cb40908fb6851f1cbc7a490ce850f1104029860d03be4554261824f09ba3d3c807932a84f72e7c56c8b9c84df308456c8c0c84cf04bc981420b849e082c39a85b1215509765d08af11739096626f81a684af2bc460a40cd825e033212ac3e51741093e26f8615034d058630680bd22aa0582122c7d50fee3eda11fc60d204508ce85a88a4844f0b141e342258c1a4554052422187260e5c615421d98ca023c5d3421b887e014c0d842158c4a107a109c7211f21083e5d7808f190108365dc8c0f21ce2f4a105c1b503f102fe2208251017e40ea103c2c508e6038c03e41fb8b622c3a0fcd1551d96069a0fac13b103647f20f9c1211f5d07b61f99020800f001c5f84015802a3e4a0f1c0150a09035600a80d483c300540fd40dd802a03720efc0151da1077600a90628397005455541c3802a099a0e0c015235106ee00a88a6836f00548c441b5802a1c1a0d8c01521f506be00a8ec88353005476241a7802a1092014c0150051001e00381af17de22a40458bec834b37bc6f640cb898a203a05bc25f25a1003611d9254800f2fbc00380b701960f945be81a517d610a4065800d17fa410497382490146174405e81b0834b0f942148443019606d20cdc2351f3d001e06581a9016e032c003819b07ca022c6a682491cde37020cdc08b1b71001e214800d195e2c6c65c8cad0482001c0d3819b02c2074c0d2419b995e198c65d4161802a10f4768842104a643ca003ccad19360b1401b824107ca10a4221816124c232d423b901f105e209c41687e710661f0405680070006427c76781e507aa32dc2c582030b5617ec1688483143d02de05b819b17fa005421e80cb25ce01540518aab04f2229486091a91f86011c1c68190816f2fbc06580b70336110c1f28b7d036b2fac5fe8bf725ce050c051905d0c1a22947c593050f5506ce208871f22f506c62c98bfa835f032c5be41ada55e482c41385d315c906ae2c991b0834b022c0d241a99962022c6de41a79a1e32bc0428c88834b427c65b419ba66a032e0658bf0832b4cfc52240e78c1208d407340cb82ee065406541978ff2149c455419580860eec5f7842907ca065c5f5819515e22ff20cac43f17d63bb45db8bef04a2019c0a78bd1058a00d411a81d305fa0654767419797ee0f940cb8bfd15e22faa0cbc3e504a2110484a8beb00722edc80f882f0fce1e8411a8a451f3e06562c5900717fd032e0658b9a82ef032c0b641739526484a0b6cb9b010a2fb20afc1e50b9a145a076c47709ed034e265840d25ed032e06580a317e222941dd800f007a42545fe80d317ee10fc77690a900ca2edc5e88beb04560cb404881d3006629e2069c0cb01462294007909517fa225413c8bf10c1210b40b1844307764a7c3908bd1030e2fe42628545228e47dc42f88530a5213e439e811b249e193a065c01501da00345f68aed17e22fbc214806107ca11043068ed117d6130c1168ad917f602945fb80cb17d600dc22080cf17a242bc0698bb68197032c5fb41458e2a0cda098c4c50a8a13e2092c40d253d044e01982c5044903fe2388555101d03be262854510d503b65f6866317fd03ae16280e9824e0892073c7e9148903962628545101d029600a860d08823b440298aab014a10842d8932b204a3aa496f40d3828221aa067c12f13f2209c42983c909f2162c38c932a819b182c265832d01932a4c54740c58dba4c5a05fc8a5001e413c032841922a902f6306868722aa16c405240bb846a291205bc42b085e32d2057c5ab0e7a2182055c4d521d5029600a860d00aa10f4574902c81474bb45ff40a1828a411a04fc1292269027604a803920fa044c84b819525e6033c82c82cd0171021e2ed845c80fb02bc00080aa80f310f4092406d9c7604bc6cc405ba3162ff2022ce031ab643b46c6402798a60f946224025810a2e8a010cc4907ca315a00dd34917e1005600d80150b8e016c03c82570042009c1e083bd1b6a27d4379816d0d863d4495d401b802a171c02d8079004e1aec96086f51ed21bcc35f81310442174c4d4401580fa016c03c80450042009c00a801b12ca26540128319244a263c46183c3131a3bac0ef8087123d0096010807d003625941598015132a016c03c8257008a009c20e8db513321c1475986d1060a0274481898f078626344118991019a212c253851922223d1c3ac889706d20e2c3b88f4b1016253c2f781ef123d006e00a807d00b601e412b8045004e1de415089f5004a3acc379809d0d7626e44b989d512220f0c15982ff06de26ac41189c30dae033400d806d13b6027c4ae902b0369027e0fa8641100501b61e083bd0765006e02d82570ef2009c022807d002a00947598079054227d437986bb122227544b9801b00e600841e083bd125a078460885fb1d562574157806d1a290096150805b04ae1dac03c80450042009c6da89d912ee0c6491289bd1c32234c77580871261005603e805b00f2095c0228021004e10741e083bf077a1b0c4fa86f31b6a))) (q (q (ReplayFast.packedGroup 6 0x30245e08c5318a230bc7a78393058a10c4995871903e9006e60e8119046211040138ba503be130c1178f0f079a18345818bf318122f6c188812103a60cb4628917f0fc2204c41381f30e322b342c5859f0b3a30bc8d281f9006e10c41e4828d22c6006a118d0c9266a41940468b868233046456a8f0d2232046411882dd06660282118cf0d15ae44640b083cd0b52094c14382f117aa300c5c08c21055608dc11842f181160a145bf8b7b04820cb41fd8a74850f3c341788df5199e36447178237050d0bc61178b8718122f6c6288287887608c69a289f90f550466013860d046204642208fd7028e06a4031801100560ad45d2915f04aa2e5c1438d1f01de3482143d325175603be0a080ee823308c456b8f0d223205c4306915500e6006408c80cb079a094c8378333050e4b7c345858b0bce0b4c178830b0636300c5c08c21183208dc38d431b81160a145178b7e86172eec0458b7885e31834786823102e2094c56b911922aa01cc00c8119103a18d421382870b160bc46fa8ccf1abe074c41c41198232139427182531e9e0a1a178cf0d046205c488c8bc11e1a01cc00c80cb04a608bc143858b170e314438d8c2e850f18c487990c68463009c1e6860d0c320bc48aa8231061605bc052828706362eea194c2911bee4e6c6f9431b97aa308460c808727350a1e30691550c3205bc052831b050e30345e98f1d27363012143c0330c1a455430c816f014a0aac22081df098603a45eb8bdf07ca050423b901f101e20b42a28ed7050e2f82074c241058a00cc074431b8c1a455430c816f014a11040ef84c3176a2f145dc8bbd025e0f9401b80ff17850c2e60e822f06162f0218bd39b0522380a185cc0900660ce2118c02705e20eec56b816104620c5c5dd8ca3170210bc5ea8c031842024411b84cb0616435a18bc08b16fe2de45bd8b8b045b04a4089c22d022508c660e802705e22b5c0b083bb17822e1c18d823118122f6c6288edd03a6024421c84cb0f561e6c185d08110d10bc65cf80eb85e203ac5ce8033172d03ae98d8b9d01d62e5a105c32d0a4e29ca0d1c027062d032e21e84db03bd009e02183bb079a183430c802702de020c00380cb0346014c2208ef504a2425482f90e1200e43fc01582ab0236051c2c5859f0e32082c14e8bbd180a0a445eb429d87ca0f2414e8be1178e44d4634429d905a3b5c4138eb902622f7c5308bc48347009c03f8b83053a009c1e68083000e01fc1f2842916fe00dc18590db171a0ca45c58b8908e2068a194d0db171a2dfc01b88411712162c999430b96fe00dc21483e516f20c2c5c58477203e05044168ed726222e5475a80e517190c2e5bf8b79058a015c1e6860d087a052426d81b1056a0c541fd8b89171a3d3478a429d804e01fc14e8b82852300cc148429d804e01fc02183bb07ca2dfc5bd803705222de414e8b8b099604bc07f8b88853b009c03f8adb079a020c003861902de183421e8153219e0fec5c48b9520e615845c681b10ae2268a148c1d3065a08d414880910539032e01383cd0106001c042860d0616110477a8329028e06a45dd8c0300c6308c019801122ba0ad41f28c21028211dc15980ca8653457404283cd0106001c2208ef500a6010c1dd860d07ca10a45dd8c0317aa00d40938291226a133c61081b118450a7e6c9829f1bed0c2e78980268347400c89240278086113c30c8639065611040138251212a019c80390ff0072046c2cf871905a62f04604858b0516171c1628235148a1f843f2867d0f6a205c445836506ce1e9c1948391055a0ac412f85f300de29bc0d1877906160e6a013c027060f30740408bf2804f0cac220805300860eec3068ef5068e094484a905f21c22bec80390ff0056046c0a386c3066a082c604804307762f040139247060d009e6d280271d010d1e1a38c2e869b35a46fe803306690d1e195806b06760cf460484411dea2f040a080430c1a0d1c0d48c532092313a1a3c035183a090419c433da64a38ba19dc4411dea3fd40aa8e75045600440158bc1056a302419cc2c5183a03a45ed43359c9237f46b48b091b350cae6178d25170e01ac2e385dd097d009e267829080370f34013801b259e2f6a192c279030e0c9218bc5c7079a0c5a192c4e1218241bc8fa4321a45e0cca18fd15520610c6e017802d1ab50c6602a82790d0e01d488c90c11df208fc0db4317991e34a469884be8003214c00092c6862b10f416986cd0e621452188c43d03be136419b8b0716062f6c052832d042e0be458e830f87fa296a186c6c9206a12120f5cecd03d505a60b4847a814305c4050430988de11e442841f9849e07e2183c47721fe401c38c858b27090c1625f8e4c860748bc180d27909ce1a3c2d242ff80ae025401442fd8c9a3d2c13f42f998aa30741028c0885eb31540c2cc1d185e31448068c08822307743ac81852306006408842f184822e72175c143178907860f0884885d311fc84342e39f1e41fc0c2833285c311c42c783c482f33eec1d48d3701563e5495a81790de248cc91685b721f10b7e3358b94847f10f411f42dd89ca3eca16dc4cb25dd0b661e6828485af10a42158cdc84b3184412c40af8c1a09e434380af0c9d0b56048812701590b4632b865f19f50b3e13c80c520610b368f9849909ae1432163c48b1ff50b060a18a80857718347dc42b99cea) (ReplayFast.packedGroup 6 0x306421482b7104e3ae40678c210196072c5ea92cf1845033e01b842903a611040ef84c30c1a157411a8113019e42bc5ea4209800a0f3400380890c3205bc221815d00361a1c45280bf16fe16ac01e8b8f07da0f5441a8829170610a4957415d800a006c973815d0412082e1838ba48413006c00292e702ba11041e6860d212a094401c863321fe2c741fe86c305a62f045178c0882bb11041e6860d000e023404180b5173a2eb484a8251007218cc5cb8ba10b1610a40ae82b6801b30bc628800d178107e63388bb283532e24000c4cb08e2155407f800109ed036623b8035101d009e11b8086800b009c002911900360f3410b8b1d07fa03647eb8ad50b5206a417c8a5b04120cb46c68da91a92164c1628a5d209629620d4c1a915aa3f5c0dc8c1117a62ee4602832d024e4e6c2148a2902aa09ba0dcc24103a606b421490c3179203a45f141ad977a03a45eb41a995aa3f5c0d48d591be6362c093939b065a37dc0aa8a2883532b5411a81d3183210a461281138b263b3c1628bba81b3006c1e683fd163a085c12980d905f2294c11d822f199d0366089808b16fe2e3c06c8b828227094c08980cb0b522e0411d92ad17a9044e5c0842f183230946018c21047606aa06cc42915b102f63d084cc812f04ac04340458116300a013c00500ea446400d83cd0c1a09e434380d9114a431444a831915f6455486085c304a2003c0b8833120221a3434b927907461d640ef82af0c5a2c741fe9001227a0c8c3cc81b9012e32645148a3b067e28b2002c01b079a001478684411dea2c740228ba5000a006c78684411dea0f3458e804505f20ff410b8c0906762f0411a833d028228340a38026808b457c021c429008609ec5d64043885202146128c03017a2eea002c00515aa006c02183cd163a30245d28c55170e30bc11b81d3086a06b2021c01b079a001456a8043163a0a2c0228b9d16ee348c11b8ba1085e044c043820302563e1c5cc8841064241fa022cad5079a2c7403f8b7f171e2e0c11a81d3085206b2021c3cd163a0a2c0218b9d16ee348c11b8ba91742050c043404385560f3458e807f16fe2e3c5c1823503a606b2002c01b079a0ff458e8afb07760014029844104a2425482f90e1200e43fc0158147245e082c361873505a616941d488810d3a0ab47f18273043207cc7b984890a8206a45d28043066a01146b98bc1058a2a6a0f9c60d109a069a0d4c2510882401c91790ff0d86438439a888107520ab4139821906460b9c89e85a50d3a0b4c38c858b20be051c08d909500560aac0f981f903520a7461b41f3973a28bc5cb41a9a1c20aac12883a9055a09cc220900721fe1c642c5905f028e046c84a802b079a07e4250829d051a30d42468c30822701fc5ce8d23234e2e82057c6711729001600d83cd07fa2c7400280af02262e1a002c01b079a2c740028427087a06a403f823b172e2ea492a8ba083532dfc0cacb79171e02f45c1400580360f340028fe1170e0f342008ba5022708ec1dd8043178204f46048c55058a074c148811317b610e462884db02920c5450e4005803618340ca807f04762e745cb8ba7175a046400281a917550656306801b032a178c1e6840116fe2ddc1dd83cd0c1a010c5c48b79058a0a445bd81a909b605245c683150132123424f8a9c832b07cc03f8b9d172e06545d641f396fe2ddc1dd804317122e2c5c78b79052207cc5bd81a917190a4e01892d0851b2b242e785d707ad082e344869483f318341d485731f721d2c0e7825f25be058c2d5875322b506562179397032a1ec20f9c42b028244c442c81958fce074c11a82c5006606520afd2db20e902be6478d291a76345c682823b027a02ba0aec82f0fce02ea089c2c50066017441c87b10f561f9c419815e818b052415a40bd8b260b1411a91be81730eec14840af87d2021e2c984350ba1009e1dd83cd0086009c0428087085602bc1f680b90652362c1618d8e817335746a38d59065a103c15b40af9aca38ac1948d96810f358c14f80351c35009e1dd8027069a021c7198d5f1b220fa418b408787760d34218808707d22b646c683171ab5021e6088d79022636a2013ce031c5e35d40898da4800b10bc9cb87ab10660fb4221851d091a00141e885c91071006e00d8087212a094422090070b1600e457d80bf004e02bc12a8b9d17422e5c0e9823508524c62057c01b010e2bec05f80271749021e043801b15f60eec1e692e704f2229403a80bd018a3f0c8608019001e00f4023838d05f63a941578313063a068c003808916fe2e2c05c8325171a0b6405740b982ba2dec05c829116f1068e97382791f8643041c68afb018a22940238ea5055e40fc827822b017a2fcc5c38c0918a2316c09b802f087201743d587af13f23b5c5ed82c1064a314a043c01b15f6009c3068639063e021c220905f1dea43840a38ba504aa0a4c5cc8ba102ef4e6c5cb411996ee2e645ce8ff7172e10bc0e9802f00ba3aec10540878036021c3068afb063e009c2e38255014b2ddc25f8ba0810f183400d8afb063e068a00dc1190462110401383cd0c1a186400d816f02ee023457c8b9f1806077c05284c3184210ac2ae81f317aa42bc0d48bbb1846306404390a683e708d460c8087006e033a00dcc1d0c1a04641188441003606a48578027174a41ec0ef9155045e13942718b0317e6)) (q (ReplayFast.packedGroup 6 0x94487f915515c634342dd900a8037001400d801f180d065638a833280df46d43c0922a8027004c037804e8027014c220906d0096004c05740cf8c1a16d4805401b8c3205bc0068005003e033c00d80ff174605960428c1a8037110400d8c43174631142158085010613142a28c1b000e094482f8ef5185a046c42a8bbe8263063c0b4811197b208d47748a0281ff11043068053034e093c128915501fd033e006861902de02fc00f80051886306c046800715aa3f5c5df822d17b1007e0068441003e04440ee80cf001a014c220906d0222077402580af111e14cc2bb4111803e003422081110262033e0b08ef502ca30845ea8c1f019e2eea027c053088241b430690390b6a02bc7a5804f04fd04c6088801f001a18640b7806f026105b66108141177501be029844120da138c272860d0b6a45548058f4f00de4caa0b2c08501d504c6088801f001a11048af90af008604c41f980851759058605a808d02d901be395806f206504460068053088241b4025888f15ba4b4c89b404d827605045db401380a6110483684e309ca499430690390b6a3d3c13e90f326564b7c199804d0222014c220906d009a1834314872b002504c660c83f3184903fe0f980a4815f16d496f83e10e1e14c2052c6331e8249aa034c039029601a204bc14101b101be2dd82bd03b20bf2009d155206616ec00982bc809b043c447401f801a014c220906d0c3205bc306828b04a24554319926b0d8606d439a81f320be0194007801f08820194015800f023618640b780530c1a45540f9863320da49ac3618719098618e481981470b0601349c7808317ed01361ee83e30c1a0114026906110a630d441f84450365013621584f9008b1574964401f89ce0c0423392c4802f10ac098400d803e3024006801f000a30fa006c01f170e0114006804d1e1a005c026c5b500aa012c0b081cb0d4100360068f0d001a011400bcafb0c1a16d47a592df22aa171c00f81a3185e12fc1f1889107b246d48a98017009a34047528b33229618ac2fe400d803e01142da92df244e46441f1906f219200340508286808b011400f8c2e808b007c5c38045003e31542c9939517b610d4124812b0d361742022c01f170e007c62a8c51092208dc34d81aa803f001400f8c07003e2dfc00f80ff0089007e052861902de001400f8b8500de0584781406f800a007c6238b85014a08241f78f03188e032c5ec80971859007e052861902de079c037816116ee3c3430685b50c963d2c0db801707c23c6c00f8ead272a2dec0fc91d7171a05ac47f406f80de3c340f380a500de2b6c30c816f03f501be0f38b8f0556079c0578b8280070424001806e815f079c052919d16ee2e3c9ca8429006e164c0f6882f104e1f9c3d08eb9015e2dec11f8ae30e5e48bc1158337032a074c196816503d22df41d48153080628ac55141e7814a18640b7860d085e00bc12981610b6a4b7c7a581b7002e22441f18f0d2072097c2e3939503ce0a32129c26704a63c32133c267233a4c8c1fb91ba84cf094c7868253014a4e541338f54851b4b445eb4267805e10bc25f807f03da0a345cc4253814a18640b7919d24ca07ee025805504a6223a0dbc60d22aa10f40d381b714ee08fa0fcc60d22aa40e42da827725be1dcc1f087511d4a48cc24a8f4f0bf607ec37740a5800a02946038b7f008a2dfc07fd19d0a21029614f80ff014a18e4045807f271e012c5d441e7a44e12fa052c2671e1a03fc03f80a504ce03fc5d0802f085e164c0f6882f105a1f9c3d08ed701122e6c0fc8bab0ce2079c5d941f983f215545d341f987e610bc0448b9b174e11c44318b991d6a07e2052c2671e1a099c07f807f174234cc052426781fe00bc217829f233a022c832888f221a05c412f92d117a9080e29a83e081ff03fc5c541b3a5be0b1c1f040ff853e03fc025888f114a058c118917102e22e3492c84450a8a06cc5c785b523222e245c192df07c611c401b873d224a44fc29441b3853e03fc02588a517023ccc5c140ff9e1a0a7c07f8b8d25ce183430c816f17064bc401b91550856080c5c78f810b6a2e2412f827725be1dcc2aa84710e9648cc8928b95105e1e8401b8b33045606cc7ec4203806e10ac0f688270ce22e5415d8eb504be2dec11a826681ff0a7c5c192f125ce2ddc5c18037089218348aa861904062e3c7c085b504be09dc96f81d30e7a2e3c2da84c50a8a10ac0b78b8908e203fc892917b105e209c3d0883f0a4a0d2c245822316524d9a101cb83006e10ac0f68593105e20b43f387a11dae19c45ca81e783a610ac11a81e703d2080c7b0825f04460d141a1813085570fdc5c4429f800a310c155829f056a00140458c1a856b183430c816f000a0ad4623831f0112001a15ac279000a08dc616914f010e02240968fc3000e05c457342ab800a2e1214fc0051e062e1214ed11b00e5094e3d48add087a183466b8d0d04a643fa0f5c1eb1d410576218815c851b20c43d9934484f707f41f0426f858a04cc50d4209846a08ec660415f87e203fa0aecea110ae03b2089c4772709033e048815e803711142248d34800b0574002801b079a033c08982310412032c1884209879a2c7417a4113819e0574002801b079a2bec05f8b1d17e62e1c09b823b181231540438c2e819f057402a800500360f34003808d041208c46018c2507da) (q (ReplayFast.packedGroup 6 0x1104128909500ce00e408d81bf1aad04f60418bb081971d7c31e81b714d901b632f8023000a02245ff4023804601b462940c9887a026a036c0050046013e32f8c76804701b433081e703da008c60e90e1170d008e027806d03ce07ac0f681b307721cfc3af8005086a00c40f18e2508a20154305823b0192052489d8171104a498c01180cb1abe1c4409e805d147e282429087aa819308ec3058d91038a133c06441e3809e10f404d81e700da10d40f1855717b5078e11d860b1bfe3634267832d019304ac06441b38cb62bec39f81b3183a012c02a875f000a42dc8b990e124b60e8c6528ceb0eb616a41968b33154e1dd43bd8aaf155a18940f141b3a2e6443412f8031086a06ca0f6c1eb03ce01b402781ed18a210c45c38fd715aa4ca4540908f10a507b60f381eb04762b7c62841eb985e079e32f806d83d601b40278005182a06b47eb81b995aa2f9c0748bcc835b022c5c9406d800a3164027800500da06b461d8c29000a43845c9804f0852001411d81d31eb206e45e6882517ce4d14267832d025645fc3d541b99cde3192036c005035a30ec21481ed1c7606e466c8fd715aa366403681e71acd07b6222854f03da2e4c637844115aa417c12884c5179a046c09841ed837231ba0f3c32d115e44b454041ad800a3052027c1e70cc206b40278c1c83cf06b40f541dd810a2eaa0d6c65f009e00145d88005010a30a2027c04f0882438482f8ef504a2046c0a381dd185e314c00281ad08a231445e084c50a8e04c20d6ce87035a34fc6d68b231af907760278441000a417c0a3811b1dea43840d583b90852077463b844717c231a45e384cb1ce10776220800520be046c77a90e10cbe153c2228251088231bc5e681bf898a04c20d5c65f1875013e02781ab170d06de16591c706262aca0d5c1b7009f07740d581e7009e30246298ba50ebe07ac39f81ed0b8e12fc0028c4102a607ac1f1843d0aae2f6c26d8f8f012a41fc84b84db01322bec8a083332436132434981bf07be3a9414482ae83db2f041248435000a0b1409e905b17b6052426d81ed062a40649618f4700dd07b60a484db03d9013e0d581e703d6196c34d804e83db0c5451241eb800a31620f3cc2f035706ac7aa85c7264212fa0d5c0050355077e11d8ade83bb010c00281dd185e0ee40ef8b7f19ce323c6778ce9098a07620efc1dd18a631440ee8c2f037230220eec1dd036f00140db41dd80fe2e745d08bab03722ea20ecc45503a6182c13682351f9906e61248ade817f3bfc05f41b58c4e06d47a041b78cbe2e4a0d9d2d117b506b674385471d1506ae338937e808710ec248804319b506560ca85a900ae069a057d2dd015d03b621880ec834b04f417541a3886e0b820c2c147057105fe21b8212824b10dc092416f886e4a7a04fc035013d032e00880ca814b10d40524169886e0b6a0b2c42903d903fe17680fe828b137483b41318862215208ec2350239044e11c8fa282230ea49b541078872218a07fc2f724d103760be9234819711a406e84a0817f27c45458a84801b003405f80cb25ae376a075c16914723442067c03500622de2006c00d07a6378a065c5530a8e376205fc5671bde153c6f440afa0de474c2d440a580624972037c58d1436288c19f8a1880bf017c67381411939017e0a1813d1ae9013e1828cea808710bc16b402584ee05fc1c7401f95ea2e52009c01314e20d5454b83411549006e55c8abd15a61dbc55d401387222a54538400d9d320692002c01b000a30fc006844100a6183483680130396135c00f80250b6a4b7c7a5806f036d009600d800d0026007c17c82170c1a42e402981cb088241b45ed8c53183a00945d2816b028a3f44521826114aa3d5c1c491e71679009600d8c09001a004c00f8c1d0482183485c8bdb05f2085c02981cb088241b40a28fd114a200945058121024e2fcc56a8bc0804b0554025805300be01d4039829d01aa036c8ac81da803f2bec00f4013801a00940218053088241b400980af0096013a009c60d0b6a3d2c029844120da1384271801300df0bbc1768a6480870034029844120da00942da92df0e1e18348aa8251200e43fc57d806f0149009600d8043174a31546288c09185e164c05f82f9183a09040658bc1004a2f6c7e8812f04c2041c8d240cb8b2607aa05fc01b18aa3024617859318a22c0c0068053088241b42618251200e43fc82f80ff0e32046c181806902262f02021c01b001a2c0c05f8c55185e1a6c0c24025a342003200dc0050086301c00d800d004a18640b78225008600145d181651746014c0e58c450882438440a8251026243fa012c043000a301c021800d003600140678217188e306c10280250086001400d800d0882032c0ef8bd9028a2c74196830e819f014c0e5861902de110487080bf102a094487f818f188a2f645d1816b0221010e00680530036072c30c816f0882183483684d70086033c8aa81c3047d010e0218c11001a18640b7801b003e19d46014043801a006c30690b90346010c0428eed01d5010e006801b0c3205bc00f81a3184a06ac1f98eed008506ae30c816f003e30620d1c61902de007c029844120da130c30690b90096068c7768ee304be06ac0d983f3035906ce77681b883572f545dd832d03a608d409393430445068e5f18c251dda03a45e4401f80a6110483681cb0c1a) (ReplayFast.packedGroup 6 0xc4c38c8792822f132c305883d046a1e84206880c80530944220909500ce00e40ad4017828605bc61d8ba1000a112461c8017040a2f5a00bc14302de30ec10c8199000a30e45d080530856051c602872104420a6461b820b186a005c5de80391dea025420b84190132045c837864b25c616d40fe8028802f1c8411c81d300660b140a0801710b21f9c3d0881903ca4a8c1b3866b03de09a47634221980a039c0898bbd064e3bd420b907c84332e84109c08317dd082e0a3817509c24a0474a801120de018c29f84190c9616d406b4209865a216a102c23d0249080e11e8449024905be61d8005112a467461c8c2d0776110c1018c35030e05ba101c0051872467461683bb0886080c5f7860908564a3a101cfd702df05bc5eb414382862e0a0d0c5b5040619420a1cafb180a3d5401781a11876050c215905d0f621e841248b71011244345f78c2d246e0eec24b8c3483433d544ff8afd000a40c461c8667186d057604880350996048c0ae8ea11f7a068478041fb8e4210c42ca90b303f620bc208928683f710c489790b28007133c0b5800281d7111407541f987e211c455f41f59d763b720f9c449088a324a0f6c283142d034e305826301a6297a0f5c545098a0f9406c41e3877210c458a41df8122297a0dbc431019906ae2a5848d07d6102c1dd84c5228e20d442f83d10c7e1492075c4491a8103461dc81aa812f151426280968117022c613808b01d6022c06880b5183903ae0308c1881a303ac04580d1183a06dc7c48c20836f306460f83b908e213142a2842d088a4a4a0d1c3f5034503ce60c83f1183d037e8e486f926623dca068c08b26a23062045c0f30116037c0798c2e811703447c480f31706022c0db40f380c20d6c337806101e60d6a0b3c0ad252a0d92079c0610416316c068806103c603ac5d28f0d02aa302462781df187e4a6c2ba80f307c6098495240d182ce30e406881678cde30bc03081670679079e38e8857203d059e0308ba501d6131422981671811078e3348c5483bf0f9c88741dd88e242cc42b819282cf165401b84330772059a0e2c60921b906de9a88c2e836b31345f483bb02dd06b6736812480530144014419d9c060b146ba4193898a10dc2a184f4831f04cc4f341678c12090c406413d81c6313a075c0eb184504362388555214205048a140f38b6a16f41ec915305fa126c23290ee81d7314c0ee80611869032e05687c509f501b60d68c28809f4d2c8084023972601fc5d8401d80fe0462006c00d000a013c629401b801a314c006806d17190036011875f000a006c0068193003a032c1d8822101d6136c0a78eed062a03cc3308df504de357a079ce0b04de35f2075c553000a03ac11580f30e7e11443308d91038a04840b392d9048a217a079ce371b5a382c0748eed1af903ae2a9800521d2316439f84510cc236447038d5e819700740118230803b064c21e800d0aa6006c011875f000a0e5c079825121d2316439f8451003a023c84a8067001e053c0658d711c0e368a00ec43d000a094431e90e901d6136c0a7801d062a3b8497991cb146229f41ac8a9881d700147d080eb031e06dc0da40f3801a006c011813d000a31640ef808f01e62e1c1158435006204dc02e87b10f4230fc93f8c0881e7064c011801b001a04f40ef81e3000a31645c3843d0ebe001439f83970aa604dc079857d0c7a079c55b8a41149a043464f8aad06822a82079c43d0ebe1cfc1cb855302c63e3c2be80050c7a2adc079819d140d078e0028c59011e114439f85531f3a078c11581eb03da329466192cf1ffe20f20f6c435006201743d5883f249a14a20f5c16302ce223c6d141e3800a316439f8397087a154c3af81eb000a18f40f38ab722ce29340b3823b1949077e01192e6836f10f431e8a471412141c31a8a4f25ba0d2452441b581d6063c0da92c3149506d6075818f1499064e00685530036008c3af80050af60e5c0c983b1036a1c7c55a8f47156e1cfc62c41b59d0e19847174193827a003400d80230ebe15ec2a980050326110412881b51d0e1cfc0f382351c0506d6128875f000a110431e80530772154c21884c502761c7c5408853036e1cfc2288ad10f7618140da8632836f1c7c1cb8005212a382c01c82351afa0b140fa4193827a003400d804318a2064c1dc813b0e3e27ea0c9c0051d0e077c677413d803630ba006c01b004600146f081e30046006c6e3800d027a064c3af80051bc210f4128863d0e7e06dc0f5c75f0af906de12890e91aa206dc6dd413d8ebe00340028de10e7e15f409e81938a9a375a09eccb3000a378421e875f0326015409e8dbb0aae2f440e08d51036f06dc4084193832632ca0f3c63d151900360028de1001a078e3308dbe801b3764262875f001a00146f0845103c60944220909500ce00e408d81311aa1078e0028de11bb20ee465981ab8062125a09ec70d0eaa1c3c0d3401b8cee006a065d10d111e0a74138916705ce036c75182b1226e17bc10c401b835601b401180050cbe30a432f843d0a9e1d7c002813d03c60944874863d212a019c007814f0196141c318807322ce0ac4798801a8197094432f8bcd182a0a8416280ca83c700145c9413d800a1d7c32f813d24a506ce09e8bfe8357008c03680050cbe06ac614865f088a153c0d9845f172631bc84a90a700722f320d9ccbb1bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x3bb45dd8723183d022e07980170092014c7768bbb180639d4015808b00c22e7c613812701222bec32b8ed51852209c00a8eb91ece308a045c2c5024e02440298049000a30a475b883d18461fe43db87bf057d014e05480530116309a054c0f3002e014c03080b5184202a45ea90db1776407c4168ed71842005c5dd847700a6018405a8c27085205b4390865709fa0acc61440a99842132c00b805300c22e7c2248c2708520ee494e409788e21554265842907721c8409790dd0c3649ba029cc21002e10a41dc80051852300c0298c23098a025c0ec8b9e812f01ac07980a91776014c61180170092300c01b8c21012e429c5f640a9800a30a422380490882308400b8429215e02ca029c00518520124601844100a602d477a816d17760b1407980a88167048c5ea40a99842005c23b80490852197c9cd83c718562f54070857321bd014e024805301522f52029c44100a609640c3859721163f0a054c0051852111c61080170852048a024c231002e4d440798005185202cc00280a91e1a012421e872f0aea030c60d8c23183e0fec2a5848d059a2b0a061c00501523c340248c23087a15d4397921b17aa133c5c0888f02c610f42ba872f24362f5457c801715f6307c7b18bbb02a63a348678add0aed012686a9359246e01247d240a981e630840028c290152308c7868b81000a30a460f8545088e005c23881ab020e306c8b98bd48153111c05480b38cbe30aa054cf0d21aa012401e801722e23c7c60d818b02fa2be457d85731efa45dc0e680b30616407c054882717aa20cc0618b728167005c0598c1f07f607e2077c157042a43a204ec14b215e105c04e409788823bd40778fd71a42025c68140ef83fe351c0778d9483ff00140ff8429013e359c08b8d5883ff111c2228e3c828b17bc1584111a12a004421f825100ce443410d811124ca070c19786310a1205120c8c24d0806064406d91368223131c96640c9800a006c06b8cf719fa332430580c9049e32aa06bc72f0aea04447a486f120250306196823d081101fe26a8f7b02fa45c42b8926d02a648dc0c590d501ae07347ad800f03fe030200ac43f02aa3dc43db857109aa014c7c2801500fe158a0f4c4cf225507262228204832b111c0ca40d5a21a09c4025926500a600e406a81c9248101a630480688393012c01c814b012a068626882ff24ce076a06ac04b111e0a7406d827b01a9013e86a800f246e09d40be8ef502a2105c078926d009d01462da8050833f100c565405180a20bfa06ed15501ba19320c2c41922aa16d47c180dd8c9609cc152889d03a214bc0e440b984f2012c0d08892815b45cc06e4017802e3062055c35d03d101fe21f80530362184c0aa87b70ae23dc435a8015092a02aa00bc017186601fc0568eed180a2ef40c28c3b233a22941198c2d007a02e45eb4185980a061461a8eed177a3adc83d8bd6830b08d47768bbd058a074c8d1821b17de181483d813317ae0cb4048819f045102b65d0807f002e30cc13b80051872084c21f8e751dea3fd40158bbd030a08ac6028bd703a60b141968091024e448c3fc87fb0f7e1f640568f6708da1edc61a42779742005c619807f1876084c870900480ff005c6198afb170601fc61b8277000a199c61c427780fe30dc32e8c3a80ff01fc5d0808917de2bf48188c3b00fe2e840448bef085e301432b8c39087a026c13b4159a59a100c0ac913684fb3bec1ed4277848a2f5a137c07f175d09a60028c6d15f62e2c03f808917522fdc167866718d508861228bdf02e202840d28220848b09149a2426797ee020c5d44263888a31da130cb7704122e4a129ca6b1ce9093e41e84cf1f8106be0a2905082b310f402a84d5092a069c30784c71126061c2968241035e0ba40ac424d880609320e1c04b00aa070c24a92e1226d093685b8a91226e0b9c172903c849315d41d4804b22e242dc92d86f12039091675d883c848715d486783a91a6d050e0b881428483135424a852d03761cc4286411582ea045200bc0171831048e08b8c0280d3048c265823d00d108fe09d812f17a1022e335808a8473001c04482791f86001411c81fd030e089211cc005172210ac948422d859e09e403a800504b6483a112cb7b040a2e42017c02f049a47020bfc17f1901088e27492f5088610ac11d876d025a2f4a050c1711f663e3405040dda46e09d406e41bd885604b609684cb0379088611d905d1d76050a10cc20517c508265c8800916f907be5f284cb03dd07f65c6808917f107be2748b9117ca4bd40dec60b04760cb420691f0832b08145e8417f840a2f9a0b7c667171d0496631812517b905a663a812517c1037e1d4930f0f2606f406f406f86a61894037415b86661c4c0ca40dd82fa01cc00c818b09c2165c871906f0d3203720a1c60b21963f62034c20902fd005e0a18afb002e01a4223842b02b62f5c08b8c0482b7051c82f900480d3111c2158bef0432023c616860b111e058c0348bd70246329c42981691872425401c815a82d3023c616888f02c610ac223860b17ae2fbc0918ca710a615740b4415b977a41d461840698432023c616910d04be223c025860b17de157457e84470c72014c21584e9247a490461a84c50cae30e4128844100d2019c5de8c050236043c0e981a7058a133411a86110ff63f348788ed7127e24cc27c857b238e) (ReplayFast.packedGroup 6 0x9e0bd805300fd007e043801f02f6009c03fc0871826303c5e98005088a133c0628c14804f021c0bd802700a62f9463d8557059e3202029c00500a601fa043c12b15cd01fe63e855717c5014e00280d7003632142ab8be8803f12fc0138510803b000426a8571003a05d408a906f0a750076000801708522bec00e8619003e10fc73a81550f6e00547768f71001e1b1438c802507c60f9413e8c0701e62efa012c65704ad007e00b8049003a05ec0008afb02de15c432b8b9302f20b7a00ec001009200748708ff5087e39d40aa87b705523bb4115802b1ee211b45e58c130e32049c04882c5065a059a00ec0010092005c214801d17ca2e4401892d104be48dc072401d800a01fc00f802516fe08ec00e4025846a001403f801f004a0464214808707e23d6402992f0810f025c04384be812f2dec5bc8b93171209b49818827205101fe21e805522e23dec9ac923703160e2c12c8f5b1a39007e26a807f02a63a3400280230cbe007a029c24517b900967fb8b7b024e2de2000c09700a6012400b8afb004a000406e8429019e1c8404c80f9088a151426280fd0496165407d40fd87722ee423b81c481f71c841dc86092162486207ccbc7181e03ce2ca80e681333f5c0a3842900723bd404a841708324504332909701320c9c83783330d2e492432b80f307e6036402893150226304206cc0d9182903ce01c825700a24c540cf40df981e03662ca8112819f3f5c21483b918ea304c5d78545098a076464080cf1796050472a80d8819f3f5c0a380391dea025420b841922823dd43329097013241bc199868b0d2e014463d867101be320a028d2e30c96076c028400188520ee40008c6917be31b422284cf065a08f430488450ffe08a40e98c0c800310a41dc925900021c8406780fd01e62ed45f08477088a15140e240f387e603e432b80f3059e072411e80fa81fb000406783f301f23fac11580fc81f303e4222821881fb195c07983f1059e03ec222812481f72eac224816881e7098c0bf40cf81e6033c9cd8205088a2f1a079c0b50cae095c0a8812f040609748ce82cf07fa4c5407d8a36819f2ed40f38be0804b025c02980170a32009407e814721b605d49c992810022018c83793130ae6120c39b80cf01bb317463680dd1819033e0678a3d1786083406ec3f115e1033e2148bcb1906318c38f810c804b012404b8053002e2bec01280cf07e23172067c05315f6005c0248097004a31b4045caf11819013e32b8c6c804b013c000802507e208f422b8124804b195c012808b0892081405acaf117a500967f58ef502a2095c12e8449004902be1028bd2804b10643358667015e455410c802501ba06142db81b5113a0ea42b981d0816704bc0a08bb4811705dc5cc40019caa2f9409784290002318a027d0c522e2013c0458b6b07f6120c05a817f03f215cc067409780a6012400b80b3012e03cc08380f7171a07cc9788b91171213142a2872108520ee4238819321ba186c8b74107802e01240799173020e2e445c6828503ce02845bc4107809205c444a8017077200c40bd8c75092e3202079c42921b602b40798b9116f21c840868b8881e705ec072ce55260d025e00b804900a602cc04b80e501e603de0bd826e81e707cc11240e5802e012402980b3012e03945c684450449039600b804900a62bec059809702f603941168c8081cb005c024817b18ea111421481ee81672e2c0bd8c6c812f025c21490c522e2022c5b5822502fe047c0f74097812e39540bd92f0812f4c1c5c88b7b16ee2e24224809680a7012400b80530166417c0a38ad5000a03946378c6917be2f1475b8c0c81cb4254015905f028e046c56a800524b2057c07280b48167014c0249095001e4354015905f028e046c56a80050332005c1dc80b318de2f7c5d48bc5181a0244162826d0522074c11a9303008200fc3de87e1104e029c0f290a102ca1f32059d05f028e001405980e587e210a47ac8bdd1816111c08b40b3a12a003c86a802b20be051c08d8ad504a202ca067c429088e197c5f48117182d02ce00280b3016a057c265936d17d102d65ee939b178502ce1d4857311020ab439d81f705120bcc07b8f5c80a7005c024805301664bc402983f118ba02d402940c38036007a05bc0b7221902d61f88005016a3d62059c0170092014c97880170092014c990808ba2e23102029c0b300a6022c5c58b8d098a2ddc0028b9308520ee40ec8b7e80a702cc02991730142033c0618b8b171a2de45c2814103d5030e0028429018631bc1108c0c818702840d280050186038663b824701c9030e05a80a588e208ec05240b380a6001421490db02ea02b4011808b17162de40a084770cbe2e541d48573039e03841e382c516fd022e002808a80a702cc029800525ea030c6378c6917be3a5c26780c5865a08ec305817281870014061808b8116008a061c05324b24bd401880050852030c5f38c7725a20cb411d844500ba05cc3d5821f22fd030e018925902be02d601883b9092e317a029c05301672e2c5bd812f085206a2029c42900624bd40298bdf270e02dc91b4053806200140298be70996057c632405380a6022e32e84be80a745c491b825f0446111c0de8bd8809302cc024805301162f5483d816081670124029808b17aa02a621f8eed21520044062408b80a6012400b808b17da)) (q (ReplayFast.packedGroup 6 0x7c0448261087a07040d3815b0046183c5bc84db16fe00ec0ed8235058a108c085831500de0a94507401fa5ce10a45be823b0062007c8208bb700ba02ac3d6401f838210f45fa8bfd07e2047a006cafb002e01240008003001a3bb40158083004a467400f801c804b0034776802517a62ee43918c0a804b020c0068eed004a00740d9811d172d00960068eed0082011422f8024808b2f945e5811d19010106886827100962bfc447825102220a7406d91371d46405c7579167028a0642015c01707722f445f58bb7065a074c11a8291024e0244162802b0fae065a015c0370f7e1f8c41580a703ca42840b280c703e21f32006d2e7221a097c21483b9005602245bd8b7f25ce467479380890c160824223910d04be08d408e81e916f200340fe402b96fa0a4c5e840298336480c013c5950175008e09b813316f1008612e8bae803f2e5c3918ba6801b012c93284d500aa10f40ac81a70386183c1749079065e06ec4478625048244dc1f085eb0b721b3c164908480070004024801715f6000c00f800d04ce008c63780210529008e047860b188600a48868bc504be303426687f91056428462e400d803e000c0008049002e2bec00680230056009c04e402b800a016c21480b901062e5c390810d174d009e270800500b600e487390af20fa06240c1841920de0ccc34b8051004e020c94440278cce2fea011c00d000a10a41dc919d114a225403f8075000e0064007818708860f9409d802707724a440114027830e2c4c1008c75080a052c268846d182600dc852400d8772025c022800d036603ac04e804d004e016c0278083144e2eaa013c04504a21104013808300a62e5a013cbf9037e2eda006c045001a1c84013865708520ee41238c770c120102013c00d0e4210a41dc8029215e001c20b813b20fa0c9c06f8a2701b100360228099009a013c0068c811796009c63a400d808a0134027825108824254015800d16d6019c04d8c4b07ca038204dc045011e06fc6224067979a023c5df400da12a003c128844100ce015c21483b924ca4434447924115fe097c0c0810f034e1814307809b001a305463b82a103a611147e9400da21a09c493284470cba00342c48c7315220f8c853400da3fe003409883a5098a31e204dcbc7177202f488a404f97fe2fe40278bb6813301ac01c8029212a026204bc097013606cc05b865700b502e62148bb70e4204345fa40b784a202dc0418b97173a11dc11a8b97174e03d424180e313d902de5cd8beb176e066c3fc80ab905642845fa409b89c2061c2cb818b20de3f0c447853f04ea3eac1994099841e312204bd1f92342016c32b81b280ff00148ce8895000e31240c3860924ae434c6224053837e2eaa027c4c5211e214c0764041888a4482014c04b247a0352013d08f10a6191a00fc0010082000c0008049002e0ee4973801f233a09e411c8fc3030e495a00fd2e71e4e023c00f8b7d170a04ec025923d03fa423c4298fd51711007e1dc80310112001c02584971609000e0008049002e007c0018267005231b40278c6f0043467462183e50115000e00f80010006012400b8429077200a4010801d00b601fc2ae80688043009c8ce8007052e00845f28bd90e42182411e83e5209a2f4a010c89502c6229401e919d08520ee42658069065a3124010810508861f5c3ec883708260f5430285ab1f15009e21483b900a6009c2ae806b099601a41968c81041e111c3058c490826223c3ec84c080ff2e6c5e88bfd08924ba2029cbfd032a2ffa00fc0010092005c02992e70082000c1dc801f03fa46742228238803f3c9c047801e80a7000497380010092005c0298269002e0124000805300fe0014044919d044a110c5c2407f800a2df45fe8007023e02e4081405380063c9c047801f00832fdc0448b8a803f111c21483b9003e02245bd8b8509960cb4305888f0826058c7df401f96fa2ffc2a88bd0803b2f440418b98800708fc5fb812117bd000602480170002007400180a92476007c02080f725e1010600f923b260e00fe5c88af116fd007e21e809b09b6052474680c2800700040018e7500563fd41158eed003a005c00f83f11c2200fc5ee844508520ee4267832d230e42c409387e1177216540e980ab022500fe00b804921c23fba00fc0170092000400e8003003e39d40158ff504563bb48708199004600fc05a8be4807f111400b84290772133c01f8af1054e2ee201fc01708520ee46098bcb175e0cb40e9829b024e024416288ab008200fc76787db0fae164c3f387bf1056079405390290f99008e63a8af1181d007e73a800f1dda4384452802307e23d645ee8e75001e229477690e10cae007a011c023004f2f9432b8be68047009400fcc7518262f2c75b8c80800700740008049002e2bec00f8b7b171a0cb422284cf00462ddc0b58003172600145c8823d0c12484c3ee87ff230a0422001c4cf088a182c13692130f721f740014023971a111421483b900460fcc1428b8f233a092406482d11725008e5bd8b8d099e111419684290772008c5c8823d0c1242b40f49213106a097c3ff910d22462e249548b8480472e342228429077200140648fc71725007e0bd801f004e09bc00f802702f600140438031085208ec03f805d0f621e8401187c91731008e2ab8022804f0fcc0bd80310852009c5f280b70041) (ReplayFast.packedGroup 6 0x3d40858135140a15e42bf801f01ee02341288441188204c482884cb08d6025a071c82d1dae11f2068c0030081023609a80e3086211c4113405d821e42ca02cc04f0006018c026804100a24e0408c80290b66025c8d0805c805301ac0928048800f03cc034808c800700a40018007009e034406d40298052000c00380db098a011422a806303c6013a014c00301da1154027843102220132001c19900d600a402c800281db03b402780f700d6066402c8029000e036c2a1843108e20ee407d41178b2a42cc125887a81fb04f402640fb8c0e1c847794007809e01ac0cc80fb00b200a407e843108aa045c86d8007012d045e027806b033203ec02c802901fa0994145847109d218e424180cb0282045c04b814703d9045e2188455000d03f6035819901f60164014804f086203f422a80450223417c031814701ff045c04b40fd81ee013c035819901f60164014847101fa032c86d809700c604bc01e40fd80d6066407d80590052007c03140fb833201ac00140ed80d6013409e8f0c81bb029c9cd80ec80bf05041034043887204b201ec24b03f500b62ba828e80570b9407f400380064c9c07e40038056000c02f8145003710e47fe4003822200ac00d800308aa00b402183b903b2045c26280fb21b60372015d2ab0079006e0268003003600fc0678439028a00aa00dc04d2556006c02fc003009100ae02f905c803708dc0fa904480070104786802b029213a40018afb02a6018c09e8243009e01fc00d90db0aae025a015c4e90006018c0278051270210d40154149819613a400192ab009e10d49cb8145a3321ec209ec0f702f6013a015c59304da00aa095c14f027a063a092c02902220494776819901ea053c031813d0256032a09ec43f05a61b1c366928c824b3bb409280628247013c09180968217042c065412b81c6063a092c0cb023a025a091d1af1dfa13ca08cc403033203d402880cb009e038c23a869b0b2627f41868a00822b395406c80ed080e029a088c02903324b9a087c82f0f4246ca014c04900070104001810f009a00a40aa90e1020a2bec08840299caa0034027843f1dea018c01480ca821f000c0268eed001a0554082806f15f6032c08a80f70c0e11540aa843f009e043c03183b908ea10cc2ca871910761954261905500fd04568708111a19e0114330807e821f3fd4027822b209a018a000c0011ae50436000819c8217000409e405f8002017a084c0011fa1041e0008e92820b00045834103800233ba080c001165d03f60008cb281f7000465240f9800235e207bc00118ad03ce0008e6481db00046bd40eb8002385a072c0011c6d03860008e8281bf000474440dd800233a206dc00118a503660008e4e81af000472640d5800235a2069c0011af9033e0008d74819700045e040c9800235fa063c0011aa103160008d5e8187000472840bd80023a2a05dc00118b102e60008e30816f00046cd40ab80023522053c0011b55027e0008dac813b00046c6409b8002369a04cc0011b49025e0008bda811b00046d1408980023642042c00116c5020e0008d7080ff000462d406f8002313a036c0011bf9019e0008e0480cb00046fa40638002302202dc0011c0500fe0008d5a807b000466140258002382a006c0011749000e000800300b6339c7418dd915aa194c74240038006000414586390806085c17c804f0d360a0c3c18a5680070124000804d001a36fc6a88d111bba36ec0018ddf004a00f2001c0011b761644001400d80020034870803f1abe346c71980251be9003602e80011c9a3a3c965800c80bb00043298c5680b700047768b8680a7000461f405180023152027c001185d01360008b8680930004628404580023072020c00117e500fe0008e17007b00048708dc68077000472440318002394a016c00119b500ae11b9066804b164c00140239dfa0b52010c02d25a1007e1258477028207ea00ec47702b9005e16284cb0122032a006caf11821000e0cd92030175000600080030cde005a003c22f01a5000e0008c390002005c00286631875000600e800300020a2c030866f175d000e002800d0006008460a801f18de3bb40008bcd011a02140038bb11fae03a45f3401f801a007c002800d000600842208c4b07ca10a40008ef5010a2f345d8809f1fae2f9a010c06d0516000200fc007011a0002006c005000600345d8801d810a0002006c003001a0014000808d111e2ffc60a817103710036000828b000a01b4001c6630003012400b80010006003400e84db0046001c04492e7170a0a140478f27000a00fa00ec007010610a41dc801f1dda009400e8ba3173a2e5c12a811d004200140d94025877210a400f843f1dda009431c8005114a2254007803d02c6018c032811b045600ac5e98c0715de2bcc5dc8c1301220cb43048b4308860f9401a8a790202199c0b9883503ae07543eb84d307aa20ac2d7909d061221ca015c3b90056117c578402b97ca0a445e54025804a30540478c06804b0ee4214801f1dda019c0038083004a2f9c625872304390096047811d17b1007e003808925ce2dec5c282850242110c0478f27000a09e44528b91007a3f0c0b1832d0c122d0c135883503fa0f542d590f90cd62c5a006c0490002000c00b800d09b6007c011c43f029e0e1200fc4db00ae4b9c035804b233a44344478aff04e2))) (q (q (ReplayFast.packedGroup 6 0x8611a800501a60074055883d0ff61f6400f80c50202055401686610191006611a800501a60074055883d0ff61f6400f80c5000600644478add0cc2000406481551d19007e00e80ab065a000c06a800520be438408d80cf0862007c96a8f76803b004483d800280370e2c7e14019809637541f0400b80c6002c00440158006003e030804e8017003c07b824b03a6182400580970212048411487f90f421efc3d8802f009a3bb408593410195002e00780f70496000c005814d1dda0b8c027804d04b649242ca805c8017136c00780f7049601bc0018199021603d4065812b02660b14019804d04b6470c4f587b1238e0b4c5a687a1001602fc347930d1589003e037810500062bec0cc8005087a02ec007801500a6015c08580cb046a0b14099910d04be410c3fc87bf00fa11d40274015801e066400a8eed046100560cc810b01ea032c0958230801f000c0028097024202ec21e8055020a2bec084883d0ff61f6492280db0362003c02680ef023a032a007c0050176155c027400d8cda198400b80c28007000c006400b801627bc54484b71505002e00589ed09622a1a005c4a9094e27ca000c00300010026001801101ee00340278061020a2bec0248009019611dc00580191d4220bc413882d0f423ae476b8015008204d400e86472146025c06d807f257a003c0294015800600347eb80970252005200cc04f0022006c07b400b809e11dc07b804d027e0f2c03140098006004407b800d009e018402480190016013407e811f00820f8c88480088017004407b804f0092002c00dc59500c5002e00180f7001a013c11e87210c1210c40058623008221e443e813b1d723b7c76b8015230201ac04b401981ee013c028858f00160104037847103461564071400b800603dc006804f00c210c407e8fd700c6002c04b401180060014000400f80ea09e487c919d207e3f0c7dc8585055e421410885c2800f032c074809680030034024801b00de00840088007001e3f5c051810b01ea120c00083fb012627f2007c06f003600840038011001e006200fc0d3019a020a00cc48300020fec04980190e422b047748aa9065a024200cc0dd01b1001e008800f000e3f5c8fc814b01460fec04985790ab228d2003c01901461564003808f0069006601c8ef502a23fac21383fb0456007c00c817d093a008c057401995f601cc7e180f10032011c13a82a3006e17fc9c48084803f041c05380cd01e5004600881990ab200a408580f5003e4af42bc8042805300ac447926500962bec01c801f012a10140a581a0803f00444478163001e156404680d9014e39542b7401180220104447816300963f5c86a80cb012e013c06d854322510046020910d04be223c0b1800f1fae3fac11580f7012e04bc0d6400fa12a00e4241800100220fec049800f01ea010408589fc801f094453f9095001e3f5c92d85a9155208d4196809c8023425401c800109060044128844115f6499401481990ab2042c07a8043007a007c0d78578805300a48b980408053223c0b19095007209440658041012e013c02f87d28043006c010806e801303dc00480ba8043008401480528087120c0008a04805301340148021009648f402081390176036c262804280a702ec0478052805300a405d404388a2182c02c804e8043016c01080ad009a08ec0658ed901b5008602d804d0872010c0109236808701a424e823b0086034c76c80bc808708ec02180ab1db2026a034c439221a008612f80cb0042025a02fcafb27024d8c049405b81424bf4014810301863d640524029809e01342a880968037006c024401f805215fc502401b80de006c00f403da702100c4fe401f803e0184075801f00c200f201ac069020d007e01a80448003000400f403580b6010406580bb00c600d402f405b808208c405d8441215e08bc305805b009d01ae8fc80da80b704ec04b81090996216c9034035806a1f0a01ed28301b100de02a81e0806b1e84761401b838e02ec00d8049006a013402280cb1fae077c04b403595aa013200dc0631e2208ec00d84390f6209143d08ec30286022200bc00501b10056060820480171c841968112800701bc00180bb000a03dc03c806b15f6002c00a80171dea109c02480630047013c39084710c12045a00bcafb002a00d41058023086e1c840598063006e035405b803308e6005a01bc0010079008e01d80cf021a016c04c8001006e008c8d7403581021c8421b80350c1201b4000811680db035406b808b01cd00d6036803f18224c5401a8609047a49da045d3150115024605a80b681171644036408181c200ec1fa808b0075002e005804901b6013c0ee80628017036c0358079009e10cc0548097087e3bd4065832d099e08f42298091024e3d9c8c387db001649f2035c06b1e1a013409e80798082027c040405789b6015c0d382e900f1027e002809f01a23bb407a80df022a018c09180ca81bf018c085812b0195034603592e6813f013c024847101ee04ec01e806280d301a404f408d80d2025a040c003017501ee0e9803e80bb04dc50a40038006034202cc4310772424c7e7400381020114001807b01a100a62b2855901bd007e23980d48007013c22a804d000600a4238843100c6017407b91a101fd000e0268059009e27d40018455005213a4238848301a2156403181050196) (ReplayFast.packedGroup 3 0x1548b883a900e243440c591771fd2488c6d880b10d3a334430b825b034e142c009401b8ae605f487a800d0001005e1409236801b00148628061002e006c01d80eb001a138405b90d5009601dc102400d9f8a0014862806100620034075401ba18a01540e5800e80331d5c0c6801a800f001c0028eed000100460058040800f002c0208019000a001c000801d013a0cb40938005004a000c8d18ff521c2019c1158065099e4d0c88b40078032007400280030022468c87080070172039475b80888033002c00e8005018e0354069807b015600fc41e82350ff21fec3f187d9003e031475f80f90032020c01081b7019d)) (q (ReplayFast.packedGroup 2 0x18c0088607004e00047eb87e101b6424404b400d80060034004800b008a094c0204007800e03da006c003000e0a2c0074001800645c40068001002e3dec009800d03163eac00c4017801a4d64000401395f6004c006800109aa4544006817d2696005a009c57302fa00340008f970e923e6c26a801b0a7a) (q (ReplayFast.packedGroup 1 0x2ec305800101b61144003804d0476000406d80090006013c91d83b9086a025c0438109099e47c2003c00700123bb4006804f08660ee400180bb0196) (ReplayFast.packedGroup 0 0x6000400a40038002001c026800b027a0102000c011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30779 : (runProg 6 (evenMask 217) (s30779,get4 s30779 0) p30779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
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
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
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
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h56 h68 h82 h85 h98 h103 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30779 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),Z5015,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z6792 u4 4) u68 68),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R Z2698 u120 120),(R (R (R Z7539 u82 82) u104 104) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u8 Z361 8),Z3817,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R Z1196 u85 85),Z5465,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6881 u4 4) u68 68),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u56 Z2885 56),(R Z7803 u104 104),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z639 u5 5),Z4208,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1396 27),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2367,Z7038,Z2367,Z2367⟩,(R u57 Z3116 57)⟩,⟨⟨Z761,Z4488,Z761,Z761⟩,⟨(R u91 Z1586 91),(R (R Z6719 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2490 57),(R Z7272 u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1057 21),Z5124,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1902 101),(R (R Z6823 u4 4) u68 68),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2768 56),(R Z7649 u98 98),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z472,Z3863,Z472,Z472⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5637,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2222,Z6917,Z2222,Z2222⟩,(R u121 Z2944 121)⟩,⟨⟨(R u30 Z674 30),Z4276,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1428 91),(R Z6070 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2395,Z7113,Z2395,Z2395⟩,(R u30 Z3178 30)⟩,⟨⟨Z784,Z4560,Z784,Z784⟩,⟨Z1642,(R (R (R Z6738 u4 4) u68 68) u98 98),Z1642,Z1642⟩,⟨(R Z2588 u98 98),(R Z7360 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 Z1106 30),Z5177,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1941 101),(R (R (R Z6849 u4 4) u68 68) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2813 56),Z7683,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z510,Z4076,Z510,Z510⟩,⟨(R u30 Z1319 30),Z5759,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2245,(R Z6950 u82 82),Z2245,Z2245⟩,(R u121 Z2976 121)⟩,⟨⟨(R u30 Z690 30),Z4344,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1505 30),(R (R Z6362 u82 82) u98 98),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2435,Z7165,Z2435,Z2435⟩,Z3233⟩,⟨⟨Z815,Z4628,Z815,Z815⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2642,(R Z7427 u108 108),Z2642,Z2642⟩,Z3417⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3753,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1151 21),Z5379,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u56 (R u8 Z2031 8) 56),(R (R (R Z6865 u4 4) u68 68) u108 108),(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨(R u56 Z2868 56),(R Z7765 u98 98),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,⟨(R u91 Z1378 91),(R (R Z5961 u4 4) u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R Z6998 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3052⟩,⟨⟨(R Z723 u94 94),Z4420,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1521 30),(R Z6614 u104 104),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2452,(R Z7231 u108 108),Z2452,Z2452⟩,(R u56 Z3266 56)⟩,⟨⟨Z898,Z4724,Z898,Z898⟩,⟨(R Z1817 u103 103),(R (R Z6774 u4 4) u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2666 56),(R Z7466 u104 104),(R u56 Z2666 56),(R u56 Z2666 56)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1012 u4 4),Z5072,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1879 37),(R (R (R (R Z6798 u4 4) u68 68) u82 82) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7543 u82 82) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u8 Z368 8),Z3830,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R Z1200 u85 85),Z5485,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6886,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),(R Z7807 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4224,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1400 27),(R (R (R Z6002 u4 4) u68 68) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,Z7056,Z2374,Z2374⟩,(R u121 Z3137 121)⟩,⟨⟨Z766,Z4508,Z766,Z766⟩,⟨(R u91 Z1596 91),(R (R (R Z6724 u4 4) u68 68) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2537,Z7302,Z2537,Z2537⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5128,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1906 37),(R (R Z6827 u4 4) u68 68),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2797,Z7655,Z2797,Z2797⟩⟩,⟨⟨Z481,Z3873,Z481,Z481⟩,⟨Z1238,Z5663,Z1238,Z1238⟩,⟨Z2227,Z6927,Z2227,Z2227⟩,(R u57 Z2948 57)⟩,⟨⟨Z678,Z4292,Z678,Z678⟩,⟨(R u30 (R u21 Z1449 21) 30),Z6100,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2406,(R (R Z7129 u98 98) u104 104),Z2406,Z2406⟩,Z3192⟩,⟨⟨(R u8 Z791 8),Z4572,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1652,(R (R Z6742 u4 4) u68 68),Z1652,Z1652⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z7373 u104 104),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1112 30),Z5257,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u37 Z1962 37),(R (R Z6853 u4 4) u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2850,(R (R Z7742 u98 98) u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u27 Z522 27),Z4092,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1349,Z5765,Z1349,Z1349⟩,⟨(R u37 Z2284 37),(R Z6958 u82 82),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z701,Z4368,Z701,Z701⟩,⟨(R u30 Z1509 30),(R Z6456 u98 98),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2439,(R Z7180 u104 104),Z2439,Z2439⟩,Z3240⟩,⟨⟨(R Z824 u72 72),Z4652,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1735,(R (R Z6760 u4 4) u68 68),Z1735,Z1735⟩,⟨(R u56 Z2648 56),(R (R Z7446 u98 98) u108 108),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3433⟩⟩,⟨⟨⟨Z298,Z3763,Z298,Z298⟩,⟨(R u21 Z1162 21),Z5433,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u121 Z2106 121),(R (R Z6869 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2872 56),(R Z7775 u104 104),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R Z589 u4 4),Z4160,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u91 Z1382 91),(R (R Z5968 u4 4) u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,(R Z7011 u104 104),Z2329,Z2329⟩,Z3076⟩,⟨⟨Z733,Z4436,Z733,Z733⟩,⟨Z1553,(R Z6624 u104 104),Z1553,Z1553⟩,⟨Z2456,(R (R Z7249 u98 98) u104 104),Z2456,Z2456⟩,(R u56 Z3272 56)⟩,⟨⟨Z908,Z4911,Z908,Z908⟩,⟨Z1821,(R (R Z6778 u4 4) u68 68),Z1821,Z1821⟩,⟨Z2677,Z7474,Z2677,Z2677⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1033,Z5090,Z1033,Z1033⟩,⟨(R u37 Z1885 37),(R (R (R Z6802 u4 4) u68 68) u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2734 101),(R Z7563 u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3840,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u8 Z1209 8),Z5589,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2193,Z6895,Z2193,Z2193⟩,⟨(R u121 Z2934 121),(R Z7813 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z665,Z4244,Z665,Z665⟩,⟨(R u27 Z1404 27),(R (R Z6018 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2378,(R Z7074 u104 104),Z2378,Z2378⟩,(R u121 Z3144 121)⟩,⟨⟨Z773,Z4524,Z773,Z773⟩,⟨Z1606,(R (R Z6728 u4 4) u68 68),Z1606,Z1606⟩,⟨Z2554,(R Z7335 u104 104),Z2554,Z2554⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1098 21),Z5147,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1910 37),(R (R (R (R Z6841 u4 4) u68 68) u98 98) u108 108),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2801 u120 120),(R Z7662 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z497,Z3883,Z497,Z497⟩,⟨(R (R Z1253 u72 72) u120 120),Z5711,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2233,(R Z6936 u98 98),Z2233,Z2233⟩,(R u57 Z2952 57)⟩,⟨⟨Z682,Z4312,Z682,Z682⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6206 u108 108),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2420,(R Z7137 u104 104),Z2420,Z2420⟩,Z3201⟩,⟨⟨Z796,Z4592,Z796,Z796⟩,⟨(R Z1656 u94 94),(R (R Z6746 u4 4) u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2621,Z7383,Z2621,Z2621⟩,Z3378⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3729,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1137,Z5315,Z1137,Z1137⟩,⟨(R u37 Z1972 37),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7746 u98 98) u104 104),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4116,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1357 u82 82),Z5852,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u37 Z2294 37),(R Z6975 u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z708,Z4384,Z708,Z708⟩,⟨(R u30 Z1513 30),(R (R Z6540 u98 98) u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2444,(R Z7194 u104 104),Z2444,Z2444⟩,Z3251⟩,⟨⟨(R Z829 u72 72),Z4672,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1786,(R (R Z6764 u4 4) u68 68),Z1786,Z1786⟩,⟨(R u56 Z2653 56),(R Z7450 u98 98),(R u56 Z2653 56),(R u56 Z2653 56)⟩,Z3439⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3784,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1180,Z5441,Z1180,Z1180⟩,⟨Z2128,(R (R Z6873 u4 4) u68 68),Z2128,Z2128⟩,⟨(R u56 Z2876 56),Z7792,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z603,Z4180,Z603,Z603⟩,⟨(R u91 Z1387 91),(R (R (R Z5974 u4 4) u68 68) u82 82),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,(R Z7015 u104 104),Z2342,Z2342⟩,Z3096⟩,⟨⟨Z752,Z4452,Z752,Z752⟩,⟨(R u27 Z1560 27),Z6698,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2465,(R Z7257 u104 104),Z2465,Z2465⟩,Z3277⟩,⟨⟨(R u27 Z944 27),Z4959,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1829,(R (R Z6784 u4 4) u68 68),Z1829,Z1829⟩,⟨Z2687,Z7486,Z2687,Z2687⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1039 u68 68) u82 82),Z5115,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨(R u101 Z1892 101),(R (R (R Z6819 u4 4) u68 68) u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,(R (R Z7645 u98 98) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z443 65),Z3859,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5607,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R Z2217 u108 108),Z6901,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2940 121),Z7836,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z670,Z4260,Z670,Z670⟩,⟨(R u91 Z1424 91),Z6030,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R Z7108 u98 98),Z2382,Z2382⟩,Z3158⟩,⟨⟨Z777,Z4544,Z777,Z777⟩,⟨Z1626,(R (R Z6732 u4 4) u68 68),Z1626,Z1626⟩,⟨Z2562,Z7341,Z2562,Z2562⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1102 21),Z5154,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1914 37),(R (R (R Z6845 u4 4) u68 68) u98 98),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2806,(R Z7667 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z506,Z4056,Z506,Z506⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5750,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2240,Z6943,Z2240,Z2240⟩,(R u57 Z2956 57)⟩,⟨⟨Z686,Z4328,Z686,Z686⟩,⟨(R u30 Z1501 30),(R Z6318 u104 104),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2430 u103 103),(R Z7147 u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R Z3209 u94 94)⟩,⟨⟨Z807,Z4612,Z807,Z807⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6750 u4 4) u68 68) u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2630,(R Z7399 u82 82),Z2630,Z2630⟩,Z3390⟩⟩,⟨⟨⟨Z247,Z3747,Z247,Z247⟩,⟨(R (R Z1145 u85 85) u94 94),Z5342,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u56 (R u8 Z2021 8) 56),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u56 (R u8 Z2021 8) 56),(R u56 (R u8 Z2021 8) 56)⟩,⟨(R u56 Z2863 56),(R Z7755 u98 98),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4132,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1371 27),(R (R Z5955 u4 4) u68 68),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2310 101),Z6980,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z718 u94 94),Z4400,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1517 30),(R Z6564 u98 98),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2448,(R Z7203 u82 82),Z2448,Z2448⟩,Z3260⟩,⟨⟨(R u65 Z872 65),Z4692,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1812 u103 103),(R (R Z6770 u4 4) u68 68),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2660 56),(R Z7462 u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3446⟩⟩,⟨⟨⟨(R Z352 u103 103),Z3810,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1184,Z5452,Z1184,Z1184⟩,⟨Z2137,(R (R Z6877 u4 4) u68 68),Z2137,Z2137⟩,⟨(R u56 Z2880 56),(R (R Z7798 u104 104) u108 108),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4196,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1391 91),(R (R Z5984 u4 4) u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2353,Z7032,Z2353,Z2353⟩,(R Z3102 u108 108)⟩,⟨⟨Z757,Z4472,Z757,Z757⟩,⟨(R u27 Z1572 27),(R (R Z6714 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7268 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u91 Z971 91),Z4992,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6788 u4 4) u68 68),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2694 u120 120),(R Z7509 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3539,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z5019,Z989,Z989⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R Z6794 u4 4) u68 68) u82 82),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R Z2699 u120 120),(R (R Z7540 u82 82) u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u8 Z362 8),Z3823,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1197 u85 85),Z5473,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6882 u4 4) u68 68),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2915 57),(R Z7804 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4212,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1397 27),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2368,Z7041,Z2368,Z2368⟩,(R u57 Z3118 57)⟩,⟨⟨Z763,Z4492,Z763,Z763⟩,⟨(R u91 Z1590 91),(R (R (R Z6721 u4 4) u68 68) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),(R Z7297 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5125,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1903 101),(R (R Z6824 u4 4) u68 68),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2778,(R Z7650 u98 98),Z2778,Z2778⟩⟩,⟨⟨Z475,Z3864,Z475,Z475⟩,⟨Z1228,Z5653,Z1228,Z1228⟩,⟨Z2224,Z6920,Z2224,Z2224⟩,(R u121 Z2945 121)⟩,⟨⟨Z675,Z4280,Z675,Z675⟩,⟨(R u91 Z1429 91),(R Z6072 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z7114,Z2401,Z2401⟩,Z3179⟩,⟨⟨(R u8 Z785 8),Z4562,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1649,(R (R Z6739 u4 4) u68 68),Z1649,Z1649⟩,⟨(R (R Z2590 u82 82) u98 98),(R Z7362 u104 104),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1108,Z5196,Z1108,Z1108⟩,⟨(R u37 Z1959 37),(R (R Z6850 u4 4) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2815 56),Z7685,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z511,Z4080,Z511,Z511⟩,⟨Z1321,Z5761,Z1321,Z1321⟩,⟨Z2276,(R (R Z6951 u82 82) u104 104),Z2276,Z2276⟩,(R u121 Z2977 121)⟩,⟨⟨(R u30 Z691 30),Z4348,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1506 30),(R (R Z6370 u82 82) u104 104),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2436,Z7168,Z2436,Z2436⟩,Z3234⟩,⟨⟨Z816,Z4640,Z816,Z816⟩,⟨Z1726,(R (R (R Z6757 u4 4) u68 68) u108 108),Z1726,Z1726⟩,⟨Z2644,Z7430,Z2644,Z2644⟩,Z3418⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3754,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u21 Z1152 21),Z5409,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u57 Z2067 57),(R (R (R Z6866 u4 4) u68 68) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2869 56),(R Z7771 u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z578,Z4150,Z578,Z578⟩,⟨(R u91 Z1379 91),(R (R Z5962 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),Z7008,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3073⟩,⟨⟨Z724,Z4424,Z724,Z724⟩,⟨(R u30 Z1524 30),(R Z6616 u104 104),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2453,Z7232,Z2453,Z2453⟩,(R u56 Z3269 56)⟩,⟨⟨Z901,Z4728,Z901,Z901⟩,⟨Z1818,(R (R Z6775 u4 4) u68 68),Z1818,Z1818⟩,⟨Z2667,(R Z7467 u104 104),Z2667,Z2667⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1014 u4 4),Z5076,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1880 37),(R (R (R (R Z6799 u4 4) u68 68) u82 82) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7544 u82 82) u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u8 Z369 8),Z3832,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1201,Z5491,Z1201,Z1201⟩,⟨Z2170,Z6889,Z2170,Z2170⟩,⟨(R u121 Z2931 121),(R Z7810 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z645,Z4228,Z645,Z645⟩,⟨(R u27 Z1401 27),(R (R Z6006 u4 4) u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2375,(R Z7060 u104 104),Z2375,Z2375⟩,(R u121 Z3138 121)⟩,⟨⟨Z768,Z4512,Z768,Z768⟩,⟨(R u91 Z1597 91),(R (R Z6725 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,(R Z7308 u82 82),Z2541,Z2541⟩,Z3303⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z1095,Z5136,Z1095,Z1095⟩,⟨(R u37 Z1907 37),(R (R Z6828 u4 4) u68 68),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2798,Z7656,Z2798,Z2798⟩⟩,⟨⟨Z482,Z3875,Z482,Z482⟩,⟨(R (R Z1250 u72 72) u120 120),Z5665,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2228,Z6931,Z2228,Z2228⟩,(R u57 Z2949 57)⟩,⟨⟨(R u30 Z679 30),Z4296,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1450 30),Z6122,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2414,(R Z7133 u98 98),Z2414,Z2414⟩,Z3195⟩,⟨⟨(R u8 Z792 8),Z4580,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R Z1653 u94 94),(R (R Z6743 u4 4) u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2594,(R Z7374 u104 104),Z2594,Z2594⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1113 30),Z5261,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u37 Z1969 37),(R (R Z6854 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7743 u98 98) u104 104),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u27 Z528 27),Z4096,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R Z1354 u82 82) u94 94),Z5777,(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨(R u37 Z2285 37),(R Z6972 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z702,Z4372,Z702,Z702⟩,⟨(R u30 Z1510 30),(R Z6462 u104 104),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2440,Z7182,Z2440,Z2440⟩,Z3245⟩,⟨⟨(R Z825 u72 72),Z4656,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1737,(R (R Z6761 u4 4) u68 68),Z1737,Z1737⟩,⟨Z2649,(R Z7447 u98 98),Z2649,Z2649⟩,Z3434⟩⟩,⟨⟨⟨Z300,Z3764,Z300,Z300⟩,⟨(R u21 Z1163 21),Z5434,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2112,(R (R Z6870 u4 4) u68 68),Z2112,Z2112⟩,⟨(R u56 Z2873 56),(R Z7781 u108 108),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z590 u4 4),Z4164,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u91 Z1383 91),(R (R Z5970 u4 4) u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2330,(R Z7012 u104 104),Z2330,Z2330⟩,Z3077⟩,⟨⟨Z739,Z4440,Z739,Z739⟩,⟨(R u27 Z1554 27),(R Z6630 u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2458,(R Z7251 u98 98),Z2458,Z2458⟩,(R u56 Z3273 56)⟩,⟨⟨Z909,Z4953,Z909,Z909⟩,⟨Z1823,(R (R (R Z6779 u4 4) u68 68) u82 82),Z1823,Z1823⟩,⟨Z2681,Z7477,Z2681,Z2681⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1036 u68 68) u82 82),Z5091,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R (R Z6803 u4 4) u68 68) u82 82),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u101 Z2738 101),(R Z7565 u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z429,Z3841,Z429,Z429⟩,⟨(R u56 Z1210 56),Z5592,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2194,Z6896,Z2194,Z2194⟩,⟨(R u121 Z2935 121),(R Z7815 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z666,Z4248,Z666,Z666⟩,⟨(R u91 Z1421 91),(R (R Z6020 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2379,Z7078,Z2379,Z2379⟩,(R u121 Z3149 121)⟩,⟨⟨Z774,Z4528,Z774,Z774⟩,⟨(R u30 Z1620 30),(R (R Z6729 u4 4) u68 68),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2557,Z7337,Z2557,Z2557⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1099 21),Z5148,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1911 37),(R (R (R Z6842 u4 4) u68 68) u98 98),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2802 u120 120),(R Z7663 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z498,Z3884,Z498,Z498⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5735,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2235,(R Z6938 u104 104),Z2235,Z2235⟩,(R u57 Z2953 57)⟩,⟨⟨(R u30 Z683 30),Z4319,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6210,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2421,(R Z7138 u108 108),Z2421,Z2421⟩,(R Z3206 u94 94)⟩,⟨⟨(R u8 Z797 8),Z4596,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1657,(R (R Z6747 u4 4) u68 68),Z1657,Z1657⟩,⟨Z2623,Z7387,Z2623,Z2623⟩,Z3380⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3742,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R (R Z1142 u82 82) u85 85) u94 94),Z5317,(R (R (R Z1142 u82 82) u85 85) u94 94),(R (R (R Z1142 u82 82) u85 85) u94 94)⟩,⟨(R u37 Z1973 37),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2860 56),(R (R Z7747 u98 98) u104 104),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4120,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1358 u82 82) u94 94),Z5872,(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨(R u37 Z2296 37),Z6976,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z710,Z4388,Z710,Z710⟩,⟨(R u30 Z1514 30),(R Z6554 u98 98),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2445,Z7196,Z2445,Z2445⟩,Z3257⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4676,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1787,(R (R (R Z6765 u4 4) u68 68) u82 82),Z1787,Z1787⟩,⟨(R u56 Z2654 56),(R Z7453 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z3786,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1181,Z5443,Z1181,Z1181⟩,⟨Z2130,(R (R Z6874 u4 4) u68 68),Z2130,Z2130⟩,⟨(R u56 Z2877 56),Z7794,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R Z612 u68 68),Z4184,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1388 91),(R (R (R Z5975 u4 4) u68 68) u82 82),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,(R Z7016 u108 108),Z2348,Z2348⟩,(R Z3099 u108 108)⟩,⟨⟨Z753,Z4460,Z753,Z753⟩,⟨(R u27 Z1564 27),Z6700,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2471,(R (R Z7265 u104 104) u108 108),Z2471,Z2471⟩,(R u56 Z3278 56)⟩,⟨⟨(R u27 Z945 27),Z4963,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1830,(R (R (R Z6785 u4 4) u68 68) u104 104),Z1830,Z1830⟩,⟨Z2688,(R (R Z7502 u82 82) u98 98),Z2688,Z2688⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3604,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1041 u68 68) u82 82),Z5116,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u101 Z1898 101),(R (R Z6820 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2754 56),(R Z7646 u98 98),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u8 Z1218 8),Z5608,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2219 u108 108),Z6902,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2941 121),Z7841,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z671,Z4264,Z671,Z671⟩,⟨(R u91 Z1425 91),Z6044,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R Z7110 u104 104),Z2388,Z2388⟩,Z3172⟩,⟨⟨(R u8 Z779 8),Z4548,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1631,(R (R Z6733 u4 4) u68 68),Z1631,Z1631⟩,⟨Z2563,(R (R Z7354 u98 98) u104 104),Z2563,Z2563⟩,Z3317⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z3661,(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5155,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u37 Z1915 37),(R (R (R Z6846 u4 4) u68 68) u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u56 Z2807 56),Z7676,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z507,Z4060,Z507,Z507⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5751,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2242,Z6944,Z2242,Z2242⟩,(R u121 Z2973 121)⟩,⟨⟨(R u30 Z687 30),Z4332,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1502 30),(R Z6320 u104 104),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2432 u103 103),(R Z7148 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R Z3210 u94 94)⟩,⟨⟨Z809,Z4616,Z809,Z809⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6752 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2632,(R (R Z7403 u82 82) u104 104),Z2632,Z2632⟩,Z3410⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3749,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u94 94),Z5353,(R (R (R Z1146 u82 82) u85 85) u94 94),(R (R (R Z1146 u82 82) u85 85) u94 94)⟩,⟨(R u56 (R u8 Z2027 8) 56),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,⟨(R u56 Z2864 56),(R Z7759 u98 98),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4136,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1372 27),(R (R Z5956 u4 4) u68 68),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2311 101),(R (R Z6993 u98 98) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z720 u94 94),Z4404,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1518 30),(R Z6570 u104 104),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2449,(R (R Z7207 u82 82) u104 104),Z2449,Z2449⟩,Z3262⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4700,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R Z1813 u103 103),(R (R (R Z6771 u4 4) u68 68) u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,(R Z7463 u104 104),Z2662,Z2662⟩,Z3447⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3813,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1193,Z5462,Z1193,Z1193⟩,⟨Z2140,(R (R Z6878 u4 4) u68 68),Z2140,Z2140⟩,⟨(R u56 Z2881 56),(R (R Z7800 u104 104) u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4200,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1393 91),(R (R (R Z5990 u4 4) u68 68) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2354,Z7035,Z2354,Z2354⟩,(R Z3103 u108 108)⟩,⟨⟨Z758,Z4476,Z758,Z758⟩,⟨(R u91 Z1580 91),(R (R Z6715 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2485 u104 104),(R Z7269 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R u56 Z3284 56)⟩,⟨⟨(R u91 Z973 91),Z5002,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R Z6789 u4 4) u68 68),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R Z2695 u120 120),(R Z7510 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3543,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1002,Z5022,Z1002,Z1002⟩,⟨(R u37 Z1873 37),(R (R (R (R Z6796 u4 4) u68 68) u82 82) u98 98),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2700,(R (R Z7541 u82 82) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u8 Z363 8),Z3828,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1198 u85 85),Z5474,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6883 u4 4) u68 68),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2923 57),(R Z7805 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4216,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1398 27),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2369,(R Z7045 u104 104),Z2369,Z2369⟩,(R u121 Z3132 121)⟩,⟨⟨Z764,Z4496,Z764,Z764⟩,⟨(R u91 Z1591 91),(R (R Z6722 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2525 121),(R Z7299 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5126,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z6825 u4 4) u68 68),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2788,(R Z7652 u104 104),Z2788,Z2788⟩⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,⟨Z1229,Z5661,Z1229,Z1229⟩,⟨Z2225,(R Z6924 u104 104),Z2225,Z2225⟩,Z2946⟩,⟨⟨Z676,Z4284,Z676,Z676⟩,⟨(R u91 Z1430 91),Z6080,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,Z7115,Z2403,Z2403⟩,Z3186⟩,⟨⟨(R u8 Z786 8),Z4564,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1650,(R (R (R Z6740 u4 4) u68 68) u104 104),Z1650,Z1650⟩,⟨(R (R Z2591 u82 82) u98 98),(R Z7371 u104 104),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u30 Z1109 30),Z5210,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1960 37),(R (R Z6851 u4 4) u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2824,(R Z7740 u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z518 27),Z4084,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u30 Z1324 30),Z5762,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u37 Z2278 37),(R Z6956 u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z698,Z4360,Z698,Z698⟩,⟨(R u30 Z1507 30),(R Z6400 u82 82),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2437,Z7170,Z2437,Z2437⟩,Z3236⟩,⟨⟨Z819,Z4644,Z819,Z819⟩,⟨Z1733,(R (R Z6758 u4 4) u68 68),Z1733,Z1733⟩,⟨Z2646,Z7432,Z2646,Z2646⟩,Z3420⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3756,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1158,Z5431,Z1158,Z1158⟩,⟨(R u121 Z2093 121),(R (R (R Z6867 u4 4) u68 68) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2870 56),(R Z7773 u104 104),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R Z587 u4 4),Z4152,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u91 Z1380 91),(R (R Z5963 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),(R (R Z7009 u104 104) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3074⟩,⟨⟨Z726,Z4428,Z726,Z726⟩,⟨(R u30 Z1525 30),(R Z6618 u104 104),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2454,Z7234,Z2454,Z2454⟩,Z3270⟩,⟨⟨Z904,Z4732,Z904,Z904⟩,⟨Z1819,(R (R Z6776 u4 4) u68 68),Z1819,Z1819⟩,⟨Z2675,(R Z7469 u108 108),Z2675,Z2675⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1015 u4 4),Z5078,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1882 37),(R (R (R Z6800 u4 4) u68 68) u82 82),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2729 101),(R (R Z7550 u82 82) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u8 Z373 8),Z3833,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u8 Z1207 8),Z5493,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2175,(R Z6891 u98 98),Z2175,Z2175⟩,⟨(R u121 Z2932 121),(R Z7811 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z647,Z4232,Z647,Z647⟩,⟨(R u27 Z1402 27),(R (R Z6008 u4 4) u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2376,Z7062,Z2376,Z2376⟩,(R u121 Z3142 121)⟩,⟨⟨Z770,Z4516,Z770,Z770⟩,⟨(R u91 Z1598 91),(R (R Z6726 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2551,(R (R Z7312 u82 82) u104 104),Z2551,Z2551⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1096 21),Z5138,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1908 37),(R (R (R Z6839 u4 4) u68 68) u98 98),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2799,(R (R Z7660 u104 104) u108 108),Z2799,Z2799⟩⟩,⟨⟨Z484,Z3880,Z484,Z484⟩,⟨(R (R Z1251 u72 72) u120 120),Z5692,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2229,(R Z6932 u82 82),Z2229,Z2229⟩,(R u57 Z2950 57)⟩,⟨⟨Z680,Z4304,Z680,Z680⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z6138 u104 104),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2415,(R Z7134 u98 98),Z2415,Z2415⟩,Z3196⟩,⟨⟨(R u8 Z794 8),Z4584,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R Z1654 u94 94),(R (R Z6744 u4 4) u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2600,(R Z7375 u104 104),Z2600,Z2600⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z5297,Z1114,Z1114⟩,⟨(R u37 Z1970 37),(R (R Z6855 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7744 u98 98) u104 104),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4104,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1355 u82 82) u94 94),Z5780,(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨(R u37 Z2287 37),Z6973,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z704,Z4376,Z704,Z704⟩,⟨(R u30 Z1511 30),(R Z6464 u104 104),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2441,Z7190,Z2441,Z2441⟩,Z3246⟩,⟨⟨(R Z827 u72 72),Z4664,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1765,(R (R Z6762 u4 4) u68 68),Z1765,Z1765⟩,⟨Z2651,(R Z7448 u98 98),Z2651,Z2651⟩,Z3436⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3775,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u21 Z1164 21),Z5436,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2117,(R (R Z6871 u4 4) u68 68),Z2117,Z2117⟩,⟨(R u56 Z2874 56),Z7788,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z591 u4 4),Z4168,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u91 Z1384 91),(R (R Z5972 u4 4) u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2339,(R Z7013 u104 104),Z2339,Z2339⟩,Z3089⟩,⟨⟨Z749,Z4444,Z749,Z749⟩,⟨(R u27 Z1558 27),(R Z6648 u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2460,(R Z7253 u98 98),Z2460,Z2460⟩,Z3274⟩,⟨⟨Z936,Z4957,Z936,Z936⟩,⟨Z1824,(R (R Z6781 u4 4) u68 68),Z1824,Z1824⟩,⟨Z2682,Z7478,Z2682,Z2682⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1037 u82 82),Z5096,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1890 101),(R (R (R Z6804 u4 4) u68 68) u82 82),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2740 101),(R Z7643 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5596,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2207,Z6897,Z2207,Z2207⟩,⟨(R u121 Z2936 121),(R Z7818 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z668,Z4252,Z668,Z668⟩,⟨(R u91 Z1422 91),(R (R Z6022 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2380,(R Z7083 u82 82),Z2380,Z2380⟩,(R u121 Z3150 121)⟩,⟨⟨Z775,Z4532,Z775,Z775⟩,⟨(R u30 Z1621 30),(R (R Z6730 u4 4) u68 68),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2560,Z7338,Z2560,Z2560⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5150,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u37 Z1912 37),(R (R (R Z6843 u4 4) u68 68) u98 98),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R Z2803 u120 120),(R Z7664 u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z501,Z3886,Z501,Z501⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5736,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2236,Z6940,Z2236,Z2236⟩,(R u57 Z2954 57)⟩,⟨⟨Z684,Z4320,Z684,Z684⟩,⟨(R Z1496 u94 94),Z6288,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2427,Z7140,Z2427,Z2427⟩,(R Z3207 u94 94)⟩,⟨⟨Z804,Z4600,Z804,Z804⟩,⟨(R Z1658 u94 94),(R (R Z6748 u4 4) u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2626,Z7391,Z2626,Z2626⟩,Z3382⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3745,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u94 94),Z5328,(R (R (R Z1143 u82 82) u85 85) u94 94),(R (R (R Z1143 u82 82) u85 85) u94 94)⟩,⟨(R u37 Z1974 37),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2861 56),(R (R Z7751 u98 98) u108 108),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4124,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1364 27),(R (R Z5953 u4 4) u68 68),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2304 101),Z6977,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z712,Z4392,Z712,Z712⟩,⟨(R u30 Z1515 30),(R Z6556 u98 98),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2446,Z7199,Z2446,Z2446⟩,Z3258⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4684,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1788,(R (R Z6767 u4 4) u68 68),Z1788,Z1788⟩,⟨Z2656,(R Z7454 u108 108),Z2656,Z2656⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z3787,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1182,Z5444,Z1182,Z1182⟩,⟨Z2132,(R (R Z6875 u4 4) u68 68),Z2132,Z2132⟩,⟨(R u56 Z2878 56),Z7795,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4188,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1389 91),(R (R (R Z5976 u4 4) u68 68) u82 82),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2350,Z7022,Z2350,Z2350⟩,Z3100⟩,⟨⟨Z754,Z4464,Z754,Z754⟩,⟨(R u27 Z1566 27),Z6708,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2477,(R Z7266 u104 104),Z2477,Z2477⟩,(R u56 Z3279 56)⟩,⟨⟨(R u27 Z954 27),Z4981,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1832,(R (R (R Z6786 u4 4) u68 68) u108 108),Z1832,Z1832⟩,⟨Z2689,(R (R Z7504 u82 82) u104 104),Z2689,Z2689⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1044 21),Z5117,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1899 101),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2764 56),(R Z7647 u98 98),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨(R u56 Z1219 56),Z5609,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2220 u108 108),(R Z6909 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2942 121),Z7849,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z672,Z4268,Z672,Z672⟩,⟨(R u91 Z1426 91),Z6054,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R Z7111 u108 108),Z2389,Z2389⟩,(R u30 Z3173 30)⟩,⟨⟨(R u8 Z782 8),Z4552,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1640,(R (R (R Z6734 u4 4) u68 68) u82 82),Z1640,Z1640⟩,⟨Z2568,(R Z7356 u98 98),Z2568,Z2568⟩,Z3321⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5163,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u101 Z1939 101),(R (R (R Z6847 u4 4) u68 68) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2808 56),Z7680,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z508,Z4068,Z508,Z508⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5752,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2243,(R Z6947 u82 82),Z2243,Z2243⟩,(R u121 Z2974 121)⟩,⟨⟨(R u30 Z688 30),Z4336,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1503 30),Z6328,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2433 u103 103),(R Z7149 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3211⟩,⟨⟨Z810,Z4620,Z810,Z810⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6754 u4 4) u68 68) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2639,(R Z7424 u98 98),Z2639,Z2639⟩,Z3412⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3750,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R (R Z1147 u82 82) u94 94),Z5376,(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R u8 Z2029 8),(R (R (R Z6863 u4 4) u68 68) u108 108),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u56 Z2865 56),(R Z7763 u98 98),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4140,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1374 27),(R (R Z5958 u4 4) u68 68),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2313 101),(R Z6995 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z721 u94 94),Z4412,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1519 30),(R (R Z6602 u104 104) u108 108),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2450,(R Z7228 u98 98),Z2450,Z2450⟩,Z3263⟩,⟨⟨Z894,Z4704,Z894,Z894⟩,⟨(R Z1814 u103 103),(R (R (R Z6772 u4 4) u68 68) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2664 56),(R Z7464 u104 104),(R u56 Z2664 56),(R u56 Z2664 56)⟩,Z3449⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3814,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1194,Z5463,Z1194,Z1194⟩,⟨Z2150,(R (R Z6879 u4 4) u68 68),Z2150,Z2150⟩,⟨(R u56 Z2882 56),(R (R Z7801 u104 104) u108 108),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z618,Z4204,Z618,Z618⟩,⟨Z1394,(R (R (R Z5992 u4 4) u68 68) u98 98),Z1394,Z1394⟩,⟨Z2355,Z7036,Z2355,Z2355⟩,Z3105⟩,⟨⟨Z759,Z4480,Z759,Z759⟩,⟨(R u91 Z1584 91),(R (R Z6716 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7270 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3291⟩,⟨⟨(R u91 Z977 91),Z5012,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R Z6790 u4 4) u68 68),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R Z2696 u120 120),(R (R (R Z7523 u82 82) u98 98) u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1011,Z5041,Z1011,Z1011⟩,⟨(R u37 Z1875 37),(R (R (R Z6797 u4 4) u68 68) u82 82),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u37 Z2703 37),(R (R Z7542 u82 82) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u8 Z367 8),Z3829,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1199,Z5478,Z1199,Z1199⟩,⟨(R Z2168 u98 98),Z6884,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2929 57),(R Z7806 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4220,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1399 27),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,Z7047,Z2371,Z2371⟩,(R u121 Z3136 121)⟩,⟨⟨Z765,Z4504,Z765,Z765⟩,⟨(R u91 Z1592 91),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),Z7301,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5127,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1905,(R (R Z6826 u4 4) u68 68),Z1905,Z1905⟩,⟨Z2796,(R Z7653 u108 108),Z2796,Z2796⟩⟩,⟨⟨Z480,Z3868,Z480,Z480⟩,⟨Z1232,Z5662,Z1232,Z1232⟩,⟨Z2226,Z6926,Z2226,Z2226⟩,(R u57 Z2947 57)⟩,⟨⟨(R u30 Z677 30),Z4288,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1447,Z6096,Z1447,Z1447⟩,⟨Z2404,Z7116,Z2404,Z2404⟩,Z3187⟩,⟨⟨(R u8 Z788 8),Z4568,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1651,(R (R (R Z6741 u4 4) u68 68) u108 108),Z1651,Z1651⟩,⟨(R (R Z2592 u82 82) u98 98),(R Z7372 u104 104),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z1110 30),Z5221,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1961 37),(R (R Z6852 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2845,(R (R (R Z7741 u98 98) u104 104) u108 108),Z2845,Z2845⟩⟩,⟨⟨(R u27 Z520 27),Z4088,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1331,Z5763,Z1331,Z1331⟩,⟨(R u37 Z2281 37),(R Z6957 u82 82),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z699,Z4364,Z699,Z699⟩,⟨(R u30 Z1508 30),(R Z6454 u98 98),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2438,Z7176,Z2438,Z2438⟩,Z3239⟩,⟨⟨Z822,Z4648,Z822,Z822⟩,⟨Z1734,(R (R Z6759 u4 4) u68 68),Z1734,Z1734⟩,⟨Z2647,(R (R Z7445 u98 98) u104 104),Z2647,Z2647⟩,Z3432⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3762,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 Z1161 21),Z5432,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u121 Z2102 121),(R (R (R Z6868 u4 4) u68 68) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2871 56),(R Z7774 u104 104),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z588,Z4156,Z588,Z588⟩,⟨(R u91 Z1381 91),(R (R Z5966 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,(R Z7010 u104 104),Z2325,Z2325⟩,Z3075⟩,⟨⟨Z728,Z4432,Z728,Z728⟩,⟨(R u30 Z1526 30),(R Z6622 u104 104),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2455,Z7236,Z2455,Z2455⟩,Z3271⟩,⟨⟨Z906,Z4908,Z906,Z906⟩,⟨Z1820,(R (R Z6777 u4 4) u68 68),Z1820,Z1820⟩,⟨Z2676,(R Z7471 u108 108),Z2676,Z2676⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,Z5089,Z1022,Z1022⟩,⟨(R u37 Z1883 37),(R (R (R Z6801 u4 4) u68 68) u82 82),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2732 101),(R Z7556 u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z406,Z3835,Z406,Z406⟩,⟨(R u56 Z1208 56),Z5587,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2191,(R Z6893 u104 104),Z2191,Z2191⟩,⟨(R u121 Z2933 121),(R Z7812 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z648,Z4236,Z648,Z648⟩,⟨(R u27 Z1403 27),(R (R Z6010 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2377,Z7070,Z2377,Z2377⟩,(R u121 Z3143 121)⟩,⟨⟨Z772,Z4520,Z772,Z772⟩,⟨Z1603,(R (R Z6727 u4 4) u68 68),Z1603,Z1603⟩,⟨Z2553,(R Z7333 u98 98),Z2553,Z2553⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5146,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u37 Z1909 37),(R (R (R (R Z6840 u4 4) u68 68) u98 98) u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2800 u120 120),(R Z7661 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z485,Z3881,Z485,Z485⟩,⟨(R (R Z1252 u72 72) u120 120),Z5707,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2230,Z6934,Z2230,Z2230⟩,(R u57 Z2951 57)⟩,⟨⟨(R u30 Z681 30),Z4308,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 (R u21 Z1456 21) 30),(R Z6202 u104 104),(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2418,(R Z7135 u98 98),Z2418,Z2418⟩,Z3198⟩,⟨⟨(R u8 Z795 8),Z4588,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1655 u94 94),(R (R Z6745 u4 4) u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2616,(R Z7376 u104 104),Z2616,Z2616⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1115 30),Z5312,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u37 Z1971 37),(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7745 u98 98) u104 104),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4112,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1356 u94 94),Z5851,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u37 Z2291 37),(R Z6974 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z2998⟩,⟨⟨Z706,Z4380,Z706,Z706⟩,⟨(R u30 Z1512 30),(R (R Z6538 u98 98) u104 104),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2443,(R Z7192 u98 98),Z2443,Z2443⟩,Z3247⟩,⟨⟨(R Z828 u72 72),Z4668,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1773,(R (R Z6763 u4 4) u68 68),Z1773,Z1773⟩,⟨(R u56 Z2652 56),(R Z7449 u98 98),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3437⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3776,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1173,Z5440,Z1173,Z1173⟩,⟨Z2126,(R (R Z6872 u4 4) u68 68),Z2126,Z2126⟩,⟨(R u56 Z2875 56),Z7789,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z592,Z4172,Z592,Z592⟩,⟨(R u91 Z1385 91),(R (R (R Z5973 u4 4) u68 68) u82 82),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2340,(R Z7014 u104 104),Z2340,Z2340⟩,Z3093⟩,⟨⟨Z751,Z4448,Z751,Z751⟩,⟨(R u27 Z1559 27),Z6668,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,(R Z7255 u98 98),Z2464,Z2464⟩,(R u56 Z3275 56)⟩,⟨⟨(R u27 Z941 27),Z4958,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1826,(R (R (R Z6783 u4 4) u68 68) u98 98),Z1826,Z1826⟩,⟨Z2683,Z7482,Z2683,Z2683⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1038 u68 68) u82 82),Z5106,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨(R u101 Z1891 101),(R (R (R Z6805 u4 4) u68 68) u82 82),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2748 u85 85),(R (R Z7644 u98 98) u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1215 8),Z5606,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2214,Z6898,Z2214,Z2214⟩,⟨(R u121 Z2939 121),Z7835,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z669,Z4256,Z669,Z669⟩,⟨(R u91 Z1423 91),(R (R Z6026 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2381,(R (R Z7087 u82 82) u104 104),Z2381,Z2381⟩,Z3155⟩,⟨⟨Z776,Z4536,Z776,Z776⟩,⟨(R u30 Z1622 30),(R (R Z6731 u4 4) u68 68),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2561,Z7339,Z2561,Z2561⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1101 21),Z5151,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1913 37),(R (R (R Z6844 u4 4) u68 68) u98 98),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2805 u120 120),(R Z7665 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z504,Z4052,Z504,Z504⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5737,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2239,Z6942,Z2239,Z2239⟩,(R u57 Z2955 57)⟩,⟨⟨(R u30 Z685 30),Z4324,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R (R Z1498 u85 85) u94 94),Z6304,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R Z2429 u103 103),(R (R Z7145 u104 104) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R Z3208 u94 94)⟩,⟨⟨Z806,Z4604,Z806,Z806⟩,⟨Z1659,(R (R Z6749 u4 4) u68 68),Z1659,Z1659⟩,⟨Z2627,Z7397,Z2627,Z2627⟩,Z3385⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3746,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5330,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u56 Z2017 56),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u56 Z2017 56),(R u56 Z2017 56)⟩,⟨(R u56 Z2862 56),(R (R Z7753 u98 98) u108 108),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4128,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1365 27),(R (R Z5954 u4 4) u68 68),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2307 101),Z6979,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z715,Z4396,Z715,Z715⟩,⟨(R u30 Z1516 30),(R Z6560 u98 98),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2447,Z7200,Z2447,Z2447⟩,Z3259⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4688,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1799,(R (R (R Z6769 u4 4) u68 68) u98 98),Z1799,Z1799⟩,⟨(R u56 Z2658 56),(R (R Z7461 u104 104) u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3445⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z3792,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1183,Z5447,Z1183,Z1183⟩,⟨Z2135,(R (R Z6876 u4 4) u68 68),Z2135,Z2135⟩,⟨(R u56 Z2879 56),(R (R Z7797 u104 104) u108 108),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4192,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1390 91),(R (R Z5982 u4 4) u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2351,Z7030,Z2351,Z2351⟩,(R Z3101 u108 108)⟩,⟨⟨Z755,Z4468,Z755,Z755⟩,⟨(R u27 Z1571 27),(R (R Z6713 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7267 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u91 Z967 91),Z4988,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1835,(R (R Z6787 u4 4) u68 68),Z1835,Z1835⟩,⟨Z2693,(R Z7506 u82 82),Z2693,Z2693⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1055 21),Z5118,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1901 101),(R (R (R Z6822 u4 4) u68 68) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2766 56),(R Z7648 u98 98),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z471,Z3862,Z471,Z471⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5611,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R Z2221 u108 108),Z6911,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2943 121),Z7850,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z673,Z4272,Z673,Z673⟩,⟨(R u91 Z1427 91),Z6056,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,Z7112,Z2392,Z2392⟩,(R u30 Z3174 30)⟩,⟨⟨Z783,Z4556,Z783,Z783⟩,⟨Z1641,(R (R Z6736 u4 4) u68 68),Z1641,Z1641⟩,⟨Z2578,(R Z7358 u98 98),Z2578,Z2578⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1105 21),Z5171,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1940 101),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2811 56),Z7682,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z509,Z4072,Z509,Z509⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5754,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2244,(R (R Z6949 u82 82) u98 98),Z2244,Z2244⟩,(R u121 Z2975 121)⟩,⟨⟨Z689,Z4343,Z689,Z689⟩,⟨(R u30 Z1504 30),Z6332,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2434 u103 103),(R Z7150 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3219⟩,⟨⟨Z813,Z4624,Z813,Z813⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6755 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2641,(R Z7426 u104 104),Z2641,Z2641⟩,Z3415⟩⟩,⟨⟨⟨Z290,Z3752,Z290,Z290⟩,⟨Z1148,Z5377,Z1148,Z1148⟩,⟨(R u56 (R u8 Z2030 8) 56),(R (R (R Z6864 u4 4) u68 68) u108 108),(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨(R u56 Z2867 56),(R Z7764 u98 98),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z560,Z4144,Z560,Z560⟩,⟨(R u27 Z1377 27),(R (R Z5960 u4 4) u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R Z6997 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z722 u94 94),Z4416,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1520 30),(R Z6606 u104 104),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2451,(R Z7230 u104 104),Z2451,Z2451⟩,Z3264⟩,⟨⟨Z896,Z4708,Z896,Z896⟩,⟨Z1815,(R (R Z6773 u4 4) u68 68),Z1815,Z1815⟩,⟨(R u56 Z2665 56),(R Z7465 u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3463⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3816,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1195 u85 85),Z5464,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2162,(R (R Z6880 u4 4) u68 68),Z2162,Z2162⟩,⟨(R u56 Z2884 56),(R (R Z7802 u104 104) u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z621,Z4206,Z621,Z621⟩,⟨(R u27 Z1395 27),(R (R Z5994 u4 4) u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2358,Z7037,Z2358,Z2358⟩,(R u57 Z3106 57)⟩,⟨⟨Z760,Z4484,Z760,Z760⟩,⟨(R u91 Z1585 91),(R (R (R Z6717 u4 4) u68 68) u82 82),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7271 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3293⟩,⟨⟨(R u91 Z979 91),Z5014,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R Z6791 u4 4) u68 68),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2697,(R (R Z7531 u82 82) u104 104),Z2697,Z2697⟩,Z3525⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30779 ok30779)
