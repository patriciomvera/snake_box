import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s32710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 123708011454609) (lf 1135030261064368224) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723839311931) (lf 1112519959374577678) (lf 68723839311931) (lf 68723839311931)) (node (lf 131407277777063) (lf 8781650066171335786528) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7379454313395251101828) (lf 3473791) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 7084387479601361141788) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356260897) (lf 16577511494) (lf 35738356260897) (lf 35738356260897)) (node (lf 8657903697) (lf 140752387571806) (lf 8657903697) (lf 8657903697))) (node (node (lf 14295670937) (lf 1035935129162006586) (lf 14295670937) (lf 14295670937)) (node (lf 91277957943850287122137102) (lf 9150539916047970631720) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679555) (lf 90169080578056) (lf 1679555) (lf 1679555)) (lf 1153058410315186360)) (node (node (lf 12684894365) (lf 864777999537930270) (lf 12684894365) (lf 12684894365)) (node (lf 16443154597) (lf 1117010368754810966) (lf 16443154597) (lf 16443154597)) (node (lf 1126021967331868826) (lf 8560009904213916385294) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 8657838145))) (node (node (node (lf 873787397950718084) (lf 3178821) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357404707) (lf 7896161310237346398232) (lf 55528357404707) (lf 55528357404707)) (node (lf 68723570745373) (lf 10737836064) (lf 68723570745373) (lf 68723570745373)) (node (lf 8121032805) (lf 1153011673150914596) (lf 8121032805) (lf 8121032805))) (node (node (lf 918828891648401540) (lf 136352529252472) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128104984289445) (lf 8265096193911231774748) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197744817) (lf 140754065293392) (lf 141300197744817) (lf 141300197744817)) (lf 2056439)) (node (node (lf 14429642899) (lf 126457260564582) (lf 14429642899) (lf 14429642899)) (node (lf 131404458745999) (lf 7084387488397454164012) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989263) (lf 127552476479496) (lf 6375989263) (lf 6375989263)) (lf 1711438235534573628)) (node (node (lf 122606352326811) (lf 1116985076229275688) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564839) (lf 9298276029010826690656) (lf 1564839) (lf 1564839)) (node (lf 8265145767599913156766) (lf 122055320911886) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162371))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 125905692598437) (lf 6862945485923151052828) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472861) (lf 16577232932) (lf 139101174472861) (lf 139101174472861)) (node (lf 1049465172316979368) (lf 140749300564016) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 927837191354310790) (lf 954870333855924252) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12550791331) (lf 9372062967922403770396) (lf 12550791331) (lf 12550791331)) (node (lf 9445602264933327044768) (lf 1153057309863182440) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8389566549)) (node (node (lf 12416393353) (lf 1117018065000661092) (lf 12416393353) (lf 12416393353)) (node (lf 106114751783081) (lf 9298167914032467279916) (lf 106114751783081) (lf 106114751783081)) (node (lf 696403) (lf 87970325725196) (lf 696403) (lf 696403)) (lf 141304358985951)) (node (node (lf 8191210140627843072142) (lf 1135002773273673774) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8120639529) (lf 1071931485487259656) (lf 8120639529) (lf 8120639529)) (node (lf 141302345490593) (lf 999883785980477466) (lf 141302345490593) (lf 141302345490593)) (lf 3326221))) (node (node (node (lf 1188972293469052934) (lf 3408249) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 6912532487) (lf 900815593455075356) (lf 6912532487) (lf 6912532487)) (node (lf 4228341791) (lf 1112516663121346608) (lf 4228341791) (lf 4228341791)) (node (lf 8523735143) (lf 140750776959046) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 1144021519011135528) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 8264925063722461151272) (lf 12684992677) (lf 12684992677)) (node (lf 127008023044231) (lf 8559928836122088685576) (lf 127008023044231) (lf 127008023044231)) (lf 1040503)) (node (node (lf 981886983952629915) (lf 774704907478728732) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 417827) (lf 1008916280176803898) (lf 417827) (lf 417827)) (node (lf 5839167513) (lf 9445624755439914237964) (lf 5839167513) (lf 5839167513)) (lf 70927023841345)) (node (node (lf 10625756967207516209176) (lf 1116998270368809024) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11585104751533025091634) (lf 1112516660705427468) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 13134604255219359170596) (lf 8781442900588476366880) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3195173)))) (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 1144039659342381156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 33539064438813) (lf 98416626106394) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870068535266394310) (lf 7305703376888051138596) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 106507) (lf 107213659177000) (lf 106507) (lf 106507)) (node (lf 89464347790445215167578120) (lf 8412553052910864777244) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 70922862567473) (lf 1071965570347876403) (lf 70922862567473) (lf 70922862567473)) (lf 1657395038999347280)) (node (node (lf 954862087519273106) (lf 954870336271843392) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16040468655) (lf 8486529186987256873000) (lf 16040468655) (lf 16040468655)) (node (lf 1794243) (lf 8781442887394336833544) (lf 1794243) (lf 1794243)) (lf 8523833403)) (node (node (lf 1302559) (lf 1116979578671136798) (lf 1302559) (lf 1302559)) (node (lf 466983) (lf 1117015866312949856) (lf 466983) (lf 466983)) (node (lf 53332690001951) (lf 9445471634152094990350) (lf 53332690001951) (lf 53332690001951)) (lf 141304358969569))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 9150548914451132366872) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187765) (lf 1044923081459916832) (lf 106115557187765) (lf 106115557187765)) (node (lf 136904835916005) (lf 140748495257636) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 43432789794823) (lf 878296495538143256) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716705222793) (lf 8265105201110486532124) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728441) (lf 15570722920) (lf 141300197728441) (lf 141300197728441)) (lf 2056403)) (node (node (lf 7895918115861830975622) (lf 963886881576763476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622125) (lf 9298023798844391161900) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893165199) (lf 9445777875628221857800) (lf 13893165199) (lf 13893165199)) (lf 16980598973)) (node (node (lf 122606352326799) (lf 837764098355052588) (lf 122606352326799) (lf 122606352326799)) (node (lf 2023591) (lf 9372081032898448162936) (lf 2023591) (lf 2023591)) (node (lf 9371950412022486253726) (lf 9445777878926756741134) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3359079) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 8412471988117571960860) (lf 125906229502117) (lf 125906229502117)) (node (lf 7084401006900703232156) (lf 1071946878650048548) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16980418765) (lf 8560181066288524214332) (lf 16980418765) (lf 16980418765))) (node (node (lf 88520417992841) (lf 878307491057238046) (lf 88520417992841) (lf 88520417992841)) (node (lf 12483657890) (lf 9150341752166807830558) (lf 12483657890) (lf 12483657890)) (node (lf 1859779) (lf 6493884492663606050824) (lf 1859779) (lf 1859779)) (lf 7852433461)) (node (node (lf 17044376608787) (lf 1135033563021803622) (lf 17044376608787) (lf 17044376608787)) (node (lf 97318390276241) (lf 9372080991117006307372) (lf 97318390276241) (lf 97318390276241)) (node (lf 6376054855) (lf 90169349013516) (lf 6376054855) (lf 6376054855)) (lf 140204578824415)) (node (node (lf 35736342749213) (lf 1035926880006225972) (lf 35736342749213) (lf 35736342749213)) (node (lf 12416622745) (lf 806222408020246540) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668512) (lf 130852219371546) (lf 140752589668512) (lf 140752589668512)) (lf 3260687))) (node (node (node (lf 110510650499207) (lf 3539321) (lf 110510650499207) (lf 110510650499207)) (node (lf 15503532199) (lf 8412499009715336232988) (lf 15503532199) (lf 15503532199)) (node (lf 12953575611) (lf 12616958003) (lf 12953575611) (lf 12953575611)) (node (lf 140203773452463) (lf 14898937936) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1728659) (lf 1135014320024813612) (lf 1728659) (lf 1728659)) (node (lf 1417357) (lf 900825489865179176) (lf 1417357) (lf 1417357)) (node (lf 8486466154191170060422) (lf 8191047997842755108872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2089207)) (node (node (lf 18143888236557) (lf 864776900026302492) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466531) (lf 1008916280579457088) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 122055186694156) (lf 8120967253) (lf 8120967253)) (lf 8658083937)) (node (node (lf 106113677910169) (lf 123158725263456) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559963) (lf 1153057303689166860) (lf 105016045559963) (lf 105016045559963)) (node (lf 16443580645) (lf 108862389141536) (lf 16443580645) (lf 16443580645)) (lf 3408169)))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 1144052853481914492) (lf 2617548835) (lf 2617548835)) (node (lf 35738221977629) (lf 1112511164086730778) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870067985174806694) (lf 8560136017098110894116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1206980094170578948) (lf 107214867136570) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97318121824421) (lf 900825489059872796) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228421268288241696) (lf 1466448) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1007715)) (node (node (lf 2080579607) (lf 1035935129564659776) (lf 2080579607) (lf 2080579607)) (node (lf 131404458762415) (lf 9372062974519473537064) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465223) (lf 108860778528776) (lf 5436465223) (lf 5436465223)) (lf 17114816731)) (node (node (lf 52229017165839) (lf 783718703803252776) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515699) (lf 1117018065336205412) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664121374) (lf 103363622961166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224751809))) (node (node (node (lf 1122437) (lf 3342663) (lf 1122437) (lf 1122437)) (node (lf 88255274414894044026257412) (lf 900806797361922076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916399665325) (lf 846775147242684452) (lf 103916399665325) (lf 103916399665325)) (node (lf 136904835915945) (lf 108863462883376) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593105864873598986) (lf 963877532842246168) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 6789194545579406164104) (lf 9298167905236374257692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115288670369) (lf 16577839214) (lf 106115288670369) (lf 106115288670369)) (lf 1728691)) (node (node (lf 2214797321) (lf 1008923977362178134) (lf 2214797321) (lf 2214797321)) (node (lf 35737416605737) (lf 1026930677746794540) (lf 35737416605737) (lf 35737416605737)) (node (lf 184724396580942) (lf 639588118269378572) (lf 184724396580942) (lf 184724396580942)) (lf 16980549821)) (node (node (lf 105014032031887) (lf 963864887921655852) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362543157) (lf 639585917299965960) (lf 4362543157) (lf 4362543157)) (node (lf 6510338081) (lf 9445453626350655242266) (lf 6510338081) (lf 6510338081)) (lf 3227913))) (node (node (node (lf 11208351879) (lf 3441009) (lf 11208351879) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 9371702679952213475356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298010295745849426076) (lf 891811144321777712) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16913301708) (lf 130854501072956) (lf 16913301708) (lf 16913301708))) (node (node (lf 97316510998665) (lf 878304193193394216) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941055082509) (lf 1008916278297755678) (lf 26941055082509) (lf 26941055082509)) (node (lf 178127595274244) (lf 8781280757807751200776) (lf 178127595274244) (lf 178127595274244)) (lf 16712114357)) (node (node (lf 85232590831888008332066826) (lf 702645114417414168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864788446912544936) (lf 7084387492795500675124) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976533143) (lf 8560081960708442816524) (lf 122609976533143) (lf 122609976533143)) (lf 9445881521099734106302)) (node (node (lf 53330676293663) (lf 1008908580776837178) (lf 53330676293663) (lf 53330676293663)) (node (lf 16711688377) (lf 891811141905858572) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 90170691190816) (lf 15504023779) (lf 15504023779)) (lf 3195163))) (node (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503581351) (lf 9371729701549977747484) (lf 15503581351) (lf 15503581351)) (node (lf 12819325103) (lf 1044938479656304700) (lf 12819325103) (lf 12819325103)) (node (lf 139654017433774) (lf 1044957166320730192) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 12147957907) (lf 1135014320159031342) (lf 12147957907) (lf 12147957907)) (node (lf 12685025453) (lf 963880282695057448) (lf 12685025453) (lf 12685025453)) (node (lf 13490503816) (lf 7305631303900850290696) (lf 13490503816) (lf 13490503816)) (lf 8658034793)) (node (node (lf 1279055281669775386) (lf 1008892088102420508) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 11363716799950966136882) (lf 9150593972437638709312) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 8781650055176219508748) (lf 1794139) (lf 1794139)) (lf 70926889590881)) (node (node (lf 88521223381137) (lf 138551888052348) (lf 88521223381137) (lf 88521223381137)) (node (lf 138001394393243) (lf 806234502782550030) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892455) (lf 1044923081460154400) (lf 1892455) (lf 1892455)) (lf 3440941)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 963880281621315608) (lf 1368227) (lf 1368227)) (node (lf 68723839311901) (lf 1112497970349654048) (lf 68723839311901) (lf 68723839311901)) (node (lf 57731273498665) (lf 9445624768634053771300) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 86321394720901) (lf 117660831580246) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104984289447) (lf 1035937875927810076) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691421873) (lf 135805256138832) (lf 106115691421873) (lf 106115691421873)) (lf 2056437)) (node (node (lf 10671562903) (lf 116561655914580) (lf 10671562903) (lf 10671562903)) (node (lf 12819226767) (lf 6862999537914772619308) (lf 12819226767) (lf 12819226767)) (node (lf 6375989319) (lf 1044909887320621064) (lf 6375989319) (lf 6375989319)) (lf 2072701)) (node (node (lf 86441664369572614550765582) (lf 109962438246440) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2023609) (lf 9150548947436481200212) (lf 2023609) (lf 2023609)) (node (lf 140202833862815) (lf 9445624756539425865742) (lf 140202833862815) (lf 140202833862815)) (lf 1157564759124410560))) (node (node (node (lf 1351813) (lf 3211601) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 9150296715071022415900) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557138589) (lf 135800692539428) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108474212521) (lf 1071953475720052784) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 783713206245908614) (lf 878294296783290396) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8560118009301034123400) (lf 9371972895929856196636) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7121298999747529801888) (lf 1071984266676387944) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8121131109)) (node (node (lf 10268893321) (lf 1117015865977405536) (lf 10268893321) (lf 10268893321)) (node (lf 11215908654132681343016) (lf 8265105209906579554348) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134419) (lf 9445372553860781031436) (lf 14430134419) (lf 14430134419)) (lf 115457138711704186634747966)) (node (node (lf 7010483411371519295630) (lf 1135001673762045996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362543145) (lf 9127223304) (lf 4362543145) (lf 4362543145)) (node (lf 8657838161) (lf 103364428267546) (lf 8657838161) (lf 8657838161)) (lf 3195149))) (node (node (node (lf 7305658333200028598407) (lf 3391859) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 900814493943431196) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 12013928496) (lf 4362592303) (lf 4362592303)) (node (lf 138553767592108) (lf 1153030364848586822) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 792713258540826760) (lf 1026927928699289640) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879686309) (lf 8264916056523206393896) (lf 11879686309) (lf 11879686309)) (node (lf 1468229558850871302) (lf 6493893499862860808200) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16443547861)) (node (node (lf 120407194837147) (lf 963853892805378072) (lf 120407194837147) (lf 120407194837147)) (node (lf 864788446778294416) (lf 1008916279774150708) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1108007568553853078) (lf 891789697402585100) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105473)) (node (node (lf 10625612834976808796184) (lf 1144016569598197818) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9150449853405299277976) (lf 12013633548) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1876069) (lf 792721500716531744) (lf 1876069) (lf 1876069)) (lf 3211553))) (node (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (node (lf 26940786663461) (lf 8412526031313100505116) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325167) (lf 1071960077420576828) (lf 17114325167) (lf 17114325167)) (node (lf 7449944113) (lf 1153049056546455632) (lf 7449944113) (lf 7449944113))) (node (node (lf 12147990681) (lf 1135014320561684532) (lf 12147990681) (lf 12147990681)) (node (lf 12684992653) (lf 1117002670025932840) (lf 12684992653) (lf 12684992653)) (node (lf 15570903176) (lf 8560009900915381501960) (lf 15570903176) (lf 15570903176)) (lf 1153058410315284712)) (node (node (lf 10537361549) (lf 1134992877669023772) (lf 10537361549) (lf 10537361549)) (node (lf 12416622757) (lf 9372062987713613070400) (lf 12416622757) (lf 12416622757)) (node (lf 16846151899) (lf 9445804899425009385484) (lf 16846151899) (lf 16846151899)) (lf 70926889394241)) (node (node (lf 123708011454621) (lf 1144030863249358932) (lf 123708011454621) (lf 123708011454621)) (node (lf 1548349) (lf 9529876494) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118569510) (lf 127554087092256) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3211569))))) (node (node (node (node (node (lf 90119) (lf 3473717) (lf 90119) (lf 90119)) (node (lf 7084274890716363292816) (lf 1144037460319125600) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064504365) (lf 1153019920428040206) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108608413863) (lf 9445732852826087604256) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7379454317793297612932) (lf 107212585435160) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 900822190524940316) (lf 57727112224777) (lf 57727112224777)) (node (lf 70922862583857) (lf 1112511167039520838) (lf 70922862583857) (lf 70922862583857)) (node (lf 8657903665) (lf 130857453863016) (lf 8657903665) (lf 8657903665))) (node (node (lf 14295670941) (lf 1116999922454822970) (lf 14295670941) (lf 14295670941)) (node (lf 11879702695) (lf 9298113868637915480104) (lf 11879702695) (lf 11879702695)) (node (lf 1794253) (lf 9445471630853560107016) (lf 1794253) (lf 1794253)) (lf 2056315)) (node (node (lf 103914654638221) (lf 954849992085504030) (lf 103914654638221) (lf 103914654638221)) (node (lf 9002857885867424759972) (lf 1144031966519083094) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826911) (lf 738668409583337486) (lf 1826911) (lf 1826911)) (lf 141304359002361))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 8265096191712208519192) (lf 29140078370853) (lf 29140078370853)) (node (lf 95507501207548606221221916) (lf 12013797408) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7047258153) (lf 122056797306916) (lf 7047258153) (lf 7047258153))) (node (node (lf 918828892453732493) (lf 138551552508028) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101716168319113) (lf 8412670146501176623132) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744801) (lf 14898937907) (lf 141300197744801) (lf 141300197744801)) (lf 2023651)) (node (node (lf 10671546503) (lf 136352865214584) (lf 10671546503) (lf 10671546503)) (node (lf 8781505959783715618958) (lf 9297996777246626889772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731087) (lf 130851011411976) (lf 7449731087) (lf 7449731087)) (lf 1711438235534524476)) (node (node (lf 88521357582479) (lf 1134999474738790440) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564823) (lf 9372063005305799114848) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194654) (lf 127552879132686) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3195139))) (node (node (node (lf 4764803079) (lf 3391845) (lf 4764803079) (lf 4764803079)) (node (lf 99517145063557) (lf 900812294920142876) (lf 99517145063557) (lf 99517145063557)) (node (lf 139100905971885) (lf 999897534573559844) (lf 139100905971885) (lf 139100905971885)) (node (lf 1117020816129196200) (lf 8781650074967428808752) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 79724190736521) (lf 963877533110681628) (lf 79724190736521) (lf 79724190736521)) (node (lf 102266259734690) (lf 9372080982320913285148) (lf 102266259734690) (lf 102266259734690)) (node (lf 9445602263833815416992) (lf 1153057310265835630) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8389566517)) (node (node (lf 101715631349897) (lf 1135032463510175844) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318524493969) (lf 9371954890327439704108) (lf 97318524493969) (lf 97318524493969)) (node (lf 958549) (lf 8560009903114404757516) (lf 958549) (lf 958549)) (lf 141304358887647)) (node (node (lf 8191210140077751713934) (lf 837768496401563700) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8120639513) (lf 1071955126732570632) (lf 8120639513) (lf 8120639513)) (node (lf 17181712606) (lf 1153006175592775706) (lf 17181712606) (lf 17181712606)) (lf 3162383))) (node (node (node (lf 1188972293469052932) (lf 3424633) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11342766243) (lf 7822203199355556839452) (lf 11342766243) (lf 11342766243)) (node (lf 8523341883) (lf 1112519961656279088) (lf 8523341883) (lf 8523341883)) (node (lf 7449927727) (lf 8560289158177139441734) (lf 7449927727) (lf 7449927727))) (node (node (lf 10109185075051814371347) (lf 878307491996762156) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 11611185293) (lf 900818892795314216) (lf 11611185293) (lf 11611185293)) (node (lf 8486466157489772093634) (lf 9445372551661757775880) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 974951)) (node (node (lf 981886983818403986) (lf 783712106733486108) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 417811) (lf 1144024268998164538) (lf 417811) (lf 417811)) (node (lf 8120967255) (lf 9395896332) (lf 8120967255) (lf 8120967255)) (lf 8658083961)) (node (node (lf 88521357631633) (lf 1135012668878323776) (lf 88521357631633) (lf 88521357631633)) (node (lf 94905178124558541550665754) (lf 1071955127001006092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638241507) (lf 103364830920736) (lf 15638241507) (lf 15638241507)) (lf 3227941)))) (node (node (node (node (lf 9518673074317735018500) (lf 3424567) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8265006124671624741008) (lf 1117019161089736806) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570860077) (lf 84670381948954) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266394278) (lf 96768029491236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 122891) (lf 107213927612460) (lf 122891) (lf 122891)) (node (lf 89464347826474012186542088) (lf 9150422815860589019164) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 70922862567457) (lf 1071965574978715718) (lf 70922862567457) (lf 70922862567457)) (lf 1657395038999347248)) (node (node (lf 954862087250788484) (lf 963877535526600768) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 97318524477583) (lf 9150611973642008690728) (lf 97318524477583) (lf 97318524477583)) (node (lf 119860593524930) (lf 103363220307976) (lf 119860593524930) (lf 119860593524930)) (lf 17114833147)) (node (node (lf 18144022454287) (lf 1134993977180651550) (lf 18144022454287) (lf 18144022454287)) (node (lf 417831) (lf 1135030264822464608) (lf 417831) (lf 417831)) (node (lf 69825498701855) (lf 7305703364793423233038) (lf 69825498701855) (lf 69825498701855)) (lf 141304358969537))) (node (node (node (lf 106501) (lf 3162439) (lf 106501) (lf 106501)) (node (lf 88253503491431971867082756) (lf 9150593950447406153752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187757) (lf 1044923082466983968) (lf 106115557187757) (lf 106115557187757)) (node (lf 128108608659657) (lf 9445804912619148918820) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9961448981879698046982) (lf 878307490654584856) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 128105521225897) (lf 9371909845535072895004) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115557105825) (lf 16577790056) (lf 106115557105825) (lf 106115557105825)) (lf 2056371)) (node (node (lf 1253401) (lf 1008922877850550356) (lf 1253401) (lf 1253401)) (node (lf 3288719405) (lf 9371810775139363586092) (lf 3288719405) (lf 3288719405)) (node (lf 16040845519) (lf 9445804897225986129928) (lf 16040845519) (lf 16040845519)) (lf 17249050869)) (node (node (lf 122608365609119) (lf 864785696119324716) (lf 122608365609119) (lf 122608365609119)) (node (lf 2023575) (lf 135800423866400) (lf 2023575) (lf 2023575)) (node (lf 1843297) (lf 9445804900524521013262) (lf 1843297) (lf 1843297)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 3408231) (lf 11208302727) (lf 11208302727)) (node (lf 125906229436549) (lf 8486258964412544385052) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808194401697964) (lf 1071955128611618852) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16980418733) (lf 12617121852) (lf 16980418733) (lf 16980418733))) (node (node (lf 97316511015049) (lf 109964250300446) (lf 97316511015049) (lf 97316511015049)) (node (lf 12483674274) (lf 7895981169550786134046) (lf 12483674274) (lf 12483674274)) (node (lf 21744091220) (lf 76974940848136) (lf 21744091220) (lf 21744091220)) (lf 16980582645)) (node (node (lf 32437673631771) (lf 1144040762276560998) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751766673) (lf 8265006131814288850990) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 9445471633052583362572) (lf 122609976631495) (lf 122609976631495)) (lf 140204578824383)) (node (node (lf 53328528793629) (lf 1135006071808557108) (lf 53328528793629) (lf 53328528793629)) (node (lf 16711622837) (lf 806234502648332300) (lf 16711622837) (lf 16711622837)) (node (lf 17181712544) (lf 140747824168986) (lf 17181712544) (lf 17181712544)) (lf 3326223))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745419427) (lf 8486285986010308657180) (lf 11745419427) (lf 11745419427)) (node (lf 12953575599) (lf 12617932860) (lf 12953575599) (lf 12953575599)) (node (lf 139654017630414) (lf 15570108496) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10403111059) (lf 878307492130979886) (lf 10403111059) (lf 10403111059)) (node (lf 103915728511141) (lf 8265006128515753967656) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466157489704943750) (lf 9445426594857286320136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023655)) (node (node (lf 33537319477275) (lf 109961632940060) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466515) (lf 1117002671636545600) (lf 1466515) (lf 1466515)) (node (lf 6510256153) (lf 127552744914956) (lf 6510256153) (lf 6510256153)) (lf 8658083905)) (node (node (lf 106113677910161) (lf 125357748519012) (lf 106113677910161) (lf 106113677910161)) (node (lf 138001528627387) (lf 693632411363393550) (lf 138001528627387) (lf 138001528627387)) (node (lf 15638241445) (lf 8560181050895361425440) (lf 15638241445) (lf 15638241445)) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 9150287705672744402968) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311925) (lf 1112516661644951578) (lf 68723839311925) (lf 68723839311925)) (node (lf 1908841) (lf 891802891542118436) (lf 1908841) (lf 1908841))) (node (node (lf 1206988890263601156) (lf 107215269789760) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 92919941079177) (lf 8265006121918684200988) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288176160) (lf 974928) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 811091)) (node (node (lf 5838675991) (lf 1116999922857476160) (lf 5838675991) (lf 5838675991)) (node (lf 131403519221903) (lf 9372080988917983051816) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376005711) (lf 8560181037701221892104) (lf 6376005711) (lf 6376005711)) (lf 17114816699)) (node (node (lf 52231030448159) (lf 810740301567524904) (lf 52231030448159) (lf 52231030448159)) (node (lf 1564857) (lf 1117019164847833190) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424395685918) (lf 8560136005003482988558) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224555201))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063587) (lf 7895918118056491204636) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021045) (lf 846766897885577252) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608430249) (lf 8191246178216592326704) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96216999387271) (lf 1008913529116033048) (lf 96216999387271) (lf 96216999387271)) (node (lf 8560118009301034123428) (lf 9371954881531346681884) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197695665) (lf 17180917811) (lf 141300197695665) (lf 141300197695665)) (lf 9224480056518695862450)) (node (node (lf 3825475609) (lf 1117010368419266646) (lf 3825475609) (lf 3825475609)) (node (lf 3288703017) (lf 1035937877001551916) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 78074720927756) (lf 14430150867) (lf 14430150867)) (lf 1153060609606975676)) (node (node (lf 122606218076303) (lf 1008900884195442732) (lf 122606218076303) (lf 122606218076303)) (node (lf 3825639465) (lf 720650710592782344) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329681) (lf 738675006653104154) (lf 70925010329681) (lf 70925010329681)) (lf 3293449))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 6641602571436743295004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298023808193998979228) (lf 1112497971423395888) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16913301676) (lf 140750105870396) (lf 16913301676) (lf 16913301676))) (node (node (lf 97317584773261) (lf 878307491728326696) (lf 97317584773261) (lf 97317584773261)) (node (lf 33538393350157) (lf 9150539910550412492830) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630279) (lf 9445363544462503018504) (lf 1630279) (lf 1630279)) (lf 16980549861)) (node (node (lf 85232590957989897477251082) (lf 756688309945958424) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 797232803100295312) (lf 9297996781644673400884) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108007568553951430) (lf 8781442889593360089100) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445881521099733975230)) (node (node (lf 53328528777241) (lf 1035930178541109306) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416524441) (lf 1112497969007476748) (lf 12416524441) (lf 12416524441)) (node (lf 15369789603) (lf 8560027928508030550048) (lf 15369789603) (lf 15369789603)) (lf 3522845))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503515783) (lf 6862999529118679597084) (lf 15503515783) (lf 15503515783)) (node (lf 12819325087) (lf 1044938475629772860) (lf 12819325087) (lf 12819325087)) (node (lf 1144045712428351662) (lf 1071978764487606352) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14295441555) (lf 878307492533633076) (lf 14295441555) (lf 14295441555)) (node (lf 11879686285) (lf 1008916278968844328) (lf 11879686285) (lf 11879686285)) (node (lf 127556839325832) (lf 720650712538939400) (lf 127556839325832) (lf 127556839325832)) (lf 113643749955258445950943288)) (node (node (lf 10805813403) (lf 1026906486611935260) (lf 10805813403) (lf 10805813403)) (node (lf 11363716797751741530148) (lf 9298167925027583557696) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8255168603) (lf 9445732841830971326476) (lf 8255168603) (lf 8255168603)) (lf 70926889590849)) (node (node (lf 106113677893785) (lf 139651399680126) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325083) (lf 846754799298174990) (lf 12819325083) (lf 12819325083)) (node (lf 61029942616135) (lf 1071944679627030560) (lf 61029942616135) (lf 61029942616135)) (lf 3440943)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 1008916277895102488) (lf 15235080355) (lf 15235080355)) (node (lf 33538661785629) (lf 98417028759584) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121032807) (lf 11006509092) (lf 8121032807) (lf 8121032807))) (node (node (lf 95118293082253) (lf 123158389719136) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447402121) (lf 1117002669220626460) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691421857) (lf 140746078945331) (lf 106115691421857) (lf 106115691421857)) (lf 2007267)) (node (node (lf 10268893319) (lf 117661167542358) (lf 10268893319) (lf 10268893319)) (node (lf 16040583343) (lf 7084360466799689891884) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 1071931485487497224) (lf 7449731143) (lf 7449731143)) (lf 1711438235534573684)) (node (node (lf 88521357615255) (lf 1008898685172187176) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564851) (lf 9150593983432754987092) (lf 1564851) (lf 1564851)) (node (lf 140202699612375) (lf 9530114062) (lf 140202699612375) (lf 140202699612375)) (lf 1157564759124213952))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 9371657643955939688476) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472885) (lf 11006271524) (lf 139101174472885) (lf 139101174472885)) (node (lf 136904835670185) (lf 122057602613296) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927828394321764486) (lf 878297595318222876) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8560118009301034107016) (lf 9150620974244193681436) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9445602264933595545776) (lf 1112519965414375528) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8121131093)) (node (node (lf 88520954929289) (lf 1135030264486920288) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524526761) (lf 9371909854331165917228) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569875) (lf 84671790792716) (lf 14698569875) (lf 14698569875)) (lf 115457138711704186634616894)) (node (node (lf 8191075032088930599054) (lf 1144008873016803372) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362543129) (lf 12013600776) (lf 4362543129) (lf 4362543129)) (node (lf 6510223393) (lf 8560136011600552755226) (lf 6510223393) (lf 6510223393)) (lf 3244301))) (node (node (node (lf 1122313) (lf 3539315) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 8264916049926136627228) (lf 3154452519) (lf 3154452519)) (node (lf 4362592287) (lf 11812134960) (lf 4362592287) (lf 4362592287)) (node (lf 1957999) (lf 122059079008326) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079378060) (lf 1035935127954047016) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12685025453) (lf 7084333443002902364200) (lf 12685025453) (lf 12685025453)) (node (lf 127007486189767) (lf 639585919246123016) (lf 127007486189767) (lf 127007486189767)) (lf 16443547829)) (node (node (lf 120409073901723) (lf 1008889889079164952) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466419) (lf 1144024268595511348) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 108861046964236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023841401)) (node (node (lf 10625756950164884652056) (lf 109964048859200) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1531963) (lf 9396215820) (lf 1531963) (lf 1531963)) (node (lf 6778806309) (lf 96767761055776) (lf 6778806309) (lf 6778806309)) (lf 3244321))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 9150395794262824747036) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114325151) (lf 108863664291910) (lf 17114325151) (lf 17114325151)) (node (lf 8657952849) (lf 1153052355081388112) (lf 8657952849) (lf 8657952849))) (node (node (lf 14295474329) (lf 1144021519816441908) (lf 14295474329) (lf 14295474329)) (node (lf 1433647) (lf 1135017068535447592) (lf 1433647) (lf 1433647)) (node (lf 745551) (lf 8781370829800298774536) (lf 745551) (lf 745551)) (lf 9445854497302812360888)) (node (node (lf 12684861595) (lf 1144000076923781148) (lf 12684861595) (lf 12684861595)) (node (lf 12685058213) (lf 9372081002112122585152) (lf 12685058213) (lf 12685058213)) (node (lf 14967070875) (lf 84671925010446) (lf 14967070875) (lf 14967070875)) (lf 8658034785)) (node (node (lf 106113677861009) (lf 1008923973939626070) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738222026805) (lf 12013649934) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407277777123) (lf 130852622024736) (lf 131407277777123) (lf 131407277777123)) (lf 3309873))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 155655) (lf 155655)) (node (lf 8264866511433774596240) (lf 1035953268285292644) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064504349) (lf 1153057303823384590) (lf 33539064504349) (lf 33539064504349)) (node (lf 131407143526599) (lf 8781695102167609573408) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7379454317793767399558) (lf 107212853870620) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727649128457) (lf 7896044218846057807900) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738222010401) (lf 1044943977214443590) (lf 35738222010401) (lf 35738222010401)) (node (lf 7047094321) (lf 140753058660456) (lf 7047094321) (lf 7047094321))) (node (node (lf 810733705035399300) (lf 1144021520219095098) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12819243183) (lf 9371900844932887904296) (lf 12819243183) (lf 12819243183)) (node (lf 1695939) (lf 7305703361494888349704) (lf 1695939) (lf 1695939)) (lf 8523849851)) (node (node (lf 12684861581) (lf 963857191340261406) (lf 12684861581) (lf 12684861581)) (node (lf 466995) (lf 1026943873765376096) (lf 466995) (lf 466995)) (node (lf 53332690034719) (lf 90169483231246) (lf 53332690034719) (lf 53332690034719)) (lf 141304359002337))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 9150539907251877609496) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714816837451367415836) (lf 16577200160) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 66527500738601) (lf 127554355527716) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828892453707908) (lf 139651064135806) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128105521160357) (lf 9150539909450900865052) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115557171377) (lf 16577708126) (lf 106115557171377) (lf 106115557171377)) (lf 2023635)) (node (node (lf 14429708439) (lf 138551888470140) (lf 14429708439) (lf 14429708439)) (node (lf 1450033) (lf 8265006130714777223212) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 140746616209416) (lf 14966972615) (lf 14966972615)) (lf 17249050875)) (node (node (lf 122606352326807) (lf 783720902826508332) (lf 122606352326807) (lf 122606352326807)) (node (lf 2023615) (lf 9372081019704308629600) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161129118) (lf 130851414065166) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227907))) (node (node (node (lf 4764852231) (lf 3424613) (lf 4764852231) (lf 4764852231)) (node (lf 125906229469349) (lf 7822176177757792567324) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971869) (lf 1044925280483172388) (lf 139100905971869) (lf 139100905971869)) (node (lf 1117020815994978472) (lf 8781695110963702595632) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 88520417992845) (lf 1008913529384468508) (lf 88520417992845) (lf 88520417992845)) (node (lf 11678351522) (lf 900812295054360606) (lf 11678351522) (lf 11678351522)) (node (lf 1630403) (lf 5682227753418909384712) (lf 1630403) (lf 1630403)) (lf 7852564565)) (node (node (lf 828750302635278472) (lf 1144039662764933220) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783057) (lf 9298276000423524368428) (lf 106114751783057) (lf 106114751783057)) (node (lf 16376307922) (lf 8781370831999322030092) (lf 16376307922) (lf 16376307922)) (lf 141304358887615)) (node (node (lf 1318945) (lf 864790094165835828) (lf 1318945) (lf 1318945)) (node (lf 12953526453) (lf 1153019920025387016) (lf 12953526453) (lf 12953526453)) (node (lf 15101313184) (lf 122056126218266) (lf 15101313184) (lf 15101313184)) (lf 3211535))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745435815) (lf 7895990175650529263644) (lf 11745435815) (lf 11745435815)) (node (lf 4228243487) (lf 891816092325429308) (lf 4228243487) (lf 4228243487)) (node (lf 8523735087) (lf 9445777909713082318918) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237139) (lf 109964250415148) (lf 1237139) (lf 1237139)) (node (lf 1417381) (lf 900822191330246696) (lf 1417381) (lf 1417381)) (node (lf 7896134315035445444742) (lf 693629114774667272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 974935)) (node (node (lf 981886983952621714) (lf 810733704497758236) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482931) (lf 8486457139288823463994) (lf 1482931) (lf 1482931)) (node (lf 6510272537) (lf 1044912086343876620) (lf 6510272537) (lf 6510272537)) (lf 70927023808609)) (node (node (lf 123705863954589) (lf 1144019868133081152) (lf 123705863954589) (lf 123705863954589)) (node (lf 11585104751532957909018) (lf 1112519959240359948) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108474425509) (lf 8560136014899087638560) (lf 128108474425509) (lf 128108474425509)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 8265006124671490523280) (lf 1135043455203901560) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570860061) (lf 10335182874) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076843046387410583718) (lf 8191147092427720228900) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 221195) (lf 107214061830190) (lf 221195) (lf 221195)) (node (lf 89464347826477860678582280) (lf 9297996768450533867548) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 70922862469153) (lf 1112519963132674118) (lf 70922862469153) (lf 70922862469153)) (lf 1007733)) (node (node (lf 954862087519223940) (lf 1008913531800387648) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 131403519221927) (lf 9150620980841263448104) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679501) (lf 8560136001704948105224) (lf 1679501) (lf 1679501)) (lf 16980599003)) (node (node (lf 52229017165851) (lf 1144001176435408926) (lf 52229017165851) (lf 52229017165851)) (node (lf 516135) (lf 1144037464077221984) (lf 516135) (lf 516135)) (node (lf 69825364418591) (lf 96766553096206) (lf 69825364418591) (lf 69825364418591)) (lf 141304358772929))) (node (node (node (lf 303109) (lf 3211591) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 6420178592157042720796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187741) (lf 1112516662047604768) (lf 106115557187741) (lf 106115557187741)) (node (lf 128108608659625) (lf 103365904662576) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9961593097067773902854) (lf 109964250251288) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 128104984289417) (lf 8412724189696705167388) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197728433) (lf 15972810803) (lf 141300197728433) (lf 141300197728433)) (lf 1859795)) (node (node (lf 18143619768329) (lf 1117009268907638868) (lf 18143619768329) (lf 18143619768329)) (node (lf 3288719401) (lf 954873083708735532) (lf 3288719401) (lf 3288719401)) (node (lf 14966972559) (lf 5903597691702104670220) (lf 14966972559) (lf 14966972559)) (lf 141304224719037)) (node (node (lf 87421577519247) (lf 109962706681900) (lf 87421577519247) (lf 87421577519247)) (node (lf 9076653869361316282518) (lf 2023475) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338129) (lf 87971265249306) (lf 6510338129) (lf 6510338129)) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3424615) (lf 13355786375) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 9150341751067296202780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697948) (lf 1153019921904435236) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369609389) (lf 122058407919676) (lf 15369609389) (lf 15369609389))) (node (node (lf 97317584773263) (lf 1116999920575774750) (lf 97317584773263) (lf 97317584773263)) (node (lf 1417261) (lf 8264916051025648255006) (lf 1417261) (lf 1417261)) (node (lf 21743960068) (lf 8190984947447971807240) (lf 21743960068) (lf 21743960068)) (lf 16712114405)) (node (node (lf 50029725442067) (lf 1135043458626453624) (lf 50029725442067) (lf 50029725442067)) (node (lf 106114751733905) (lf 1008916279371497518) (lf 106114751733905) (lf 106114751733905)) (node (lf 122609976631447) (lf 7305703363693911605260) (lf 122609976631447) (lf 122609976631447)) (lf 140203773386943)) (node (node (lf 35736342749209) (lf 864793392700719162) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526441) (lf 806241099718197260) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 6936714450018637217824) (lf 6913040483) (lf 6913040483)) (lf 3424531))) (node (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503515811) (lf 9150368772665060474908) (lf 15503515811) (lf 15503515811)) (node (lf 12953575583) (lf 16577429564) (lf 12953575583) (lf 12953575583)) (node (lf 139654017630382) (lf 15972810832) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14161207443) (lf 109964250431534) (lf 14161207443) (lf 14161207443)) (node (lf 97318390243469) (lf 9150449844055423057960) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147913) (lf 6493974564656153624584) (lf 128106595147913) (lf 128106595147913)) (lf 2023639)) (node (node (lf 33537051025421) (lf 954848892573876252) (lf 33537051025421) (lf 33537051025421)) (node (lf 1482805) (lf 1135017070146060352) (lf 1482805) (lf 1482805)) (node (lf 8120868889) (lf 130851279847436) (lf 8120868889) (lf 8120868889)) (lf 70927023611969)) (node (node (lf 123705863954577) (lf 126457260146790) (lf 123705863954577) (lf 123705863954577)) (node (lf 12685107355) (lf 720654009127665678) (lf 12685107355) (lf 12685107355)) (node (lf 16443547813) (lf 9445624766435030515744) (lf 16443547813) (lf 16443547813)) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 900814493674995736) (lf 1351843) (lf 1351843)) (node (lf 35738221912093) (lf 738678303241830432) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274597) (lf 108862657576996) (lf 7047274597) (lf 7047274597))) (node (node (lf 1206988891270258698) (lf 13423370384) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 128104447402149) (lf 9298023790048298139676) (lf 128104447402149) (lf 128104447402149)) (node (lf 96718788228421268019740704) (lf 2023504) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 111830139851395718072385586)) (node (node (lf 2080563219) (lf 1135014321366990912) (lf 2080563219) (lf 2080563219)) (node (lf 11745419407) (lf 900815594528817196) (lf 11745419407) (lf 11745419407)) (node (lf 7449747535) (lf 9445624753240890982408) (lf 7449747535) (lf 7449747535)) (lf 16846119099)) (node (node (lf 52228882915351) (lf 837761899331797032) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515687) (lf 1144050658216755320) (lf 1515687) (lf 1515687)) (node (lf 140202833862871) (lf 108861181181966) (lf 140202833862871) (lf 140202833862871)) (lf 141303956119745))) (node (node (node (lf 1155205) (lf 3195211) (lf 1155205) (lf 1155205)) (node (lf 125905424130211) (lf 8264852999531353325596) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021021) (lf 891811143516471332) (lf 139100906021021) (lf 139100906021021)) (node (lf 136904835899593) (lf 8560181059691454447664) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96217938927759) (lf 1116999920173121560) (lf 96217938927759) (lf 96217938927759)) (node (lf 8560081976655523119240) (lf 9150611967044938924060) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197695649) (lf 17181892736) (lf 141300197695649) (lf 141300197695649)) (lf 2007157)) (node (node (lf 3825410057) (lf 1135024766928781398) (lf 3825410057) (lf 3825410057)) (node (lf 4362477613) (lf 1117002670294368300) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 8559928838321111941132) (lf 14698586323) (lf 14698586323)) (lf 2089087)) (node (node (lf 122606218043535) (lf 1035922481959714860) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825639449) (lf 846775145363636232) (lf 3825639449) (lf 3825639449)) (node (lf 53332689952801) (lf 90170288537626) (lf 53332689952801) (lf 53332689952801)) (lf 3326217))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 6862963500321660567580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 98418102501424) (lf 1564735) (lf 1564735)) (node (lf 15302492332) (lf 13288210502) (lf 15302492332) (lf 15302492332))) (node (node (lf 97317584773257) (lf 109964250382376) (lf 97317584773257) (lf 97317584773257)) (node (lf 33538124849165) (lf 9371954882630858309662) (lf 33538124849165) (lf 33538124849165)) (node (lf 1468229559387799623) (lf 5682236760618164142088) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16980549845)) (node (node (lf 85232590957988797898440714) (lf 810731505474502680) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 864788446912544912) (lf 8265006135112823734324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553951382) (lf 103363488743436) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445881518900173848766)) (node (node (lf 53330676293661) (lf 1116994971833925690) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711622825) (lf 135799081926668) (lf 16711622825) (lf 16711622825)) (node (lf 15504007331) (lf 9445471644047699640352) (lf 15504007331) (lf 15504007331)) (lf 3440927))) (node (node (node (lf 92919001391241) (lf 3441021) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 7084360458003596869660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325179) (lf 1112516663926652988) (lf 17114325179) (lf 17114325179)) (node (lf 8657952873) (lf 1153043558988234832) (lf 8657952873) (lf 8657952873))) (node (node (lf 12147990675) (lf 109964250480692) (lf 12147990675) (lf 12147990675)) (node (lf 12684992677) (lf 1026930677478359080) (lf 12684992677) (lf 12684992677)) (node (lf 127556839325832) (lf 87970057289736) (lf 127556839325832) (lf 127556839325832)) (lf 141303956283625)) (node (node (lf 88521223397517) (lf 1035913685866692636) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916265447589) (lf 9371954901322555981888) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087579) (lf 8781695091172493295628) (lf 6376087579) (lf 6376087579)) (lf 8658067553)) (node (node (lf 106113677893777) (lf 1008922874427998292) (lf 106113677893777) (lf 106113677893777)) (node (lf 16845856923) (lf 846775145766289422) (lf 16845856923) (lf 16845856923)) (node (lf 108203214782563847118798918) (lf 1153009474127659040) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 1859747) (lf 1117002668952191000) (lf 1859747) (lf 1859747)) (node (lf 68723570810925) (lf 87968916832288) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047274537) (lf 999889283538616356) (lf 7047274537) (lf 7047274537))) (node (node (lf 774704907479523460) (lf 125357412974692) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716705222821) (lf 1135017067730141212) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744829) (lf 140749501890640) (lf 141300197744829) (lf 141300197744829)) (lf 2007251)) (node (node (lf 14429659287) (lf 123158725681248) (lf 14429659287) (lf 14429659287)) (node (lf 16040452239) (lf 8264952087519248678956) (lf 16040452239) (lf 16040452239)) (node (lf 5302181903) (lf 1152996279988125704) (lf 5302181903) (lf 5302181903)) (lf 14020102025499227619388)) (node (node (lf 88521357615247) (lf 1026913083681701928) (lf 88521357615247) (lf 88521357615247)) (node (lf 1466535) (lf 9150593984532266614870) (lf 1466535) (lf 1466535)) (node (lf 140202699579551) (lf 1071934784022380558) (lf 140202699579551) (lf 140202699579551)) (lf 1157564758855778496))) (node (node (node (lf 1006706695) (lf 3342673) (lf 1006706695) (lf 1006706695)) (node (lf 99517413531813) (lf 6420223628153316507676) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557073053) (lf 12013830180) (lf 106115557073053) (lf 106115557073053)) (node (lf 1117020816129425608) (lf 127555160834096) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 927837190414786694) (lf 878307490923020316) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11745468579) (lf 9298194926834138529820) (lf 11745468579) (lf 11745468579)) (node (lf 9445602264933595545760) (lf 1153049056546455603) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8121131061)) (node (node (lf 10805780617) (lf 1144037463741677664) (lf 10805780617) (lf 10805780617)) (node (lf 106114751783085) (lf 8412724198492798189612) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 8559982881516640485388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 115457138711701987074490430)) (node (node (lf 8191210140627843104918) (lf 837765197866680366) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8120705081) (lf 16577003528) (lf 8120705081) (lf 8120705081)) (node (lf 8657838113) (lf 108861986488346) (lf 8657838113) (lf 8657838113)) (lf 3260685))) (node (node (node (lf 1188963496369373188) (lf 3252619) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 6912548903) (lf 9150359765465805717532) (lf 6912548903) (lf 6912548903)) (node (lf 8523358271) (lf 16577331248) (lf 8523358271) (lf 8523358271)) (node (lf 7449960551) (lf 127556637229126) (lf 7449960551) (lf 7449960551))) (node (node (lf 792721505079378056) (lf 1116999921246863400) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11879686285) (lf 900815594260381736) (lf 11879686285) (lf 11879686285)) (node (lf 127008023060679) (lf 78074452492296) (lf 127008023060679) (lf 127008023060679)) (lf 16443416757)) (node (node (lf 837756402579759250) (lf 711654512695427100) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 434227) (lf 9298167918430513791028) (lf 434227) (lf 434227)) (node (lf 6510272597) (lf 8560181039900245147660) (lf 6510272597) (lf 6510272597)) (lf 8658083965)) (node (node (lf 10625756967207516225564) (lf 1008911879311720512) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 34638710399003) (lf 16577036300) (lf 34638710399003) (lf 34638710399003)) (node (lf 7047258149) (lf 8191147090228696973344) (lf 7047258149) (lf 7047258149)) (lf 3277089))) (node (node (node (lf 6198790635083801870468) (lf 3408255) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 9297969746852769595420) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 135802974240838) (lf 1581121) (lf 1581121)) (node (lf 8657952817) (lf 127558247841886) (lf 8657952817) (lf 8657952817))) (node (node (lf 12147957893) (lf 109964250529850) (lf 12147957893) (lf 12147957893)) (node (lf 61026184060943) (lf 1144024267790204968) (lf 61026184060943) (lf 61026184060943)) (node (lf 1486246157188972554) (lf 9445453616455050592264) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 1153058410315284664)) (node (node (lf 103914386186381) (lf 756691608480841758) (lf 103914386186381) (lf 103914386186381)) (node (lf 134702859460773) (lf 1144030867007455316) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698569883) (lf 6936696425724523053070) (lf 14698569883) (lf 14698569883)) (lf 8658034753)) (node (node (lf 123705863905425) (lf 1144031962760986710) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738222026797) (lf 16577052686) (lf 35738222026797) (lf 35738222026797)) (node (lf 128108608643271) (lf 140748226822176) (lf 128108608643271) (lf 128108608643271)) (lf 3375413))))) (node (node (node (node (node (lf 286727) (lf 3359031) (lf 286727) (lf 286727)) (node (lf 8265006124671624773784) (lf 1117018061578109028) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570860085) (lf 738675004706947098) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407143297191) (lf 9445777888822361391136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379454317793767399556) (lf 107212988088350) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 89464347826477860678582308) (lf 8264979100320919928860) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738221944865) (lf 1112516664597741638) (lf 35738221944865) (lf 35738221944865)) (node (lf 8657707057) (lf 140753461313646) (lf 8657707057) (lf 8657707057))) (node (node (lf 954848893111255172) (lf 109964250579008) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11879702671) (lf 9298167911833444024360) (lf 11879702671) (lf 11879702671)) (node (lf 1794255) (lf 96766150443016) (lf 1794255) (lf 1794255)) (lf 8389615675)) (node (node (lf 846764701413228684) (lf 1008893187614048286) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 516153) (lf 1035951073020133472) (lf 516153) (lf 516153)) (node (lf 69825498701911) (lf 8191093037137563779086) (lf 69825498701911) (lf 69825498701911)) (lf 141304359002305))) (node (node (node (lf 73733) (lf 3293509) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 8265105198911463276568) (lf 55528894308389) (lf 55528894308389)) (node (lf 95509714830349899516968988) (lf 1112511164489383968) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121032745) (lf 130852890460196) (lf 8121032745) (lf 8121032745))) (node (node (lf 1171471) (lf 878294296514854936) (lf 1171471) (lf 1171471)) (node (lf 128104447385737) (lf 9298113862040845713436) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115557171361) (lf 15570108467) (lf 106115557171361) (lf 106115557171361)) (lf 2056419)) (node (node (lf 14429642887) (lf 139651400097918) (lf 14429642887) (lf 14429642887)) (node (lf 26941189365801) (lf 9150449846254446313516) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714439) (lf 9445732839631948070920) (lf 16040714439) (lf 16040714439)) (lf 141304224768189)) (node (node (lf 105014166282383) (lf 810742500590780460) (lf 105014166282383) (lf 105014166282383)) (node (lf 1368215) (lf 9150621013826612281444) (lf 1368215) (lf 1368215)) (node (lf 9371954918370892693662) (lf 140747018862606) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 3457381) (lf 9597689991) (lf 9597689991)) (node (lf 125905424130181) (lf 8264898035527627112476) (lf 125905424130181) (lf 125905424130181)) (node (lf 139100905906333) (lf 1044933530847346724) (lf 139100905906333) (lf 139100905906333)) (node (lf 8255299691) (lf 108864268189756) (lf 8255299691) (lf 8255299691))) (node (node (lf 97316511015053) (lf 1116999920441557020) (lf 97316511015053) (lf 97316511015053)) (node (lf 12483674284) (lf 7822176178857304195102) (lf 12483674284) (lf 12483674284)) (node (lf 1728707) (lf 5903588682303826657288) (lf 1728707) (lf 1728707)) (lf 7852564533)) (node (node (lf 1269787) (lf 1117019164512288870) (lf 1269787) (lf 1269787)) (node (lf 106114751766697) (lf 9372062976718496792620) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 9445453618654073847820) (lf 1761367) (lf 1761367)) (lf 141304358756543)) (node (node (lf 18144022470681) (lf 109963243552820) (lf 18144022470681) (lf 18144022470681)) (node (lf 12416622761) (lf 1153057303420731400) (lf 12416622761) (lf 12416622761)) (node (lf 140752589668512) (lf 127553684439066) (lf 140752589668512) (lf 140752589668512)) (lf 3244303))) (node (node (node (lf 92918464454791) (lf 3473785) (lf 92918464454791) (lf 92918464454791)) (node (lf 11342766215) (lf 8264925057125391384604) (lf 11342766215) (lf 11342766215)) (node (lf 8523341871) (lf 1112497972228702268) (lf 8523341871) (lf 8523341871)) (node (lf 69826438291503) (lf 9445804931310846591046) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269907) (lf 1116999921515298860) (lf 1269907) (lf 1269907)) (node (lf 1548461) (lf 7822257249148155150376) (lf 1548461) (lf 1548461)) (node (lf 8486430125394151096454) (lf 84671522357256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2040055)) (node (node (lf 1286173) (lf 837755302262030364) (lf 1286173) (lf 1286173)) (node (lf 1532083) (lf 9150539925943575281722) (lf 1532083) (lf 1532083)) (node (lf 8120885273) (lf 1152998479011381260) (lf 8120885273) (lf 8120885273)) (lf 70927023808577)) (node (node (lf 88521357598865) (lf 117661167124566) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819341499) (lf 1153019920293822476) (lf 12819341499) (lf 12819341499)) (node (lf 15369789605) (lf 891800692518862880) (lf 15369789605) (lf 15369789605)) (lf 3375401)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 1144050654458658936) (lf 1335331) (lf 1335331)) (node (lf 35738221977645) (lf 16577151002) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076870068535266164902) (lf 103365099356196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 107214464483380) (lf 1155085) (lf 1155085)) (node (lf 89464347826477860678565896) (lf 9371783744745506291740) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 96718788228421268288241712) (lf 655411) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 974947)) (node (node (lf 954862087519273092) (lf 1026927930309902400) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 105015240155279) (lf 9298275998224501112872) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 891787498379329544) (lf 1695823) (lf 1695823)) (lf 16980598971)) (node (node (lf 52229017165847) (lf 774711504548495400) (lf 52229017165847) (lf 52229017165847)) (node (lf 93696104730989123072213014) (lf 1035953272043389028) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105784551419033653416149022) (lf 8781442890692871716878) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224751841))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 6862900449926877265948) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139101174472891) (lf 1071944679626792992) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904835915977) (lf 891809488611885104) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961593105863866925062) (lf 954870333587488792) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 128105521160329) (lf 9150593952646429409308) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197728417) (lf 15973376110) (lf 141300197728417) (lf 141300197728417)) (lf 1859763)) (node (node (lf 1677910025) (lf 1135023667417153620) (lf 1677910025) (lf 1677910025)) (node (lf 4362477615) (lf 1008916279237279788) (lf 4362477615) (lf 4362477615)) (node (lf 16040714383) (lf 6493893502061884063756) (lf 16040714383) (lf 16040714383)) (lf 17249050813)) (node (node (lf 122606218076311) (lf 954857688666898476) (lf 122606218076311) (lf 122606218076311)) (node (lf 1515577) (lf 1112466082901360648) (lf 1515577) (lf 1515577)) (node (lf 8657838175) (lf 8560009910810986151962) (lf 8657838175) (lf 8657838175)) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 9297915703657241051164) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808194401632412) (lf 1153057305299779620) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16980222125) (lf 127555966140476) (lf 16980222125) (lf 16980222125))) (node (node (lf 88520417976457) (lf 1144021518340046878) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538393350181) (lf 9371720695450234617886) (lf 33538393350181) (lf 33538393350181)) (node (lf 21744091140) (lf 8559919828922833928200) (lf 21744091140) (lf 21744091140)) (lf 16712114389)) (node (node (lf 85231410240267290920763402) (lf 1144050657881211000) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7084346957107568115856) (lf 1144024268192858158) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 118211661586583) (lf 96766418878476) (lf 118211661586583) (lf 118211661586583)) (lf 9445881521099734106334)) (node (node (lf 53328528793625) (lf 954865385248292922) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526425) (lf 846775145632071692) (lf 12953526425) (lf 12953526425)) (node (lf 6778806307) (lf 738678305187987488) (lf 6778806307) (lf 6778806307)) (lf 3162395))) (node (node (node (lf 110510650499205) (lf 3375485) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745419399) (lf 9297942725255005323292) (lf 11745419399) (lf 11745419399)) (node (lf 17114341567) (lf 1044938474622779443) (lf 17114341567) (lf 17114341567)) (node (lf 131407076245678) (lf 17180917840) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 9371810772940340330536) (lf 11879686309) (lf 11879686309)) (node (lf 15570903238) (lf 6936696422425988169736) (lf 15570903238) (lf 15570903238)) (lf 2039929)) (node (node (lf 33537319477261) (lf 963856091828633628) (lf 33537319477261) (lf 33537319477261)) (node (lf 93091568025198314593337380) (lf 1144024269400817728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967193) (lf 140746884644876) (lf 8120967193) (lf 8120967193)) (lf 8658067577)) (node (node (lf 123708011454623) (lf 136352864796792) (lf 123708011454623) (lf 123708011454623)) (node (lf 16845873339) (lf 738668407637180430) (lf 16845873339) (lf 16845873339)) (node (lf 1099005867797004452) (lf 10738073632) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391789)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 8264916047727113371672) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311917) (lf 846764694902824992) (lf 68723839311917) (lf 68723839311917)) (node (lf 66527500755045) (lf 8191246171619522560036) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887652997285959254020) (lf 116561319952468) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318121824393) (lf 1026930676673052700) (lf 97318121824393) (lf 97318121824393)) (node (lf 96718788228420168508112928) (lf 127555362160720) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 2023669)) (node (node (lf 10268893331) (lf 1144021520621748288) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 8264925065921484406828) (lf 16040452263) (lf 16040452263)) (node (lf 5436465167) (lf 9127460872) (lf 5436465167) (lf 5436465167)) (lf 1144052860663316666)) (node (node (lf 52228882915343) (lf 864783497096069160) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515671) (lf 8265105231896812109908) (lf 1515671) (lf 1515671)) (node (lf 123710025162911) (lf 8560181040999756775438) (lf 123710025162911) (lf 123710025162911)) (lf 1157564759124410592))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499043) (lf 8412426952121298173980) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557138605) (lf 90167940087844) (lf 106115557138605) (lf 106115557138605)) (node (lf 136904835899561) (lf 11811815472) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113811198713999) (lf 1135014318682636312) (lf 113811198713999) (lf 113811198713999)) (node (lf 8560118005452542083208) (lf 9298185919634883772444) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197630113) (lf 1153057309192093790) (lf 141300197630113) (lf 141300197630113)) (lf 8389599349)) (node (node (lf 10805780631) (lf 1144031966183538774) (lf 10805780631) (lf 10805780631)) (node (lf 4362477609) (lf 1144024268058640428) (lf 4362477609) (lf 4362477609)) (node (lf 14698602707) (lf 8781289767206029213708) (lf 14698602707) (lf 14698602707)) (lf 70927023726687)) (node (node (lf 122608365592719) (lf 1116987275252531244) (lf 122608365592719) (lf 122608365592719)) (node (lf 8120639541) (lf 891811141637423112) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329633) (lf 96767358402586) (lf 70925010329633) (lf 70925010329633)) (lf 3178765))) (node (node (node (lf 13356032135) (lf 3359091) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113757855876) (lf 7084324429206577840156) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362592315) (lf 11811577904) (lf 4362592315) (lf 4362592315)) (node (lf 16913105068) (lf 1044943972181082182) (lf 16913105068) (lf 16913105068))) (node (node (lf 720655664502898824) (lf 963877533915988008) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1351112876781576228) (lf 900814494748737576) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1468220762757849094) (lf 5903597689503081414664) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16980549813)) (node (node (lf 102815008792731) (lf 109961364504600) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912512144) (lf 9298023803242437673012) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1108003719927611542) (lf 8560136003903971360780) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9408965512754617893054)) (node (node (lf 53330676293657) (lf 1135009370343440442) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711622809) (lf 9395658764) (lf 16711622809) (lf 16711622809)) (node (lf 1035953273856082082) (lf 7305703374689027883040) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3178785))) (node (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (node (lf 1384489) (lf 900818891990007836) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 1071960072789655603) (lf 12819226783) (lf 12819226783)) (node (lf 7449944145) (lf 1071984262045827152) (lf 7449944145) (lf 7449944145))) (node (node (lf 14295670931) (lf 1116999922052169780) (lf 14295670931) (lf 14295670931)) (node (lf 11611185293) (lf 1035937876733116456) (lf 11611185293) (lf 11611185293)) (node (lf 127556839325832) (lf 8191075019440519381000) (lf 127556839325832) (lf 127556839325832)) (lf 141303956185273)) (node (node (lf 103914654638235) (lf 1116978479159509020) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685090997) (lf 9298276011418640646208) (lf 12685090997) (lf 12685090997)) (node (lf 14967070931) (lf 9445777877827245113356) (lf 14967070931) (lf 14967070931)) (lf 8658067521)) (node (node (lf 123705863938193) (lf 1135023663994601556) (lf 123705863938193) (lf 123705863938193)) (node (lf 9224227824150620029082) (lf 1112492471583473678) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798886) (lf 122056528871456) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178801)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 1144024266716463128) (lf 1351717) (lf 1351717)) (node (lf 68723570810909) (lf 135800424103968) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500754985) (lf 1071946878650286116) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918820095555379332) (lf 126456924602470) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121808009) (lf 1144024266984898588) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691323553) (lf 140746079264848) (lf 106115691323553) (lf 106115691323553)) (lf 2007219)) (node (node (lf 10671546515) (lf 125357748936804) (lf 10671546515) (lf 10671546515)) (node (lf 131403384938639) (lf 9297969755648862617644) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449862223) (lf 122054918258696) (lf 7449862223) (lf 7449862223)) (lf 14020102025499227619388)) (node (node (lf 105014166282395) (lf 1035920282936459304) (lf 105014166282395) (lf 105014166282395)) (node (lf 1466519) (lf 9150621006130030886998) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161194702) (lf 1152999578523009038) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1157563659344150720))) (node (node (node (lf 1543577607) (lf 3162463) (lf 1543577607) (lf 1543577607)) (node (lf 95119098552453) (lf 6641584557038233780252) (lf 95119098552453) (lf 95119098552453)) (node (lf 139101174472877) (lf 11006828580) (lf 139101174472877) (lf 139101174472877)) (node (lf 1117020816129425576) (lf 130853695766576) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 927837191354318991) (lf 109964250284060) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12550791341) (lf 9298275991627431346204) (lf 12550791341) (lf 12550791341)) (node (lf 9445602264933595480224) (lf 1153049059969204328) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8389566565)) (node (node (lf 12416458905) (lf 1035953271707844708) (lf 12416458905) (lf 12416458905)) (node (lf 97318524526737) (lf 9150593961442522431532) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 6493974566855176880140) (lf 1744981) (lf 1744981)) (lf 141304358985967)) (node (node (lf 8191210140627843104910) (lf 109962840899630) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 3825541145) (lf 1112516660436992008) (lf 3825541145) (lf 3825541145)) (node (lf 70925010214945) (lf 10335420442) (lf 70925010214945) (lf 70925010214945)) (lf 3293453))) (node (node (node (lf 1188972292462395396) (lf 3375481) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 6912598055) (lf 6641611578635998052380) (lf 6912598055) (lf 6912598055)) (node (lf 4228341807) (lf 1044933531652653104) (lf 4228341807) (lf 4228341807)) (node (lf 7449960495) (lf 130855172161606) (lf 7449960495) (lf 7449960495))) (node (node (lf 792721505079361672) (lf 1135014319756378152) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1450157) (lf 7822203205952626606120) (lf 1450157) (lf 1450157)) (node (lf 127007083520135) (lf 8190993954647226564616) (lf 127007083520135) (lf 127007083520135)) (lf 991351)) (node (node (lf 981871590655615122) (lf 756690508969213980) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 483379) (lf 9298023806540972556346) (lf 483379) (lf 483379)) (node (lf 8120885333) (lf 8781541968785162420236) (lf 8120885333) (lf 8120885333)) (lf 70927023841377)) (node (node (lf 10625756967207516225560) (lf 1026926277821235264) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 67624059232283) (lf 999897532962947084) (lf 67624059232283) (lf 67624059232283)) (node (lf 7852564517) (lf 8560081971703559094304) (lf 7852564517) (lf 7852564517)) (lf 3326241))) (node (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 9371756723147742019612) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356260913) (lf 13288128563) (lf 35738356260913) (lf 35738356260913)) (node (lf 7449747505) (lf 130856782774366) (lf 7449747505) (lf 7449747505))) (node (node (lf 14295441541) (lf 954870335869190202) (lf 14295441541) (lf 14295441541)) (node (lf 11142328850567662002214) (lf 8486457129393218813992) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695949) (lf 738665111048454152) (lf 1695949) (lf 1695949)) (lf 1121531563521933496)) (node (node (lf 10805813389) (lf 783713206245113886) (lf 10805813389) (lf 10805813389)) (node (lf 16443220149) (lf 1008923977697722454) (lf 16443220149) (lf 16443220149)) (node (lf 16846119067) (lf 87970459942926) (lf 16846119067) (lf 16846119067)) (lf 70926620958785)) (node (node (lf 123708011454617) (lf 1117015862554853472) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222026781) (lf 1112516660839645198) (lf 35738222026781) (lf 35738222026781)) (node (lf 131407277777095) (lf 8560289137286418513952) (lf 131407277777095) (lf 131407277777095)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p32710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93e12b8011049d4036028831f0179402e0d683aca01300ac7665007830e2582802c2af075920361c7881f10191f4643687d0a00737bc0b58dbea003006c0854fff8c8a190c2e886109ffb35547fdcde302d236e27fcc7af1fef21b43dc4c6b98d631b41d64ff580463f4274ec3671d392c4e6b4816d1b892c3e3888752960f2c3c583876516253fce18c83ac9fe3011c7f7c03100f93fb63a283210ce13fae3d7805c9fc711b47f181c087ef0d9c23983f69fcf3f9c0b7816b1a753fa618e8e9a9fcf35040b68dac9fcb0d9c1fb4fe3872e12e22abc6ed0aad3f861b6810a9fbf1f740ec4fdd8f7221b43d78fdb826201727ecc2e31faf0854164484d90ca21327eac37904993f4e29986b29fa30a1475b4fcf802e09427e6c01704993f2e09880609f3706342d8813103b51ec60d98f9a80c721743d8806180c600040304eef82323bba7e4c047018602f27e3c31d0ce11f7e40a87de9e831bb47a04fc583521cb27e1c48703b93f067c083ad0dee1e7a7dfc25306f20eb27dec5790a153eee2bd81608e5b17043964fb98e8619c27d0c0371f413ede26486b29f6b006c0824fb385c63c127d8c21505853ebe2d8813103c13eb610a824c9f4f05d47d3809e9f570f3c25c4fa982820eb27d3c50302bd213e09e807e9023213c40847c1902a1f027d2c53f020e04ac02e4fa3802e02f27d0c2e301491f7642787dc9f3f011c06f4f9d808e032405d4f9b81ce15ec0af4f998046024a7cbc6ed0dd216a27cac50309fe3e4e37686e90b3d3e4610a80209f1f17fc3374f8d8546020a7c5c0cd1f130c4c05e4f7783523dda7c3c02300bd3e1610a82ca8e5b1d0c2d247278e4e1cb43594f83842a09427c0c4a3096a0eb27bfc5011efb0dac1b480209ef709f41154f798b7637da7bbc31d01813dd618e80bc8ff721043fd45af8b5e3dd42d68e809eeb39bc2d7c5af0b7239a27b9c50d01493dc67b7829b07593dbe157814101053db60d181a707593dae12e8e888b4f0f4c0a245a38b4e141c2d14f698242155278ac6e908ea3c523a9c6e90ea53d9e1ea82b89ecb1c14370875d0cca1ce27b1c05d0f871f0c43587ac9ec300ac29884cd1ebf208c41c4f5d80563d6e0498f598a621f0440a883c9eaf11bc25d4ee38dce3b8a797c85d0f611c06373870090f33cbc43c4eb58dce3ad278bcf1706e13d561eb8eb487c70d7c0a583e29ea70d7c1f14f51902e21ee43d88789e9f1b9c1ea86fa9e9b15d40cb81509e970e8c2604f4983ea12fa7a3cf3d01253d163e2882390da208a7a1c7cf0f6d3cfe0158f3f01213b8e31d8ee29e8314cc2ab4f3f899a3cf63e0881510513cee417885d0f8d3ce641f886b106d207640e881f10ed20064328800901f21ec4074f3784d2183279ac5e30d653cce0df83709e271b9c1ea8f129d5b1b9c31b86fa900b11e433747e7850e0e3c75687e68f531ea4402437186ba0dc2798c6e90e161d3a797c87b10bd1fb642a87ec9e5b206c431c86510c53cae36987329e531fb442a8866837f1ffc43041bb83760e8c0df4f278f7221b43ec4f258dae1cca791c6d70e161cca790c7a910393c7e23784c09e3b371c6b581691bf13c6e37386cd1e320e5437d48578dce1b441e586fa8f571eac42b86949e3317443064f1790321ffe43987fe9e2b1c4c3a948078f56201c1c747eb90ca1faa424c87b10913c4e36586fa90a721544294f118d560eb2787c70b0d653c3638582f10e653c2e1b386e90e261aca1c1c36507053c2638383e186be0f82783c70b0ea13c1610a82c49e071bb408e85330aa93c0637386cd14493bfe3738efe95df0e3c7568816944f1b9c51344c38dd609b42ea860a897f130c1c984be95db2bbc575876515d93bfe1ea86cf0dfd3bf60d08efb81ce057a77cc78d08de1d4a77bc3d305713bd60bf8ef3806a027a778c14503560eb2777c3cf03d20512776c4b309420eb2775c2f70a1a00dc050482590ba2092774c3cd05723b9e1d084ba8fe70f44380430186020e3c3f988651015139e26284e69dcb1b9c771c3d50e0128a651483a30ea93b8634c86a90a893b7e17680a09dbb1b84233873d060222043fac8550fe93b6e1e98a2b823a0512514c6e90aaa1aa43a742bb84d2183a15ac2b5072a0aea512c3d50dfd288e5118a25145215745154ed987ae1c02513c3d70dfd288e5108a270abe288a510c5630ad2288276bc2710ba2182a76ac6cd0df13b4e092859d08f6155435487528ff31ee443687f89da302ec05e808100fe049423b83d31d3d3b3e184866e9d9b024c3d3c7bb0f4e20942674ecb878a12f2764c26d04d619ba763c0250506017a762c2e90ca93b0e09e81049d83209c3f2c8410fc93afe2bb86b287d30fa40cf815c9d7b0bf40574ebb8af6142a3f1c0290fc6024e04480929d7300b413e8eb78086017a75ac6cb0df902be04580ae9d670c1c05e4eb1855a0202757c3cf098121664398858905721ac4154ead90f6201a755c29f01013aa602280ae9d4f0a9c0404ea58f6e3a8e43587c29d4304ec1d647cf90d61f3a3f1c22d0f7621743f14e9f8dd609a41d64e9d88ea1c4c1fb4e9b8a5e030274cc235048e008274bc3cf03f6051274ac6e90cd23a4e1388610961b18543118b0c9d2309a43054e8f8c2a17342f04e8d823a15525cfc2ab05320eb2372c6e30dca2e7a745c3b107f6123a744c5cd0bed) (ReplayFast.packedGroup 6 0x175a879c6d121e5445688a8ea8a10300cc840512586060b12891c521032e02c2890c0e7020a08cc01046dd820a1b74083511f8e1e0fda88ec1a90a5a3e7288dc0c90a5e40347b68f9ca23303240238f758a5e3dd27c5c52f1f15445e01582d1222144563e291139fee024a888cf47212d443e08281070dba0e0a886c13d2085442e8099109843a17ba883c4d905f644162f8866ea20704f403e5101863a0b2a847c51b211d43fe78c866ea1fb15fc1fa8162a1f714847b750f9844a017a87bc2df0ca943d613b9010a1e70f2c37e50f181d214f2877c03d21b143b600d8250a1d7148c84680aea187430c80850e989b23cec75450e7a06e0172872c02305a209f47cc87bf0f761f9479788251f0e01842668007025614fc087c22b06da0426087800f0211438e1728250a1c30b4413e90df9f323fe47c350dd85be0b1286dc5eb218d43660118283212e3fac7c350d78afa1aca86ac2ef1f05434e0668f91062640340d381a31eda2e7c2588356a1a30c7481a50cf909620bc2f050cd833a417a7d1c3071f460b12865c2ef0542432601c82510036041a863c2ef0ca943161688eb921873fe47cc50c18f8a1f1c7fb88231e5e425684a8f98a17f0b9432a50bd8a1a41da85dc2e9014142e616f82ad06a542de744807ca16b1cac359501b85de406a859c03d00bd42c638c8650a15f1e7c3ce870b0ead42b605e81e3018142ae23a87130ead3cd62f48f34a153427426750a78ba2182a852c7830e65428e27f8654a14302ec02783aca13f14cc2aa50658a46419284ec5d90ca940de7f584cca03700cc06a829f06a6406c1ac830d206e3a860a18ea0a1371544094508f8bba423a84cc82b1041425e2ee84cea12b00ac8089093844a133a848c5d9099d423e26785f3104220ac26c508d85f640d2845c4711fc9422625b85c106aa0d641828e890276069483150878daa1cca842c82b0f59420e01b82ed01394206153807ca0ff1c541fb507d875a41ee08f8123004141e675180aca0ef033c77a50758bfe138a75dc52b1d7541ce3d087ad00bd41c60268020a0df009413e805ea0db3fac267506b8a921eb441584d6a0d3405403e506785ba0272832c03d1d79179610b85e4a0c712dc06a820aa0c3188c02f505f82e63bea82ec6a90aad416e18283aca0b303541568356a0af17c426c505584260082829c2fb2059414629f81069e9b05cc7a6504f80220b12826c57b0e59412e3a1879aa09304ec744502b807240aa823c5f309b1410e0199042a08b09dc02f5043853e01f2810c49f204141060118090a07f1d0c3354fef827a3fba81ec02b09993e3e2938f8ea0770c0c1d65039807a02b281bd02100f93fb609b813f07593f1e29384e49f8b180431f45e58bca17ec2eb4f91819a0c4c29780be9ee300f402e4f6f807a02ba7b5c52900a603027a6c0e7020d3cfe30082749de30114768c54909ad02360cb808d000a02b2745c5ff09cd3a2614b82a9075928a602284d6944314a402980ba90e700f43db88719d4602ba436c04d098a3e423f3c0230fcd21ae0188f7090cb0464778485d808e3b4242dc0891e7d21562978fec908f00c47b7472d8a561cb2422c52f1f8902360468f4c8dc71b8c7b548438dd228a2420c56f14411bce3718e888bf31b8c2fc45f58dc617d22fbc6e30bed0f961af83e48dbf1b7c379473b8dc21cea39ec6e10e791ce63708738829f02340a74155811a05520a9c08d02a5054604681508163022c058436f86ba0dba1b9c35d06e502ae04580aa815b022c056483f88ae3a2a048c089012102560448094812f022404b481f8a5e3f1a3e9c81f0fa50e3e432838e81c72194071481590ca21123e5c8150f9513f643684fc801721b400547e190da1f8241ac855108d20ce4398870905f21cc42147ef90e61fba409c84110251e9642e87a49017217441747cd90d61f323d0c86b0f412026435883e8d2b216c34a44fd906a13f23e6c83309f90e3e405838e8f4720241c740e38f9a038a005c7a300151e963d2800a8f431e840054ea98a3a022c7544f558dce3d527b2c4671ec93cde3758f369ed314e47b44f078dd23c1a756c3d51d593c6e3148f1a9e331bac78c4ef98dd23be2769c6e91da53b663738ed89dab1b9c76a47f38dce1fca512c6e714493b5e3758ed685771bac15d44eb898a13aa271c4c509c51d3e374874e8eaf1ba43ab47518dd21d4229ec4c70a791bfe37386fe8df71b9c37d46f98dce1be23aac6e90ea91bf637386fc8c1b1bac3064e938dd63a4a308c6eb0c21182637586089d231bac748460b8dd6182a307c6eb0c1d13a626284e889cb131427245d78992175a746c6ed1d19154e37685528ab71bb42ad45558dda15522acc6ed0ab14036297900ca06b0b947824f018c6e3c02372c6df0dc940ce066903180a614a4759502f8c0e09d2816c2d91e0940ae1d6813f06f204127f5c8230f5d1ee604987b910da3faa814c5270a153e460198f90a04f0c2c1d6502585b20c1c78250238a5e0c4c3374f898a5e3e223dac13d0f6940862589014a03f00e4128501d8e1e0b2280ac0492029406e24f831106ad40662f88640a02f0b74051501580960eb23dac7b5020d1f9e7c3805d077e1f9a3dac01500f9021e40a87b4810b02140068086a0270c24162501180863e1a807c0431fb521661c7869510b2202212bc2a50759)) (q (ReplayFast.packedGroup 6 0x16ec098923aa4d30b947eb5267961e142a932c5eb220f143417b8654a09f0114751882b220e02ba7d1c0c7060e3e8c82780a09f4713fc7d140a38a1a0be40515263804e1332514c5b90a61151e4158ea3008a28a4056854723f5498601e8465044a3e1a92fc21507da0b2292ec04309b1496e2f58652a4b303140d48a20a4af3d0c0485255973e0eb4929c4a506a149463978652a27f015489f51458212039c36883cb228a041a927c01b0022042a800c03920020952926c21504a9487e01e8517243e40e2925c16923c54926029852909c941d62939074a48f0f3c25e5245823a155a921c3a307260512920d1e30a2e3d6291fc225044e109a4b7c97712da157c4b7523d8bfe18fa91dc03d0a2e468402e47f5801a1fd23dcc03d0f7148e64bb856912e148de1a584bea46b1444919c5bb0a6148c61fe89c4a45f1474514522d8a2e14c2031c0630f7548ae0cb9038a4530b5404b51998aae46642aa52278aaa210252bc415083610245a84a5594aa489452983fb14ad489652a83ff080a2c6a901d20315f2186c57b522385de195a910c03d20f2017a590cb310c422cd258cc51323ed295652a8b1908222c82591d22116522c7c1fd8b22a4434884590840716354886200841316311ee601187b88237009c8369218822f046c08b8020a43f1f1c7979218a43b133c90dcf5f0a614866013805ca42f00ac04952158a2e02ba909c5171ec700f47b180ae933b189c4ce5211862e0c6c1d6520f85ca17ba046c7cf1d461484046520d8bb244ce0159132970304840104b7f842a00cc1294a1d8c0a13aa50dc03d01551c7e38291c90e3e20cc43e4a1994322dfc50d856314392dfe2b38565171128665bf8a190ade2e02905c517016148262818650a2db1af48b647a98f5221da903c86310a14816407886ea407189c30e8b929e8f00ac7a384cc9e8b1bac374866a973b00948594b9b80aa139a5ccc03902092e5e7a28ea894473a8c7544841944621045cb85650ac22e6a5cbcb990ad62e72420c56d1082159c5cb51898072042408383652311480680a8082a3ff47fc3118627172147fe57c862115e947f63db8092a3f706242d051f9808a13628fbc5ad0a6147ae7fb8ea323d602428fac7dd03b5458e0179162a3e70f4c15b51f19d4242da8f7c2e905913e762978f9c8fcf04f4018849f095612c4887901501ca42da232c023007a3dbc0568f8700ba1194088832704b61f9a8f6c14106ee041285bc0d5216d47ae00080aca3d3140c1f6816323cf006c16451e58086135a8f1c02b0121478603f808102323a228efc0e707da058a8b1c50d22c53f262978fc8a3bb1a6437e51db84e2182a77cc70b0b2a3be28ecc0211efa09ac1d6470d8e1a142a8ebc4670e714756006801704a9474e19081a7017d3a2e276804d1d1547463ce879b0d9628928e7c7091ea547362348fe4a397014c29480bca3931c1439c51c78dae1c3c7f2839308e240d41c1445b88b612428e2c15707ed470e38587528fdf0a1c16b87ef0fd143068608f6e85db0bb40524edf806e3b7a8e0c7ed100545ae8b58efa905f0a1c41785e0a37f03340d4820aa37b3a3c417c82f0fd146ee36f8f2d091d46e63e58530a36f15ec0bc8efaa34346842985079a0f21eb277ec1731df9432e2f590caa36b1b9c31f51b385420bbc1ac51b18f4a1eea8d7c52d035202ea8d5cff7235646b641c8530a357010c3db87bb10563cbc26b856500b946a625b8358a34f145c8d385308f971f2c41e51a7906e3a8c81c51a1810e20f28ced19d09b1467e28891a0a22714440119113233d4696405883aa3470c4c297900d21fe19528cfc0430f5e20b48cf51a1808602443db87bb10563cbc8cfc4d90c3a40427c8c1a91f21467630c8eb68fef3a8c3fb4f8d82823e328cdc60307593b0676084cea33314942735197802a020a8cac57b0381464e0689082a323208c26648598a8221628c7c0270a3a40e48c6cf45099d45c636d9170a3171434779518981ca0eb28c3c03522554616267882710521f94043822d000e017a8c1c70f1fc9460606180352177143485d517f9d8208b28bec02101ea09527d1c0c71f4545ee13b83529f470b747d15179836a02ea8bbc5d10d6545d6022851d01593e960138fa5099945ce26285250a1545c61248382a2df0bf4058485d8a520134273885d09c93af62918ebca2db0edc36f44758e2611d43a8516b88e6058a8b4c8330e39459e2ae84d6a2cb062c81c516381a2458616e80a0a2bf05040834eb3808e3aca802c29b2009457606583072171409e05d90270179456e29e86b2a2b31e9c04b431f863e0c841d650e3842a438a7f9c3151fe5455e0da81b70759409e23b90269d5700cc02380cb1d55455629c85569d67032c759506ba01e010c28c906aa2a71ebc7fb9040a2a303a42a5853ca29f08ec010514d831a15d40a8514b809e01441d650478a36411a805c1b1201545260a09014a28f08641d647f5802e094a17fc7f505fd451601c8382a053131481451438a7e04328a0c03300fe020c14f80daa27f015c1d6513d8a420644056513b808a14740c58169015a3a94048513980360b1289bc2831d6d44d61e48144a2671e9c048513188e20c8a745c5271d1544ae286912aa25f031477a512d806a02927d0c50d1f4144ae17480a4a02f14340699016a2530b440495127843a) (ReplayFast.packedGroup 6 0x2a4173835b175a315c6538f9718fe01349478c3b0066085443692a5236249a41f78215206a0b9c2939211024203b450e92750d660df412a528f8bba42de0159318a0e73d0c62b8f9718fe3a2c656867f191d3e5e015808b06c60d84022851d0f424cb43db82fb22523e5a508ca0f13ca1dcc5084f43a0e602a4173802b06b62eb465390b718fe01349998c0d1e86308406a8c8f0a2e4a3c61d903520860c0c1828ea0a51f00ac1ad836106ba17742678827104220a43f28ea30f8208bc13b928ea667329c9368309236332b433b8c8ea16f022c1b18361008a14743d0932d10420bec84b8f96a0e702a417382ad21d641cc6108c7f1e8642da875c0d509560d627a1c36306be05a47a150b789da01342628bad055a02a41738c0d07da49b4018884701ce05ec9738305010604648ec507381520b9c01580450a3a4cb417d926d2172303406a913b1841067e01e828520e502a685b8c69015200ac045836306c22eb46068c5705a6024c3df87b710261e8498a803b008a00f46108c7f1772067c2768ca70d0a323a0cfc4c5014e0d6c0cf50b7a36242dc3d2c02b01160d8c1b08bb9194e00f487787a518761f1c87553318a463dba85bc2df216d4cbe7af84cea65b022c1b183610f4a1f1c05750b7a36231a40548c0d194e42dc63f8bad06b64c8461d829f006621b410a926901de09441fa9274a64317748f351b185be31a48d8802b01160d8c1b08bb9007a1e843db809305aa30ec10a85eb0542407a920c4ed0c2243cc31f51b1a16e46c28f3c02b05aa479c04951b198d202a4053835b175a303463f8c8f098a0134276819f184205bc2dd9240a16f4c846474f97a06a30ea054c0a902da31a2651c5170b723d82054d32d01160d8c1af91b123c600ec01e87b71fee1f3c0468839029e05540c480a90ae24cbc651835b0a4a3e5c5dc8c8f0a6228a42d58cb30b424aa43968031027a154485b8cad0cfe315a997c08b2362011463f532da65e4cb27a1c18b23c63d0c0a7532f82d205b460b532d86c60d7c8f187b70f9e053c0c58c20a65711ac191532990724c9e2dd922ca6430d84015808b06c60114005882d0f4220dc410851d099a459c9165319a2520b448f3c7bf0fca4c62875d0eb25c632b2875c03d21d53ce61f691e702b921ae79c8590833f00c477e8173027a4a34041819f033600c4073802104c621ac99081c087d3039c1f484ab02e60fb416d92e705921124163819b002e00441bb91d896d704742a78b6aa62b0b4c98a532586120d52991cfed02094c8601880e7109e04f40b980d5010604141e3912105654c7e184926c9e9b00c409e8f4ca3630d8c1b0802b2362478a402c8050cd54b2601992c8a63b17443168e90a537039c94d528180724a0298dcfed17314c661b0835d005208c27bdc36106ba3dea98bc36106ba00a4115531586be0d740b78487084548660219218a627144492e43e982ee0fa2824d31300fe41240405313809601247508e8901094c461f382c6a61f0be4050484f8062213a986c033054e08542f58250a6170f5c37e5309834e4012983c0f100414c162b59262a60714fc7a352f58a264bd2980c03d22793ede2638fb6a5ff0bdc32c52fd82f21ec297dc95b0ace27ea949d2931d514be682787aca5ef144401191ab012545ee17d917a9dfb15ec77e507f904220a47518087015e0cb402f415b82b641fa8bfd17f099d4bd62da8530a5e7039c0b252f18a4202b2977c50d25db0ba485452eb808e032c7c452e983d2491a0dfd2d1037e45b2973c0e702b94156262805720a93b4628c8ed0a5cb1d5478a846f089d4b8e184902ca5c31afc96fc7070e391b1e36383709ffb3f9c7fe52dd84be198c37952db8d72189496cc3c10dbd4b0623192c09e13203c78451bb8772189c35e877d23754b5e35b86270dbd4b5612d8286a5a71b0c1b852d18d7a0dba967c3c5259b1b5c1c152cb8f220f4475a52c9853e094223cc4790ea94b1e382873a9ea306940d590b688b73d4422d52c590662182961c7090e75454e011803d22a6017a960c7090b161cea95dc6d125754ade95b8150a57f11b425e52bd83ee169295dc3cb0dfd4ae61e586d10705413e28e904e902320443de52b789f602b295ac4eb09dd4ace3978656a56313142639244a55f226c01052ad8f063ad27abc3d10f163d5a955c6f113fd4aa63a381ab0b494a9e21e84be9f930c747e452a580660dd4151824ca54700a489452a186f6093a94fce9d0b454a762bb859ea5370fb40ae51df82f6477a94cc0391f594a5e0298020a52b05e4779529385f63eca915c52124553e360198f8ca52301340405047808a411a947c0d5006204f403e803b015e02b417d818920420d3c10182cd02ce02527d1c2dd1f4541e683c805ca51b039c82f857d16d71b742a281068edb1db45b54fcf801a3f3a89bc025226d4a2e28d925ca51300cc86a5287809a139a942c5d10c113ade09580608faf010c75b9085208d02ae0c581dd0fb21f5c3e88ea3016202ac27d800502a14a0e075819b02bd4a061bd824ca4ff0b84782527d830212bc229527b8526084c126527981ca04e40855277853e03541ac525f85ea497a93ac5ed0bce1aca939c433049d07960fb81e5144149c62818654a4df0d7c230880ca33b009c41c88371076208c4158f2f233a133a936c3ed058d151e28e8546a4d7))) (q (q (ReplayFast.packedGroup 6 0x5bc6f7528fa5e6061a8bcc04f22f14a2e1bd91e7830246728dac4c509e622528cec4ab08a542de2818656a1430144813508b8dd61bb402984ea82c306740b04f6d9ca205b46e441a785de17ac1508a53049e0d940d34eb38a661512758c5150a2639fa65ec4ab096e394a0d3c0cd2146069c185830f14fa32ce25882ab06b1069e06680bd017e0d4c02781a7173d32b609e8ff0824703341898c07143a14bc338812306aa1aac25b8752994f1bac2754c8989de0202622c4ff0cad3086021919c97f314b41898fb897e74cbc97a4bef8aea06340a94bed860e0b1a5f5c047019600c47584bb1860e49b2211c36506ce11421b0c36b06ce058a08fc11f02322e621aec039049e095413b801b17320434095853f00c23fac93141998b6a16fc74040a986b60b340158ca701261efc40987e501520d840cc8bed06be0d7417282e717de2fcc7bd93171762108c0b68c4517d50666653836106b602a45fc82e717e5053e0aa814f0aea06621b0cca718420d6c17283609843329c64483251841108e19b8422994f0d6c16f8c5699130b9c1ad4c45a6063d325fcc02b18890d6e1ad8bf89023025c408842298ef08541b14c69854601f261dc5f325153056073817b00720dec086435b86b6323a606c57f21ad2ee602380c9109d0d6e60685d906b642dc3428ca686b70d6c62b43638592422c162436186c60d841ae802b011230ec16892a30f7e1edc3f287a11ef608ac01d8bb904ee03247f74c0d86b649c43298719182a30841af835d005631a462b82d301261efc409842502da43346064c21805631a462b8c21188b0b4c98a88110125305660a8652985f00e41bd924c982f00e412a4c15991e0d6c3978c570d0e32ca1adc35b17f302a45fc4c078a5a06a405f4bc18026007c1264bb38a5a03025d6c375049d2eae36d838294ff1a6435385ee94fb3db48504123862614bc8118f890ce20d4c1aa80bf024611ec1e68e9e94f71bb409283ac94f3112c0ab845294bf1cbc8e14a538dd646d251fc5ff20450d6e52f8307058a08648128eb306b60d4c1aa83cd056d0d6e53f8a5f204a03341ad8c29182e4c8460a435b94fe297c18382c50432087400b82c7204a0d6c1ae8bab06a2294c2f786970d321b4c36686db239a195c27f80c1191247140d68a7d14f628fc77686270ede32f2529c35d0caa194c27f870f0f4a030464491c514f2294c51f8623044a31125d5ca7f14be0c1c16282190022005c00d82c7204a3acc15b83c707a62eac2ec8c8922652eae32a865309fe1c3c06091c5020929fe18382c5002e29fc95480bc94ff297c8128eb30056033453f8bb31852305414185dd185d29fe066830724da297c1628219058e409453f8351085e194c2ec8c77226529fe7598277069a0adc1e383d514fe17646034a7f86ba194c397843518ee29e453d8a750c421df465e4a5f860e0b1400b82c7204a0d6c1ae8bc10cb629fc05c80bd06a60d5423684ff0a5a4a9432b90ab0e1e1e948e691c5033a06b452f8b9f19122eaa53fd02518760c1c1628017204a2f040668a7f058e2eb41a88cad0bb2479c6344cad8cb60d7432a865309fe1c3c3d280c1239a47140d990ab14be3084644c16f18d12eb613b802b175a17646174bad97820c1c81280cd14fe0b1400b82c706b6195432984ff0e1e030423983f7035a2eb45cf4a7f858e49b48d883ef1912176453f835104ee301e6568c0694ff196c1ae84ad085a10a43a88a7e980f30546038ec182d244ca644c65b0ca632243978f06995b00ac6174c8986ba194c219843514ff297c63b8c2094bf29fc3328a5e98ef05a46064c2f86c20d747604bc1860e0b1400b8eb306c60d840158089185e3e2481883531782322413b8043202231263d087ac985f40941ad80cd195a4b446248c2f18ee05bc94752d1860e0b1410c8017058e14bc7a2881f1d363a7423d81b3035a3c5492acb9f1dda0d42656c35b195a0c1c8d882c50432005c163852f20463d1440f8e9b24aa06d478a872f095a194c3168350a59f0b249349108a2174b8c8854ec19d8208ba961c6d30bdd4aa627f92a49d674aa475980a918d22fe49758cad191e19542ec91e70cee329e61d85eb194d4aa60548bf901963acc952c3070cae0b1c2178354a51f00ac04887bf10260d7c1ae82d523ce10942ec87190ca53ace05484ff1d662fe25b5c12116d5412606a9048a2ff00b48bf528d82e64a32860c51d2181448601c9120a44b3cc497251bb866e46ea52bca572449467e011919ea11f00b4847527b8a5640fa93cc0271fb53dee0128f7a837f0edc0df52738b824aa28fcc76f25ad3bc628e8ef0a3db00c48f651d3805a425a8e7c025212d426e02a909a81c70d8c07151c785ca4c328d8c2e7262144a6286930ea1f311b497450738c2a4b72826c03124f13e5e1db92d09ed300cc93d4f438a3a47e27a0c46325853ab621991c698ff118c8e74a1d8a5e474a3f7c1a120991b8e30c86e28f4b10ec967438b823a3d021c2c6ed1ed1067e3668eac815300ac50e80a9070a022c1b1836118ae329c0cf8bb8870b02a450e87a481530e1450e80a905ce00ac045836306c2315c5dc803d0f421edc3d691291876017c2f5926904ee49cc32943858c260c9450e80a907f200ac045838506c60e2c1b08bb9007a1e843db87ad10423e64267805f21f21fba50ed0731e86) (ReplayFast.packedGroup 6 0x194c0718221044a002c16bc18109564f4c6918bbd0b9d002e015803d00be1ebc41184cd0a7e002c28e85171caa4e8c73640e3864a0b5c3f885d9059a194c0c080e30a2e386a071c2cd06b600ac0714c498ca6302e0c084ab27a636945fe85cf8612404c16391b10036004410c8ead2645038604780d703021764166802b064a50a4291942b0ca61cbc0708e29044208942e78ceb102b00f4005805f0a7e40da2e7c02b0112312469240e1859a0d6c2ec86530a4600ac2e78221044a038429f84cd104220a475180870cf61a4c6728c0b24c11a4e01580891892345a070c5230d26339c005d425025600ac044803d1ee23d8c3d782fb00160b1c16280e11d5a4f5a349c52300560224624868f8cf6345a2e7c2cd06b6148c01582d70fe2038e07184cd0293208c08acd01187e1192071c815059a0d6c01580890a7e1b14a1285e102561a3c34985cf1a0200f423290790016052408a80e2a8570fa493686eb0dce0d0c31f5429859a1764329872f284f509c6d3542582123ab4164801b2849509e33d8d9a989300f4910805f02923122a12c011020d45260188081229202128a3c031098a013403e8021027205048a35423a8220d4c1ac846b1dda491aa10c55d245d507e1d6940b06ae50762378670a193176429f90c8a8372fc47548c34a8170c34a0544b389660d4279fd01306123cfc163924f06a211a493c541982f63beaa0bc6eb0dce190aa0ac5bb1eb9504e2568358a8230d941b4824ca81f14b40d980baa81b062417d80b0a8170c441d654099d52198c7a1538f82de342a9a1cb9f06a53efe01c9343002e013c7df527986ca4e3a8becf2f24f1448601593b906f64a042ec801b099e2e64414812b010e3dc27eecfdd01213f9610a82d9007230bc8be90d504aa00848908fe4a80f1d0ca015405839e48b2a01c3090ce1500680980171d3504b6096805ca7ff20ac3db4df3a74637ca9fec3071ed54fee15093aea7f31e3c87953f7895a0d429fac3d109794fce7a393f18ad63d720e3c517107220dc41d8ff71d463cbc8209039038e3dc29f7cfdb1be54fb614f803319114fae2778084a7d305b46df4a25a15e474451286990ead4f9e1508358a79f05cc9e742eb85d60d429f2c30905b60d429f1c2db20254f8621982c8a7bf17f48935289853e4a229eed13f0aa213aa886c0d522194e9e8109042869f00f47b88f87025609dc10193a7069d41e601e9078a7b71ba433643e9a3be14241f453d980364f5e008810c88cb1ebc3e28464a7ab0a8498c53d386ca0d9c22453d18f863dba9e7c0e720554f3616c82c8a797024c28b80450f6e3d747a3882b22cd4f268e18670a78f0de489f53c58bb2435298dc47126354f0e2958ecea78342647a14ff99f323fe47b853ab89564eaa766c5d91d994efe26e8840a77b1b9c374879ca777013427753b985d64a827ddc1a102ee0fb47dd53b79ede148c73b53a986124ea29dac2eb25154ece20989a68f571eac40b849482cb30340b253b190163bc29d7c21505b2407a9d6c6410be23d0a948c4ed25214eae1758358a7530b6c1aa5053a0a63dba9d3c18905f6286a9d2cfed23114e8e29385ff1d9d4e869bf879ca73f09bc8ec503b97f62ff481d5105863a4412979c37b25e54e768458c80a6834d047ae410f800e043a9cdc5530d3a14cc99e904d03020e0a031c27d00c64a8a2c7c5b10b1d4e6603d896a8287011c064814322354e5e28985ad1eb944860789120a72b0cb44d25257a0163daa8a6c16924ae4532323c4c9042e00822b9c6470ae61f328a6c16922994e4e43c8738a72337a42df8e60a71f0f141d6538d8bba45fa9c5c36706d20b2a753c0331d4d4e262f884d4a70f0ddc084538581d215129c1c17f02094e0629681a901814dfe334863ea6fb3b847f2537b86f204229bcd1a51da14dde37686e90b454dd61bb83d89eef14b47bb537382ee4a6a783c7871e0d4dc61c284ea828700cc0a18c68a6df0994159536d88d612ea9b5d2cd02114da60028fdaa6cf04ac084536580362e629b1c5490aa6246a9b0c46f0ea94d7e18e866ea6bb4bd471d535b8b76009c2889359a342403a9a4c511107220dc41d882310563cbc9a49262a6af13e427353559fe60b12515c385021a041c1e48a2aa6a705ac0f053518cfe33ea7c1c03705c63e0a9a7c7490e2d132e2ec84caa69b04349a5c01b04a9186630c90cf8b9a433c2fb5349a3ca158490c534784ee09429a2c82324c54c3e29786e90dd60c7433941d9890e05ac987856b03b14cce0a0933281d703ac010534386ca0da412953418a22144c719533f86d60d94085533d806204e40728106a677011c7f453399ebe474a99bc2a305260eb2570c17b02c5163e2a4858e86530cc41948ae0a66b04641d6533386f22e6298cc21526314cb601080e51fe54c8609c80e502514c661709280a62f063498753158b6a3de28cdc4ed108e466c2734fd580660a8c7ea531180360932617c2e1185d4c3e0b58fc286430c847b5508b8a52422a986c743103d4c0e1bd844a9e7f086479f4257852a095a2c7c18d0aea163a979c0e702f62e62974c57b25e54b961c2886ca5bb05e497341dd82de077296bc48b03b94b4602380331ef94aa618780bf08da0d528a7c24b229d43b600790ec9ff70d941b482549fcf0a741bc824e940f023c7f38ffa940b281430d8a06a54b)) (q (ReplayFast.packedGroup 6 0xb042808f0b202a03a401042219846309441c883710463a8c26784cd1d5202bc2ec853f1bd200ec851933d2335071e00581c71b4608846c842d7859a44cc42d85d90452089429f92710ca6477c16b4221855a0b341a782212266216c2ec853f24e2194c8ef8d850452089416b83590876264a16bc2d7088a10d457182c90d2701dc92742d7a84a01dc5214221859a059c16b41c78016368c01882cd055a071c6be8bf717ea074e06a813d00fa40841ac41c7855a0b348758d7e8017074c047800b038a035c1108e6b059a071c28b802b01221edc3dd8ea31e5e300469041c7838e3482110cda303a7002c1108e4b011e071406b82cd0056364428b81d301221edc3dd8ea31e5e300468541d3a71e071e28b802b038e074c2984221a7aa08821a7c5eb2771088604781c501ae0d3c1108d17059a00ac34991330122216c8a985d90f7614fc13b86531e5e0d647b8844108764d9a349c2cd02ce1a3e0b48dbf192a32440a44221859a00ac110868f226602442ec8ff70ca620e4397922d0b7e3492347c2cd02ce05a46738bbb177a0522110c2cd06b6145c01581c7044248b426781d30122454c7fb82250229074e0e581d320f10d3e6cd868f069e3372347c08f038a035c166816722661764329872f08824c94071434f859a0b5c89985d921ee194c8f48c49044a361216bc1691af62ff45fd8149a3be039c87e92710afa3cd2005c2cd0056002c725834f1a1a379463a8c711b2631bc63985170292087c2328ff71046024426784cd02ce176429f8fe7007243548168291060a4e920a4ce110292059c16b91328293145c01e82cd00560524267811b104220a40958ea3010e3dbc85982fb04ee0b141a8801b002212c4887434f869e0fa615080390bd643521aec7250d650d3e0058e4b059a00ac047834f1afa035c6e68cef0a2e088426782250292059c8a94221904220a4751808718010526166802b0bb2088411292710292194a1a7c00b1c96364468582cd0a2e00ac1a784cf104220a44128ea3010e20ec7b790b305f609dc1a88a2919790d3e166835b0a2e00ac1a781670122454c7fb8225186611921a7c2cd0bb2194c93885170056383c1108225029348840c48efb1029038679f90ae80170b34015800b043e0dec9ea80e11b0237c467c8c2b1852145c2328ff71046024426781670bb20d72070c14906f60b340c0928b095611249e980e10e1e33845ff835d24ea0d641aa80e905224c6a0a4c2cd011e035c6d180e183020dec01580e10bb2133c41480871a4200ac8908277216503861ae8d2080170b34015800b0d1e368c07084cf226620844148ea3010e05246f88a1b19f10526414808710423a8c0b382cd005612ac1f4834f1a31038616685d9029237c467c8dd3044208948a9816701c11a3e005802b011e035c6d18149099e39ac1f4c2cd104a20ec414808710423a8c0c084ab27a600ac916868f06a209dc8598d20829339ac2ec8181059a389411082251a42038628b802b244206243298f391029002e00580e107d2052401584cf1052021c4108ea3059a302c67986931801302e015851719ea3006859917b1edd286e01e90b30a2e45ec05743e9a26635fc1668d9b09560d640b393a907d2194c227863701c61e7c3cc85c12155038604780d702920382352ccff186e36cc2328efd0a4238720a4c02b099e12ac414808710423a8c16681490d4a09dc8598d168d4b0d449f282fb1a2e4cc47364149859a0d6c0c084ab27a600ac26788251076208475188270fca48b40a4868f06a246c416282770532006c1078011045e0db48ce810d020a1cc47f686a50a891a3e2d5851705f60c0c1828f6f016206241038bbd1fd9052628b814881c300ac267882510760b346c28d9b0d1e0a641a18277011e035c0c084ab27a600ac26788270fca03848d882c50c5a006c1078011045e0db48ce810507d24f6c7f6468f811e035c255835103024f4c9f28303060a0fa48f3844f06ee0fbc34780e28fe315342d0468f97fa369481d8fed0a2a14c42d582070f3606943ab40e381c636921f4c72f0d1e0fa4600867b18091a3e3978c0b01c719ec6d340e1811e035c329942b0e5e1fc2005c2cd01c2286c00580e3044a177c8a98cf5064a0604255896b12be25a431d8977077a1df436f8f2d092d038e6e8818109561a3a005c0e114360b342ec92710ca6059c8ef80e304420894005869319ea205601588148d27147428b85231be6379a005c72f02ce12ac9d4835505f6002c691852319b61a4c6724cdb8cf63492005c02b007a002c02f852327a1038e16685d924e2477c0718dd0989300ac048885b0f7614fc7978eb72849286e2ec8d7f059a194c397927123be1fc6a138c4885af08948a940e181c20b5a347cd01005602447fb88390f763cbc3db8ea31ee2173c0958189040e16ac9168e1a85af00ac04887bb1e5e216c29f808f01ae06042ec82cd28561a3c3f88653284a04ac7b882d68fe30b342ec808f01ae50ac624468f859a176404780d7285600ac04887bb1e5e216c0c087f1143608948a986530e5e1a3c6924a1b8f763cbc29f802b0ca650940958f711a011fc616685d9011e035ca15853f03021fc411286530e5e509409580611a4a19ec66d47f19b06194c33d872f1b11173e01e8a1b00be0bec13b835081c30384166808f01ae06042ec942b1892) (q (ReplayFast.packedGroup 6 0x4249e985cf05f60ddc0c48f6f1d52081c29185c31caa0d3c73640b181c6002c0e98115016200ac04987bb104a133c2ec868f85be194a058c95312aa00ac04987bb104a133c2ec8f470a7e145c7ae85ab1a221a3c87b872b0e4a12dc281864f01620d524aac9530056024c3dd8825099e17647a385171eba43dc2ec895488cb119415584b106a2503410349939a3e16cc69249558c9e140c29f85ab1a221a3c25b87250e5602c41a882a105560e0c162801b0022493c0f8810c816300ac04987b71d46145c17d80b10312417c25b93bd06120d8c182830327be006c0088369042a3fb4359810b0a7a4ae42a590ae92a700ac04987bb104a133c2ec85171eba0d6c347c5b91a49038e00580e30d1e368a3abc2df0cad1bd615682f121d51a3e6cd86f51afe505434785111b4a3a2c6ca46f59e8e00ac04987b710560ab401880d5027a4a4403e8d95007614448b38f5c8d1f1454a0a40e381c6368a232d0cb26d50fa60c084ab0419038e071800b0056024c3dd8f2f19ba366c80794151b2a14549d18da481c735fc0058d9b0056024c0718cdd1b2a14448d541e39eaa1942071d3970056024c3dd8f2f1e8e33745fd8bfd1b42038c13b82ab00c20d3c2b58da50a2a3d72071cf47272e36845fe8bfb0056024c3dd8825099e17647fb88390a7e078c1f484650d1e1a941a781811b4a038c28a84b70dea14c48d983830ad636144aa822712a50fa65fe8bfb027e0d3c07184b705be0d620f1cf47272e36842928bfd17f600ac04987bb104a133c2ec853f07d2119434786a503c60d3c07190f705be140c329878325790d3e29285ff069e20149ee46a5a196042495c835b21e5119631f84650bfe1704071468f8dee4e8c07144658c7e4efc32243e98a4a2ff45fd802b01261eec41284cf0bb204fc09b8e97069e038c87b82df0a060d44939903a86b70bc4928434f8bfe502c33742d7827a4e9c3f342218bb240620e9c02b279504567a3802b1ff2145c9f840e18a2e5052006c2190595002e005800d022a0b5c0e98221059a00ac0b7903525120bec2ec84cf10423a8c7548df900720a7ca08910d01c2013464342d783a60454006800b069e05bc16b434f80720b340159133012217643db8fe71ff63a8c329803924d240d486a90f70e1e0bec18282770a023f947549153177e44fc68942d7801a074c08a82cd1bf2059c015903525c60bec16b85d9099e2084751834f276e34621a7c5171ede348216bd035060a0c0c9348367042a00e412a92710ca63ab40739283195640aa0e9c00d1b450456006800b05aa3892006c00b001a471c16a802b1b0a04540b780911fee20e49938e1a822b0b541668dd1055a00c406a82d72522147428b8e1281c300c40e9400d87d2002c16a834f001a05bc01580911fee0b341ad80e0801b002c16682d5069e00341ad802b01223fdc070c0e11c35003616a83f902ce05b4166835b005600342ec84cf104603843528dce81c3145c08a400d859a0d6c01592710ca6340461e8e1b187e37446208db5007a145c0738efd02c63bec94190fd08ca0fcc0c48b9f104641e405684cd02563a8c29f9145021220dc08387a50dae48b400687330b5603821a7c3e91b0908869069288839708947e541c7899e176487b400b8016071c11081cb1c9e39ac015868f059a00ac6548cab069e1d5c6e3816918151d5e8ef91e90af6195473e85d917e50d3e1a791330bb24ee44c98e24869f00ac0b48dc7186600c4166834e839700ac0e58e4b0d1e0b340158757038a00ac5038c2b1867209441d93269857039c01884cf099a176429f8653021a041c1e491c725991a3e0b3875683970ab401882cd0056072c0b3817b10b644cc048853f0bb21edc7fb86531d4620ac41c872f088211141a882fb1d521a3c615810b002a020c2768e548d1f145c91680b10b7e062c6e541cb855a00c4166802b03961a3c42d9133012214fc2ec87b70f76194c41588250e5e0d3ca128c2b9eaa191431f84ed0be23d0c72a468f859a1a3a0e5c02b0eae00ac0b481ca869f039c26784cd0bb214fc938865302c610cc08641cb859a145c156834f185620844128ea3107648b42df81cb01620bec9fb926d1b9530ae0e282cd099e13342ec853f24e2194c8ef872f284a36d46e582250b7e3d542e5864500ee266a3dac4ed09c91d5e0488ff7265108860e3800b0442393c16687b5192e32646f8818101aa04f42558203041a30a41aa830506123a2499e81a51dfe3b842e187570e5e1e62614c13d006202149dd807c8f6b1ed46fc4c0b90b614fc99e8e8917ff0c148d84bf78af6477a3dac51700620b34015818101aa04f42558203041a06242d5922d107220dc4118ea3099a02c429f82fb2272041a110c2cd055a088472585171bc60b5e018802b01aa04f41a9807d05f600ec05787c51fee208c04884cd02ce14fc3da4221855a0b3411090eb1bdd088615682cd069e43ac11091330bb2194c5fb8dd108820b5c1ac4bf7859a44cc15690eb069e37444c9c2d7044a257a110c2cd044120567af922c8443059c15690eb0a2e00ac40a8993093212b485c8dfd05f60884514499382ce0ab487580310056205425683451bfa0b14163801b0852450c6514815855a43ac6118c250a2e00c49f283511bf60bec1828221245a19ec2d58dfd0e5e194c229844f0f36195c2f185e906ee) (ReplayFast.packedGroup 6 0xce433f868504ee2f0c6258cb9247e1904487806913bd260679e8eb70cfe2f8a3fbcf3d1d6e0c941b280db138a277c4c0809517962f241138ea90fee0ce24c0c7bf0f6e1fec4098ea3067248fca0d464f82b23adc611848706d20d9c16582fb1b9a49a4192839b072212e47f28f3d06ca2f4461a816f012a1efc3fd83390cfe09dc645831d01b63d5479c864b13bd056675b8c23090e3734192839b072212e479e898102b233fc06f41598a5213141b383651eaa27144e68a210c9e10142858db102b2061a4c0c4c51b9a0da41b382cb24d20e6c1c884b9073a0d9406d83231eaa27144e685270c96193c202850b13be36c40c38cff1d76056415889811e722fc40c88c429fcb0b346e64fdd85ce37327dac48711c53d561b383651e7f27144e6840713c52f0e5e1827d18952ede5db827d18693cf61b4836723dd3ce64cb822713893c4641c91eb106d3bfe0178dce9d9b15942984eb798b23aae1b4836705be0b22639c2d918e53876877800a9c230d9c9344c73853e31ca6f9cff71046021c84a4d578a22355a6e9c5bb1ba537c6011914d02d200147ee4dd39eb241026e7c36906d613148384cff898a013467f4a958d3e1ac42a2406f952a101c540406980d201bc7be4dcd86d20d9c1644db186ce0d944b3896507f625a26bec2f91ee533fe0188f7c986f041c1e4810c95c305a46de43f181ce0fc45704b3d83664ff23d0c79f0f361bdc3a383ac8a37146c0ed465d8db61aca28dc18927f9053680583ad061e0302070cfa301c2032c67a8b3d01c233fc61b8d41059a0c1c93680230112010c28d8bed1932006c107801117622084414882b0f421f0404393132082404433d865d04ee1f349fb814d1b6133fe0708cff1afa40946f182d51ba135f60708d4099ff2cf40708c37a5ee350259ed02501c22cf46e740e19f4635f467f90250a36032c6e6802b282a0b34070830724da2fb464c8c37003600448f18f3d176137366be80cb199536ce4118a0699ff409467f42bb85764a1426182509b27008c1bd80390086404402e82770256360e7da92809afb4d6c8128b3d1c3533fe0658b3d19fd31be63787ba9aaf008c2dd9358967b3e8c59e4d198a1a458259ecd19167a358a5d8c4cf1762176421a86529763133c26685d90a7e194c756810c967b2cf46f782f100862fb464c8bb100360044599913323c617643dd86531e5e209421a8fa4967b010c0168e4b254a2cf43dd8f2f104a133c2ec830717da326416f801b002e0044851865301821c3c8e28fa49a33032c68b4d0d83664ba2675c02519d533e61788bb099df039c5704ceb85061f5a672d09918750a1e1e0828699c33e8c6a24cdb8f7a16ec8fa45938a92164a5f6c2df17d932f60b68b3d805248a24acca7b12b12b6658e8ad9044e2cf2654c11d0ab1328e296917899330c1c86e4c978992140432b92c30ca931ce019941098df20942684beb9aae05ac6a14b3382d236fa58ac2f128251a8e2f786db0db2493a065c0cb20621a8c8ae84ee8d470c1c5f58b15059a032c02380bd1d564e2c63786970d4617bc8514b158196472c5f592eb18e60aec0658047017a14b475592eb05be2fb49c58c6f162a2ccc85586970d461b9c59b85ef166a199c5988617197531ce02380cb0102004486e4c6f808e032c05c82df17da0b14239801123c131263508f10987f06041bd8448987b35fc0b78d90940f0dec5034c3799ea05a46734c338f8a1f1c4118f2f20c2133a503c039140d30ae36c85450d5a17ba605d19502c53006022908e97f7148c83c4a77853a0a441d64a07899e13342ec853f269925568768fa4902b27bc31089ea8d4b20548e9468f899e11962ec86528553144429840e3a3b209bc1d640e19a160b5468040b19d4620dc514400b8056002c07180b108ca3b341548e6b01c237e2154cf470a7e3d3409e80d500624a2416f8653135a50942778181009a01f415492cd249e143e80e836288cb02c4071800b1cd60454690434f8ada15ac59f40b18162038c005802b1d9a00ac232850f0d1e0d3c4aa8e4b254a025c3db8e551d463aa417d90b8869f1a3c2878465055a00c4015808f01263d1c3db853f1d4620ac4aa8e551d523d0c17d85f10c8218fc03b86a5030e039c08592b905de0d3c92d495583a603846f4468f8a1e119415682f106b6194c01580930f6e3a8c415868f1caa3aa47a182fb0be20d44965863e8d1f00ac0498ff71072074c9c8922c8a1f43dc15684ed0c8a00c4026808302721904301884714a63dfc28783ac8b9f104c53b450f85be0c141a7865288cb0ab452980d5055a00c409e807d00764a4401580931e8e1edc29f8ea3267e408482c82fb1d5202bc28b8e54869f4b2c1a840b181c6002c04780b101ae0d3c68b834f00563e643dd8825099e176479790b304ee1edc4158ea312aa0b7c8598277007a300432983590a464b2c91e93ee869f145c7ae81150b7633d2058c0e3001602c468b802b1ff204ac7a38f990f6e3a8c3dd8f2f104a133c2ec834f216609dc41589550b9e1a3c232850f0a4639b42ff866b0f0618fa4aac4f1275a39522e7c5d904ee3e643db8ea30d1e173c232cf6f08ca0bec16f895386a208041a945cf8a1e148c73685ff0cd618fc38586cb0e65119629f8f6f05f60b7c232835103ea0d4a1a7c02b216609dc529853f05e20604255835b06a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c2c051d18d5a1a6c2a24357a3a20d5a585c61d16152c26313861b0c422c228e2c7090e7146ce3188f36a35b196c74951ab90a6220258fc2271c4906160c28b1ea3470e841c982b09bab49946ea519b90b63fdc645919a8f9745d43e582a8a33720e4154512d8b763fdc28a91ac9ea706940d593369e6710cc32c4c8ba25a1eda58fc50d19152c6e85987af1046473a20cc4191636108420d8b5696371064594841f1635106620a841908222c7a40ec7770802123c40e92e08e4748147a94721878e4b3224bc7210d1a1c8a249c365078e0eb21c3c497070e124a5a8c41d08162d4259dc20109712ce635e8f3322d92b3e2478f2d22d92b2e5658b39159a16345a14acb96762b2c2c38ace967716242c58b3a96a70ff420b840f16a546561ca83a7028945f641b92f4a2f74bd43e5913ca06f143481b517980a6472c9c080dea2ef0a1471247658ece1d928b9c31d280145be0e2931490bb2edc42e45d78bce175a8b5c0e722d5310e2868c42a2a315dc8a8515d842a4f328aac049264132b60648caca29b0bbc92d5145878247e2090c12122a9306e0348c1aa2870084078824ca27306740668a20a25f20dc8fb512d90565082890c18902bd4406069817f006a419a87ec5891c9943ae02287430a5643a6338866b05f617c48744db18a2e36c2865c51900863a6e2d68e9a943b403450e8a7ca15f01348cd509f863a06cc5d950998f6e1eec41588251e86185426750958196424e33b800a9d4f0134753507981863baa2ebc2170c0a175a5cec27d173941d67c4804f06264aa49a150719f12014c8d15059804e3cbc41290932165412e012926aa07f00f405694051ee140ee75c87af0f5a3cbc411882b107613348f2855d0a613b162ec8ec4a06f0ba4050850b0022056c16450318cd620145875019891a394a7efc52322dd1f267ef87c89fcb15542724b9b89c62e6c84f4fd785b64c7a170c2e11fad3f7609e818104053f6e21682c89f73005c00880809f3f11ac23b820a965b1df45964ba98ec61dac3ae8b76966b11dc1914b2d8eee2ea23afc75f16e11d963ad876516e5285659a8b2d0ada28527aac341079a4db2637c02b18de025a79cc03125193b0e8be87c687e315fc1f84e9ba6f214c26d8c5ad0a6246947784cff8b7646847ed4cb9819a0382657c57b22e5322e17c912c990b00d463cc17f225531c602684e7263a0202632c7c5105a502262fc52b280d31662e0904a98a315dc2bc852b0e86195c32a866b0e5645da625c4c5188f13bc44a4c4385f24aca61ac02f22512ece0238bb28bab09b42ea860c9847062c8ba4bf5842a4cb25efc0cb00152f469cd8558950309b40104a7587a21b34539c7950df90a2e1b791c10515295e622867094ab295452b8a8114e60ff453a4a81881e100c5404bcd979a2f445b8876b17452f463b4878116f12f363be877b0ec62dd25e5c03906f609525e4c5af13f627fc2af89f497771d6c4f14bb5863a3e3a57cc0bd08ee02ea1f0c70907c12bd60bf80dc85db00dc1764ae9807a4bc24cbc997065e2642571c503138b11bc234871690e3014c29484e681330e741c88bcf013217ac15c47f783063e82358c5171edd1abe0188ec2880b3aac20246ab8a563ee234fc2ef054217ac127409986d20d9404c440586ce2ed4934840481333bac17b8fa101320952202cc59177627141c8839d05621a1c33f840509f21abc13e8caf004e01a4355869f07360e442938f8f0bfe19ac35886fd0ea64dfc2ec84cf10521f040438bf521662f9c92c8c028d63149c2ff866b1f1e0bec358839f0e863cf46e687f70aaa0b34275803b21be017c5ef8bc90f5a144c43846af989a312c29385ff0cd63cf46e6874317960b349cb8c42880b1a1433f868700d21ac41cf84050d5e313462590750a4e17fc81f85548d5f19fc013827d0d5e17642678829010e017c0038fe522fd1abe32085ff195d1016357869f07220d9c1b285ef0dfe311c13e8ae315ca266457a8af90bbe0edc36f88610ffe1b1c1fd840515d207d452149c587220e7415886af0d3e1ac41cf84f10aae27142f786ff23fe317c6238c8504fa14449a48af115f2158c29849c587220e741588069138a2f445e68c51186a308c90c4bd1938a0e441ce82b100d22f4461a8eb924322f2c611c12b184530d601387af0f5a208c41584cf04424c4a5e8cf3d17a12716358839f0aae009c1c8839d05623f945fa8f470f6e1eec4158825099e176432085f1262630d44e28c5100c615845784c3189aa17c493d4c2386ca0dac01a938297eb3f940494bf186d20d9401c825297c714348974bcf86d20d9401b82f704992f0e0c180a2976f0da41b584c5252d2ed601880690d3e1ac409e8545267d05de1b3836b02ed277e30d8627133d27165db8c5082ef05dc0ae498193da19844f947f786d20d9c88040699fba01a2327c07100d600820acc52f1d363e7c05f40699e7a3adc1b4836724d20b2c17d8069179e30c495187b71d461a1463881590cfe31e418e8bf51d523dbc6328e8b1769056628b851517ea0c7463c406998463cf4034816f17b101a675b8c23090e0da41b382cb064a0e6c1c884b91e7a01a47aa80db063a3adc33f8cae80d3193c0ac8eb71846121c1b4836705960bec6e69269064a0e6c1c884b91fca1abc1ce87190c961fdc18e8611130202543df87fb1026) (ReplayFast.packedGroup 6 0x35ac635d2790c7e180c2784c0f9b5e02fc1a5849f03d236f409e82cd079204ac635816d181e339c93c802306163fe46bd4c6b98d6342c18580231ff236426dec16725cd36be0b380bf1b5e140c6de80f102c536f616e8ffc9b5f0d2c0b38daf1de63ff26d7c167017e0f241b280f11de632943dc8daf24f133c60708cf09b7705b46e34dafa5ce058c0f48dbd1409102e4b08967081625e269ecd3d13ae10244dc4d3d884210344d447e7817e1f9c1a58345058d1f9e6d786db1a7a03e43688697037204ac1b28dbb093e07a43f384b724f20c2c8338b9f0c89419e712802d1cd63a146908da30b7248ea6ddd06701f203f46d786db0da21b5c34b81b9017e0f241b290a1094236ec0a250a1a48e42841a3864505ba491c2378ca51df63a12833cdaf0db603f407c86d10d2e02fc1b290670c8a0d1c5cf90a1813a32944b5506781f203f483381b903fe03e407880bf079205140658a0525ce2fac4b54dbb9d1245226d7c3c9070634f605f926893f7280c4fd858d130d2fae6d78beb1a7936be8508dbb02de36ba850c16d02d2379282ec6e70dd21e5a7d3cabf0ec62b0a77dcab10eea1d745594ab1957e1dec5584eef9c9e37e40b58dc68373184c95d81b89b7b141c8504a99948622fc30e8a3515312c2654e8a83081629620dcc0bf161206e41a2834b1f612e9e3038527049219c2505ca0b0c4e186c5254a0b949a187455d4a0588da05724cec06d18d9137e29e87170d650926374846f24f106e626f8b09140a0d4c5d38249133a06e24efc0f10c8e4964262860c89bf06e450289a113bd06e650284df134206e451d49a188d61bac13892788373137c502861307920d940dc89a10c3a282a0dcc6eb28163b5a0aec15d03713296236849f25ce3ff226fc0bf1612137c7d84c6d83fe051226fca05174e2c2430983c906ca08dc124894123fe28ec3758a3524b201b426f860f00b214bca0f4a0596120a7c89a8b09048a0d345d383c906ca127c74f8a04974f2c2405f8ba706820d1c11982c2972718543108b92981701dc74b4aab8bb218845554ba7961200e49e28b089643290c3128a9a961b04f427c4b0987920e0c34d869725722eac30980bf161249e42378b21059a2c3451d92050c152e463ad8e52961b0f241c1869b25722eac309834d056e2c3403d8ba7171f2e4430d8b8e974f18544f64b2187924ae45d58613174e0d1c15b807b16412c367488b0d0c192e9e23783c907061a6c95c8bab0c2628ec306860b161b149ca014b09879203c407e92b9175602fc5848879146a28ea0aecc0b02b928d61368a349613007c5848b0b86820b2a584ca3b04e22b2e00f82ca95572374311894094772c245868b0b174d02fe23480bf07920e0c34c91cd01f21e945d58a3b097207a49048efa947711a41e480bf07061a5c93c82190606437251ac27324b1119e35f8667219d0bb61e08466817f0f2423480bf0972085416c82ed224a3122176c469017e0bb41e48101097203e40a291930f7240b41a286e712df1bb44b742ed879211a410a838105da0d947db9259202a3bba176c2ed079211a405f84b9042a0b6489242ed879211a405f84b9248e49e462491cd01f23bec16c85030af648fc17687b90dd21bb45198ca48f732f74636816f184902fe05f81e901e203f40fd83c908d21ee493c8c49239a3e9c5ee47b9827a03f40fd821505ca0b14132826f04a249642f591b4817f07fc0f4813d01e203f40f982150256023c97580bf146a41545658aab02da2c4c77d850914761ee492c4acb9dfa2b2c82e91cc95973bf494f4aaba5d60f6c23e836d155600ac4084aab83fe07ec0f481f3017e28d410a82cd058a09bc44292589477142492c826f1e0928d6234927926ee329205fd2eb020207fc0f48381027a07cc0fd8469042a04ac2c18a35147628cc0b68aab24f22ef460780231df6141c6de8acb057e02fc7fc8bfc9b7b1b9c1698c5d096e2f22555ca3302da03c407e905525d22aaa3dcc38106ca09243dc4aaba4b2142477d8dbd0a9222623dcc2cd075201441398aab0e2a3bec67387b91af52aae8e68efb224e435a51dc46906ca1ba474e8713251649e47db82bf257a496251ac1f303d211a4376928d24f128ce5198a35155216345594a358b1616245554a33946a28cc2c38a3aa5d70f24234821525d631aa978c2490c7d0c2e028830b01714bae0ff81fb25864ba61379034a5c31c3c8e652c381e203f40809259255e225c958855d11314af600a827302be141c2bd866f21554a5e26e8556a51b03f407890550ab61aa429b8efb23994a2e23483c506ca1ba4855927904324844162527ba29e2eaa930c3c906ca0eb4133826324b303f4983487984ce21e259ac265016a2cd291fc793216d48f699c8b189e7304f479c51fb80523d6a000c00122f502b60458ea30f9a02b42b891faa45f0b9493482150caa195c2f685e70a1e1c3c7db86b30afa142a914c0270f4e3e62874c0450a3a43a2910c02f01860282906c51710422094751882b107645d491785890a61481618482c68e4308f4390487984c6008239ec6b90c421b7a233c6650ec6119c36f88790e7947e61328322a3ef14bc28551f58d7a45b48b4d16910c10d7632a86570bd2178c1ae51eb8e2a0d8a8bbd1eb1c1645dc68051eba3d638f413e8d20a3d709fc1418d06a3cf131427a51e18d5a)) (q (ReplayFast.packedGroup 6 0x2b0c5378aa7156e2afc38486c50cca1ce443f886325b2293c0a2807b153928c68d5868a945f02fc27a82c693fb18d495d49fb8d761b0455f45a38e1227ea052c3c9014a03e42d149fb9566299c5508aaf148e1aec3329393100f189c96c46e194722b045368a4d2582199412d832d10fe3b743f580a70512016c06e42ed92c625ec4fe895f12e6188417640a58a0e003408080a5097e07fc0fd81f307cb25b4879923885c715a44bb40a58a0e1f9c23680f913f60294518807712b9029607c89fb09ea141c052896300ee2982052c2490a0e1f9c07c80a513f602fc22a846d0eb228bc07e8a73013a4e641af80f90eb20f24171838325721ad44bc895f12f625dc383819584b61b841e092d910be203c43d880707ca06549634a738492141c1b287e7074a3e0407c80a513f602fc27a845508da03c43ac8a2f079201d403b8065159649ec7c180f907920e0c95c869d0d6a2a7c53985830b1a162c2e28e8d155129ce7a0887f10c6290c96c8a9a945f28bc5468a8f01fa0f24539917115120b8c1c192b90d3a2a2c54292c710fe218c96d8a4100f62a0a542c5830b1a3a345424a73813a01dc54149fb86ca1f9c1d28f81226902961e483650fce0e947c081450c260f2407c8507001a4aec0528bab056627ec03b897312ee18944af40a58c264aec3f383a501f20f240808507049202fc0529171047a08dc26f806d13f5029607c8613257603f407885070792029404e850100ea01dc032927b13f527f64b8895d0b1625ea4fdcb21152d26365578aad0c4a291a283c7e708da02fc0b392e70a0d25be5c98b8e8a0f0f2405f800d09ea141c0ff84bf0f263ff416391710a1a1942283c1670fce11b405f850725ce25bc7fe49838b5a3de24b7c96f017e003428384bf09ea092416382e31305137e1c080f101fa0d9492c86470a124ac426f4983a5721e5a4b7c1670792168e7d092cc8a0f02fc12484f50fce11b40fd84a321e6059c97381011306168c95889850a0e25bc4c689fb1e4a1aa438685250aad27ee4fb89f98ad228324c6c98d081a273c2b489d4931b394c6dc877102962752283c5a321e627444ff8a030a0e16942bc8f25140210345c8450787921494922869d0a0d261627f85030b49260e0b392e71306462c46049838b123a3434e86a90e66260c4e889871402052c2068db8930725bc2c58a0f0ad227e24b7c983118715a44c4458993f616244c68587130923065898e4c90f3394c72685b31c9516262c4858b13f91f9e27a80bf079249e434b85079f0a0e0a27ac0bf079211ac93c869724d20e0a185c1e9037311b40de407388d609bc93c400d817e003400b8b0b0fce00341e4806d028a12dc879849f017e45741b28bab07061a5c93c913f04e613d2006c0bf079223043f38c0b01f2003416e8dae801b1a5c1e480bf001a21e40a2400d817e03e407883c9061613fc3f38c0b06ca1a5c81385c900e61b5c368869d0a06141c0dc807b11863a3400682491dda3bec53948c38b4216942ab846f228d23068ae838290f3127c00692788b9307a4502407390f21284185850107921f9c4ce80f124f631b4039807b181613fc2e483531b7a26843768a532569172643c830b0a020f243f3899d24b202fc1b2823707061a5c2e4487983fe172a185c3c911820e0c34b80bf06ca0c2c2e4ceed001b0c0c006430ba1f20f2446083830d3a1e9495c80fd01f22fac28387e70372302c461830b014e25bc2e48879093e490c03d8ab1252249142e58a7295632f7c6bb48798a0e03e446092b90f4a230c3f3896f0b920c2c05390f907920e0c34e8697175603c407e8beb0372491c93c81ff027a29cc958929709f221e431f4a739466168c0058d7292df0f2446083830d321a5c5d592b90fce0d9423782490ea2491c5868b9f1f8917263b78fa68617230c3f38c0b079223041c1869b0d2e2eac3d292b901f22fac28381b906ca0c2c1249279093e490c065807b0f7223149208efb0b9214aca0f430ba1f20e84185924703fe23143b78ab0918b002c69c48c38fce302c46092b901f2141c4bb48c18a0e03e446190f3118a230460748c58fce302c07c8507020225b2460c50701f223043f38569118a230428380f91d2e25c2462c07712e1230646190f30792040428380f9070223043f381ff18da267403b807b24b203f40808237042625bca1148c38792040428380f9070223043f384b7028a01b463548c191824ac4461855f0aba231c53988c498d7085492c4c0f8fce303c609c1fb12ed13d631f84f4981f0f240a2807712ed2fae779834b01fa02923dcc0cb17be34d2283cc0f17d631ac0b387e7017e0f241b280f125ce058c0f48a050a0e14242bd857d0f72032c8058e8d146a014427584f2981f2fac6078167017e36bc0fd80c701e228149734beb98d6303c0b381b917d636bc0fd8eee97d731ac60787e703722fac24f81fb01fa03c409e91e71b7a31d4609816d17c136f61e4927924c24e7c1a94daf81fa0272652c21304a131ae65283c918d617ac5d54ca5981e059c05f83c906ca0d34150838301fa1a5c04e8ca5173d31ae607836514a631ac31f92b9203e43cc1098eec98d7303c3f389a118160d4a607c16707920d2c1a38daf22e2303c24f87e70792420c1c192b9027a1a5c6358b0c981f0f248b881b90fce36bc24f84b7068e04f48798c0f17ba) (ReplayFast.packedGroup 6 0x2b1457885970b89086e962849680cb00341bd80f101fa1e3424e81ff0202137413186db086e10a421d83f907920514171807700ea01941f18643240632ac10d85ee85c70b8c44589b7135e16242af86ed1361137600686e7086e10a426e90f28b4737a45708d5a8b1b11bc3a9458988d601cc8ec45078a02195a27ac46f0f161302052c52d014906560198194813b00bc04e42c38dd6268493c826d0585137e1688e2489bb127423044db88c6198438f44678dd6294c51d8caa88c3103493c4249881a0ac205fc249017e49e222fc45f081a092222fc43b0f2d0fc667783f121ad103610c82c887cb062c78843e3801a0dfc07880fd085210ec1b286eb24f209b41f187171f6e28d21f1c50900410e0e3228e9f0c790b8e17189a508be26a2171c9a5137226dc4dd86650d6e1d7438f428585a24e5a137c4c104cf11ac163421b89920d9493c9015043600820cac293194902fe9bb86e70dda16246088cb7032a02fa131c00d087610dc3294195832a098c0a589710ee225e2131c9d70ee227420cac9870ee2262a05fc97713aa052c4c440bb8a021962052c051017501b64c28658801b00341e4806d074212e40ff81fb014a098c13392c2814b0f24006806d017e040405292cd01fa03c41d084b9042612ec3c881fb03fe06541654259911a0cb4444419587420ea413792af23b2225c0b8c5691141029605283c9001a01b41d084b903e607a40fd80bf020205c495c8f5725ce065412c828504260ea413784de850b0a142068db9029625fc196897c850b265419689bc84b30f24006806d074212e4109810103f60ea405f8e2d081a137c03982730cda27644de86651c7d06561e4800d00da0e8425c80bf03d207cc05281fb13ae09641e4800d00da0e8425c81712572084c0fd819513450966142814b1315065607880fd0792003403683a1097207ec1d488a300420cb403989c082e306540b883c9001a01b41d084b903f602fc4ea83c9001a01b41d084b903f607fc05f856913a105c60ca83c9001a01b41d084b903fe029425d875903d207ec17186c1081a096443b87d302e10bfe23083e282e307140b8814b1186261a171c3c9001a01b41d084b903f607fc5008195001a0f2403683a1097207ec4fc4285a5ce36da0cac3c9001a01b41d084b903f604044fb80a50792003403683a1097207cc0f480bf020206545698b67029610349738db8832b02941e4800d00da0e8425d8759097207a405f81010d6e0654171861f05fe10347168285027a342a17fc10111fe28d45b242e383f61d6435b92d910c220cc4e78259881a4b7a0cacac715ce11840a5840d0e0e1c8c96f40a5814a003403683c9074212e40fd81f303fe04040ca8970814b02941e4800d00da0e8425d84b903e607ec12c83a9017e040495c8f570f22087c10992bb05c6137c03982ff13fa25e44b1897b12e6119c4ba42ff8c8245c417642e384260ea413984de814b0f24006806d074212e40f9813d0c264aec54c8a0b23ce28d2036c06d0c264aec03680f901e2141c00682e301490bb65218b0914c229641938e2c85c7184c1e482b31dee01c4035807b046608de45f8020814b01b407c850709ea0f2405282371755029628380f900da282c30984f5079202941c1869b0c162e9c30640a58a0e03e403691ff1416029403686130fce0e9427a8249001a02fc08083c905c6267426f85d50986136c33842e38f2e2c3425f40a580da03e428384f5001a0f2496684dd046e0b8c4c684f50a0e03e403683c9259a003411b80a505c703f430982331dee01ac03d89df12dd029627a87e70a0e03e403683c9259a003426e823723fe0294236824918160bb44bb42378c2609145058f190ba22e9c30540a587924b3403680f90a0e1f9c236845509ea092408082e30d1a029435d8aa30c4e091452240a594722b045368ab50b1645c412287690cca1cec52e8a4d11020cac12d82fe80db0f2403686d7014a1e4437e40a5801a01b426e80a501f2141c3f3846d08aa0e9427a8249017e0d941f286ad0eb23e042c685a3046e3dac06d45a387920514080807700ea168c06d8bb302b23dac7ff8f791ce11636080858c8dc319948eb45a3950e168c55946ad801a01b426e83e501f2141c08084bf03f616364b8856912d913760ff8793097d0f9628380f9001a2abc1f28759182612fa1f2c5070fce11b407c8249017e13d4036800d15160f249668fb114722b042c583c9259a087c0808721032a07ec37042e38d721b14552419585c625b2036c06d0492065400683e5027a1e5c25f43e581f2040428387e70792051474b84a307c908de2c18ca9146501b61e48a2f01f2141c3f383a5049202fc08083650da24ae411b86fd1f02051426f806500da25aa0cac3c9145e45c407c85070fce11b422a84f50492003405f810103fe12fc3ac8795148e06545318a2d14e229b453486c5146e28f496c885f10f64b1c8e485830b1a196c3308a6514d63a3465486ad09ba19143054a37847a468c03a8962832b0f24080845522e2291c5338a89146e2ae45518ab513f60654524823d234601ec54b41958e0e0d7c0ca4a678792040422a9171148e29bc547870514cd29be35f83c90e0e299c5608a6f14a2096c1e092d9065a219c3f6828d00b60512537c23d234601d44bd4a678d7e3d9443ec87d0e3720cc38d4a47951a))) (q (q (ReplayFast.packedGroup 6 0x2662537c62713dd297672982d31c81287e3b4877b168d263e9ca898e8de31bc42de8b888c1f183c3a6852b0ce125ee1e98a5c8e7b0ef439e8f2d14e51dfe23583450d7b07ec7d5449d87260e541c88399072e47c21e4cfd500364cca042c2a3006602147dc83c9049903ae02480ea892314d42a2445588d60d04260436f8d86088c1b791c114dd10461a0897a86e70dbc24e8e8e84cf1ffc1b942298eee0cdc24741d59e12217a079cb9501e62d6c5c68229171a15a40808b7c81e72e545c680f30ad22df2079cb95171a2dbc3bf856f143e104435e83bd01e603ec1b88a9f0ffe075413340f3972a2dbc5c6856f143e104435e83bd06e21ffc40c80f303aa03ec54f40f396de15bc50f84110efe0ef4248845508b2115c5a78b6306ce03cc1e98afd057e0cc459b441188222a7c2b78569143e03ec5be472188861c821c5c3cd068e12ea114c56f143d03fe3108229037d03ce49385690ade158c5be8a1f17060e2c376811d0a6603fc079913f075a2a048cc4a7388b2123a538c3c5086e12e24d2c3cf1f5613041fc89a494df0c9c96a4a6da27e13aa535d14b018129a61da92d294cf07ec7574111822249ba532c3c5086e12ea138c66b04e219c2531c02905aa024a51ec5d50c1a13240104a39947a28e247fc8ff20692986397837b05ea49f252ec2650c81294e2578a518352081a527c37b27b228b2526c5d906b5292e28b91fa94930b8493a4a47895e3162522c1a32611290e37686eb09c51dce5d18ba50ee62dd20e0c39707260702520c6490a1528f651e8b290eb62c9a51ec7670ec22d1251ccb4916561dcc5a34a378e5e0b9c32b4a35878a0f341294a3388d211ac1654a2f93f20be428340bb93f20bd405d4a2d85ea2f2a50dc9f90cad27f6392872b1f6d27ee3b7891293f31ca43988fb693ef009c8c249df84320c5416249d9931242a24ebc2e90a5e0c7416282c7002e007c060815b12f92756174850d0cb23e8481a9269063212660bc849893a303145e149cf8a1a00d40bc9295135e03724e0c3a107260ae2379cf0506864c62143c25b065a0a1a333c25f0cce1bca4dec46d038126c6414808710423a8c50d49af85e63dca4d2c759037d268e013804300be187498949a18a56413c410499d85a23d722c8c59105f61cd43384995809a13b4041498d863a45e24c5c2772191262601e8517004e41fa2cdc5370b3616024c3c50f0cad25fe0bc918692fb143428547518f161d424bdc3cd04ca0ac247fc26511fe0ae22a3c821104a151c41d85ab055125de093915492eb463475442e187de0b824b6c2d305a225b46e885eb0bb225d46f2925f2266023c78e49758d0a37ba4b8c54b09d525b6168896d1ba10fc61f682c9043a0fc24b6c2d3185e378a4b5c03d20b21f1c90a426b84d60c8a440c02b1101258e013906d216523fe1c9832280af015c30384e691870bec17482c4917f19fc86793129103413c8fe48778a5e41d243ac04325f2017a439c4f9249121be39486b2900f1a1471247e78b8a1aac2e547d392be0cdc4b4473b80722fd2391c4690f2610bc25e471f8f06470a360c3d10df51abe2378b0e8d5b00e495c464388ee41f2320c4772669182e361841306dd172680f92b88b2f1b3c9854589888a3c9226ec36500d610dc1d383ab1fda3eaa093c1271701136e08b806a893b20d44014499886a460a231cf310cad1186156929088bf041c085837b030d1136309800a88730bcc851440d97522cb45bd43e380a614a49ab4387880a31ea185c8731f310b8e5768b070ec21dcc3bc8ba285870d941b586ae84df0d9c1b284af0899099e40c838684c70edc59c4249880a315210dc9cb07f6275a0a2c03d0a2e1ebc41688391ee23b3426b40bf807a046a035c06b1d2e01ac1e4800d028901960b48dca801b0034257849b03d2019421b8439085210ec973840d017d01ae09e806a828f0ccc71e406b80ca003403584dd086e10a422f406b801a0dec03540fd8e2e3eda035c3c901e203f403584dd001a10dc214843b06ca09bc24c81470436190ca0b92790a0e4054540421b801a10a41e48439086e1374032806b020203f4078826f0196172403b83530592007c2c486ed26ee2f220a3c00d04c61b6c884843700e310a4164406b84c61b6c0068437085210ec1e4824501e2195c03580710a02008413385d309820ab42f7406583fe01942e5409d88d60d1426040658eb213740068439085210ec1fc809d00ca086c5468a8b028e290210dc00d093a10dc21482c300ca02743c6875902021374006843908760fe410d8a4d149629145288a4f0d76136a10dc0650f1a1d6408084dd001a10e421d83f9043627ec5528249154d086e10d880710be218443d883325be2af4561866108c6471210dcabb157e136c560414784364512032c14700ca0ccc0068437093a12b42148c5d08c10926006875907f21adc96f887510c6201a0a3c09d0f1a1d6408084dd001a10a421d83f9028e2c045828ae71606118c35b871f0cc2199457f89a115bd0276032800d093a12b41318437087210a41e48245049201d404e414780ca003424e84ad03fe10dc21c8429079205141bd81471816027604e840d24f2310462e82d117b9051e00683f9087610a426e8afb15ca1e343ac86c10e0e4b7c437880f10f60bfc1718b11159231fc7a081470b060c2a171c1ff0abe) (ReplayFast.packedGroup 6 0x349c8ba82a9039e48623ebc1c71c820bcc28090a88d7300342808cfd1afe009c854800d098a37b42848505241a151c701461f922622ac2b3890a8bc306247f441c7838e19fc05d8685064a003403484c5145e394c25f85e1090e224c483861f09e6389403c82f711a60ccc471461f801a0c94034867f017628bc25f8e530d0a1784243890705d2140432a88e30c720ccc46945e19baa381a0e3c2e9038d0b8644783fb1121071e33f80bb001a01a410f8501003e131c64b86550cae407479a40bb8a0a1782006c501001a071c720861f017603140678d9f1806301467186851b5249945178d891ca609f41678ec513ed02ee1708be7038e2fa435c8e411ace1a146bb85eb01761404282922e8d730b8400684c50c3e34e40648cd3038e359c6b085111c8214146a58eb90f5a20ac33f925d220a35e230fc1c71c820034262861f0c261ae406784f30fae0ad44c9827f11a9264e3428e208faf003417b8fa111ca05d40c181f51ca6241c1fe8417081e23f44928ead11e91ae630f81c71c820b843428d668c3f0b846b787d70c3e071c720800d0a02004c282801d019e1ae44c980451446009c4c484cf0bb227647158655209e026c3d68fa493b3009c28082f713b1288e68192651a51264e35c84c51cca499470c46b98fae071c72082e10a0200b44c98a230d71264e4c9802d001a033c3eb861f038e39042808d2b14470ba44ec4993805a1404282904f10424bb23ebc61f038e3904170800d0a0a131472c8d671cf6033c68e80270fae388413e88748faf00341708d67019e347401384c51cb24a4c3e287c710463cbc26790b30bb209dc1708f831acd187e0e38e410cfe39ba0e3c2e1001a140406980d5019a359c6698d39158a009c0e342e1801a131401582e1014e264c06a800b0fae145c30f8d15007a43bc61990531c31187e3eb84c5001a264c06a82e1014e002c30984f30056141433b8a230c3e34ac82788210c46133a30fc61322260b3430f8c9694471314006899301aa0b84053800b0c2613cc264850511aa3cdc1a189210cde18544b18d2a8faf1314006899301aa0b84053800b0c2613cc01585051cb234748778e2105de187c85987d70f5a413c73d461f8c2600ac00f801304ee2f0412888570bb2248c267861f2781264e46282e11c82264c01584cd1e8e20841958a2293270b844628e6f154e059c4c98013003a4142553d19b23c5264e04782e1014e003409e80d8918b131473042e180560034009801d098a0b844628e41132638646cc92a305a203243df87bb1a2a1f947978f4704fa018c837853f0256001c7f0822a9327231472082e1001a14046d380c9132638846278c4d1a062a9c1668a1b14b9264e0068da701922314720802b003243141688d1d0a2219fc7ad8d2b1eee264a462c2e1011e003426280d5019a338c4628d991b122ac602190d8954f1a1445fd21720123d1c86187b704f71b1413d882b117d0b86006801f002613141708e59193a367c06480cd21a234747208aaf05ca2ad42f5934721850b86047800d05c203349718ad311890b8628082e105ca427480442e19c820b3452e801f05922a9c2f5840505c2131c93a868519812a9e280801f00263ccc12a400d801a3904280801322c22b0c8da84c5154e2b0c6bb800d1c82004c00c8c89053e352c56491d2954f2b0c55c800d1c82004c00c84c500562b048da8c8901962ac414f8ad30cee2a9c7338e2b1ca642645314ad38cee36aa560cac3001a3adc72091b50a0a3d14264801300321314644901b1e6e2b02564c4c51ac22b0c6bb800d1c820064410882b159234e40658f8919a630ec6bc4ac9958a2ae2563c50105e2286a561c00d1c82004c00c8ac303c52b162628d610a12141490685471ae52b0e1569102958319bc19d8c969573131455c8abf8c26311a55cc4c51cb22ae46b3800d1c82131c00c8bdf001613c48d793631ce92af67298ca10a02141416a8abba45e388255cc00d1c8214040099160801b14040068ab91dea359a55cc5011dea003409d86b9098e131455c8d730aa616b42a485c312612ae6006813b19a60064625813d2102352c016884f002601f431d86b90a12141488e8d390a8e220c450856d09991ae628084c51ac241dc68a413b898a016c09d45e19e8a330a006c00d03c7131409dc4f1112900360068c4b027a2254009801900fa220c840863b02763882006cc4b002600642628895001a04f403e8883210218ec70c813b91420b442b68f46801b312c44a85010a22178400688a10c6a078a006c895189614442f0807b1112131c2629245113204ec3098ab90d720b4c19881bf112600344474ab985a21ae62af8f468bc322543098013003201f444186390c7618cc44e88a1113e173435c83c30dbe219c41a85e105a215bc7ae4ab7898a13ba55acca1064a131c52e8a4901752abe73c86791cf52ab67528f98925b24ac4968aa9898e13142b78563115e49144944aa7853e0bc464b417182e24aba552c28316352a8e09c909a951b0e5c7a547b5809a1ed2037c06f07f6104c5464aa182124e140824a9f80720dec17a81811b052a6e2f58d6a9533179c2f685eb241e195a54bc36b01de49d2547c6811c812a2e1388f190cd52a2637586e724052a1e67284ce950b1e443604a838af249d2537ca6f1331287e50f8b430ec62cfa540c9ed0c3a)) (q (ReplayFast.packedGroup 6 0x243c48883b3044e09742e6882f0cfa433a1a3c1971b590cf6879828e83e702ec0f9800d067a1dd4486433d83e602ec3d38ac504ce245c49f890b15be24242b088aa83e71e9c0f981f9158a007400981ff020d07ce3d382670a12131c28284c503e60e8c1cd846f08da11a407e849b127a241446785a50da2156c47d8937080e43f20f9c1f30f4e0f4425d801f067a0b24216801f00e2165a19ec1f30f4e0f4425d843d14ca165a0f9c00d04ce29d424f87a707a207cc8ee875083e723a419e8acb001a099c53a84ab0f4e142400f80130032141400e84c51d3a3c5423a81a11d9e404c0af834b068e07cc03e86170c5e13ca53ac77512791e9e3d3876f0019252612f888c909711a41e2842909751e9e00680bb122625243d34267801a099c4254949840222824a1c3c508d210a425e48f98ada22da07ec509074a11a407e48df84021302425c7630eba2532133c00d158e2b84562884b21e6237c47c86c90fe629d4133892491bf1d7400642679dc618bc133484b8eba24ba133c00d0eba250c47c88df12920ecc11386610dc6099c4254ae18eba1da449d4ac7817600343ae8914817711f400680bb158e2b844928635156d2b865638943158a24bc3628925156e3b8c309862f11be43cc4a483b9066e097447c85cd044e20ba562c4c715892b7e0fe889295a71b542638544959315b4455493f898e131449f4ac78eee0032562c6cf0a89165e0068013003a041408681ff0b2e1e9a561c43b1d952b062828aab88d65072474c01f2025239e474876f11cd1ae655586b8957b004c00c84c5191246d255dc01f05ce0b221c4c32305890a3e05d800c85130a3c1c48288957314043284ab5802600740854a8788864f82511c6d50a89286e28086370ca127ee173850693f312ec217843f0591229e2b388a6938b271446f49d98e1e3c924e2c76f11b9264e1ca8ee6927f16542a948f1928e188449f48ef8dd21c2c7db460b8762182a475c6cd0bdd2326477876f11e12316491862711a922ee1928eb7158d22a628483d1138a12f23d3c7a712721dbc49d47a78eea1dec4a64617923a1dd449241c7838e1dac3be894e838f245c3b18912817702ec4fd891481771df43bb894c812b22843b788a2801b22ec01580950a0219542ec87a7117602ec720800d012a140432a85eb0cae00ac9518093189a313c4fc8a5c8177003445d8613003e3264005400d8c2e071c0068cd3004e35dc5f48be7098a231404a8501098e141432a8657192e176493a870b15162a1c6bc400d8176025400685011192381c65f8cc1143622a2464c6170176390401588c5012a140432a86570bb2133c41487c1010e485c7e88a5d178e2f144fc40bb864a3adc7428617012a00ac46285010caa17642678821105602ec61d86771a3902ee04a8c970a02141405d8ac7245d185e26286171cc122a652e8e41012a00344758e528c2f025426288bb0c2e328464e88a91c82032c005861309de23945638abc9153185c45d80950026007446488e511163d1c03b853f1152042c2b690f311cd232664e82d1156a388230bc8bb00560254006801f0a22185c72088c912da0b4452e92351072208c26785d9145a38a2464c8e511164fcc03b88a88c2f003445d84c50196002c30984ef1192248c6fe8511005648d42dd8839106e3d84411882b0abe133c30b84d491d712fc7da48e39e6e227a22ac3cd08a9158e491856312352366456856f1245232600980191db23b9404148bd898e1314450856f0ac6220c92288989177071c6b748b99e76308a04ac2e701291f5e751882b281112160118f62867f186c30e88dc860309a4308412d913e19844524095825a0254166833f06020b7c720433f838e00342628d471bda074c6bf4095801a37f40968485001a071c72982cd098a05bc04a8ff710721f5c72084bf090e224c06f867f067e02d446488b905520c7473348b9839e241c03b88aa867f121c19f88928faf032c462935b1a49121600681c7025a13146a38d61090a032c9ad8cd2890b071c096800d1a8e394c72084bf090e16ec2e5890c825b0b340e38d670056394c0068df502de025c3dd8825025a0c04720800b099e0bbc2ee8e208603394c0e3800d064a121c25f80db112504b600682cd038e359c0158e531bea05bc04b87bb1e5e209418084bf1c82121c449812d0a12121405a82bf251d12160068df5059a071c6b3802b02de025c3dd8f2f104a0c0472084871126037c19fc90700f2234c19688ea8603071c6b3802b098a396400685010026141400e80cb01c2347473d8043099a133c02e83130a7e1764095810b0ca219c436b8f0c825b0b340e38d670056394c0068df502de025c3dd8f2f0f6e3a8c64d84c51cb2327c4429237117a121c24284811c820d2419f88b91176096c3eb8d9f019632e468e8301008604b23ebc1c71ace00ac2628e59001a37d4284801d227645d48908dc2838f071c17981850a02007c32a86570da6407439941c785d239040e38c9d194200346fa85010a0a061472984bf090e238c1678aba8d7323643138940838f071c72080131a32031c6d381c71c82458c17980131a32031c35c84c50a2e264c68a80270fae208441488251d46021c41d903e9327071c720916305e6004c68c80c70d72264c3eb80271a49264e022917b0a1214144108829104a151c75180871076) (q (ReplayFast.packedGroup 6 0x10de2648505098a0d043378f37080f18cc44a415d88da04640ae42638b06161c455889880ff137403f413b90921984371407f80fe04ea12cc5010ca245c432b407f80fe222412c807f03920f142808333111610dc8b8865084b3228c04a875909ba197430988a1111e098c3f4807f11120ccc4458259111e228c20382bf112107fe0ff8eae8fd3137409dc07f111204ec45147979056497232ec07f1579166601591588b170cfc46d8627128d137603f8ab909ba1b340098019010201f431a8a2689bb2ae48da8635112910ae444888f044e2272208c58b110d075600980190a0a00742628271147a19aa0e4c889066e224a03fc5010ca2195c4fd807f078e45c203fc1c90a02195c15f88a30a02194416b88a900fe072404a8799098a132474a81d48513132426383650cb90756450889f0c3602543ac81d5112501fe0e48265051216641e682b30c26104423588a3012a1d6428080130032194432b8a1b0c72228403f84dd111e1e5c1fc842b23ea1c1c448479788d6006442784b88b33228c04a87590992131410f8ab905ae090412288a11116223c20e81bf0c26186c47145078dce1ba43cc449591e2185430d894088b31c24218d39322d9072628281c90ce20c0414488a3114a223444f80950eba3d9443f884d10c641cc44e82d70f321e5c45086b70c361b7c8b683c3111e220c1b286db03fe141c07e8a7085af18dc16b41c9839211bc05d874708b21e244518431112511660e4846f01761d1445188b111190726451809503921e343c587e88603132426283008393228c04a8289003e004c00c8505003a224c446832f092a072421881f30f1219bc44f92af0cc638e42da8e42886322341978459012a1d642648505098a228435b83bd0b3219bc134860d0c2618cc31686df240e10c22ccc3bd0d6e02543ac90ab1122100440e848f113a206c98e8863113e186c36f41c991260cbc75b8095002600643a188b10f1216642ca88a1110e226445781e3039201fc44280fb0abe225a24ac495114522c6449832f012a0a243cf81f3116112564468893065e116404a8505051212543cf81f30cde22c644f86631c7d125604a8759098a1e2445086b7077a125440d8863157e1b7a457c6e90032007426284ef09e222bc802807b0b32165409448af898a1e7c31d84ee8d930e5c1d382b88ac324b42b0856d0ad624e22b0c8b30d9222d22abc5571162158445745578aae15842b2892a8aaf24c42b589288aa714242638505098a154c2ab81250b4922ae26384c5024a156a454c6c30d6e23da2b0c5610aba22ca3fec47124d11fae132932a83af007c0098019003a075a3f4c01f0026006400e861083af224c95781d7110507564508891077a1b7c22b840103a9184645e92ae817702ec04a891485af140416b838d8482195a144c289071a0ab40f144318c2602543ac84c9098a18f4308865b0d150e368da84c509920a2479b889f053e0e3430d861511420b5c44e438d81960a2426284c91e6e14041c6833b0cad0e3644f80130a0a22343378663001634646ba4289864a22244518289027722848a2862710be21ec1c6813b05190e3604a8759099213141c6825b04ba1fa4446889f114a3a4c32d91c885130c9455e81e30c262224009801900b6020431a862f113a227c35f8289044a089c445888f0862087c95c4431886e10c444988910772115c40e4289a37a0a223f4c4c9098a096c12e888d1d2a227a3d3c11913790a361e0828c8f430ee43d0881b0ea21e9c481828d851a3ca48a2475187721d423d3c3b9071a0974114840112011e8643187eb228a0a3412e89468ea3115c20082288dfb184c04a875909921314749865b14621ce21cfc4570802123a16bc4c911d50b0e16182d6867b0e7c19e40fd88de03f2364c56915511a8e0728aa286e31b241b842878c4e0a1a233c6e708cd185e28692fe8b2f105c5a8458f8ed62cb22b9c5190b1d147601584ce89eb0d0c59a44bf8d962a1202bc52700ad11d62378f06812b1c6404a43afa77a1e821b9c51d21d50dbe2818c5085af035416b405180a23efa19ec39727b90bfea0b8ffe851f174c35142678a3e15ca111cc73203507ce26484c523650256006876f051e0034133833d06e611bc0f9822311920bfc25f84c107f20e541d783cd078a271447b84f508ea0dbc02d88e7012a0be406f44f589921314309833f0c1a251a17fc33d1142088c147828b803e0eca111c33d051e088c1a288a084470cf4147800d04ce0dcc23786e903e612fc26083910446016c04a8a2f01bd088e19e828f001a099c1b9846f03e613041e288f70d8613142648e95128e0f344e2825d079e22d419f83af097e0fe4546801d0516088c47392a70856231c481870714d21ff440782ff119a025405a8a0488eb0cf4147800d04ce0dcc23781f309820f1447b83cf116a0f344e283af097e0fe4196825b051a1fa43ff8a6887670d2c16243738ede253a19ec28f07a21b9c0f982670992131419e88a9097a0e6c1d0846f08d22b047db90f311f6241430886b50d9a101c4938ee306e50cf614783d103e6099c00f83f9067a2adc771862f0c6a43cc37e86b50d320dcc23784f527c61d421b9c8e11296251447d83b3044e0dca19ec267124e07cc14783d109ea1b9c45d428f851e02ec19e88f30d8600344838ab71dc618d4309862f11a6) (ReplayFast.packedGroup 6 0x1e1449286b70eb2132426386130dbe21a4790812d0bd617a41588f0b04ca23f4476832f073d04b649186b7077a184c36f886710a604b209dc09d1246026c07f878d120e0ef43c289250d6e1d6409d891903ae184c36f886710a604b404e8923013603fc3c289250d6e1e3448383bd0eb2184c36f88611066132426386d91e1623f438384010e39075e49286b70a0213242628f371242186c36f885f10ce212441a81d7123e1b641c685ee83af13142648f37124241cc74788ed043e4dba09dc8ad0ada248a096c4c9098a184c31e8e95060223b432d832f0d1503fe03f800d0efa241c1a68201079a3c7a04ec09d124e1e2404a812d1249027604d83d5013a24943c78eb4813b026c0f989210cc21c6404a875d0e0a0b5c3ca891f120e1afc22e887d2391026e46a809b1246027449280950eb21e543c48907124e0cdc22e80ff03aa2484330861d1462472207fc09b1246027449280950f2a241c3c4892708ba1c1446a833707721d6407f8229102e21ec7b2873911da198437e892081ff235404e89250136248c04a8795120e1e24493845d01fe23d437b83f904b103fe1dc86c308263c5c114409d8136248c03f801f0f1e003409689270ed6241c10083d1013a1c8c165409b91aa01fc00f80130dde189c04d8645123e03fc492813b001a1df43b18907124e08042378ac311ea094c58f413b8eb21e1496d892703aa217c09d892081ff1404858409b813601fc00680950efa1d8c4928907124e1b4c100846f11de0e4475b83250981026e46a875901fe241c3c9878d124a249c35b91450e0a217c430887b10663d94476846b00fe0d14492871d124a01fc1008501003e004c00c801d07f21af459d8083078a037c47a841f0cae026c11b40ff91aa189c19b8eb701fe24943c2892713fa14143758f45282e32ec330892082e31b7c35d8ad3123103fe23e83c10dde13242638719228a141c3cc886110d21ffc790875111fa1c4c78582890db223d448c841306e1027e26386d90a8901fe04f800d02e201fc44980ff0efa2284096c6cb11de0e4495640ff813e00340b888930ed6229204fc09f02e201fc28287590f1e1e1426e80ff0be219ac13183bd03ae0d9436b828706762294096845d05c2123c1fc89fd0732318c65d92cd05424bc49f3433b8be21324309833f092a09142f742e1902e21ec40d886309ba117413183bd01fe1d6436f868d0cc21ce2143c1d709ba01fc0b8855683af027c03f8785114a098c07f85f109ba027c03f87850eb2117414381d70c661c24447812d0c3610c2143c26301fe1d64143888f05c221fc431861b22d90b8626e845d04c60ef407f85f1013e01fc3c28759025a224430d873922da2b3c348885f081e212444585f7057e2522143c4dd08ba098c07f85f1013e01fc3c78759111e0ef426483fb107e2b3c40d8613092a200436985ef043e3e5a131c09f00fe1e3c45040ff813e01fc3c780ff114107261b286d70d6503fe2238263113e1bac21b80ff09ba027c03f87850eb2132426388a5111e222422e916d2376219c20782e10fda222c1b3870f057e1acc44686d308560a1a07fc43703921bac26e809f00fe1e143ac84c9098e1414180862d0ce23adc393833b111e2274445840f01fd0cee26e82bf06760b8471641c989ba027c03f87850eb205c40e481d7060218cc452888f0cb6115c22c455783921c840eb4437813e01fc3c284dd0dd61b5c26484c706ca1acc38784370e061d64262855710be21ec45286e10e7246b4446455780fe1bac36b84c9098e0d9435984dd077a1d6436f86bb1dc2225a131c09f00fe1e141314447813e01fc3c2861304c7075444f41e38e161b2c85241638aa62b4c2ab409f82c6098c00f801d00260064957817111261404050809f00fe1e0400693bd088e223c07c872100fa078a223c17111261e04006807f00261404050809f088e182445e86cb0b15182603f80130a02028404f84470c660fec308458b82e2224c03f84c9098e3adc71686b307f61c3c4484263802634640b1c171112605c4131800d277a058c03f858b088e1824308ce4b080a27f2304c07f02e2098c00693bd0c1218444fe463391220afc197888c8c230d9c448460982e2098c00693bd00fe0fec4fe8365111d162e0b88263001a4ef403f81d708db3adc4fe443788ba115c482426388da226a0ebc3351115058e03f843702c61b54365856082c7162c0b8843703ae083460d807f0a121414477889b110a22940b182631f26309a0b1c4c9098e1c9c0b186b28b17226c236800c89bb05c4449446d82e21e04449443780fe007c0098019003a4abc9588ad31132157444b41638a12007438781631ff9104636a88ee82e301fc0b884c71446225a203c4c9098e162c35c86eb03aa1b4c78741d5899213140ea860882e3101c03f84c9003e004c2638019003a05c400684110dd21c2c237846d255e10dc3bd86b30d962282236c07f08223be444c846f02e21c2c37484070992131c21b86b30d96157c450443780fe0e4475b8325066612ec21f888a882305c4006807f114a1d8c96588a082e301fc00f8013003200743c9879102e1098e1318410880f01fc00f801300320074444840708ea229421b87930f22184221bc07f001a1d8c4508f130c762252203c8890a0a10dc0ea84070cd510de5608437079a01fc00f878713f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6617286588027144415491a509b1003600685010ca2132404a86d9098e026c785807f0c26003400980bb098a00640e484f10c7218d4315805b0f3e24fc00f809f013a01c446e409f8026187a04ec3370f41007e006801e813701fc00680130176026c3cc4095801a004c05d850700fe132426380190c7218d4315879f0f32072449f86e5012a1b6c1448f0b0e06046404e891311ba22d44998903128e0ee4089835f0ea2115c12e8aee813b01fc00680190c72184c00980bb0eb2027446988d1080203fa04ec6b7001a01fc309801301761d6496c871b10c1025600c81c9156901fe26284ef003101c645388d68027004c0068501013e1942009c00d01fa11bc080809d00261e340ff893f012a007e49a894d0ace22da009c1010026158200ec7411e69004e04e80fd08de01fc00f8013003a07ec35e811b02c601c4086416380fe07ec04e80fd08de1af408d801f1fb5046e009801d14e210f4086410181fa003403f801f02021e2c04a892f07a211bc03f811b14ce058a08cc00d023225320bec2650cdd058e45b856b127503f6262801901fa13ba08cc8f9125d03f608c807f001a00640e482010a02004c00e86510cae17a41a580fd14e2042a08cc01900fe06fc2b0800d0026007408586e70a120d943688fb70e2e10a41e88013003a0964085409b8c6a0062006c01900fe13140be800d0232058a006c00d03ae0d9404d839913f9026e0eb809b08860034390836522e2119c4fe400d83ae00649fc809b15a6072408c807f00260074006810703ee07440e3409b803a026c00c81c900262b4c083409b83ae00640e4810301361e4c3c781d501361e3c0eb807f03ee11140b38365003201fc28084c513fa19541cc85d9175644cc2f5824509e6101c6168c751536121c0688c6083af00640e48013003a2b4c08541d592122b2448941d1887e48da04dc09b00fd046608c8a950821072603f81bf898a05f208cc01900fe131408c817d80ee13c208cc01d0dd21c2c08c8013021505de361860b0f521c720b8d0031c95052e0be8d7c81fb0e6c07e413b85fa04b60159114823701fc46f80ba8233132426381c881ff1adc1de91690dbd026e0fb85ca80d7046404140198032241c04d891d00fe14143c0800d00d61e6c493879d08ba03fc19b832f066a235447688e503e6075415f87210cd623f447a84f50e12075c1d888cb0e72074422d40ff8136247400c89070f020034035879b277a11b2035c019013624744838781001a140426484c700d624943cf80ff0ca20b5c36688d51e160ee447e8401073e2064419849681ff01ac00c809b123a241c3c0800d0f3e140419b88d505ae1942035c0ff1d6e0c9403540ff8032241c04d891d0f0200349de89fc80d7026c48e8019120e1e04006878312461324262836506ce0e441ce8eb711ea23f419b832f066a0fec46a88ed11ca04ec74a81bf043e0acc325863c8033026c48e807f003e004c00c801d00d6027408d846f0f0e003407f836707223adc47e84c109761a1c0f581f502ee3024465814b046d046e493809d00d6026c48e807f0ed200343c889230e5e046c1cd86bd0ade22b208dc06b124e026c48e8769001a1e444918505023604b447686710cca0cb419588d511ca04ec1808721124223d412f916d10be212443d85f70d221b82096c06b013624743b4800d0e5e1e44096411b80d6249c04d891d013a046c0b881d58992131432d86611d2624820b8c769001a1e4426484c70a0a04b43938f4518c504b603f877f11b1046e0358927013624743b4800d0a0a027447686710cca318c4fe409d813a01fa080c345076503fe3c388ef001a1b2c3bd892280d701fc035809d868a04b2035c09b123a03fc03588ed013a140455d82bf0cad027649280950f1611bc04e807e80d7249404a80ff0f1611bc04d891d00fe01ac04ec6bd11b101ae492809501fe1e2c04d891d095e236404e8925012a03fc3c5892308de1314095811d020201ac46a88c511ea0cb412d8e31134a089c1468043023504b6145807e813b249404a80ff0f16026c04e410180fe0d34280807503f63eac06f82f90cad03fe04d85090a0a154c2cf891b01fe2484493891d0b0e01fc282866b0cc239cc2b285bb115a07ec70040ff8aa6140404e81d50c52194204ec5631239026e04d809d124603fc09683bd07860edc48388ad11ea04040358919023a157c48d412d9246249c3b1800d027601fc0968907069a08043c983cd124a1adc38286df10be218443d88331eca23b423584b907f21c72096c923124e1d8c006813b00fe11f43cc817110be21a4424880f1e4204b41fc81d711fa0d9c387826311ea0f1c9668229050f0d0c816426383ae23f44938505081e239415f864b0ce223b448f83010cce2482114c9230276132426386d7078e1c8496686b311ca09141d583a5066a0e0c63041d787f60ff447a872111c904b622e8763091e0cbc19a88ed11ca0afc1f088fc81ff026c04e8923027603fc3ac87850f1a249448386b7077a1b7c43088690ffe3c840eb812d078e0f4c47a88ad082629a20ebc07f064a0d241a188e511da105c539413b89921314309861b1e6e2482096c09b013a248c07f878d120e01fc2648505098a04ec03a812d1e6e3bdc49082650c3619bc476832f0cc63912096c09b00fe04ec03a809d124603fc3c68907077a) (ReplayFast.packedGroup 6 0x14066a78d551ffa17847e1432d8a1a017491a935b107220dc411832d1a023f246c2804522f6413c2958e22898f4cf41d68141270d11b6263805d08b611b42dd82a9106e3a8c8c08d8d184613d64bf8db688db16ec8c0867f1b4a01143e5917b08da39fa26ed35b1995131e263805c8993121c80c44c7898e132426dd35b1a0d132691a883b1e5e3ae422e44c7a6b63402262c31d058903ae29780ea892f14ac7a28ebf0755125633f8e3c891f19fc664447581ba42ea236c189031646dc6e444678bb211961749271214610aa22ecd230cfe341a22dcd4f08b319fc6b644579a9e352475c8cca888f14ac1de405d80ba37a2222c2f10e52195a221c5ad1eb503ae0e3935e801b0034075443f801a290221ec00d20f510de006864281c700340714431801a136a093c00d024d10ae006897c885300343274117801a045a20fc00d24b1106e00691f68823003481b4407801a1cea1f3c00d229d0f8600692d0878700347be43c1801a1c321dec00d1f790ee60068eba876f003474c43ab801a142a010c00d00410d9e3a185c485970f9c18c82c682b70034023852f23ee0c747f4815b05960b862ea866e81a3003414f8033042a450a02ec0d105c201741b38bdf07560ee46e8829f17be184c1789281277217542ec85ed2266059c1e483b68773184c17891d3104a1a0441d82a90b5637f4256835b0e5e1e7c366910a8757034417083ab06cd0ede27786ff24050b8617080d08763119489942e184c614446ed896d037e1a1c7a38f5d03a61edc6bf882b0a5e0ec2144c2fb24fd075e33f8d3e80bb0a2402e80d105c24b8c0eb43b3905a208c28e41d783ae0eae5ef86771bf5075e971805d03ae424c67d42e187560b846ed43b18a2237f44c187430aba4e24335433b8cfe0cea1d5c51119da25b433f8f471eba06fc67d8c8b21a2335a1c6c00d008e085417290351faa1cea144c28901a20e346e8439f8bba0e6e16a8598871b0d9c0658bdf0cee17748e99133105230f46fd87c1241a26845318e4c81a303446a04383906e1764851904e851303441448dd1071a0b341c1438d9ba200b46a08ddb059a14447ad867f0d0e37ec6fe930d13050a260688dd100ba0a221b8c01b01ca4d52144cde306e20a241c1cd410052024c2888f5b1e8e322c6bf42899bc633d41b88ddb1a8219fc7a390090a7e1764329838d07060a221c6c9df008e00c403480e71bf64c3c18e8fe9058e402c0ab915e8707061c1c1807728490e0e7fe818714b10dc616a82cf1a7d0a267fe900681a30d9c01790bb051203441b3c05d19e90a260c28288865b00b4976428992fe376c1448de9065a03721afc5771e690d2e0069035042a3f5418b92110c8625da196cd7f1bc6143417482e11ba20b3c01686570caa143c2ec820f22fe133c1968b9685c3471c170433b8cee377a164d1eb059109ae164847704d50a267d18289056706144eb4289a30201749a88cec816f003401b903524d208544ea80b7016625f4010871504f714ec93a41ff9d3a48120f9c6eb27b5074629780c71e8a21da02fc82d1be620c202ec1ff069609ec30981ff03a237a40f9805d059a0cec81185f1262620b47fb8f991a8101763098025043e016c02e80d7051226c484880250086194c851904f21d21eb402f827706a60d64965937e80bb010c189852f204619c47a285f10c024c4c41688311046021c02f805d04ee04ac1a8868f08de14bc18980690f0e1c2c3d28753067e12943859087249e404a0f9c61303fe074413d8de900b607cc06b828905660b7c01289b12122009402186530fae1eb402f827706a60d6417d8475242a1f1c40593130cc226ec1128a088567002c6a24289801634b20f9c27b03e637ea0ffc1ff03a2087c13d82f30a1a0a2432b86550da617bc2e89023004a37e45528d7e851307441598de883ff37a413d81d105120094179850d0caa17640348c25099e07fc6bf89a1241a37da144cde904f607440128dfb0a1a03846bf828921ed0c063c391c283a30744180834b84f637a41a580e10cee002c6a1434b804e010c6fd8d41069617c4811800b0c3a18547c38feb0a390d2e0219313105a20c441180870a3a41846fc43498e862a2a19fd15714d507466e8830104f637a4309805b03a237ec070833b801635020e8c2ef0bd6428c8a682a10c26074406b800b06a634b49ea90e903c64dfa0e8c1d122990c06286827b05e637a46e88edf05ae031c1808de9004e19542ec84cf104220a4415808713450c066c08027206a43dc17d85d912e90b5e28690da84f737a416b80431a82376c0df896d222648a486287b721be09ec7a342d79bd20b5c01285112076376a16bc2d71bb60b863428df885af49946e842b39bf633ac6fc428d8d0a3812145d1d31fd644da144c5d904db133c3eb882084c737ec12fc67f1bb509662f589d4846f28b40e3928084531c9485a41ff818e21da0f9c0e11bd1075e0658cf119f50756295940283a314bc34f831305de0a8433883510e164f543c38f24839305cc97341c784d218b478c41bf92da485a0b1c6d91fa5046e3b087671419046620f841b1371044e1e38245175504067298e2d0d0e392a07fc77d0e7903f6006826d04e6008205dc6291e31027e0069266813b47fc78c92028137376c0b48db6812b00548f6901480ff18747a14071882605da00fc02310e9)) (q (ReplayFast.packedGroup 6 0x341c71f805f2182497417d85f10cde0b1c8d8866d0a560fbc3a94443870603ac26984db00b909260758e3d01d60e0c22182d51c5a363426984f1059a09242888d0718ba05648658a2913be0b2c1548e3b1c8216ac0c08fed14a5110e97b8d06870703ac2698443008a074c55382d51c5a0e0c04d805d22f62fdc71d4383888603ac0e982d51c5a0b34015826d1c8219ec09e838284db494439785d9188a42dc267826d1042413c2a34383859a38fc31c8e3b241a16cc28e8383055118e655381671f76268481e851d0a7e1764a128652888703ac2218d8d0c723904269805d0a2216ec7ae850b059a0b542ec86608c73134c02e85110b7e19ec7ae82a91c7e0b3416a8839063a38b47fb926d08af026c8f1444381d638f46c680470192110c720867b1eea38fa221d11d005638ec22182cd05aa2ee46568e2d0c724942075c0eb08ae056c6a4445781d6199c01684570f5e3cbc411883b099a0aa40ad8ccb0aba193a22bc15b08ad199e33f84d301d6004c343815b0cce1a2c346cdb11ad20dcc6b7468b82b635b2333c15b1ada4464699466382b634ca075c66701d61a340e940eb8d0e19fc33186670d160b4c1668e2509a6361471386650a5e0c74075832b066619bc3158adc8d1722fc68046678cc619fc28892a305a21a1c7a38f5d0f6e20ac8628d231a4a4e5c2ae8c311a3d198e33f84d30d16198c16682d30d1a199c02e8e271b0a383c18e926d1b6a05a489985d90d0e1992346c2d3059a1a1c1958ea90f8a208c28e85d90cc9199e33182d30cfe1a2c71284050d0e0cac19a83331c4e31046c28e291c1e446c18e84af055e2b6a332ce2924a2383a331c67f0d163894288840509a63d740e990090d0e176433192170f6e20ac33286671c511a2e26992a305a23fdc0e988390d0e1a2c346805d25ea3a0c6d18e85261a39f2346c1d31d0644646d1468b8a220b449518f5d0d0e40243db882b080a134c33185d903a614447ae86650cce16bc88e8da68ccf14447ae85ab0cce011c064852f10aa403405e8f4514fa0abc37b84b52741199e7a385111eba4e5c2ae8c311b4119966d2911d272e39fa331c5bb00b919869288e2c8cbb1c943cc44438a22110a327c5111d7242148f246438042012c191463b8bba2fca31ac027154918ce0628eea8c5b346400882f3130d18a61ed92048c3f060c6be461d9f9e3222067c0cf1dd5184610a89868c1713cc4cc46098a223a6a2fbd2e31b4917463428d8c8a130c249028e9d0cd9141601a817fa25605fc23a4349a3a648342e8415b8692142404784d30a1a41dc034818522c6141434286771c7e056c6c64509811e134c1a4850d20ee01a402e9163008a45ec33b85d10bc23e840bc86851c7638fc6db83730316142472045e18d0a382a2e8c6770d0a474c71d89a11c7d164e33b92e31a45162e7f6857ba6f646221a4c505006a023c28884d30a1a06142c58c8500ba01a42bd8d1905e6031c66e8c210cee1a0497a8da51b4e368432a852b069115ee04784d300d213cc2bd86850cee275c71f458b830a143428284d309e6023c0538045190a017403489cf22f619dc2bd82f30b16348c6e480271866308a2c5c6570caa176436985871a3e37140c5918e8b0f0dcc22387328af7037477582b522ee26622b7c50309fe1d340d585a88acf446c1578cac8ac34a0c9e74547a41a151c7214505806a023c269861318f201a2193c3271695096617a92a084a311ec33840698026094412c805d00d234cc2dd82a90a0a20da2afc017009201cc126425980ba0964932850d008a45ec73e83b906e6371c742818b0a1316fc3e5425980ba14249328da284a3004c034825100ba2a6c12c8d750cfe35449ad9289199d0966009806904a201748e38a9b04b219fc9fd935b199109669ad8cd084a315841288e831a42458c24a4251a38e3bac16b80dc80d3004c12c8069153615842af91c7175e00e410a9269206a0b9412a847104a20f1c12b804f080d154e17a925084b301a42b0825920f2154a2b1c02717e515869ad805c8a13096477580c30a11157e5f0838d199d155e0658d228aa72efc05b8eea84db00b4136450b805a4cbc91a44c9899239042458e2c892f14ac1de84968a0f08840af44d9890e4d4a110c00f232d056641d8f2f0086009c822822080270564288805d0a0e458c0658d6b1a9234cc1568045005a45ec6b485bb246a1f2c0098839106e08840c4818b0be2208c7518d3b099e1334754857b0bb214fc17d94190c7e42e486e92b90d25088641c8837104620ac267822109b1141e0ac805d0a0e3524665802520d6403c6b487ad10564c4c2f8850b1ada14ac811904f1a65142e07087d71a6514269ad8d208a0f01747d1850726b616ec3e5818b139e339a283d35b19b914062808d330a0a45ec41b8d6905520dcc2df8d6e8a03408c2f880130b7e16d46b78bf91ad1137629583c1092d074628682f3018e0744838446d8fae1eb2196cd750cfe35420acc46d0a220174034832d09ba35245ee802d246a16ec41c8837107a208c40487df099a14fc01885051a66011c29785010a0e039c0bd8021267a47b4764831f20160562283c51109ba16ec91a8837101220f43ef8d49005a20e441185051a661404018831d05ce1314163801b17611416022917b209e14ac6b44501808e140440f8fe9213e1cd40c485931ad1) (ReplayFast.packedGroup 6 0x604527468d8bd630ba345c8bf04b9199e68386871a49198e03491e30f763cbc009821f0086467c7c3833304b9193e68386851a4118e69ad85bf0aa6349230ec0ed07cd12561bd818117310dce24a8373212a01a224ac013238e1252304c6771c7912561b984338cee12521e4c5eb24a10dce2198013238e18241b9816700260a7c03484d3079214042f8805c879301a45ef801309a60bbc1e4829f27720dec2f68f6909de1bfc04e460986e601a455380cb1b4917c606a813d27d516e63428e828a0305bc72844d7830228b41bd813d26c910ce00991c70865132e3428a8e886710cc20284d7099613763428e3e89af38f403481d3059a0b4c343832b1d521f14411851d0bb2194c727872f1d09132e00980330d0a31740a2443388663a0c00990d11b4510ce2028433002643442e8443380263694658838c869719dc54d928882b70854066c0e7004101a61a584d3019a0714034815b08650d2e26980cd038a01a40ad834b0a15110e3408d6e86970d2c02280cd02b614021a5c15b1a6603349ad80cd09a60714034815b0696110c0708426886719dc6b64373a5c6004a1a4c2ef0446035414f86970d423d148d493ab0e663112066c34900264b8c06643498692056c06680130a2210146d88bdd1ad20dcc6b78a2926920564665434982b60334269805d0026144420284330bca17ac1a480430c1234cc6b49349145235bc4228503091f482439584dc86930334009815b09a60d2402e443382b6033400990d10865116e2858d6a86932f745ec8348886734d43428d2e8697434400943499a66050c665432d86f606045cc8109003614fc2658a2c82b300cc0a2c2e5069503360ad8d6d028a056419680cd00260a848a6869f0bd6144481a926921aa0bec21986ad1d5218fc3e385f110164972066c0cd0cc50cb60ad867f1a9d056600985eb02b20a849d7801282b3004c8e3815b091d051606684d300ba056c0ac86771a6a11b4013934924320514916856b23210566009815b09a619dc54d8ccf0066056417780d5053e18720acc67f02b1069e387926882b3056c33b8d50819b004c269805d019a069c0ad845a819b0564269805d02b635ac202801302b6432c33b8be51ae214b42dc8681019a0bbc9548d79194629dc8d4415989a6017400981590692471c1a480cb02b60cb21a4c15b19a2056c0098ccf034e123a0acc15b09ae032c221401382b605640098d48851703f451e401380260a2c1a445b982b6110a2a3c2e724d90d261a481590a8d135e0ad867719a10d2626b81590026056c1a48d6d0d021a322b2c5b92555135e0ac815b09ae0564009815b0a171a146a744438cee1a146a9442799a2032c69b41598886109c0ac85112196142c711852b06e6413c2abc837145238a2221c42700261a14269867702b2389c6ab805d0886382c7c88d848887134c213801302b2444c34286771c4e355c02e90cb059a38340918d86884f109c221801302b2184c269850b06120b7c1628e230baa4f0a285c1590026136e33b8e26884f36c42218159084d131668682c1176506760ce8f9c888705642f0801282b30564558801285c30b846c843498cee004a0acc0290026184c269868102b2110c8e985dd10521f045318093059a0d24262850b00b9131609184c48693208490689a1209e0d2474044c589a60bfc06a8cdc888719dc30984d309de10148e985dd10521f045318d23196239442858bff0062412402e4159802619dc0ac43d790762c621a4ce4d09fe28da0acc34902b10e0e06a82fe861f155c6d242ff86120b7c809920506aa175424f84b71d9e19b429587130ea50b867eb8d7a82b3004c342861309a603ac16682ff02b2342466c852f063a0b8426242ff80261a1416a8e2d059a38fc6c6831d0bba49b404dc09b226505663428e3f22321742075c029222102962618c988027056c1c18d6b09b6016c2698383002603ac2888443014a0bfc34584f1134214ac0ac9263209e0aa43d6856b24310bfe0ad85651a65029602d851109a60294236921909e2056415487d710424c12052c65b00b60c9475b815b0a22134c2788d3302b203340d48c070a5a029465182a9061e16ac9bb8a7d173e12c417f83d7237d110e1c1815b0886134c1c1801301d602f43314565864a3adc5ee90d31ad9136e1c184db02b635aa26dc38309b6151e0ad8cca817b0b7c05e44db89a60e0c00980eb02b6135c06a82ad02b6144485c82df05f646a475480b1816235ba26bc0cb1a65110e6d88d68877f0c2485c438387064d6c075832508860e0c12e9217059a002c26980bd00b9097628887b70f7620ac797882524ba404490c903d0a3a09741df85cd0d8a20ba221c02b0a220e0c021805f2692135c15485650aba439a1c1c0eb00162f7c269838300ba038491a88391fee478c9258442870703ac0058bdf09a613c406684db0706485a26dc51109a61edc3dd8ff71056209441c903d055215742b5916713ce255c01d91af1951110e6738d231fae4e3a213cd8501963402212c1c70ca50a66296829905560cfa1eed30f21a50e0e16680bd819a2fb464c8307002e0d5405e80b9095631140ce911e8493104c4e340eb81d609240ad8d4e84db109c21283df07ba1eaa124c0eb1c1600ac07584430492074c16682d51c5a09b407584430492074c1c18e410cf60b5471682cd0a22))) (q (q (ReplayFast.packedGroup 6 0x418a161c0d50bba44cc0b382c30a1107fe17f81d50bf63a2c0ff868b9b1a361488b8da28bf7145c745804d0d1617ec33192171fee20e42658a291d091a2e74587ef0c5a198c34593971cf91a2e28b86851eba16b471d46638abe382c1698e0e83ff01342fd41d583aa0bfc745845a83ab18bc17f86630d1635a40ea82df03fd1a2e2938f4501aa101418482df20264814a018353098e18b400d82191e2a3a2475081a12135198e29385830c5a18e616f92051e2a500a316c0d50c5918be06a84ab0a1118b625b85088bf700c409e849d042d142618482df06a90bfe17f83bf8086395217fc0431c2a010c17f83bf1ab6010c2848e3105a24e5c3438e5b03a23982284c4050086157c90b87b71fee3a8c41c8d950a2e4e5c51490091eba396c73085d90b5614ac355874305f619ac90585fb091f06243968985091d0efe02182ff077e38bc7098d59222e395a1dfc04305fe142470a80431cba445c71842ff81aa0bfc06a83be8c3f39043428e648abf0b542af45999e3219b22c3c6851b2d15ce3428e088abf0b4471645198d0a38b2284cd5d0d0a3532269c29f0066157c9f6435786221d142508356898f0c4424f835486df14ac1b783aa85574054076802083a717742cc41d18e5e291a0bfc2f51759010e021818503a6010c0bf83251d6e458c0e889cf0a11074e021817f09a6405c0ba8424808705fc97180130086358a075c6151c35010e0bf81d301d6184c17883251d6e004c2b984c7062614bc81180cb03e619c430082ab0ae6010a1a3c0a700150aae3a6829924a60cfa02fc52f062619c41788bed068e4fdc78a40438026386c68b805f0085074e0e980130ae603ac309850902fe0c9475b84c7055612ce0d982df22e50aae18482df21ba07cc90280170432207c7f48f1520160aac259404382fe004c7348d171b3614640219057204515ce05380eb0c26002c0bf45678b6e4b5a284c17f09a6109618482df0a12481474e940314ae109485144c7801634c2212d2e1038e0d4204cc0371dd62f3c04c806707850e0e10a82e50a1e194a1a3c52f063a207c173866f2362297c21242b583220d1a159c2f5092a006c5e5421781ce05cc887417f8026085c6b18035056605fc00982b31b3603ac2868c9120ee37bc4bf84651b7e178c2f48c23092e1f1c9d88e68842f004c71b80eb042e366c15a8d1700460e0c70d85eb206a30bc17d8e4b05a644521c1c013056a431468b42b58026325464881591c364a8c3db882b056a3bc473442b5992232540ac8e1b05a214ac4404217802638dc10b8d1721a2431470d421780263254648821702b2386a10bc01301d6324464a85671bde38dc16892a30f6e1ef440487dd063a4cec0c482171b7e151c84f8e4b1cd216c49528fc2842f03ac297831d0cde180440f933b08f6004c6488c950ace37bc02387e70ae63d1c734853f067e167442381410c5e21020a9cf3508c903ae0a9801301d6345c0218e6b0c5a436470d4153802603ac15a8e37042e358c053850d006a06141799101135e195432b8def139e059c36985871b7e131c734818b0aea054c3e240eb80260ad471b91631ac618b470d802901d636fc0658d9b09a644ec1c140eb80260ad471b91631ac639ac3168e1b0c3e03aa316c013056a4b8c71b4383870637ba30aca630c29187e16a86159fae392a263c045002644f46118dc081a7143480b80d302ea18b20c1c183202d08de2ea82368933187c06e9128856b0c9400984d309de39ac24c8e1b222e09fc2ee81d3098e392c16782e9135a2b5c59882b500ea3c046158a14898f004c73584991c36445c0c281d2893312640098e6b192a324430a81d3005640d417d831b062e3aa488a87c50f8e0b4c7fb88231e5e392c048903d1fea059c29f84c71a2d18a60ba861089330bdc28686571f423ecc7ec831b093118560098e6b0026366c10b801321a2445c70d45f785ea0dec800459390ae3eb2288ca3906622ddc3af8b7888db47842c0869d0bdd117678a926887931c2c3c28732876703340c3425d8f0a470a10bc21704b90dce03f8b0e842f0acc0e94051842e00e4028864704a6107c07a80f70af5054e3e8862902a509760098d9a83a7004c6b1414787220e7415c941080ff0e8478c880480d314bc818841a802709741b980a700d21444009800b00fe40444b187ad0c2a1e5a03fc06900fe007e31183b2802701a45538167008a004c0a3801f0072074c71f811518ca11b4166882320223e9413b90ec83a701a4009867f03a60b4c6178e50803f01a40a38aa702ce01140098039022a0b34851801f209e09dc3d6882112a90dce12e80a706e601a400983c90b26002a1e4c069154e059c01583730026341c81a82e505f6445475482d30f8a36cc685425d84ba01a400983c9001619dc2fb43c9a04a004a154c209041a25ec1aa425d88ba0f2415480690026087c26981470c7238b46c6816f02da01746db90cd24e20b347cc911304b918e60348013043e1a1445f867f05a639448688d9088bb0dcc22e8012879301a48f183730026087c1e4845d99ba434422e43c9a33e198c34542a98552059c1b98069002600ac17a8a071052021c6c9864f0792199a0a3c04300d2004c2ec85eb0a3a2084414882b0f82021c4d18f99028e3e1a154c37309a601a4009885b23c644cc29f8ff70bb220e4154863900ba) (ReplayFast.packedGroup 6 0x17fc17d866b242a1d0c05841a1807a145c76387ad1d4602bc17d86ab0885067602f81a10c26067402f850b0b06014c7c583d71a81067602f819d03432ed46b5419d9ad2002402f898d1ad22fe422141718b3a21ca035c0df0b8e266a02fc357008601ac0048d1100be38c41428e5b25461eec79782d104fa3f2c86f805d00763dda02fd39d0a5e101418990230ce2017c72d8bf90e9a39843408e5d0c020a6419f809b0966109202fc029080a160c289805f1f323d743dd85b5104a017484b83dd1cb9017e16a805f1c8d026e178925280d70024021806b1ab64a8c3dd8f2f1a222e746ca406b8012010c6ad8d111b2a38747184009801246040358e1b02e20024035809b033a3a2c88b8e6a833b032c71b417180d6358a04dc3bf00d701ac004809b02e23a2c4034171808601ac70a409b8196382a035c009230200240358171033a06840148e8b0196026c95187bb1fee209441c9097037e1a1c9868e84837f4bd473e409b8136177471e409b838a026a0d0c19d005205c474580090196068488e8ddb25461eec41290971bf106860ce8029001205c40d092a305a21eec41290971d1644649cb8dfe834300240b88e8b019644646ee923d1bbd06760b88e8b0012032c22d41718012010c0ce81710d0e4c34730419d834201741ab8043033a0b4472d851305fd06760ce800883434464004406b8012427c035800903423a2c0df8e7d1ad6144c2b941bf805a425c412883b0d0a032c9ae41a180d60024021819d06ae4a8c3de87dd063a4cec2a381891cb6391c2da81dc833b010c0b8c0cb1c6101ae004819d00ba3a2c0658d411bf200b484b88290f8206fc6ed400983a201ac74581a103fe0a5c8b1802f1b36386c7358e3704fe0b840b88dbf0316061472582cf00110b864bf829682e3059c6be81708013474c9c68821000e002475187cf256d0a5e0ff81d100d63a2c14b8e1b1ac639ac6df85dd1d810a5e0e8806b1d16386c6b18e6b222e474c71b88290f8218520ffc1d1034237ba0e8c1ff00d63a2c6d181d103fe458c2e841ff83a2458c0358e8b03420b8414b81ff1c7a371c0c585bb264e20f40c287df1dde3f0c72741ff80d63a2c14b82e103a214341dc8e7d0b6a48b417081d10a1a0ee40358e8b052e39f42da90290a4e20dc751880903fd0a5e17081d122c61a1428b85bb052e382a170c06b1d1606846fc81d122c606843428dda83ff145c2b881910b22482a0e8c06b1d1607440ff83ef1b0a368c2ee9117226636340b7816905c10fbe0e88d3283ff07440d08d7e83a301ac745851703a20fbc2ae850903fe38942dd856483ff145c0ff9415264e0b3441c8ff723c6492c0b38db523d20ee22aec1d10a2e01ac74583d70aba389473e85738b6a15965ef8f5d05a238f22aec06b1d1607441eb83ef0a2e01ac74581a10b8a45bc9168f5d10720b347fb882323c6492c28e903d23a6059c2ec853f1b6a00c4073925123da041c71487010de201dc2b243ef83a2145c0358e8b0a120fbc7128e4f05aa50521f7c3ef265114266a481ff1ad5131e1f7883925ea3934711816f073d0fbe7fb882323c6474c0b78e0e87af35246b58d69005a18ea184c0310199074628b806b1d16068418481d11ba237e40168685212e376c4128681107637f429884ad0e5e1d0c2d5879a87372c54780879883a337446fc8de303a23502184c1a100d63a2c6e88df9247a37da161c82507ad01ae03583be83e7070495f406b808636540d0805d00d6143420282c3008611942ec85e90bc6125c0f98e17000300045f941f380ba010c72d802d17e501ae0218d95008606841618e150a2e010c02e835700d638c416882fe80d7101418482df240a0ab40f990dd06a2005c008821908d20e6c9fb83ef085e12943f38653216e31141d68f351d9e18e42a6862b00d616821cdc2df240a0ab4184835108d24374008801700ba010c21283f5073614ac62f8ecf1286491c041924f0c56421c329439b8736123e16a8e46873745bc52543578086356a17fd4151ab50b0e1df804305fe3894161857285ff0b0c02182ff0b0e362a17fc2c30342017402182ff1c6a0d5c6ae850d05d20e6c62186871cc90e6e02e80430b7638d464384051c920b3c24386871cca0dbc2e28e63164a06447f18acc86af16ec28b899c83bb121c0ee42ff8586010c3428e3085870c2416f920521ba175410e8ecf0cda14ac62290a31e2a1cac2f74297805a486c84b4231805231bc118853f1fc107fe2dd86a4834342f40d041d18bba0b5480441a18342074417f862f1ac6386c74581ff1cd506860e882ff1d160b0c14b83251d6e149c7a280d506120b7c90294031d9e18e486e8353098e3a7430381a100363a24750909a8587074417f8e8b0c5a0a5e6b18e6b1c3607fe88b8e3683ab069484d41d183fe075417f862f1d160a5c7128e3d05a24e5c3438e7d03a23a1214bc02b0bc21a1484b8825099620ec0e88b191c7507fe0ea82ff1d1607fc14b868b17be36146bd8d910bba05b41cd42979d160a5c28b84050a4e198c90b87b70f763fdc751882510720b0c9cb8a2920123d7473e8e850bb216ac355874305f619ac9058605091d0b0e0158685212e382a14bcbdf0a4e3d1406a802b0a2e1014745804d006204f47f7849d052e0b0c7078db502da024442d8ff7107248b451485ab0ad61574714835712b2)) (q (ReplayFast.packedGroup 6 0x1acc4a8897312be25743a586230ce211ac4b487d3039a377a236c36507720e0a1ebc3d71c95111e004842506ca149c7a28159001210941bc83650a4e3d1422380e508b70eb427c8056888f10941b2800906f2149c7a2913f0072008410a800882fb1b240be82b882ef4db4338406f92ca259c4bc896900de1c1c0bb444388f611dc3384425801200e41ee924c881b0fbc729417d9d3e05f21f7cd6f02da372a1eec2e500110f5e9f48d62878f002c6b2425184a23cac2d7827e84a3194c843900082e3149c188817104a23daa1dfc35906a20eee18980d6877330340af43b582c60b0a1b7ceb302510db632483c11e550d5e01c83251d6e06f408284f900ae3fb218ec1f503ee2f32180c3110ce21d1479142e180724d2c17041bd8072005400d80e514ee09341bc83ad281640ba0b8c00905de05c40de829f01ad0bfe1d6913f16d613948aa84f885c300e45cc91d5049e043414f8f03058713e427241bf837e2c8c2cb8b5708062d7a15fceb31f8d0ade54e8a59082e2a42158cba9081a163c3b78b7885070a7489f83b684ff09fc1418b5d081e2dca141c41d082e2d5213fcb1d1682104c59241bd862206f20ffd24f209a3ea20dfc47d16a62c8a0dec67108de0d420ccd3c707cd05c6188867108de0d520a9ca7b227e3f1a075d2e3001102861898f6b0a4e19c400482ef0246032c0b8803908f60bbc0de843d023e08ec119865306020d4202fc1991bf9002602f818500be002407582e901420a0c02f818500be06fc79e8152837f017c0c2805f037e07fa0e4c03d0a4242cc3e180ae837f017c0c2805f064a3adc286852705e6195c1e08655205206fc13f846c82a7054c0e4429789f2138a142c4f91f8d06fe286852b0756111c1798f45037d0a0e212827f80be08be17981788393143481485270bfe072433580171d3a47ba0a9c50d205215f42bf85271e8a054a0ffc0eb00121412050c0350a1a3dcc57a80a0837f0dbc0df41c98a4e17fc33584eb0e22166a0dfc6551e5642da0bcc03502f23dca075c9d700bf03ac02f8e1a81d703ac02f83be81d7017c6b181bf01d6017c00493a303920b4471b41c98052149c2ff866b1f1e0bec309865b01261eec7978e371a2e0724837803b09d507261fc80291a2e024c3df87bb0ff61f947978e3704fa41bc0318f7b0672001c01f804107761f8c11586c710061ffc42986890eb2120c2468ed30f4630741fc80291a2e024c3df87bb0ff61f947978f8700c2001c09587e304560ed471b833908fa1b1c0c08803040e214c2ca86890eb2170a0dfc05f1c9603ac2ff8f8f0c26002402181bf0392036471b81ff04fa345a108cc0d205107fe53187bf0ff60b5417d865b062e0ce4244868910a221340ff899f136a0ac41e382bf13920fec4e941ff8bf217d410885cd0fc507269d180ea834306844d341bf976a03aa0d0c9a907f626aa075c05f1ac6002402f8d1701d6017c73591cf10521f049518e3681d7017c07581a121de366a0d0c05f001603ae0298f8b1cd617748e7882922661f040758b331bdd02c60138c3280cb06440b7856680bf002402f8d0100be010c70a8d49004606846c280b100ca382c3428e251f1e0bec35887c50f8e3fdc7978f99066642ca032c0431c2a00247118d85007a008c293800b00ca45ec3098c33059a37443588ae924560bec0c48db50ce219bc30381bf1e2a07220dfc745096e0d4413b915312c6059c2ec81bf04ba194a058c05f0342361428b80431c2a149c0588e0b0d0a38947c785ff05f619ac35887431d46155a058c05f0342361401e8d490046002c61986b105f61aac05841a180be010c70a81a11a9207fc5da88071c1507fe2c180530046149c1898a3f1f163dac3388e251ba2062439a8df10b6a4bd413f8db5107215c441184cf098e33bc2ec835b1e29068602f80431c2a0024711898d00be388c0218e151a9200240ff8bf901631a047144065807a48a431190de80bf002402f80b100ca08bc68f81a10c2600a429385dd212e20a441287c110764a8c3408d071a4a0a0c66e809325ea48b48998a63059a33d42d581671a1612ac3978ecf27ca46743cf860707960ada141c0531f162fcc67a422f8342184c3278c5f0d0234920d0c22f1a3e34840d082851a0d08be2938d210bfe19ac3a18667034328fc005406580ca08bc0d0427f8a2621ac298422f8586473a0d0c0650162017c13f803d045e43840d0427f80ca02c402f822f04fe0a146c6427f80be02c4032822f176a0a1471e422f8a26160c01485270016014c1898a3f1f163dac3388df908f616d45f98f5d0bb20b3416a865314be393a032c0b100be0194877803d21c2029c00581a19c7a3e3c17d81a080cb02c402f800900ca08bc141827f0ba10a0e3428e3a845f002402f822f016109fe02f8009131908be0328527045e26346c68da30bfe19ac3a186871b4d08be6d08bb51cf901960ff82830052473c2ee90d9104e27dc899800700761f9416682d5045e0db434081670a4e09fc0328c5f1b4d01961898f8b17f23dac6fe81b300c909fe6d08e4d1d02500c16584ad14be114a0ffc52700160c4c51f8f6b0ce205c473e41d1a566170a0dfc20723e60d420d0c6b112d62ab20cec76f13fd02c602f8009199606746998517007a02c46b486351ad63e3c17d92151d4644ba058c03d0a2e149c0d08d6b1f1e) (q (ReplayFast.packedGroup 6 0xdec17a85270e6219245e582e10036066203bc5271e8a0154004837b05ea108c32984530bda01dc2b9800e80ef015400482f506f6114c2288469084600e42938357094a02840dd82fe80df0dec01c852725e6039c0bd9419182a45ac82a84f906c2047c7818a4302a640ac92481c080ab01bc02a80091dd63bfc28682f7220e195c293804d080640a41e0815924ea08ec1ff853700ee3f1a02ac00900de0bdc28690291f4201540ba820b1fb10156004815b00de3bac02a809901ba1434004908b20520bdc2938657078249d429b887280ab00240ad85ed00de14342eb8527064a488c75b8f4507821acc79580e900aa0de41f38301227d015600485ed0a1a149c91183c1064a3adc2eb8f450d6640a429b82c30a4e3d1401b82f71dd6005c02a824d14ee0d0c3a2867082b7119403741598a4e013420180331b9e008413d902881f700cc7d6406f80de07fc07d800902b603ac293804d08062aac1088fef048237340ac4211806612e47d58c6883ff01bc00481ff01f6149c037800902b617b40758aab0d7a08140fa83d2840b00cc55040fb81f601bc00481ff809a149c201820481f70024037804d0422175c0ad85ed076a08e47b480fb030e3fbc11a850f076a01bc02682110012056c11c852708060e0207dc527009a100c019830901ce373c11a83f300fa03ec0ff42398066090411c8fef07650ed610883f502e600241ee815b076a192430843ff806603a4207810a876b01bc1ee8527009a100c1da43f5801203ac1e9d0d101b50db62f685d7092d0846004815b00de149c026840304220b941b683b580120e0601986571efe05121b3ca551c950846004806f0066056c2f685d71542289c09e82bf0c96084215fc79f06ce1e62108c6490c22149c02684031b9e0842128cd3d0815003e007819884171c5463b41998072043427c8b9900ae3bdc1268017057d04662a7812880df002403783dd0a4e03ac08c8039028e15cc0cc80f581ea003a0ccc3dd01d6002401c81470232149c5558f4502b6066400480eb0a4e04641ee8039028e15cc7d64119898e0f7403785271e8a00240ad80eb0072051c08c8567020603d407c800906f2149c7a2815b0bda175c32b90b707ce44fc402844307e613840c3856f21e2082c93a92bb0e961e642e141638666266208cc3dd01d6002401c81470a4e3d140ad856707ba03ac0048039028e131c037815b0a4e0e040df8557023205cc74e90351f5a11c40be83d50f32104c52e8a9b0996359a08cc3dd070206fc85b80eb001200e40a3806f0a4e3d140ad85ed0bae061c073815702320fcc1fa8fad02fa0f4c08581630b961684128438187ba03ac0048039028e056c2f68527020206842b28119801200e40a385d70a4e039c1f990351f5a05f41ea83d30f32042c3a1866909f22e6a08bc1170232272c21089a6822f25944b0841d12f1003e007931080df0f742938f4502b603ac0048039028e01bc1bc8117155644fc1f3903501ca484208bc00902b601bc12283dd01d600e40a38381098e045c75683b508020ffc20a840913990ffe4d483ff135510064b3896107fa25a208bc15b001201bc11d824506f20f740758039028e0e0426385271e8a100474e903504e211c49088437227e039408b8b6b025110061da8d3d12ce25a42008978876b392c716855d0fa501be1ee80eb001200e40a385271e8a056c2eb806f0ae6093400b93d91dc20ed22b9c9c1079a05f2037c00902b60f740758039028e149c7a2806f0acf1924917443f81d20434207c535087d01be1ee80eb098e01bc08084190aae25a4207896480df03ac1ee84c70012056c01c81470702149c10f875900de159674e90351f5a19ac3cc84710d920f5474f406f94aa01ba1c0c0390a4e3d142f685d7181a0e04073916b20aa158410a9035087a48441bc8b990b4e3eb2037c06f1c9638b42aec6850405104e209877d0ed6283a2abc9ab276626e220bc96912f2105c4b041a1a4d200220bbc1770341054e02b81528a43212c934450b8012142601990e28a0b16cc2658e7c89c70b9432943218a4e110c19044c7801203ac259d0d101b112b62568ba10efa2dca256c7770eea1dbc5b8448d8eba1dd45ba4489953a173c548411b9422046c5dd89e0881b0adc2068a39084210545b64483a1a2002213fc42504fd11f62bc934e88f727bc3ad89f288ef170c104446d8072039c82a93ce884b1dcc3b28ba10ec22dc2201c6ed194d09fe13f8e52877300e4871406b8b8e037c03589dd066226ca1c0c0e707710d9632e90b50f31056e0ad80090a4e3d14212820586ca05620bbc177080648c20bbc9c3081e27320adc1770a4e03ac00485d7040a056c212838101ea0fcc1c1441393c21d8c4f243f388863d141f9816482b7002407582050a4e3d142128379227e0e0c01c815a84a70e54109817d04a508161ce820484373cfc10d84010826270a223c79f0e7e42d212ac21505ca0952102c39105722fc20bbc5271e8a0024212836502b205da101cd6b1b76393a0e6c85b1ad505de223852708860c84004842506f20e041b28f4501d6175c0e680d9040a03a407886b3040605dc5718650840b00242eb842506ca149c7a2844708860e041dc8383001105de10282030f260f240bb41cd81d6111c4e0852708860024212838106ca3d142eb80df08da039c07480f11ffa) (ReplayFast.packedGroup 6 0x5fe22581bf1c8d056606c89f113de1dbc0a3c61f1cb101a6075800900d201ae28682f70cad01a600485ed0d82215c0078f1b09e6010c03582f50c9a01a4050c0d913e2276c1248e4680d700242f686c110ae003c0218c4515163c5403580a082330024177800f068a134a050c44b1c8d01be093855a80db002c6ae406b90ae1b040df400f8012003c0358e110a4e17fc335870b100a3d142f585d700da0cf43a182570c7e43cc36587f512e21aca036c5270bfe20143358f450bd63e3c2eb91c304ba1c7c3c3937f088e0a9412b854f14d901ae007800900ab0b9492d400f8012149c02a800f00d6154c10880a100da01bc12c829f028d01b600485530b9600cc17a8ffb0a4e013420185d702321d340ff806d0d66152c94e406d85ea0df4398844b08e601b208cc00902320a8c01982f51ff60654293804d0806175c1d686530e621ca40e686b28233096400440a18422002402a806b0aa6028412c845520690286004805500d6154c108805f0b8e003c0ac8119074602840bf89ff033a01ec97d85550a6607020cec00900aa01ac2a9821100be171c0078119014227a40bfc00905ea01e403a804d00121954190850d228104660ac800900aa01ac2a982110b8e003c01982f51ff6149c02684030bae028414f933702fe30d497284e500f6194c398872914be1acc0768119087a08cc938853d0a7e2f341028e4102ce06720bfc00900660bd47fd8527009a100c99b85d700f23f1c2a7817e84230024007805500d6135a0ffc72907d611f20e0c9ff12b615b44fa419993ba1df44ff4159801e0024019805500d6154c0a2c85704a901ae0a28009001e01ac02a82f52566149c0ac80a1053e0a8c0a3caab0981017e02f81c1028e39a20acc05500d6003c0508009046a056400482f503310736076886c82b31ca40ac4199848a08d422590290e2a05620a2c00900aa0bd4035800f0cae1ca40a2823502b1056e19a8e40828b01540048057001d01ae004800f006601347bf85270806051202bc13d153d003e035800900aa003c07584f900ae056a0bfcf450ca61cc4437415b85720962035c00900aa003c2a9806b0b96002402a800f01d60e540bf8ef70565003e27c800900aa003c075819902b6149c52181cc8333002403580eb001e0154293864902b63d140ff8aab0422066411c421180aa01ac25384a90b9507fe2938f4500120154075815b0c92140c035800f03fe06641088239a27e0b0a108c4430e9a16a20ccc5271e8a00242ca854b033219c493a847108f907fe004805501d60e5432481ff04220afc7b39318842307fc2e5806a8417082c3bb877d1419082e4f0876f13c507fe02a864900120bd41ba81d18302114a035c00900aa0bd403586550012015403580eb001e056c1b68008839b40a40bec577150501be1e6817e80d703ac004805505ea01ac0ad800f1f2a140c2eb85270ca61cc439486b30a961684221806f02fa0962037c00f0a4e3e54004805501d6056c03582f50ca61cc42eb87290d66152c03741998aa2116a0b8c8571dca093a037c37523aa0b0a035c0550012003c075815b00d63e543a492750a96149c81a8669052d01ae7ca85030a4e167c2a58a48802b10bc934400f80de01ac004805505ea0054959852702b6003c32c8729087616340b8824e801f002402a82f5002a4acc03585ed00de056c293819920521abc1bd800f02e30f340b8419980d60154004842d24d101be035800900aa00542eb8527064a111486392231d6e3d142f68039088210ec21f86b280d701ac004805505ea00540e8406b802a002402a82f50caa03ac004805505ea005495981cd00de149c2f681ff04161ca401c8581206214ec29b85350c0e01ac439849880d739041bd81990216060477b806b00bf017c737420b8012015417a80150cad07fe00a9028839b002492f805482b70bd41b48391073a0ae4940406f8012015417a80150caa03ac004805505ea00549598527039a40a481890d100dd051e2db8dee80df002401c82f5093201bc42b819f1f5901be06c8413238619a44e081471c7a056c03741cd801203ac02a82f5030a0dec229818101be13e44f889e90ef2276a0e0c5bf0b6637da0dec8571e9e093a0cece6f0d0a07320baca39084a0b8c0ad851106621d943b88b7a82e3270436482b91d3e0994339415382a6263a0adce3b0b6638da0a3c9970666263a08fcddb0b6a38ea08ec077023d02664ee876b140501de3bd8769141d01be4ff86271335005602a8077030200241bd803905ea175c2938f45002a1cc4394864904b23fec8ea86b3050a14cc76d85f6802b13e4004805505ea194c2938f4500ee0604281806f06f600e402b8099028e005455585732502005c272815b249e0f3c08e83ac82b7149c004805505ea140c03780770302194c04c8039028e00542b99281002e13942f68eb282a70ccc1958990823f0674500401580aa01dc0c080090a0601bc17a86530132015c1bd8527089602843648f671dee047c00a80e91fc9047e0048527076e17143cf8f150cd6138450c40a180aa4c64004409980ae00242f685271e8a00e428682f5064a05c475b81bd05064a0400b84e5013212940a983ad023a0dbc22f409985d60eec1ac40778012015417a837b01321144281806f0072175c293865300ee17b4138905501d23c2a04cc0550012))))) (q (q (q (ReplayFast.packedGroup 6 0x186c4f64019801e0024024852b01da002403f801900122a6403fc00909c600240b2807f0092003c0bf864d0dd21d343a49275010a03ec0428033047610c4277806e82cb00240b2801902ca06840244165801205f40de800f09ee01fc3f980490a56010c0b291ff032906f6177865282fb143400784f700fe1fcc02181bd02fa051c06f89f10ede27ba0bec1bd02fa0024024800f02fe1d2437492750a5601fc0b2874d0a0613dc3f9804303820e540e6c09d032907060d4852b143a29ac10087f1063d06f60be8009001e012403f817f0e9a193409190231e320e5411b84bc82fb0024971817c834300242f385ed092d05f6004800f00fe012402185e70bda13cc360817d02b105962b982ef06820a4487f865280ff0124295800f001201fc076c7431516138a03fc00909c6003c277800921a200242f685e702ca0124295800f1e8a2a2c03f874924ea05f404280ec82fb143424b40ed81da0124295800f00fe3d14004816502fa036c172808082fb0024007804305de0d441868ed50253027403640ed801201242958f45001e2a2c3a4927500fe05940be82a305264cdc7a990151d421534076812882fb003c0b28009009214ac7a2817d034219341d541a18a563d14545874924ea05f403f80fb01020de4019901524020f9c0fe81e70a7216820cec05d1bcd0656732817580ea38d20b2c00921a2003c27981650012003c024852b008605d430b865305de08fc11e89c102b2094c7b3417582ca002400780430482067c32b850d25c605620b2c009001e010c0b286170ca60bbc0414165801217b42f3804902ca193424b4165801205942c986570a1a003c021815900da0d44186809c82cb00e400441618c8e456a08dc13d240102861d0846f08d61662024c00905ca0122041c0d913d6276c4cc8623066e38d2024c049001e00243298657188a05fc7a2807f0e7e49d407580a1006602140b08083023612e41e28fac823705fc39f9275010a12d408d80fa8107002402486530cae31147a2800f00fe05fc39f9275014202140b284ef0105059600480490ca6195c6228f45001e01fc0bf873f24ea028404280431cba03ec0a2879f09de00cc040809d03fa0e549004161801201243298657188a3d14007807f02fe1cfc93a80a102c2021601982a3046a0aac99b40838012028401980eb009231147a28653001e195c03f850d0102036c0238083057e00242f68a26810300cc04080852029058600480a1006601246228f450ca6003c32b817f0e7e49d403f8fad04760dd480a802101da0eb418b9034817744cc6a640a181d6003c02486530cae05fc6228009008613cc72e80a10f1615cc0b240a182ea003c0758653001213cc32b850d014209140ba8043001e03ac0248653001239742798c451e8a195c0bf873f24ea14340b28c451e8a194c004800f0142092c1e5816101d219bc07e80ba8143003c004804321a202820bac043001e03ac02486531cba13cc32b817f0a1a31140ba878b0ae612bc06f8a6e82eb003c27980eb0cae143432985d9008605d406f89db135a0cd47178e331a0a158c6eb4175809229840044165a40619a481a41618cd22a0406c80b30c3a0c7a0a2c3cb023703a480a83e6813f13cc03680d714dd01d634186871cad0126004806b009101a671793411a99012600490d1009201a40758009013e1174004803300ea148412a40758086003c0048033028e01d408d409f8012117404f40f38a0a395204fc0430012003c07580690092036c0a38033013e0804871807904aa215c0ba409f80d20024019804900ea170c2d7842480eb0514004404980121174021800f01d6012476a814709de0582039c9b713721d6c4dd404980121174024406f8066480404183c51f99012600784ef001e002407580431daa01bc241804880df0bd412081471cba0ac44c9809c809303ac06d8009001e01a476a85ed0066010c024824500ea01bc0fa8aa080df07447238147083203cc0fb84888093010c007800901d6036c64080691daa17b42f38033032a01bc0fa81eb040207ec1e2884b0442020c9008165009201cc24d82ed028e0f5c46085b3013d01be021800f001203ac06d8c8100d23b542f685e7033a391c0a3806f01e630340f681f703fa141a0cec00900d203ac76a80db032a08ec94041958066093400b808303f607c4229817082ff13fc5454069801e13cc0348f15034105d62d7809e80d305d4034800f01d6010c0b0814682e3170c2d7827e80d3003c27b8857001201a400780eb008605d40b88f15032a0bd47ab821b02fd05c60ba800900d2003c075821f0cb606741e886c10d6a1a6c0b882f51dd2264c9b6860d13d6182c4df825b0c3227b20cec1750012215c10f807193e2271c4f989db0e0a1d84038419590ae06f4127869913821d4a0bfce490a32392a0bac0eb001201a430b84b280d30024035806881e703cc04f87650ed9058623d89f0813f2e345c5875b171101be20681f702e901a6021800f01d6002472e806909e60564297807f1516027c326806f0ae602744c9900d01be299c54f406f801e311403f8a8b0ea61aa478a90b7008603ac00484f300d205642f385d900de40343069303020206fc12292031aba344c71a82d3245101be279815901be05fc11d824b187e391c037816101f207dc50c416182c20adc1eb84cb0405) (ReplayFast.packedGroup 6 0x1c94397807900fe0204277806e813b314c3428c7c8103010c0078e5c80ff003c277800f006e010c1c3801900121c9437392750072192c395807f07261bfa03fc6e7028a093437f80171f1901e67d08eeb0c92192c034c62901b9016600490d1001e01640e38009048a00dc02183870032192c07587250e5e32047238f0100be02143a2879d0cda11c40bb8a5503ee036a02fc0d900bd016600784ef0086003c1c38019006e002472e80390e4a01bc021800f070e006401b80090e4a320493a80590f0601a401c864b070e05147d6406987423c6418d866c80b3003c01b800900860e1c00c80390c96176407587250e5e13cc72e80590a5e01bc3c18a8a80b313cc06c80751c8e276c0b18415017500de021800f070e00640048037097e01642868eeb1f4211040fa8f4922c6431c1a684f30bb2028403484bd00fe0e5404e407589e603644d6406f95120274901927501d203f202cc483006e010c00783870032002402c806f00f200cc034807500d2142203cc043001e01bc02c852b070e006401b84bf001213cc06c814713de01a44f580790ae6266203cc62502e901be02c852b006e010c0078387003200241778aab1e8a01bc019829f06920464561866f0baa0932037c0590086003c1c38019006e12fc00484f300da01a48ff834d102901a62f385ed0c92125a02cc043001e0e1c00c8009006e0164034803300de03fc0218009001e01641c38019006e01a403780330876095203ac3cd00ea0bd47aa838b08de01e4336407584aa428c21d8aab097501be0218009001e0e1c00c803700b201a40508c8100de0f340428729097501be021800f070e006401b80a100b23204325800900d213bc0408a6700dd01a625f84f301b227bc02f89eb00d2182c00a8ee880d3189472e405f89e6397402481c714dd016601b8043001e0e1c00c800905de016414f834900be428c1278aab1585017e004829f00660bbc01b8043001e0e1c00c85d90142470c561824d0baa19b40be811880b3002417780370086003c1c3801909e601b402c90a300d22aac1a093c880b300dc021800f070e006405091c300b2071c1a0866c80b3003c0218387003200dc00480390bda01b427982ef097e027c04e920309560e9c1098273061a0a2c399824d12a603c435480f7244d00de02f80750a1a14ac021800f070e00641de8009006e01647d0858904a901d600490d100120b9403a40799e6e1a6c353873280eb003c27780590012003c03a80ed024600cc12a8043070e006402f80f300f2002411986d724e214ac7a28043001e00cc1c380db00ce3d4c01081210b4216a454383c88247002402c850901d903ce42b8f1316fd03b603a80590086003c1c3801900124344076407980f2276a076c4f301b2276c0418f1300f327bc40a80ec80eb0164021800f00120bbc03a80cb053e4b2412785d510ae28ec036407580be14ac7a2800905de010c007838700ea048c1899023077e09a4307829d067d01d600784f300120bbc02c8043070e006403680691e2625bc79b869b0d4e08dc3994069849e215c8ff405f8012017c02c910680bf010c007805f00f20b340a380f300ea01a203cc00921a201e207fd26913b2095203cc05f00f20164021800f070e006400490a301fe00cc149825502521b5c39986a70e1618343354129801201e41198043001e0e1c543801881ff3c4c27989c101b2470c40a817e80bf010c0078387003201e4789805900120c94177829f214613cc09481230626171c02f8b4d0ce22cbc5c48b8516d23c5407f83fd16c104a6007807900120a7c279805900860e1c00c8f1300da170c2d78b890c422e1208dc329064e2baa03cc00921a2002402c910700f2010c0078509010713cc041407980b2010c00783870032002417790c706a2428c12790ed1f9e143418883131e8a215c8e180790cd60efc019828a80b3010c0078387003200242f385ed0c92125c02c4079801e0024021835104460c34279812880b3010c00783870032192400485d901d606f402c811b1e26071c0ca8199039a3bac03c816483330654007811b038e010c1c380191e26016432481bd01d6171c02f816500f230d40cc8146832b003c0048043070e00640e081948343314c63381a117a50706021800f070e00640048059023608d439481c1085212520e0c3871902069e0749274810b021493a411b801e010c1c380190c9206f407580090072192c2f685930236069c0e041cd88ba036c2098e531c8206846b041c18e66171c3858bcd028d069e2e3805f028e06140ccc0db0331046e00784ef023506562f681a70e65046e004800f00860e1c00c864b007203ac2c9811b0742073208dc009001e010c1c380190c9600e4075859300b2046c0ca41a185a6402208dca89013a0e5408d4059801e010c1c380190c9206f407580090072192c0d08f1313821b2411a81c7238619b413282b900b20e6493483b70e1e2a5c1b184991cc2036420941a18012003c2798043070e006432481bd01d600e432585d90b26068406e8a6f00fd0686004800f00860e1c00c864b007203ac2c98649034206f6297841b06e62a2a0d0c45d09e606847758fa1063a39820d0c0d914de05fe2098e6482fb31f46418c1917a600ac5f941658b8e017c5b48b871712186c076c77d1cc901fe72b8d131cc6158c6f5404993de)) (q (ReplayFast.packedGroup 6 0x5200cc009006e3cc42558019006e1cc437c4037806e0be462290b7085500de00780370012015c024820b26c20b9c02a807280af003c01b800900920b9c3298a7f0e9e0ac41008a1f00ab015c02f8d6509be38f2024c00f006e0b9c00486530d9a17bc37d85d3072a0e4c1c4403780120bc4255865314fe1d3c76a82b0801f00dc004800f24d240d423891f924d21c3c02493191e55012601c8c2f01fd00de177800f006e0854934870f1e4a3cac60b4037801e49a421a925f206a0c1410a84ab0072016401b84768033170c5e640158d0219ec0058d74801f015400c800f1dd607d47d0400f802a0064007899300124cac81a400f801200649b0800f05de194c2f692850d8201240338e6f00263982033c5c3001901261a680d509e6480c024401980d6006202fc6750d0638e202bc687099619ec722401985ca003c00a80570012006481a80438ffa47e200cc0090ca617b400c90ab259d0066007801500ae006401980430012194c94282b11ca6017c11d9269206a11c419183a707520e5402580e3061203d41f78a0b1d09017e02b80fb0031015e329821f001249dc279805706b20d54089847900e1015e329927709e6010c004928500920a1c901404980da004c1e340438ca6215c0cf9298801f01ac172800f0066013400480150086311432985ed009231c47f7931d022601ec27583851d66042a024c04d01aa07d40fd8993214e13ac1c28eb3020d003e172801500861fcc00780490d4242dc004936124d2473482f81ef001a32d2024c399074a015c25d400f8ca6179c6228043002a00240248ee9093e003a024c009002a010c3f9936100be264c06c932b02a63904716804904a2212c08b405f8ca6179c6228009008612c424f913f09f2139c8ed835300af0d1481a40438012010c37386e90562328466086771985010e17280150012311432985e70bda015c021804d00be3a447a7811309d6210c0b8405f8df216bc2e184ad1c82017c08d8b25065e2c5a02fc04d23b64dc4436404380ae002447f865300ae03642f680430df2082a021c01500ae036408080091c82054c3fe80430646105c1d3846d07dd015e32985ed0bce311400a800900ae08d47a78113001e017c15890ab037e21e42e184ac80bf394c0df847121b9015e1a8830506a242dc00a804324d20c0c7f6856126fa15ea021c03901ea08547d693c70041005600480150086017c81a404983ea07e408e401585ea1fdc00a93b50032194c0048043048a0a4c22591312069010e17a87f7002a4ed402b80198ca6002494285ed09e6036403a89f10032276c360936102b201244c080131ced00663bb815a802b1fdc9da82f50ca6179c62280090b5e170c00a804d00ae3a449b883b6802b036427c89e8801f08d414e8e9114ee091c0938a6c8013120c004400d80ee280c3b189fe801300340048043001e03ac00c83870bd6019c00a821524d20e0c03c82e5206a28cc93880b30f0e19ac1dc82a51d3e12e40cd905e8167212c7aa824e8143422c92b409f85ca184204ec3e10719021679e80b6810707a40ae40818a0237ea03fc777091901e627f90be80df149419e406983d21e9a02fc3410fd5014682e8fc0806f0b6c3794019801200348e3800d003214ac7a28037001217942f58043001e0e1c02886ab0e8613c402f86450f320d941528577042a0b942879211035e15342d44051801a006429580370012499407580d90086003c2f5807900d201fc028806f206901fe3358631082501e601b8009001a17ac03c805126fe40d203cc0370012003493280eb01b2010c007805f082601a672c8d611b32345452e81148033019c00c87250e5600dc004800d0086003c2f285eb070e01a41528295042a0b9481a850f24e2428c7a286b3242201e40778243086e049c0af81030a7901e600680090bd600e412a406f8cd213c431e406980be002400685eb001e13c432240198086003c004800d24ca03ac02f80d90031019e00480550019017e01b805180120b940284059887a070a028c009001a17ac92d90a303c619ac318824f042a172201bc0090d1a003200cce6108ba104a006c0090086003c01b838700321cbc0758059097e0144277805f220e003406c88151cb9017e021800f00a213bc01b83870032016425f80eb0e4a1cbc00480390142017c033806f1cb9014601b8043001e0e1c00c80590f0e03ac39780090a5e21547a28a8b0cd617540288033028628d425c4051801e00dc0218387003201643c3852f04e219ac306800915163d1442a80eb0ae60142006c00d0a15019e2ec8387079a021425c80cf0341017e324864b00d2017a02cc0090086003c1c38019006e1cbc02c806700f20036019821505ca40d428790a3063600347a2933680f300248688043001e0e1c00c803701d6019c03c800900b2441c06c84f313b6205472b8e351b2e35746898335022901e64e086c90f060f547b38e9f04ca19b2033c00900b21424021800f0012016488380eb21a2020a02cc0eb0086003c1c38019006e1c9439780090c96192402c8eeb00f2071c03f808100d2019c0d383b681033bac297866f034e02cc1db407f813a321a034cfa100d23baa03cc059001e00dc02183870032192400480390c961c9439780790a5e488454584f31cba078c037407980120164007803700860e1c00c803901d6) (ReplayFast.packedGroup 6 0x40cc6ad40ad815a033c0058da5007a18d405880f31c4d033e6b680ad815a424c05940ada1263adc0138d33019e02b49358d4081db0624095921e819f145484680ae815b34cc6a486351ad62f7428a80270cf635bc25b80af05f6197c16f8351015a09dc06791a1216502b607680ac815f00f40578101237103b616f85c117fe494407685d9025602fa056c2df0b823bf425b80ad245a040417d82c706a23a743cd879d223e18dc4c290f6820300f40139213015e03fe2b593450f8902b62e08525007a022c0138839106e20ec41184fd015a3cbc82c84cd099e15c42a88f71069e17649398b9f0ad64ae456c4085810a3baa07ec4c903c103ee0b483e481ef36948258e2681eb017400985a31ba503be09880ee817716d40c6816b017503ce84686b081e3397c33b8e5c81df336c82040ed830212ac10381a5173e0d4418183ad0dee4dd2075d26b1bf503a6935805c80db1bb403640e39b4a19dc6d140e19ada19dc6b540dda1564894397844e819f16b46b440cd806a014c0668f6b05824b72064ca51027e04dc7f940a38a2e028a035c2b500d5031e0838c37232a2192061c0bd01c102ee09881db0fb21f6c3e88f2f26d20542052c0a507c502e602381b3098a0c2205bc2f71f4200cc81a821500861ff407a86428167004c6ad407d80664cdc03e40a38a2a363a03fcf5f212d01d67528fde80cf1b74248810680ab019c28e401580ea015400a807b801219ec71f40759c6e005602a8687002a19f402a40678bb2438a02ac06700aa0024720867f1d0d015603d8067080a002402a805900ea013429284030b8201fa03dc0a3009a0154292840300ce10140048031027a02cc27687b5132a211c94385510a960a6c03d8e9e816719fc2dc40a380ce025e004867f0026397a033d0bd00ce38da03fc4ed0f6a025c943407b8bfa18c405940679ac601ec02a8e6f00ce1cbc2e084af0f361d1c3cf816704de417403f8525006204f410381a5215e4aec08486cf154101fe88e80091cda01fc1688a611c3501ee737805500f617042578009223a04f40c082070312478c3db8ea31cda3f7c6cd407b80f639ba04bc5510a9617f43018f8104520eba03dc0551c960024051804d0a4a100c09e803105a6002488e802b012e1edc75187cf016e39b46488d9b1d7a3f7c00281890d4601ec0aa83db24d2386c0e98e6b09da1ed44ca90af250e152c3a384a30bfa18c41b2407b8d4632440268525080615c493990af00f502de77e8dbe81673e043a38364814744741698e6d00ff395409d8d9a80cf3bf41eb4055a17a01546a7805500ce01546b140678012116202cc0131c61015602a80591c8201fc71d8031027a16b42898013272e14c471882cd1072019c41186630132147203fc05900aa002403ac6091c7d016602a800900b219fc73f405980aa144c2d693971ec214c416682d305a214fc41c8f4d104614742ec866509ae0e0a02ace3700b201fc02380c9006204f45dc8ff10786420427682af00aa01d464a8a4480eb011c01883c30172455464a8ff280b301fc03a8009008e0324018813d17723fc41e184ef211614a48e58a2115f209940d184931f0228940f2810900b2474474884ea80ff01fc71b40998bb2494203fc07f002a366c8e38e6905fa026470d8dbf25463a9489140999c364a8c3db8ea31fbe062479c407f801239b403dc6791cd501e61698e5080ef025c3fc833880eb0024557407383762b42038c8230302281a036c6eb09d101ae66b818d19a9019e153899480cb049c7f94059870a0164086405f88920d9a02ccf030209015e095810e80ab15641cb8bd0809313b47534037805e13b4061885c801f0b44a0a400d8012003401b8e68801b0034004800f00ae39b2007c049001a0154725848b001e1d642e385b70012016428682f308c639b439b8b751f46366c0c881f315a90166024800d00aa392c2458d6302de01640658d1723c61ef43ee8fae80b3358c0b78d9b23c63c9c0324055801a015400a80578cfa38da02ac185001e1d642e38049001a002402b80150cea01646b185b70eb200245ff8cf917da1d546df816900aa2aca02cc3251d6e0bc43ac85c70b6e00245ff875500162f546b28d3103222b540dd817b0291015e39b8e6c80ab10b421a807f17490126007800d1bdd00668458c8c801b1a1c00787590b8e0064004867b009238fc33d8ce1014e01540068fa3084d00362d98ce10eb2158c2ec8d6d0a1a031c179843908c6003495493f5013101560538055030a109a02ac2f10b661d642b185d90ca63cc46b680c70146110404c40498cf638fc33d8dfb0cf601540248d2280ab144c2d98531106e3a8c9808da48093458c6b640198cf6003c00c80091c7e144c2d98009009202047ac91e28093029c0048dfb061e37c467c8dc880330024340800b1c7d003e00c867d0092003c05e8e36809319ec00cc0150d0e003c00480bd1c7d003e024867d001e006471b4049802a0066007867b00121a1c71f400fa202003c6b1800f0032113433a8e6a8033003c00ac0091cd9003e004800f0cf635b2007c759064a3adc0078009002a006401bc67b1cfd006633d8e511c4e0b549cb4015802a0c9475b87590dea006200ac037002a11346b14037802a184c004867b001635b200ac3251d6e1d640078009002a39ac33a8d1b1b3a18d470f40158012))) (q (q (ReplayFast.packedGroup 6 0x25c001403f85ca49a481a90e304aa277c23884928077000c01d867f001201dc03882d1007e36947138289015d01de03c8071822a369201dc07b013e00ec0478003064a002403b82d100e2037c51081890146497c713407180ee0b4416680270012022c7138b1900e220e203bc0771f31027e029808f00060c94004809f01be2884a078189014719fc6fd80b11b91027e03d808f00060c948bc803b0012027c1f184c31dae3a0c88b8a2d1c4d027e004809f05a21a34713409f804e00249148f991e8e17643df853f0fca06045278e2704fa018c02b90e080f719fc001403b80f6023c00183250076037c510818900a60024a078ffd2082216c3de87dd0cfe000c6e48e5103b237ea01dc03b00f7000c33f80030012022c03c939680ef3fdc41c8b19011500ee0478003064a45e477e82fb004e002433f8f6d2266176472882d31b9200ec7ad84fb00f60b4c82087b70f9e1efc3f2827d21c201dc003800504560fec0aa403b801219fc7b691330bb2216c01d807b8706389a01dc56b00c500d603d803b00d600d40018ccb0056002467a8d230cf6347c6928a4d17e501ee001803b00d62fdc0048cf51996339c05f8d228077000c01d807a81370bc406e872f07360d6a03dc0131a2100ee0358035030600240018d23006a40cc001803a80d700d4035822f00d600d40018eb70012332c69190931a4619ec69286771a42004c6888bbd27fa0c1c16f81b1035a277c92a406b800602b401a807b00d63e8c04d8cf519ce347c051917c80d7026c0c3809f01ae06ec4ae806b19ee33a40c58cde813f026c5f683db013e20e467a92f51a3d027e7fb87d123c633146668bef198d026e6858cf502d6339a03dc03500f6000c75b80130a1a0b7487b809f0eae261c369821d0bde2ef404d8d1080f702b401a8003030e002403d82df0a5a0c1c5f68c9913be006c00b8011018206dc0da83f718923b8461b40ad806a034c0018035001202f403d40a39a3e023466e407b9996424c691403b8cee002c66540359a0e000e03d803b0006009c6ed80351c76061471684f50aea02ea01ac00300f6376c01d803508ea061497e8e2d1b6e05ac0098e310a4a002471f851518ba143475b82e9085616ec2bb8131246619dc41e8e3d0fbe0d7407e407b990a00ea028c411144100ee0018d4f0006014401d811f1bb638ec289856325ea3d742ec8839059a01ec7fb91e302de198201dc00300a2037c6a780091c7e14546ed802724d633fc9198d8d007620e4a078ff708ad01ee0068e4080a3000c028807b1c81014600180a300a202b2064c039206a09541bc8406815b009c6a780ad1c762c649cb8839059a208c04c84ce815b002475b8c5d1d6238ec2d68b19272e3d8441c86630a7e3fdc8f1903506320c540b3858a80a30144051801300063adc7189179095e17040d4937703020322028c0030146004c6a78e3122f23bf40048e3f0a2a004c7188c5b18ae38b42e081a926ee1d640e28eb71b6e05b442d91e322660c6418a86c50a821efc3dd8ff70bb23fb44098f2f107214c433b856b1c7a0e0c0308e0b0cc6176c140822704da1c6402880e503a9028e00180d9019e028c6c68e3b015a06240cb93731b6d033e2e080cf014700240518d8d1a9e02bc17d8115206a198a067c4af1b1a060410480ed041902fe896924a816305a407740ad8a2e469c90f80ff2071022e0048e7e8007000c7d180090115026e29280a48117026c001808b1b4244046bf84670ac5022e04d803d00064404056803f007a1434045802721ee176426780bf10422094751883b20724854298865f039e1f342c28df6815b37ec8bd8e7e8137000c880803f1d6e026c071801301e2009c075850d0a4a02b47d08677195649a491784350ead02b600980ad1cba18d470a40ad807a14340568dd11c4a02c48b28caf1b6902b629282f30a1a18d46fc842b195e371c0c5921f030a04ac87b828f0591026e8808eb705ae004c01f8027013636945fe8d7f1b2a149428682f30cf6369c1ae854b19fe00ec27584e50c561952052c50d077a11941af842a813700fc04d802701d200f404580270a4a11942ec84cf10423a8c90a865f0f9a15c4215409b81ee37ea01fc5170a2a3692001c009015a3adc00180bd013637ec01f8e83014a17748128e26814b44cc2b1816702d239fc3d88dc8807f409401f8eb1019d00fe009803f1cbd026e05e809b002602948128e14814b017428a8013004e029472d800d17e616d473085d91eba0d6c24740a58a2a14b41838c99002e03040d980f48137029428a80bd01364094067c00d05be009c4c18f5d0a6220e441d8ff710463cbc8f184cf0bb2033c0b781cb0cc9033e6e88dfd05aa0d6c6f1409b802600fe9ce830727fa2fb416f89df036606dc8ab829901363ff488f83b0800702b475b8d6d0cee35b40678d410026356c294851517ba009c6b5800324660bbc54d82a10d3e453441c927121da1b5c41184cd0a7e4f5401c8fe7194a00fc392870b1ade172c00691570b4900fe02980390c8e14a4359816122a2153c515814d030d000e6a48d6d019e350428a80131ab62f5c5ed80270b7648cc0988cff107220dc41d883d0006010401f88231e5e1f7c26684cf00c21b142a085d90bb60a0433d8d6f06b635540798b3d1ad2099c34a880d032612040ef40f39a823ff428d40cf8026) (ReplayFast.packedGroup 6 0x2e03580130116002c00a808d25461edc751906500390036600805880170c9475b808b0026196c0058037001a387400e400d813e00c409e80d5009a118424e807f001a026c16a8217014a074a005c045211e002a006c4ab030201e400640af85be0b14892905a815b4ffc8234027804e062c5fd407d890e062c0b587c91fbd01d645c904680df01bc1d64043807a3b0c8324033809a00cc4369269206a0b940728471008601d403e405f8116321403540018002017a052c00107ad028e00092a4813f000464a409b8002392a04cc0011925025e0008c8e8127000460f408d800238da045c0011ac502060008c9080ff00047354077800239ba039c0011cd101c60008e6c80db00046ec406b800237ba02ec0011b7d01660008d0e80970004709403780023952017c00118f900760008d168033000467940138002386a007c0011871000e6cd8001806e00bc000800f0012000c009808b272e0b448e38e2680270024000801d0032004c000809e806f000c00e80cb0002026a017c001001e0024001801d005e00dc6b640198026006402e402f8026000c00e8001001200ba00ec04b000319fc001800f238e000c00080cb003a016433d8e410b7600ac28a9415243a0b3404c866280b3000c00080cb002a097a000c67f003a0004226800e803b016400e80590cfe000c0658d4e80bb003c00185290f6a1014038405980b219fc000c0011b190166000800322c634ca007c009001e3a0c00780590012000c06584dc80b3003c025c00100123692024c29f0be100be8c08d5e801f19fc0078608803b4604001400f8002000c8b186770f71003603b83e88003000c00091c7001a029c007808f00060074192801501b6145ca0a82cd00910036001801d064a0054006800905190076007800d0002145c004801d038a16ec9168f61107203ec29f8ff71b92305404091e2803b0074004800d000600bc00a8de0805f000c026800d000200248868dfa803b0034056400f800600741928001014e002405b800e803b00340048003001e458c71f400f801235b4006c02f014e003c00681c501b60074024c003000200cc0538405001240d410a80430ffa093419183a70752012c20f807c805f0004007802f000500761728000801f028c001916306960002006c00f003a01740478001014e000c00680db00920cea00ec0010006005406a801c805f029c00480b6803b471c14f8096801f000405380090006003c00a801d016e036a00ec003001e00540008eeb03ad003e001801d009a458c00780d51a81007600191630165003e001800120860bbc06840018a2e024c000802f003a003c0048e26805f01640008093001200746b69327106e20f43ef802e803b0074000809a80b30004202800900060164035804d0a4a100c0528d6c80d700040564059803a000400485b90135007600e802b0002024c05380091c4e4c9c03f800a803b000c8b18001001235b2000c0a70002024c0e2801d011e036c33f806b023e19dc2e28e3d0006023402c401d803a01ac04981c50b8a000433f811f014e000c02c8e3b00e6353a035c5170cfe01ac0498677000238f405381c5011e036c33d8e410012000c02c8e0b282a149427682cd0abe00c4638925080d719fc0008405000600746a78059009a1494276806d0149007621980018cee029c005800322c619ec33b8093038a01ac059801d0b8a35246b48d6b1ade0ab4276800115e61764113835b0c8a4ae45ac401d8006458c059804d0cf619dc29284031ad600746b7408d89da27a2017c003005e02bc0048e7f032244ac0b3808d1f8637240a58e50815f00242da8e7e815b004c04fc0091cbd026e0048e3e80e713b40c8897f00e5007600182ad009a026c16f809f0039024e004809304c6024c0048dfb001b029c849800c803b000c15684ed009a101429287b509ce15442a585fd1dda0eb437b8645003a0d9204dc2190135027e250830506a1024e00680a70006005422680ad013e00ac001801501aa145c05384050012002c8e986810bba20a441291330f8220ec0b380930a620b342d58e87096e46a49de82a8813f029c33b809e815b002426d8e248147029c849409f8006002c00a400d801a00246fd809f001a000c8b1825e813f00346a0407b80624a42006c09f000600548b1800901c2000c00a916305be003406a82ad217232cc8d485c317d201ea04fc003002a458c0048d6d0cee19ec04f407b8006005406a8405006201ea04fc003002a458c06a840505be028c15691a906b22fa404f40a38006005416f916301aa10145f090891aed027e8108fee8137180c1818274812f30a400140718aa201c204ac04d221901ee09e8f9f20d101e606a84ab1fba060409e81ab012a3d4203bc09b0b8501d610a841f049901c685781b706323daa035c5bb1a81015e13b8258806b492c0c58074800700d40048002806b19fc01a818500d500d600480350007000c691403ba06a00ec06440358cfe00d2001c00300e1014613e906f00ae018201dc5eb1dae0f8a001c0510076000c013800900f636946b6898925dd014601d800900f601440c28d6c80a30024028807b1bf6394401d8d6d0a52422c00184050d0a3a0c03b80a51d6101de2dd8131090e0024919883d0fbe13640ef8dc903120332028c07b007600246b68529018a014201dc03b00e3)) (q (ReplayFast.packedGroup 5 0x1c98c90f5006d0016002863301160054046801d01360066169809f010248a42ec8018800f00e45db908b00a600ea002c00517c6022a002c00500260054046801d218a00da002c0130136001400a801d05aa023402e8f991e8e05cc3df87bb0a7e1f947978050800b026c00a80a9003a32f43dd88251e5e1edc3e787bf0fca1fec0b6802905aa14a402981c501320234266827d00c614fc8708135025e01440038005008242b411582fb067211fc1fd838f0faa053a00fc20f0062003492883ad0bb204e4118401980720324027803e800300240008070801b050437b82af06ee12a41ec400b8b6201ca000c01f014e017c047800b001a0004022808f0cb6029c00c8c1b00da024c06d82fd12da04b4019819c803f0004006801f011a0bf48c38167005e061432d80a7003a017404d80b7031601f424380131fbe02ac01687c50ad6208c23384d0805f25fc00fc02f003e022c01a805c805f000432d80a7005e022c00f800d0002011417e80a701b6026c243816f05a6478c33c813b0f7e1fec19c8277003a01fc03d8036805f05ec17383ed0a8e09ac94d402782f6039c8ef8547253608643208066803f0004046400d803e0004022806d008a148c17e800d00bd007e0008043011900364b6830a8003003400e800105b2007c0988027042a148c24282fb058900060008027005e00f400990d900fd00be053844c801f16f403b400d80b6000494485d9042a0b6414f8027003e44cc0b792810135000602482df00f23aac0008613004e007c053865b003a004c04f804d0bba44cc0b3816902de017404d803101ce0c245ff91df07e247b494d84c300de019c1bf873100d229e2000c325014e3adc007802f01360bc402a80e702f6004c006803107e20fb494d837f0dba020c000402f804e007c0b7839f0095003e0078c01005d012e013804b015a478a02ac037003e01d402e401f804e007c011808f014e002c29182ef206a0bec7b784850f8a1f1c0958ff710463cbc8f1851d099a42cc0b3898a803f007c024c347004d007e013808f014e002c022801901260a7c00f82ef042a21b47ea80e50129007e0228027011e029c00582ef0c2600e432d819d09de0aec2f99047003e2bda013c04900be022c17981790262009c02e4049803a458c0454045838a029c02f808f001600e402480450056007481a82fb21f607243e2827710460152024c073190a01140e280a70016022c2918048808b029c0e290bd008901460128050812b3aac05740798432449202cc36b06e1012677e903505f600747b784850f8a04ac7fb882323c60cb405240458016011404a8014808b002c8e380490029) (q (ReplayFast.packedGroup 4 0x83c4614007800e00340388047061200c4073809f0102002c0bd80268017022c01580470612083c01880e7011a01ac044809f012e026404d848701460b4c04887bf0f6e1ef43f2882b0fba027405c801300e6002c88b851f04ce07740f0807f0326063c0958133004a08c401b85df0bb61524768885b09aa098442c4007811a01ac00e8131011600640b3816f000e026a006c02900d6022c02e8169011a01c4016800d0cfa01da006d1e30f7e1f940188047013e0204173809d13be0b2c009911705a201fc0068059003e0082016c08b00d601740b4808d23c61ef43ee87bf0ff600ac04f80970132026c0c3848705a60274009911700fe00b40f081dd262e04cc0c4807317660bec42d91330672150c2a085db044e09e4408811107be1a52016c16923c61ef43ee8047013e0204007800b0a5a216c29f856b0ad2076499e818901823fcc0a086f7142500a6035808b00ba05a400e8131003a023400cc08b23c644cc03187bb0bb2004c797801900c2015c04d4027a3da009a012c5290062011c1e187b509da21c442e88470c0600a405a83191fe6009425c86a30b8a2c92014cf6b0142455c09281870b8a06e45494025857a019200ac02504fa42741164005800a00544e8808a802b060400a808d000f007401190e500260bd45038829010e) (ReplayFast.packedGroup 3 0x8009000600147d18071000e030c01b40078116001c0059139064a3adc051885b0a7e039c18382df17da32649fe89df0142055c0088c36800f0174065801d0116008c819806b026205a404891330f761ef42ec8f2f0fba3f2c7cd827700e6001c04d82f106b64ee42e5800f0026089452d8a1701f22b62003c3251d6e0fe40c38006801733e404d40078a5a032c1838bed1932006c00b801101820fdc35086a90d3215140634005800a001c8c08007003a023403581850136121c098850d013e02141748013059e09f403087af0f661f843fd80150672)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32710 : (runProg 6 (evenMask 217) (s32710,get4 s32710 0) p32710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h46 h56 h74 h85 h98 h104 h108 h110 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s32710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z823,(R Z4887 u8 8),Z823,Z823⟩,⟨Z1504,Z6164,Z1504,Z1504⟩,⟨Z2627,Z7481,Z2627,Z2627⟩⟩,⟨⟨Z190,Z3884,Z190,Z190⟩,⟨Z1003,Z5127,Z1003,Z1003⟩,⟨Z1609,(R (R Z6580 u46 46) u110 110),Z1609,Z1609⟩,⟨(R u56 Z2876 56),(R (R Z7836 u46 46) u110 110),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u74 Z501 74),Z4496,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1173,Z5387,Z1173,Z1173⟩,⟨(R u101 Z1890 101),(R (R Z6800 u46 46) u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u74 Z709 74),(R Z4773 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u74 Z1353 74),(R Z5765 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2325 u110 110),Z7078,(R Z2325 u110 110),(R Z2325 u110 110)⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3632,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z890,Z5021,Z890,Z890⟩,⟨Z1520,(R (R Z6325 u46 46) u110 110),Z1520,Z1520⟩,⟨(R u56 Z2658 56),(R Z7545 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4040 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1028,Z5158,Z1028,Z1028⟩,⟨Z1641,(R Z6628 u104 104),Z1641,Z1641⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z554 91),(R Z4572 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1194,Z5443,Z1194,Z1194⟩,⟨(R u37 Z1973 37),(R (R Z6870 u46 46) u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3182 u46 46) u54 54)⟩,⟨⟨Z754,(R Z4796 u8 8),Z754,Z754⟩,⟨(R u91 Z1387 91),Z5850,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2430,(R (R Z7158 u46 46) u110 110),Z2430,Z2430⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z922,Z5076,Z922,Z922⟩,⟨Z1542,(R (R Z6380 u46 46) u110 110),Z1542,Z1542⟩,⟨(R Z2696 u120 120),(R (R Z7677 u46 46) u110 110),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z352 u69 69),Z4156,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1079 85),Z5191,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1657,Z6700,Z1657,Z1657⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z605 74),Z4684,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1232,Z5492,Z1232,Z1232⟩,⟨(R u44 (R u34 Z2119 34) 44),(R (R Z6940 u46 46) u110 110),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,Z3240⟩,⟨⟨Z775,(R Z4824 u8 8),Z775,Z775⟩,⟨(R u27 Z1403 27),Z6021,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2471,(R Z7372 u104 104),Z2471,Z2471⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3859,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z956 27),(R Z5105 u36 36),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u27 Z1565 27),Z6480,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u56 Z2811 56),(R (R Z7786 u46 46) u110 110),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z406,Z4312,Z406,Z406⟩,⟨(R u85 Z1126 85),Z5333,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1811,Z6744,Z1811,Z1811⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z668 u69 69),(R Z4753 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5665 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2227 44),Z7008,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3268⟩,⟨⟨(R Z803 u8 8),(R Z4856 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1469 u21 21),Z6088,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2563 u54 54),Z7432,(R Z2563 u54 54),(R Z2563 u54 54)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z827,(R Z4893 u8 8),Z827,Z827⟩,⟨Z1508,(R Z6262 u104 104),Z1508,Z1508⟩,⟨Z2641,Z7503,Z2641,Z2641⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z3988 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1012,Z5132,Z1012,Z1012⟩,⟨Z1621,Z6593,Z1621,Z1621⟩,(R u56 (R Z2880 u54 54) 56)⟩,⟨⟨(R u74 Z508 74),Z4520,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u85 Z1178 85),Z5403,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1898 101),Z6827,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z724,(R Z4781 u8 8),Z724,Z724⟩,⟨(R u27 Z1364 27),(R Z5771 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2389,Z7094,Z2389,Z2389⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z901,Z5033,Z901,Z901⟩,⟨Z1527,Z6333,Z1527,Z1527⟩,⟨Z2675,(R (R Z7556 u46 46) u110 110),Z2675,Z2675⟩⟩,⟨⟨Z318,Z4064,Z318,Z318⟩,⟨Z1032,Z5165,Z1032,Z1032⟩,⟨Z1645,(R (R Z6658 u46 46) u110 110),Z1645,Z1645⟩,(R u121 Z2940 121)⟩,⟨⟨Z560,Z4592,Z560,Z560⟩,⟨Z1203,Z5462,Z1203,Z1203⟩,⟨(R u101 Z1997 101),Z6880,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u118 Z3193 118)⟩,⟨⟨Z759,(R Z4801 u8 8),Z759,Z759⟩,⟨(R u91 Z1391 91),Z5872,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2434,Z7169,Z2434,Z2434⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3784,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,Z5082,Z927,Z927⟩,⟨Z1547,Z6393,Z1547,Z1547⟩,⟨(R u118 Z2796 118),Z7701,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨Z384,Z4212,Z384,Z384⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5205,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6719,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z619,Z4704,Z619,Z619⟩,⟨Z1239,Z5508,Z1239,Z1239⟩,⟨(R u44 Z2175 44),(R (R Z6953 u46 46) u110 110),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3251⟩,⟨⟨Z780,(R Z4833 u8 8),Z780,Z780⟩,⟨(R u91 Z1423 91),Z6030,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7386 u46 46) u110 110),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3386⟩⟩,⟨⟨⟨Z174,Z3864,Z174,Z174⟩,⟨(R u91 Z971 91),Z5109,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1580 91),(R (R Z6509 u46 46) u110 110),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2850,(R (R (R Z7803 u46 46) u104 104) u110 110),Z2850,Z2850⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4364,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R Z5363 u36 36),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1815,Z6774,Z1815,Z1815⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z673,(R Z4757 u8 8),Z673,Z673⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5710 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2235 44),(R (R Z7022 u46 46) u110 110),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u56 Z3272 56)⟩,⟨⟨Z809,(R (R Z4861 u8 8) u36 36),Z809,Z809⟩,⟨Z1476,Z6100,Z1476,Z1476⟩,⟨(R u118 Z2578 118),(R (R Z7455 u46 46) u110 110),(R u118 Z2578 118),(R u118 Z2578 118)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z833 1),(R Z4903 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1512,Z6276,Z1512,Z1512⟩,⟨Z2646,Z7518,Z2646,Z2646⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4004 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1016,(R Z5138 u36 36),Z1016,Z1016⟩,⟨Z1629,(R (R (R Z6606 u46 46) u104 104) u110 110),Z1629,Z1629⟩,(R u57 Z2923 57)⟩,⟨⟨(R u27 Z518 27),Z4536,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1183,Z5416,Z1183,Z1183⟩,⟨(R u37 Z1959 37),(R (R Z6850 u46 46) u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z733,(R Z4785 u8 8),Z733,Z733⟩,⟨(R u91 Z1378 91),(R Z5776 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2406,(R (R Z7122 u46 46) u110 110),Z2406,Z2406⟩,Z3303⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3651,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z908,(R Z5063 u36 36),Z908,Z908⟩,⟨Z1531,Z6358,Z1531,Z1531⟩,⟨Z2682,(R (R Z7654 u46 46) u110 110),Z2682,Z2682⟩⟩,⟨⟨(R Z324 u8 8),Z4092,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1036,Z5176,Z1036,Z1036⟩,⟨Z1649,(R (R Z6668 u46 46) u110 110),Z1649,Z1649⟩,(R u121 Z2944 121)⟩,⟨⟨(R u44 Z583 44),Z4624,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1212,(R Z5467 u36 36),Z1212,Z1212⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6893 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u118 Z3202 118)⟩,⟨⟨Z764,(R Z4805 u8 8),Z764,Z764⟩,⟨(R u27 Z1395 27),Z5957,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2442 44),Z7306,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z932,Z5087,Z932,Z932⟩,⟨Z1551,Z6458,Z1551,Z1551⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R Z7721 u46 46) u110 110),(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨Z391,Z4268,Z391,Z391⟩,⟨Z1107,(R Z5270 u36 36),Z1107,Z1107⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6729,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R u121 Z2976 121)⟩,⟨⟨Z640,(R Z4733 u8 8),Z640,Z640⟩,⟨(R Z1249 u120 120),Z5587,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2214,Z6978,Z2214,Z2214⟩,Z3259⟩,⟨⟨Z787,(R Z4842 u8 8),Z787,Z787⟩,⟨(R u91 Z1427 91),Z6066,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),(R (R Z7405 u46 46) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3443⟩⟩,⟨⟨⟨Z181,Z3874,Z181,Z181⟩,⟨(R u91 Z980 91),Z5114,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1590 91),Z6518,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2856 u117 117) u120 120),(R Z7808 u104 104),(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z488 74),Z4416,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u118 Z1136 118),(R Z5374 u36 36),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6784,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,(R u44 Z3069 44)⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R Z4761 u8 8),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R Z1330 u10 10),Z5735,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2276,Z7029,Z2276,Z2276⟩,Z3276⟩,⟨⟨Z814,(R (R Z4866 u8 8) u36 36),Z814,Z814⟩,⟨Z1483,Z6114,Z1483,Z1483⟩,⟨Z2594,(R Z7464 u104 104),Z2594,Z2594⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5013 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1516,Z6316,Z1516,Z1516⟩,⟨Z2651,Z7538,Z2651,Z2651⟩⟩,⟨⟨Z284,(R Z4020 u8 8),Z284,Z284⟩,⟨Z1022,(R Z5152 u36 36),Z1022,Z1022⟩,⟨Z1634,(R Z6616 u104 104),Z1634,Z1634⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z544 91),(R Z4556 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1188 85),Z5431,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1969 37),(R Z6859 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3158⟩,⟨⟨Z749,(R (R Z4789 u8 8) u36 36),Z749,Z749⟩,⟨(R u91 Z1382 91),Z5793,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2418,Z7144,Z2418,Z2418⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3690,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z916,Z5070,Z916,Z916⟩,⟨Z1538,(R Z6372 u104 104),Z1538,Z1538⟩,⟨Z2689,(R Z7665 u104 104),Z2689,Z2689⟩⟩,⟨⟨(R Z347 u69 69),Z4128,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1040,Z5182,Z1040,Z1040⟩,⟨Z1653,Z6694,Z1653,Z1653⟩,(R u57 Z2948 57)⟩,⟨⟨(R u74 Z593 74),Z4664,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1222 u8 8),Z5481,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2106 121),Z6900,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3233⟩,⟨⟨Z771,(R Z4811 u8 8),Z771,Z771⟩,⟨(R u27 Z1399 27),(R (R Z6005 u46 46) u110 110),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2452 44),(R (R Z7347 u46 46) u110 110),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3373⟩⟩,⟨⟨⟨Z139,Z3835,Z139,Z139⟩,⟨Z936,(R Z5092 u36 36),Z936,Z936⟩,⟨(R u27 Z1558 27),(R (R Z6470 u46 46) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u118 (R Z2804 u117 117) 118),(R Z7775 u104 104),(R u118 (R Z2804 u117 117) 118),(R u118 (R Z2804 u117 117) 118)⟩⟩,⟨⟨(R Z402 u104 104),Z4292,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1122 85),Z5320,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6736,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u121 Z2980 121)⟩,⟨⟨Z648,(R Z4743 u8 8),Z648,Z648⟩,⟨(R Z1253 u120 120),(R Z5610 u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2221 u108 108),(R Z7001 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3264⟩,⟨⟨(R Z798 u8 8),(R Z4848 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1446,(R (R Z6078 u46 46) u110 110),Z1446,Z1446⟩,⟨Z2541,(R Z7426 u104 104),Z2541,Z2541⟩,Z3470⟩⟩,⟨⟨⟨Z186,Z3880,Z186,Z186⟩,⟨Z990,Z5121,Z990,Z990⟩,⟨(R u91 Z1597 91),Z6526,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2866 56),(R Z7814 u104 104),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 Z497 74),Z4464,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u118 Z1141 118),(R Z5379 u36 36),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6789,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u74 Z702 74),(R Z4766 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u74 Z1347 74),Z5751,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2316 101),Z7036,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3280⟩,⟨⟨Z819,(R Z4875 u8 8),Z819,Z819⟩,⟨Z1500,(R (R Z6145 u46 46) u110 110),Z1500,Z1500⟩,⟨Z2619,(R (R Z7475 u46 46) u110 110),Z2619,Z2619⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3568,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z824,(R Z4888 u8 8),Z824,Z824⟩,⟨Z1505,Z6166,Z1505,Z1505⟩,⟨Z2630,Z7482,Z2630,Z2630⟩⟩,⟨⟨Z191,(R Z3976 u8 8),Z191,Z191⟩,⟨Z1005,(R Z5128 u36 36),Z1005,Z1005⟩,⟨Z1615,Z6584,Z1615,Z1615⟩,⟨(R u56 Z2877 56),(R (R Z7838 u46 46) u110 110),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u74 Z504 74),Z4504,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1175 85),Z5388,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1891 101),Z6805,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z3105⟩,⟨⟨Z711,(R Z4775 u8 8),Z711,Z711⟩,⟨Z1355,(R Z5767 u36 36),Z1355,Z1355⟩,⟨Z2382,(R Z7087 u104 104),Z2382,Z2382⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,Z5022,Z894,Z894⟩,⟨Z1521,(R (R Z6326 u46 46) u110 110),Z1521,Z1521⟩,⟨(R u56 Z2660 56),(R (R Z7552 u46 46) u110 110),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4044 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1029,Z5159,Z1029,Z1029⟩,⟨Z1642,(R (R Z6653 u46 46) u110 110),Z1642,Z1642⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z555 91),(R Z4580 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1199,Z5452,Z1199,Z1199⟩,⟨(R u37 Z1974 37),(R (R Z6872 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3184 u46 46) u54 54)⟩,⟨⟨Z755,(R Z4797 u8 8),Z755,Z755⟩,⟨(R u91 Z1388 91),Z5851,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2431,(R (R Z7159 u46 46) u110 110),Z2431,Z2431⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3776,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z923,(R Z5078 u36 36),Z923,Z923⟩,⟨Z1544,Z6382,Z1544,Z1544⟩,⟨(R Z2698 u120 120),Z7680,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z380,Z4160,Z380,Z380⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5192,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1658,Z6712,Z1658,Z1658⟩,(R u57 Z2953 57)⟩,⟨⟨Z608,Z4688,Z608,Z608⟩,⟨Z1233,Z5493,Z1233,Z1233⟩,⟨(R u44 (R u34 Z2131 34) 44),Z6942,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,Z3245⟩,⟨⟨Z776,(R Z4826 u8 8),Z776,Z776⟩,⟨(R u27 Z1404 27),Z6022,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R Z7376 u104 104),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3860,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z964 91),Z5106,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1566 27),Z6488,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u56 Z2813 56),Z7787,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z429 u10 10),Z4328,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u85 Z1127 85),(R Z5342 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1812,Z6747,Z1812,Z1812⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z669 u69 69),(R Z4754 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5671 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2229 44),(R (R (R Z7010 u46 46) u104 104) u110 110),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u56 Z3269 56)⟩,⟨⟨Z805,(R Z4857 u8 8),Z805,Z805⟩,⟨Z1470,Z6094,Z1470,Z1470⟩,⟨(R u118 Z2568 118),(R (R Z7438 u46 46) u110 110),(R u118 Z2568 118),(R u118 Z2568 118)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3575,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z828,(R Z4895 u8 8),Z828,Z828⟩,⟨Z1509,(R Z6263 u104 104),Z1509,Z1509⟩,⟨Z2642,(R (R Z7506 u46 46) u110 110),Z2642,Z2642⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3992 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1013,Z5135,Z1013,Z1013⟩,⟨Z1622,Z6594,Z1622,Z1622⟩,(R u56 (R Z2881 u54 54) 56)⟩,⟨⟨(R u74 Z509 74),Z4524,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1180,Z5405,Z1180,Z1180⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z6833 u46 46) u110 110),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u121 Z3132 121)⟩,⟨⟨Z726,(R Z4782 u8 8),Z726,Z726⟩,⟨(R u27 Z1368 27),(R Z5772 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2392,Z7109,Z2392,Z2392⟩,Z3297⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3642,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z904,Z5039,Z904,Z904⟩,⟨Z1528,Z6335,Z1528,Z1528⟩,⟨Z2676,Z7566,Z2676,Z2676⟩⟩,⟨⟨(R Z321 u8 8),Z4080,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1033,Z5171,Z1033,Z1033⟩,⟨Z1646,(R (R Z6660 u46 46) u110 110),Z1646,Z1646⟩,(R u121 Z2941 121)⟩,⟨⟨Z565,Z4596,Z565,Z565⟩,⟨(R u56 Z1205 56),Z5463,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1998 101),Z6883,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u118 Z3195 118)⟩,⟨⟨Z760,(R Z4802 u8 8),Z760,Z760⟩,⟨(R u91 Z1392 91),Z5894,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2435,Z7172,Z2435,Z2435⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3786,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z929,Z5083,Z929,Z929⟩,⟨Z1548,Z6394,Z1548,Z1548⟩,⟨(R u118 Z2797 118),(R (R (R Z7706 u46 46) u104 104) u110 110),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z385,(R Z4216 u36 36),Z385,Z385⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5214,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R Z6725 u46 46) u110 110),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,(R u121 Z2973 121)⟩,⟨⟨Z621,Z4708,Z621,Z621⟩,⟨Z1241,Z5535,Z1241,Z1241⟩,⟨Z2207,Z6958,Z2207,Z2207⟩,Z3252⟩,⟨⟨Z781,(R Z4836 u8 8),Z781,Z781⟩,⟨(R u91 Z1424 91),Z6046,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R Z7387 u46 46) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,Z3390⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,⟨(R u91 Z973 91),Z5110,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1584 91),(R (R Z6510 u46 46) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2853 u117 117) u120 120),(R (R (R Z7804 u46 46) u104 104) u110 110),(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4380,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1132,Z5366,Z1132,Z1132⟩,⟨Z1817,Z6778,Z1817,Z1817⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z674,(R (R Z4758 u8 8) u36 36),Z674,Z674⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5714 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2236 44),(R (R Z7023 u46 46) u110 110),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u56 Z3273 56)⟩,⟨⟨Z811,(R (R Z4862 u8 8) u36 36),Z811,Z811⟩,⟨Z1477,Z6105,Z1477,Z1477⟩,⟨(R u118 Z2580 118),Z7457,(R u118 Z2580 118),(R u118 Z2580 118)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z859 65),Z4918,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1513,Z6280,Z1513,Z1513⟩,⟨Z2647,(R Z7531 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4008 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1018,Z5141,Z1018,Z1018⟩,⟨Z1630,(R (R (R Z6607 u46 46) u104 104) u110 110),Z1630,Z1630⟩,(R u57 Z2926 57)⟩,⟨⟨(R u27 Z522 27),Z4544,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1184,Z5417,Z1184,Z1184⟩,⟨(R u37 Z1960 37),Z6852,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z734,(R Z4786 u8 8),Z734,Z734⟩,⟨(R u91 Z1379 91),(R Z5780 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2407,Z7124,Z2407,Z2407⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,Z5065,Z911,Z911⟩,⟨Z1533,Z6359,Z1533,Z1533⟩,⟨Z2683,Z7655,Z2683,Z2683⟩⟩,⟨⟨Z332,Z4096,Z332,Z332⟩,⟨Z1037,Z5177,Z1037,Z1037⟩,⟨Z1650,(R (R Z6669 u46 46) u110 110),Z1650,Z1650⟩,(R u121 Z2945 121)⟩,⟨⟨(R u44 Z584 44),Z4640,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u56 Z1214 56),(R Z5468 u36 36),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2093 121),(R (R Z6895 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3207 u110 110)⟩,⟨⟨Z765,(R Z4806 u8 8),Z765,Z765⟩,⟨(R u27 Z1396 27),Z5969,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2443,(R Z7312 u104 104),Z2443,Z2443⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z933,Z5089,Z933,Z933⟩,⟨Z1552,Z6460,Z1552,Z1552⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R Z7722 u46 46) u110 110),(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨Z393,Z4272,Z393,Z393⟩,⟨Z1109,Z5282,Z1109,Z1109⟩,⟨Z1765,Z6730,Z1765,Z1765⟩,(R u121 Z2977 121)⟩,⟨⟨Z642,(R Z4735 u8 8),Z642,Z642⟩,⟨(R Z1250 u120 120),Z5596,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2217 u108 108),Z6980,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3260⟩,⟨⟨Z790,(R Z4844 u8 8),Z790,Z790⟩,⟨(R u91 Z1428 91),Z6068,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2523 121),Z7407,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3458⟩⟩,⟨⟨⟨Z182,Z3875,Z182,Z182⟩,⟨(R u91 Z982 91),Z5115,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1591 91),Z6519,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2858 u117 117),(R Z7810 u104 104),(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨(R u74 Z489 74),Z4428,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u118 Z1137 118),(R Z5375 u36 36),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6785 u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z3074⟩,⟨⟨(R u74 Z698 74),(R Z4762 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1331 u10 10),Z5736,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2290 37),Z7030,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3277⟩,⟨⟨Z815,(R (R Z4867 u8 8) u36 36),Z815,Z815⟩,⟨(R u85 Z1487 85),Z6125,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2600,(R Z7466 u104 104),Z2600,Z2600⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z872 65),(R Z5014 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1517,(R Z6318 u104 104),Z1517,Z1517⟩,⟨(R u56 Z2652 56),(R (R (R Z7540 u46 46) u104 104) u110 110),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z287,(R Z4024 u8 8),Z287,Z287⟩,⟨Z1025,(R Z5154 u36 36),Z1025,Z1025⟩,⟨Z1635,(R Z6625 u104 104),Z1635,Z1635⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z546 91),(R Z4560 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1189 85),Z5432,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1970 37),(R Z6861 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z3179 u46 46) u54 54)⟩,⟨⟨Z751,(R Z4792 u8 8),Z751,Z751⟩,⟨(R u91 Z1383 91),Z5799,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2420,(R (R (R Z7146 u46 46) u104 104) u110 110),Z2420,Z2420⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z918,Z5072,Z918,Z918⟩,⟨Z1539,(R (R Z6377 u46 46) u110 110),Z1539,Z1539⟩,⟨Z2693,(R (R Z7673 u46 46) u110 110),Z2693,Z2693⟩⟩,⟨⟨(R Z348 u69 69),Z4136,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1041,Z5184,Z1041,Z1041⟩,⟨Z1654,Z6696,Z1654,Z1654⟩,(R u57 Z2949 57)⟩,⟨⟨Z596,Z4668,Z596,Z596⟩,⟨Z1228,Z5487,Z1228,Z1228⟩,⟨(R u121 Z2109 121),(R (R Z6926 u46 46) u110 110),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3234⟩,⟨⟨Z772,(R Z4812 u8 8),Z772,Z772⟩,⟨(R u27 Z1400 27),(R (R Z6006 u46 46) u110 110),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2453 44),Z7349,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3375⟩⟩,⟨⟨⟨Z141,Z3841,Z141,Z141⟩,⟨(R u27 Z941 27),Z5095,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1559 27),(R (R Z6471 u46 46) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2806,(R (R Z7782 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R Z403 u104 104),Z4296,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1123 85),Z5329,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1797,(R Z6740 u104 104),Z1797,Z1797⟩,(R u121 Z2981 121)⟩,⟨⟨Z660,(R Z4744 u8 8),Z660,Z660⟩,⟨Z1254,(R Z5616 u36 36),Z1254,Z1254⟩,⟨Z2222,(R (R Z7003 u46 46) u110 110),Z2222,Z2222⟩,Z3265⟩,⟨⟨(R Z799 u8 8),(R (R Z4849 u8 8) u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1447,(R (R Z6079 u46 46) u110 110),Z1447,Z1447⟩,⟨(R u34 Z2551 34),(R (R Z7428 u46 46) u110 110),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3471⟩⟩,⟨⟨⟨Z187,Z3881,Z187,Z187⟩,⟨Z995,Z5124,Z995,Z995⟩,⟨(R u91 Z1598 91),(R Z6570 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2867 56),(R Z7817 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 Z498 74),Z4468,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1148,(R Z5380 u36 36),Z1148,Z1148⟩,⟨(R u37 Z1879 37),Z6791,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3100⟩,⟨⟨(R u74 Z703 74),(R Z4767 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u74 Z1350 74),Z5752,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u101 Z2317 101),(R (R Z7062 u46 46) u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u56 Z3281 56)⟩,⟨⟨Z820,(R Z4876 u8 8),Z820,Z820⟩,⟨Z1501,(R (R Z6146 u46 46) u110 110),Z1501,Z1501⟩,⟨Z2621,(R (R Z7477 u46 46) u110 110),Z2621,Z2621⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z825,(R Z4889 u8 8),Z825,Z825⟩,⟨Z1506,Z6168,Z1506,Z1506⟩,⟨Z2632,Z7484,Z2632,Z2632⟩⟩,⟨⟨Z192,(R Z3980 u8 8),Z192,Z192⟩,⟨Z1008,Z5130,Z1008,Z1008⟩,⟨Z1618,Z6586,Z1618,Z1618⟩,⟨(R u56 Z2878 56),(R (R Z7839 u46 46) u110 110),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u74 Z506 74),Z4512,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u85 Z1176 85),Z5389,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1894 101),Z6820,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z714 74),(R Z4776 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1362 27),(R Z5768 u36 36),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2386,(R (R Z7089 u46 46) u110 110),Z2386,Z2386⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z896,Z5026,Z896,Z896⟩,⟨Z1525,(R (R Z6328 u46 46) u110 110),Z1525,Z1525⟩,⟨Z2662,(R (R Z7553 u46 46) u110 110),Z2662,Z2662⟩⟩,⟨⟨(R Z298 u69 69),(R Z4048 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1030,Z5162,Z1030,Z1030⟩,⟨Z1643,(R (R Z6656 u46 46) u110 110),Z1643,Z1643⟩,(R u121 Z2937 121)⟩,⟨⟨(R u91 Z557 91),(R Z4584 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1201,Z5457,Z1201,Z1201⟩,⟨(R u101 Z1995 101),(R (R Z6873 u46 46) u110 110),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u118 Z3186 118)⟩,⟨⟨Z757,(R Z4799 u8 8),Z757,Z757⟩,⟨(R u91 Z1389 91),Z5852,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2432,(R (R Z7161 u46 46) u110 110),Z2432,Z2432⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3778,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z924,Z5079,Z924,Z924⟩,⟨Z1545,Z6385,Z1545,Z1545⟩,⟨(R Z2699 u120 120),Z7683,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z381,Z4164,Z381,Z381⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z5198 u36 36),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6715,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z616 u108 108),Z4692,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1235,Z5506,Z1235,Z1235⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z6944,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,Z3246⟩,⟨⟨Z777,(R Z4827 u8 8),Z777,Z777⟩,⟨(R u91 Z1421 91),Z6026,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R Z7383 u46 46) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,Z3384⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,⟨(R u91 Z967 91),Z5107,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1570 27),Z6498,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u56 Z2815 56),Z7793,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4332 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u118 (R u85 Z1128 85) 118),(R Z5353 u36 36),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1813,(R Z6771 u104 104),Z1813,Z1813⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z670 u69 69),(R Z4755 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5675,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2230 44),(R Z7012 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3270⟩,⟨⟨Z807,(R Z4858 u8 8),Z807,Z807⟩,⟨(R Z1473 u21 21),Z6096,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2571,Z7440,Z2571,Z2571⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z829,(R Z4901 u8 8),Z829,Z829⟩,⟨Z1510,(R (R Z6269 u46 46) u110 110),Z1510,Z1510⟩,⟨Z2644,Z7507,Z2644,Z2644⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z3996 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1014,Z5136,Z1014,Z1014⟩,⟨Z1626,Z6596,Z1626,Z1626⟩,(R u57 Z2915 57)⟩,⟨⟨(R u74 Z510 74),Z4528,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1181,Z5409,Z1181,Z1181⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6835,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u121 Z3137 121)⟩,⟨⟨Z728,(R Z4783 u8 8),Z728,Z728⟩,⟨(R u27 Z1371 27),(R Z5773 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2401,(R (R Z7112 u46 46) u110 110),Z2401,Z2401⟩,Z3300⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3644,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z906,Z5059,Z906,Z906⟩,⟨Z1529,Z6336,Z1529,Z1529⟩,⟨Z2677,(R (R Z7637 u46 46) u110 110),Z2677,Z2677⟩⟩,⟨⟨(R Z322 u8 8),(R Z4084 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1034,Z5172,Z1034,Z1034⟩,⟨Z1647,(R (R Z6665 u46 46) u110 110),Z1647,Z1647⟩,(R u121 Z2942 121)⟩,⟨⟨Z570,Z4612,Z570,Z570⟩,⟨(R u56 Z1208 56),(R Z5464 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1999 101),Z6886,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3197⟩,⟨⟨Z761,(R (R Z4803 u8 8) u36 36),Z761,Z761⟩,⟨(R u91 Z1393 91),(R (R Z5930 u46 46) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2440 44),(R (R Z7301 u46 46) u110 110),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3787,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z930,Z5085,Z930,Z930⟩,⟨Z1549,Z6398,Z1549,Z1549⟩,⟨(R u118 Z2798 118),(R (R Z7718 u46 46) u110 110),(R u118 Z2798 118),(R u118 Z2798 118)⟩⟩,⟨⟨Z387,Z4244,Z387,Z387⟩,⟨Z1095,Z5215,Z1095,Z1095⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6726,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,(R u121 Z2974 121)⟩,⟨⟨Z625,Z4724,Z625,Z625⟩,⟨Z1244,(R Z5544 u36 36),Z1244,Z1244⟩,⟨Z2209,Z6973,Z2209,Z2209⟩,Z3257⟩,⟨⟨Z783,(R Z4838 u8 8),Z783,Z783⟩,⟨(R u91 Z1425 91),Z6054,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),Z7400,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3405⟩⟩,⟨⟨⟨Z176,Z3868,Z176,Z176⟩,⟨(R u91 Z977 91),Z5112,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1585 91),(R (R Z6512 u46 46) u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2854 u117 117) u120 120),(R (R (R Z7806 u46 46) u104 104) u110 110),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4384 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1133,Z5370,Z1133,Z1133⟩,⟨Z1854,Z6781,Z1854,Z1854⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z679,(R Z4759 u8 8),Z679,Z679⟩,⟨Z1307,(R Z5715 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2239 44),(R (R Z7025 u46 46) u110 110),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3274⟩,⟨⟨Z812,(R (R Z4863 u8 8) u36 36),Z812,Z812⟩,⟨(R u85 Z1481 85),Z6109,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u118 Z2585 118),Z7460,(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4956 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1514,Z6293,Z1514,Z1514⟩,⟨(R u56 Z2648 56),(R (R Z7533 u46 46) u110 110),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4012 u8 8) u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1019,Z5146,Z1019,Z1019⟩,⟨Z1631,(R (R (R Z6608 u46 46) u104 104) u110 110),Z1631,Z1631⟩,(R u57 Z2929 57)⟩,⟨⟨(R u27 Z524 27),Z4548,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1186 85),(R Z5421 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1961 37),Z6855,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z737,(R Z4787 u8 8),Z737,Z737⟩,⟨(R u91 Z1380 91),(R Z5787 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2414,(R (R Z7139 u46 46) u110 110),Z2414,Z2414⟩,Z3309⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3663,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z913,Z5066,Z913,Z913⟩,⟨Z1536,Z6366,Z1536,Z1536⟩,⟨Z2687,Z7656,Z2687,Z2687⟩⟩,⟨⟨Z334,Z4112,Z334,Z334⟩,⟨Z1038,Z5180,Z1038,Z1038⟩,⟨Z1651,(R (R Z6672 u46 46) u110 110),Z1651,Z1651⟩,Z2946⟩,⟨⟨(R u44 Z585 44),Z4644,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u56 Z1216 56),(R Z5470 u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2096 121),Z6897,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3211⟩,⟨⟨Z768,(R Z4808 u8 8),Z768,Z768⟩,⟨(R u27 Z1397 27),Z5986,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2444,(R (R Z7314 u46 46) u110 110),Z2444,Z2444⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z934,Z5090,Z934,Z934⟩,⟨Z1553,(R Z6462 u104 104),Z1553,Z1553⟩,⟨(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R (R Z7770 u46 46) u104 104) u110 110),(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R u118 (R Z2802 u117 117) 118) u120 120)⟩⟩,⟨⟨Z396,(R Z4276 u36 36),Z396,Z396⟩,⟨Z1112,Z5297,Z1112,Z1112⟩,⟨(R (R Z1786 u33 33) u36 36),Z6732,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u121 Z2978 121)⟩,⟨⟨Z643,(R Z4738 u8 8),Z643,Z643⟩,⟨(R Z1251 u120 120),Z5601,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2219 u108 108),(R (R Z6986 u46 46) u110 110),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3262⟩,⟨⟨Z793,(R Z4846 u8 8),Z793,Z793⟩,⟨(R u91 Z1429 91),(R Z6072 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2529 121),Z7410,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3463⟩⟩,⟨⟨⟨Z184,Z3876,Z184,Z184⟩,⟨Z985,Z5116,Z985,Z985⟩,⟨(R u91 Z1592 91),Z6520,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2864 56),(R Z7811 u104 104),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4432 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u118 Z1139 118),(R Z5376 u36 36),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6787 u46 46) u110 110),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z3089⟩,⟨⟨Z699,(R Z4763 u8 8),Z699,Z699⟩,⟨Z1344,Z5737,Z1344,Z1344⟩,⟨(R u37 Z2291 37),Z7032,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u56 Z3278 56)⟩,⟨⟨Z817,(R Z4869 u8 8),Z817,Z817⟩,⟨(R u85 Z1493 85),Z6126,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2615,(R Z7467 u104 104),Z2615,Z2615⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z5018 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1518,(R Z6319 u104 104),Z1518,Z1518⟩,⟨(R u56 Z2654 56),(R Z7541 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4028 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1026,(R Z5155 u36 36),Z1026,Z1026⟩,⟨Z1636,(R Z6626 u104 104),Z1636,Z1636⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z548 91),(R Z4564 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1190 85),Z5436,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1971 37),(R Z6862 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3180 u54 54)⟩,⟨⟨Z752,(R Z4793 u8 8),Z752,Z752⟩,⟨(R u91 Z1384 91),Z5820,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2427,(R Z7150 u104 104),Z2427,Z2427⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z920,Z5074,Z920,Z920⟩,⟨Z1540,(R (R Z6378 u46 46) u110 110),Z1540,Z1540⟩,⟨(R Z2694 u120 120),(R (R Z7674 u46 46) u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z349 u69 69),Z4148,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1069 85),Z5185,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1655,Z6697,Z1655,Z1655⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z602 74),Z4672,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1229,Z5488,Z1229,Z1229⟩,⟨Z2112,Z6928,Z2112,Z2112⟩,Z3236⟩,⟨⟨Z773,(R Z4814 u8 8),Z773,Z773⟩,⟨(R u27 Z1401 27),(R (R Z6008 u46 46) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2454 44),(R (R Z7364 u46 46) u110 110),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3854,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z945 27),Z5099,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1560 27),(R (R Z6472 u46 46) u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u56 Z2807 56),(R (R Z7783 u46 46) u110 110),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R Z404 u104 104),Z4304,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1124 85),(R Z5330 u36 36),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1799,(R (R Z6742 u46 46) u110 110),Z1799,Z1799⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z665 u69 69),(R Z4751 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5636,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2224 44),Z7005,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u56 Z3266 56)⟩,⟨⟨(R Z801 u8 8),(R Z4852 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1450,(R (R Z6080 u46 46) u110 110),Z1450,Z1450⟩,⟨(R u34 Z2557 34),Z7429,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3472⟩⟩,⟨⟨⟨Z188,Z3882,Z188,Z188⟩,⟨Z1001,Z5125,Z1001,Z1001⟩,⟨Z1606,(R Z6572 u104 104),Z1606,Z1606⟩,⟨(R u56 Z2868 56),(R (R Z7833 u46 46) u110 110),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4476 u36 36),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1158,(R Z5381 u36 36),Z1158,Z1158⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6792,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R Z3101 u108 108)⟩,⟨⟨Z705,(R Z4768 u8 8),Z705,Z705⟩,⟨Z1351,(R Z5760 u36 36),Z1351,Z1351⟩,⟨(R u101 Z2320 101),Z7071,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u56 Z3282 56)⟩,⟨⟨Z821,(R Z4882 u8 8),Z821,Z821⟩,⟨Z1502,(R (R Z6148 u46 46) u110 110),Z1502,Z1502⟩,⟨Z2623,(R (R Z7478 u46 46) u110 110),Z2623,Z2623⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z826,(R Z4891 u8 8),Z826,Z826⟩,⟨Z1507,Z6237,Z1507,Z1507⟩,⟨Z2639,Z7485,Z2639,Z2639⟩⟩,⟨⟨Z193,(R Z3984 u8 8),Z193,Z193⟩,⟨Z1011,Z5131,Z1011,Z1011⟩,⟨Z1620,Z6588,Z1620,Z1620⟩,⟨(R u56 Z2879 56),(R (R Z7842 u46 46) u110 110),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4516 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u85 Z1177 85),Z5401,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1895 101),(R (R Z6823 u46 46) u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z721 u110 110),(R Z4777 u8 8),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u27 Z1363 27),(R Z5769 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2388,Z7090,Z2388,Z2388⟩,Z3294⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3639,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z898,Z5029,Z898,Z898⟩,⟨Z1526,Z6332,Z1526,Z1526⟩,⟨(R u56 Z2665 56),(R (R Z7555 u46 46) u110 110),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z300,Z4060,Z300,Z300⟩,⟨Z1031,Z5163,Z1031,Z1031⟩,⟨Z1644,(R (R Z6657 u46 46) u110 110),Z1644,Z1644⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z558 91),(R Z4588 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1202,Z5461,Z1202,Z1202⟩,⟨(R u101 Z1996 101),Z6877,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z3188⟩,⟨⟨Z758,(R Z4800 u8 8),Z758,Z758⟩,⟨(R u91 Z1390 91),Z5854,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2433,(R (R Z7162 u46 46) u110 110),Z2433,Z2433⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3780,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z925,Z5081,Z925,Z925⟩,⟨Z1546,Z6386,Z1546,Z1546⟩,⟨(R u37 Z2714 37),(R (R Z7699 u46 46) u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z382,Z4180,Z382,Z382⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5199,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6716,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z618,Z4700,Z618,Z618⟩,⟨Z1238,Z5507,Z1238,Z1238⟩,⟨Z2170,Z6945,Z2170,Z2170⟩,Z3247⟩,⟨⟨Z778,(R (R Z4828 u8 8) u36 36),Z778,Z778⟩,⟨(R u91 Z1422 91),Z6028,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2485 u104 104) u110 110),(R (R Z7384 u46 46) u110 110),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3385⟩⟩,⟨⟨⟨Z173,Z3862,Z173,Z173⟩,⟨(R u91 Z970 91),Z5108,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1571 27),Z6500,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2824,Z7796,Z2824,Z2824⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4360,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5354,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1814,(R (R Z6773 u46 46) u110 110),Z1814,Z1814⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z671,(R Z4756 u8 8),Z671,Z671⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5677,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2233 44),(R Z7015 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3271⟩,⟨⟨Z808,(R (R Z4860 u8 8) u36 36),Z808,Z808⟩,⟨(R u85 Z1475 85),Z6098,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u118 Z2574 118),(R Z7453 u104 104),(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z830,(R Z4902 u8 8),Z830,Z830⟩,⟨Z1511,(R (R Z6272 u46 46) u110 110),Z1511,Z1511⟩,⟨Z2645,(R (R Z7516 u46 46) u110 110),Z2645,Z2645⟩⟩,⟨⟨Z247,(R Z4000 u8 8),Z247,Z247⟩,⟨Z1015,Z5137,Z1015,Z1015⟩,⟨Z1628,(R (R (R Z6605 u46 46) u104 104) u110 110),Z1628,Z1628⟩,(R u57 Z2920 57)⟩,⟨⟨(R u74 Z511 74),Z4532,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1182,Z5415,Z1182,Z1182⟩,⟨Z1958,(R Z6848 u104 104),Z1958,Z1958⟩,(R u121 Z3138 121)⟩,⟨⟨Z731,(R Z4784 u8 8),Z731,Z731⟩,⟨(R u27 Z1377 27),(R Z5774 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2404,Z7116,Z2404,Z2404⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z5061,Z907,Z907⟩,⟨Z1530,Z6341,Z1530,Z1530⟩,⟨Z2681,(R Z7652 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z323 u8 8),Z4088,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1035,Z5175,Z1035,Z1035⟩,⟨Z1648,(R (R Z6666 u46 46) u110 110),Z1648,Z1648⟩,(R u121 Z2943 121)⟩,⟨⟨(R u44 Z574 44),Z4616,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u56 Z1210 56),(R Z5466 u36 36),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2000 101),Z6889,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u118 Z3199 118)⟩,⟨⟨Z763,(R Z4804 u8 8),Z763,Z763⟩,⟨Z1394,Z5956,Z1394,Z1394⟩,⟨(R u44 Z2441 44),Z7303,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z931,Z5086,Z931,Z931⟩,⟨Z1550,Z6400,Z1550,Z1550⟩,⟨(R u118 Z2799 118),(R (R Z7719 u46 46) u110 110),(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨Z390,Z4252,Z390,Z390⟩,⟨Z1106,Z5221,Z1106,Z1106⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6727,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,(R u121 Z2975 121)⟩,⟨⟨Z639,Z4728,Z639,Z639⟩,⟨Z1248,(R Z5550 u36 36),Z1248,Z1248⟩,⟨Z2211,(R (R Z6976 u46 46) u110 110),Z2211,Z2211⟩,Z3258⟩,⟨⟨Z784,(R Z4840 u8 8),Z784,Z784⟩,⟨(R u91 Z1426 91),Z6058,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2497 57),(R Z7403 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3441⟩⟩,⟨⟨⟨Z180,Z3873,Z180,Z180⟩,⟨(R u91 Z979 91),Z5113,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1586 91),Z6517,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2855 u117 117) u120 120),(R (R (R Z7807 u46 46) u104 104) u110 110),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4412,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u118 Z1134 118),Z5372,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6782,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z3052⟩,⟨⟨Z685,(R Z4760 u8 8),Z685,Z685⟩,⟨Z1329,(R Z5716 u36 36),Z1329,Z1329⟩,⟨(R u44 Z2242 44),(R (R Z7026 u46 46) u110 110),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u56 Z3275 56)⟩,⟨⟨Z813,(R (R Z4865 u8 8) u36 36),Z813,Z813⟩,⟨(R u85 Z1482 85),Z6113,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2591 u98 98),(R (R (R Z7462 u46 46) u104 104) u110 110),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z866 65),Z4959,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1515,Z6305,Z1515,Z1515⟩,⟨Z2649,Z7534,Z2649,Z2649⟩⟩,⟨⟨(R Z272 u38 38),(R Z4016 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1021,(R Z5151 u36 36),Z1021,Z1021⟩,⟨Z1632,(R Z6614 u104 104),Z1632,Z1632⟩,(R u121 Z2930 121)⟩,⟨⟨(R u91 Z541 91),Z4552,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1187 85),Z5424,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1962 37),(R (R (R Z6857 u46 46) u104 104) u110 110),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z3155 u117 117)⟩,⟨⟨Z739,(R Z4788 u8 8),Z739,Z739⟩,⟨(R u91 Z1381 91),Z5789,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2415,Z7141,Z2415,Z2415⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z914,Z5067,Z914,Z914⟩,⟨Z1537,(R Z6371 u104 104),Z1537,Z1537⟩,⟨Z2688,(R (R (R Z7661 u46 46) u104 104) u110 110),Z2688,Z2688⟩⟩,⟨⟨Z336,Z4116,Z336,Z336⟩,⟨Z1039,Z5181,Z1039,Z1039⟩,⟨Z1652,Z6688,Z1652,Z1652⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z592 74),Z4648,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u56 Z1219 56),(R Z5472 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u121 Z2102 121),Z6899,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3219⟩,⟨⟨Z770,(R Z4810 u8 8),Z770,Z770⟩,⟨(R u27 Z1398 27),Z5994,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2445,(R (R Z7337 u46 46) u110 110),Z2445,Z2445⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3833,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z935,Z5091,Z935,Z935⟩,⟨(R u27 Z1554 27),(R (R Z6469 u46 46) u110 110),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R u118 (R Z2803 u117 117) 118) u120 120),(R Z7772 u104 104),(R (R u118 (R Z2803 u117 117) 118) u120 120),(R (R u118 (R Z2803 u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z401 u104 104),Z4284,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1117 u21 21) u54 54),(R Z5317 u36 36),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6733,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u121 Z2979 121)⟩,⟨⟨Z647,(R (R Z4741 u8 8) u36 36),Z647,Z647⟩,⟨(R Z1252 u120 120),Z5606,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2220 u108 108),Z6988,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3263⟩,⟨⟨Z796,(R Z4847 u8 8),Z796,Z796⟩,⟨(R u91 Z1430 91),(R (R Z6077 u46 46) u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2537 u117 117),Z7425,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3469⟩⟩,⟨⟨⟨Z185,Z3879,Z185,Z185⟩,⟨Z989,(R Z5117 u36 36),Z989,Z989⟩,⟨(R u91 Z1596 91),Z6525,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2865 56),(R Z7813 u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z495 74),Z4460,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u118 Z1140 118),(R Z5377 u36 36),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6788,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3096⟩,⟨⟨Z700,(R Z4765 u8 8),Z700,Z700⟩,⟨(R u74 Z1345 74),Z5750,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2313 101),Z7033,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u56 Z3279 56)⟩,⟨⟨Z818,(R Z4874 u8 8),Z818,Z818⟩,⟨Z1496,Z6128,Z1496,Z1496⟩,⟨Z2616,(R (R Z7474 u46 46) u110 110),Z2616,Z2616⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z883,(R Z5020 u36 36),Z883,Z883⟩,⟨Z1519,(R Z6320 u104 104),Z1519,Z1519⟩,⟨Z2656,(R Z7544 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R Z295 u69 69),(R Z4032 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1027,(R Z5156 u36 36),Z1027,Z1027⟩,⟨Z1640,(R Z6627 u104 104),Z1640,Z1640⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z550 91),(R Z4568 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1193,Z5441,Z1193,Z1193⟩,⟨(R u37 Z1972 37),(R (R Z6869 u46 46) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z3181 u46 46)⟩,⟨⟨Z753,(R Z4794 u8 8),Z753,Z753⟩,⟨(R u91 Z1385 91),Z5829,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2429,(R Z7151 u104 104),Z2429,Z2429⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3750,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z921,Z5075,Z921,Z921⟩,⟨Z1541,(R (R Z6379 u46 46) u110 110),Z1541,Z1541⟩,⟨(R Z2695 u120 120),(R (R Z7676 u46 46) u110 110),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z350 u69 69),(R Z4152 u36 36),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1070 85),Z5190,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1656,Z6698,Z1656,Z1656⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z603 74),Z4676,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1230,Z5491,Z1230,Z1230⟩,⟨Z2117,Z6934,Z2117,Z2117⟩,Z3239⟩,⟨⟨Z774,(R (R Z4816 u8 8) u36 36),Z774,Z774⟩,⟨(R u27 Z1402 27),Z6016,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2455,(R (R (R Z7371 u46 46) u104 104) u110 110),Z2455,Z2455⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3858,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z954 27),Z5102,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1564 27),Z6478,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u56 Z2810 56),(R (R Z7785 u46 46) u110 110),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R Z405 u104 104),Z4308,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5331,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1801,Z6743,Z1801,Z1801⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z666 u69 69),(R Z4752 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5661,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2226 44),Z7007,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3267⟩,⟨⟨(R Z802 u8 8),(R Z4853 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1457,Z6082,Z1457,Z1457⟩,⟨(R u34 Z2561 34),Z7430,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3475⟩⟩,⟨⟨⟨Z189,Z3883,Z189,Z189⟩,⟨Z1002,Z5126,Z1002,Z1002⟩,⟨Z1608,(R (R Z6577 u46 46) u110 110),Z1608,Z1608⟩,⟨(R u56 Z2869 56),(R (R Z7835 u46 46) u110 110),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z500 74),Z4480,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1170 u21 21),Z5385,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1889 101),(R Z6798 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u74 Z708 74),(R Z4770 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u74 Z1352 74),(R Z5761 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2322 101),(R (R Z7076 u46 46) u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3283⟩,⟨⟨Z822,(R Z4886 u8 8),Z822,Z822⟩,⟨Z1503,Z6156,Z1503,Z1503⟩,⟨Z2626,Z7479,Z2626,Z2626⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32710 ok32710)
