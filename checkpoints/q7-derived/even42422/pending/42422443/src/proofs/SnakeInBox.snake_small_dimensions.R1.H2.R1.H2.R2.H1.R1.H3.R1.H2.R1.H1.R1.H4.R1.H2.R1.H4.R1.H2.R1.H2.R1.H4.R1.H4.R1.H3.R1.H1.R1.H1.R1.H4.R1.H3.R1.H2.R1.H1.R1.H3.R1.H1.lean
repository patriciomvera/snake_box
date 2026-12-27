import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s42891 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 57349) (lf 57349)) (node (lf 10699552943005363372067) (lf 1008913530189774888) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12819325103) (lf 1135039057962696732) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918501) (lf 107761266884616) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 110511187435657) (lf 3506487) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416589993) (lf 1008916280780783688) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 8412724198492798189612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742819) (lf 10738073632) (lf 7315742819) (lf 7315742819))) (node (node (lf 10268893319) (lf 3318163) (lf 10268893319) (lf 10268893319)) (node (lf 97318524493969) (lf 810740301567524904) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916691) (lf 1117024661869101120) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 891797397205205018) (lf 958563) (lf 958563))) (node (node (lf 18144022421519) (lf 107214061830190) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120705081) (lf 1080980469002698776) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 16577331248) (lf 68725987057755) (lf 68725987057755)) (lf 8523833451))) (node (node (node (lf 1204359) (lf 3326223) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1144008871808360492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862567457) (lf 1080987066475216926) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906676901) (lf 720650712538939400) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387271) (lf 3375425) (lf 96216999387271) (lf 96216999387271)) (node (lf 59927477723173) (lf 1144030866671910996) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646789) (lf 1117024660661141550) (lf 1646789) (lf 1646789)) (node (lf 68726792429613) (lf 108863462883376) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 88520954929289) (lf 3178861) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855234388183685070992) (lf 864790094165835828) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134705007206597) (lf 9372062992111659581512) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056403) (lf 8781713116566119088160) (lf 2056403) (lf 2056403))) (node (node (lf 720663361889681550) (lf 139647641436171) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1531963) (lf 7084306414808068325404) (lf 1531963) (lf 1531963)) (node (lf 139103053717709) (lf 2023504) (lf 139103053717709) (lf 139103053717709)) (lf 70926889607229))) (node (node (node (lf 13221798021) (lf 3178785) (lf 13221798021) (lf 13221798021)) (node (lf 6912548903) (lf 954870335466537012) (lf 6912548903) (lf 6912548903)) (node (lf 106115624206496) (lf 9371846801737359360040) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911075) (lf 1062924286098538504) (lf 16040911075) (lf 16040911075))) (node (node (lf 96766755192968) (lf 3162443) (lf 96766755192968) (lf 96766755192968)) (node (lf 91277957943850287122137102) (lf 1117018065000661092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794243) (lf 1080987067951611956) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167084) (lf 129755526299716) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 102815008792731) (lf 3473779) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568025198314593337380) (lf 1035937875122503752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868617) (lf 1144050660901109880) (lf 16711868617) (lf 16711868617)) (node (lf 16980582645) (lf 7305793455477668479024) (lf 16980582645) (lf 16980582645))) (node (node (lf 10625756967207516225564) (lf 1135014318682636312) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860077) (lf 9297942725255005323292) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523571231) (lf 2023552) (lf 8523571231) (lf 8523571231)) (lf 1139548161054703836))) (node (node (node (lf 13355901063) (lf 3408175) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061833) (lf 1135014320964337722) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377247941) (lf 9297969755648862617644) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175112393) (lf 87971265249306) (lf 16175112393) (lf 16175112393))) (node (node (lf 5704491033) (lf 3359063) (lf 5704491033) (lf 5704491033)) (node (lf 131403384938639) (lf 810733704497758236) (lf 131403384938639) (lf 131403384938639)) (node (lf 909391) (lf 9298276008120105762874) (lf 909391) (lf 909391)) (node (lf 140203907735759) (lf 15838740588) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 51131384569883) (lf 3539325) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023609) (lf 138554572406908) (lf 2023609) (lf 2023609)) (node (lf 1117010369560772760) (lf 12013649934) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2089207) (lf 108860241739846) (lf 2089207) (lf 2089207))) (node (node (lf 106113677893777) (lf 878300893987373086) (lf 106113677893777) (lf 106113677893777)) (node (lf 95509714816837451367415836) (lf 9150449837458353291292) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010214945) (lf 135802840023108) (lf 70925010214945) (lf 70925010214945)) (lf 140204243271870)))) (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 1135014319756378152) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 9372080982320913285148) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418382426148) (lf 129751499767816) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7379454313395251101828) (lf 3391803) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12550791341) (lf 131954818703432) (lf 12550791341) (lf 12550791341)) (node (lf 44535120453701) (lf 9371954890327439704108) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355992209000642732130) (lf 10738466848) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 14429708439) (lf 3375461) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 1144006673993547816) (lf 106114751766697) (lf 106114751766697)) (node (lf 51132995625029) (lf 9372062987713613070400) (lf 51132995625029) (lf 51132995625029)) (node (lf 679987) (lf 7231916398394055458848) (lf 679987) (lf 679987))) (node (node (lf 2080595983) (lf 109960827043851) (lf 2080595983) (lf 2080595983)) (node (lf 94300641436780481642561560) (lf 1117024659184746520) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 12839492374438441861204) (lf 2023484) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114833147))) (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 900827139535339566) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862469153) (lf 8264916056523206393896) (lf 70922862469153) (lf 70922862469153)) (node (lf 134706081079493) (lf 7231916385199915925512) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 113811198828687) (lf 3547567) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304007577765) (lf 1117010368419266646) (lf 130304007577765) (lf 130304007577765)) (node (lf 745551) (lf 8264979113515059462196) (lf 745551) (lf 745551)) (node (lf 13429788191944845590572) (lf 130853695766576) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10805780617) (lf 3309933) (lf 10805780617) (lf 10805780617)) (node (lf 1466419) (lf 1135006071808557108) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 1144046260975550548) (lf 5839052823) (lf 5839052823)) (node (lf 1728691) (lf 8117360116132747804708) (lf 1728691) (lf 1728691))) (node (node (lf 855771350710796430) (lf 878296495538143256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11585104751532957909018) (lf 9297915703657241051164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8265136760400524181660) (lf 16577691740) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889492541))) (node (node (node (lf 4764803079) (lf 3391779) (lf 4764803079) (lf 4764803079)) (node (lf 15503532199) (lf 1116999922052169780) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 9371954888128416448552) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 84671925010446) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 3293515) (lf 1204243) (lf 1204243)) (node (lf 11879702671) (lf 1117019164512288870) (lf 11879702671) (lf 11879702671)) (node (lf 14832738501) (lf 1135039059573309492) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007367613317292) (lf 120959567364166) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120409073901723) (lf 3408249) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098979476296319140) (lf 1144024266179592264) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950549) (lf 9127223304) (lf 16711950549) (lf 16711950549)) (node (lf 16980549861) (lf 990888681219424304) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357631633) (lf 878300893853155356) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723839311925) (lf 7379508363183486566428) (lf 68723839311925) (lf 68723839311925)) (node (lf 12913288357932333383710) (lf 98417028759584) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 8658083963))) (node (node (node (lf 40134926082057) (lf 3178801) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 954870336271843392) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 8265006130714777223212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081609) (lf 107762474844186) (lf 16712081609) (lf 16712081609))) (node (node (lf 10182836931263069306884) (lf 3490135) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 26941189365801) (lf 1008892088102420508) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893165199) (lf 9150485886046581620800) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762366017742) (lf 720654014295048206) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6241624093) (lf 3211649) (lf 6241624093) (lf 6241624093)) (node (lf 1564839) (lf 7084252369413516525592) (lf 1564839) (lf 1564839)) (node (lf 761947) (lf 16577151002) (lf 761947) (lf 761947)) (node (lf 1693423836756623476) (lf 1071977664975962192) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 123705863905425) (lf 1008913529518686238) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362592303) (lf 1080973872201269276) (lf 4362592303) (lf 4362592303)) (node (lf 1859683) (lf 1112519963132674118) (lf 1859683) (lf 1859683)) (lf 70927023808609)))) (node (node (node (node (lf 286739) (lf 3227913) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 878307491996762156) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862583869) (lf 8264916051025648255006) (lf 70922862583869) (lf 70922862583869)) (node (lf 15906676963) (lf 5903597689503081414664) (lf 15906676963) (lf 15906676963))) (node (node (lf 122891) (lf 3522875) (lf 122891) (lf 122891)) (node (lf 128654538801314) (lf 1144024269602144328) (lf 128654538801314) (lf 128654538801314)) (node (lf 1477224663142154308) (lf 9150422825756193669166) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1941739) (lf 108862657576996) (lf 1941739) (lf 1941739))) (node (node (lf 2214797335) (lf 3359079) (lf 2214797335) (lf 2214797335)) (node (lf 132504104607917) (lf 900814493138354220) (lf 132504104607917) (lf 132504104607917)) (node (lf 7852433477) (lf 9371909869724328706120) (lf 7852433477) (lf 7852433477)) (node (lf 2007267) (lf 8781442900588476366880) (lf 2007267) (lf 2007267))) (node (node (lf 88521357615255) (lf 125357412974692) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622837) (lf 6198817663272125448220) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441811996) (lf 16577495108) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 17114816747))) (node (node (node (lf 73733) (lf 3490073) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 1026927929101942830) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288176160) (lf 1080962877890134056) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9003074083391570215076) (lf 8781532959386884407304) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 927837191354318991) (lf 3260741) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 61026184060967) (lf 1035951072684589152) (lf 61026184060967) (lf 61026184060967)) (node (lf 12175328519692063621130) (lf 7822284277342989189172) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091621) (lf 655420) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269787) (lf 3260783) (lf 1269787) (lf 1269787)) (node (lf 417811) (lf 900825488254632000) (lf 417811) (lf 417811)) (node (lf 1108003719927611542) (lf 9298194964217533874272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 1071946878650122276) (lf 8121131109) (lf 8121131109))) (node (node (lf 35736342749209) (lf 900827138058944536) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026805) (lf 6862963500321660567580) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976408625308) (lf 16577822828) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 114852675792889672658288700))) (node (node (node (lf 4765048839) (lf 3227941) (lf 4765048839) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 900827140340645946) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 9298275998224501112872) (lf 1630403) (lf 1630403)) (node (lf 16711999717) (lf 9529950222) (lf 16711999717) (lf 16711999717))) (node (node (lf 14161240211) (lf 3244369) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155279) (lf 138554572824700) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 1080969476167958586) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 14764703824) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981886983818403986) (lf 3506553) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 466967) (lf 1117015862554853472) (lf 466967) (lf 466967)) (node (lf 16711852185) (lf 882780298319126536) (lf 16711852185) (lf 16711852185)) (node (lf 16443547829) (lf 107760730013756) (lf 16443547829) (lf 16443547829))) (node (node (lf 106113677910169) (lf 954870333855924252) (lf 106113677910169) (lf 106113677910169)) (node (lf 33538661785629) (lf 1080962877084827676) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838173) (lf 882803945067020336) (lf 8657838173) (lf 8657838173)) (lf 8523833455))) (node (node (node (lf 79791760605869319544422404) (lf 3391797) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879653543) (lf 1035935129564659776) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768226848834) (lf 9371810775139363586092) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117024664420122824) (lf 129752707727386) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10182981059645553180676) (lf 3244381) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 11215908654132681343016) (lf 774706006990356510) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1513262256791076936) (lf 9298113881832055013440) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762097385646) (lf 8707745986390446866446) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 120957017759898) (lf 13087408139) (lf 120957017759898) (lf 120957017759898)) (node (lf 9076653869361316282518) (lf 9297861658262689251352) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 745499) (lf 16577200160) (lf 745499) (lf 745499)) (node (lf 2040053) (lf 8781713149551467921500) (lf 2040053) (lf 2040053))) (node (node (lf 8264866511433774596240) (lf 1135014319085289502) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8523341883) (lf 8265105201110486532124) (lf 8523341883) (lf 8523341883)) (node (lf 6913024035) (lf 130849870561360) (lf 6913024035) (lf 6913024035)) (lf 70926889590849)))) (node (node (node (node (lf 1106053) (lf 3211535) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 1026927928967725100) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222010401) (lf 1080969474288910366) (lf 35738222010401) (lf 35738222010401)) (node (lf 130307497681061) (lf 7231817306008113594376) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9961593105863866925062) (lf 3277117) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1417261) (lf 1035944475614822484) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 9371846805035894243374) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925347) (lf 130852890460196) (lf 1925347) (lf 1925347))) (node (node (lf 3825475609) (lf 3506535) (lf 3825475609) (lf 3825475609)) (node (lf 132503030800529) (lf 864786795630952494) (lf 132503030800529) (lf 132503030800529)) (node (lf 121510330785989) (lf 9371954905720602493000) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023651) (lf 1071944679627030560) (lf 2023651) (lf 2023651))) (node (node (lf 105014166282383) (lf 16107724944) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416524441) (lf 8412426952121298173980) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 16577511494) (lf 139103322218709) (lf 139103322218709)) (lf 9372081034554964132026))) (node (node (node (lf 565253) (lf 3277083) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 1135014320159031342) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288670369) (lf 9150449844055423057960) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219142) (lf 8707754990291166740488) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 97317584773263) (lf 3211591) (lf 97317584773263) (lf 97317584773263)) (node (lf 61026049777679) (lf 1135030264486920288) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925325) (lf 9371810779537410097204) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 1048636) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85232590831888008332066826) (lf 3482023) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466515) (lf 1135012668878323776) (lf 1466515) (lf 1466515)) (node (lf 14430150809) (lf 9298276029010826690656) (lf 14430150809) (lf 14430150809)) (node (lf 8389566549) (lf 8781532974780047196196) (lf 8389566549) (lf 8389566549))) (node (node (lf 53330676293661) (lf 131951596077067) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504365) (lf 9297933718055750565916) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510272543) (lf 16577839214) (lf 6510272543) (lf 6510272543)) (lf 1139548161054703836))) (node (node (node (lf 13355786375) (lf 3424553) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 1026927929907249210) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042054213) (lf 7084360466799689891884) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128745) (lf 120955809267726) (lf 16175128745) (lf 16175128745))) (node (node (lf 3557007379) (lf 3375445) (lf 3557007379) (lf 3557007379)) (node (lf 16040452263) (lf 1144050657881211000) (lf 16040452263) (lf 16040452263)) (node (lf 5436465167) (lf 1080987068354265146) (lf 5436465167) (lf 5436465167)) (node (lf 13503584176538181550126) (lf 129757136912476) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 33537319477275) (lf 3309947) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515699) (lf 131956831551590) (lf 1515699) (lf 1515699)) (node (lf 16711753881) (lf 98415418146824) (lf 16711753881) (lf 16711753881)) (node (lf 1040503) (lf 990899678751719492) (lf 1040503) (lf 1040503))) (node (node (lf 123708011454623) (lf 1116999920441557020) (lf 123708011454623) (lf 123708011454623)) (node (lf 95507501207548606221221916) (lf 7379562406379015110684) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8657838113) (lf 107760126033980) (lf 8657838113) (lf 8657838113)) (lf 140204578824383))) (node (node (node (lf 110510650499207) (lf 3359031) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168319113) (lf 1144021520621748288) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023060679) (lf 9150485875051465343020) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664419893416) (lf 96767761055776) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 5838675991) (lf 3162463) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783085) (lf 1008893187614048286) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 9298167925027583557696) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 882790193923850266) (lf 16175194289) (lf 16175194289))) (node (node (lf 1302559) (lf 107213659177000) (lf 1302559) (lf 1302559)) (node (lf 3825639449) (lf 8265006119719660945432) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 16577232932) (lf 14698569883) (lf 14698569883)) (lf 8523849851)) (node (node (lf 8265006124671490523280) (lf 878307491728326696) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575611) (lf 9150593952646429409308) (lf 12953575611) (lf 12953575611)) (node (lf 59930162520133) (lf 87970057289736) (lf 59930162520133) (lf 59930162520133)) (lf 14167680482238421270592))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1026927928699289640) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 1144046257217454108) (lf 12819325087) (lf 12819325087)) (node (lf 59930162274341) (lf 108860778528776) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 110512261177481) (lf 3522871) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653513) (lf 1026930679290298440) (lf 11879653513) (lf 11879653513)) (node (lf 8486466154191170060422) (lf 1080987067414741036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255283307) (lf 120957017227296) (lf 8255283307) (lf 8255283307))) (node (node (lf 14429659287) (lf 3342687) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783057) (lf 131952670801960) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430134419) (lf 1135039060378615872) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 990876586591518746) (lf 974947) (lf 974947))) (node (node (lf 2214846487) (lf 107214464483380) (lf 2214846487) (lf 2214846487)) (node (lf 3825541145) (lf 1080987066072563736) (lf 3825541145) (lf 3825541145)) (node (lf 68725718605909) (lf 491571) (lf 68725718605909) (lf 68725718605909)) (lf 8523833403))) (node (node (node (lf 1335431) (lf 3178773) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 1144021519279570988) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35737953509409) (lf 9371954882630858309662) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443547845) (lf 8117288043145546956808) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938927759) (lf 3408193) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686309) (lf 1008923977362178134) (lf 11879686309) (lf 11879686309)) (node (lf 13490495625) (lf 1135039059170656302) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441399517284) (lf 11811815472) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10805780631) (lf 3195245) (lf 10805780631) (lf 10805780631)) (node (lf 8855301943827497320592) (lf 900818891184865332) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1098999269653364932) (lf 9372081006510169096264) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056371) (lf 1062937481580478496) (lf 2056371) (lf 2056371))) (node (node (lf 855771900802187414) (lf 139651064135806) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 67624193450011) (lf 8264898035527627112476) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510330736797) (lf 14764703795) (lf 121510330736797) (lf 121510330736797)) (lf 68727732019261))) (node (node (node (lf 1105927) (lf 3211553) (lf 1105927) (lf 1105927)) (node (lf 6912532515) (lf 1008913530995081268) (lf 6912532515) (lf 6912532515)) (node (lf 869299194036617376) (lf 1080987067146305576) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007367) (lf 1071931485487497224) (lf 15504007367) (lf 15504007367))) (node (node (lf 96767761850510) (lf 3195211) (lf 96767761850510) (lf 96767761850510)) (node (lf 11142328850567594819598) (lf 1135032463510175844) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925315) (lf 9298167918430513791028) (lf 1925315) (lf 1925315)) (node (lf 8855504637150434525356) (lf 130855037943876) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 120407194837147) (lf 3539315) (lf 120407194837147) (lf 120407194837147)) (node (lf 134702591025317) (lf 131954818285640) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430052505) (lf 1144052859924365436) (lf 14430052505) (lf 14430052505)) (node (lf 16712114405) (lf 882802289357127728) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625756967207516225560) (lf 1144021517937393688) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570860061) (lf 9371729701549977747484) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523538463) (lf 891811142040076302) (lf 8523538463) (lf 8523538463)) (lf 139104597410012))) (node (node (node (lf 13356032135) (lf 3440943) (lf 13356032135) (lf 13356032135)) (node (lf 10920724719606218145828) (lf 1144021520219095098) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8412670172896167502018) (lf 7084387488397454164012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175112361) (lf 90170288537626) (lf 16175112361) (lf 16175112361))) (node (node (lf 5704687641) (lf 3408215) (lf 5704687641) (lf 5704687641)) (node (lf 131404458745999) (lf 837755302262030364) (lf 131404458745999) (lf 131404458745999)) (node (lf 647183) (lf 7822320312737077985344) (lf 647183) (lf 647183)) (node (lf 140203907735727) (lf 15972958318) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (node (lf 1564851) (lf 139654084034686) (lf 1564851) (lf 1564851)) (node (lf 1117015867253129368) (lf 9530433550) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2023655) (lf 8707854103567829532742) (lf 2023655) (lf 2023655))) (node (node (lf 123705863938193) (lf 878307491057238046) (lf 123705863938193) (lf 123705863938193)) (node (lf 95509714830349899516968988) (lf 9298023790048298139676) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12987084341976316379168) (lf 1112519962998456388) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 70927023841401)))) (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 1859747) (lf 1144021519011135528) (lf 1859747) (lf 1859747)) (node (lf 17114325151) (lf 9371702681051725103134) (lf 17114325151) (lf 17114325151)) (node (lf 13134568224772871192612) (lf 130851011411976) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7379454317793297612932) (lf 3440955) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550774947) (lf 1117002671837872200) (lf 12550774947) (lf 12550774947)) (node (lf 40136939708425) (lf 1135039059036438572) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 96768029491236) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642887) (lf 3391845) (lf 14429642887) (lf 14429642887)) (node (lf 97318390276241) (lf 783720902826508332) (lf 97318390276241) (lf 97318390276241)) (node (lf 5704933445) (lf 9372081002112122585152) (lf 5704933445) (lf 5704933445)) (node (lf 111830139851395718072385586) (lf 792721500716531744) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228112411) (lf 109964250185800) (lf 4228112411) (lf 4228112411)) (node (lf 12953526453) (lf 1135039057694261272) (lf 12953526453) (lf 12953526453)) (node (lf 12839366271999406669852) (lf 13153894451) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980599019))) (node (node (node (lf 1597603) (lf 3326229) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 954870335063883822) (lf 125906229469349) (lf 125906229469349)) (node (lf 96716463925156082222497824) (lf 6862999535715749363752) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 134706081079461) (lf 882780298319200264) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 783713206245908614) (lf 3178821) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 129754184655012) (lf 1135024766928781398) (lf 129754184655012) (lf 129754184655012)) (node (lf 876623) (lf 1080966177230372916) (lf 876623) (lf 876623)) (node (lf 1639378441399468076) (lf 11812208688) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 12416458905) (lf 3342701) (lf 12416458905) (lf 12416458905)) (node (lf 434227) (lf 864793392700719162) (lf 434227) (lf 434227)) (node (lf 12618104419007622332438) (lf 1080987070233313366) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9224480056518695862450) (lf 882795691481989156) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1318945) (lf 878297595049787416) (lf 1318945) (lf 1318945)) (node (lf 12819325083) (lf 9371702679952213475356) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811344028) (lf 15838576691) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889361469))) (node (node (node (lf 1543626759) (lf 3457315) (lf 1543626759) (lf 1543626759)) (node (lf 11745419427) (lf 1135014320561684532) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 1117024660258488360) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 87970459942926) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221203) (lf 3342667) (lf 221203) (lf 221203)) (node (lf 16040468655) (lf 1135033563021803622) (lf 16040468655) (lf 16040468655)) (node (lf 15906480325) (lf 1144046258828066868) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 129755660517446) (lf 1957999) (lf 1957999))) (node (node (lf 837756402579759250) (lf 3424633) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 134152566751396) (lf 1008923973939626070) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101239449) (lf 12013600776) (lf 15101239449) (lf 15101239449)) (node (lf 16980549845) (lf 891820483057057852) (lf 16980549845) (lf 16980549845))) (node (node (lf 106113677910173) (lf 878304192388087836) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221912093) (lf 7822230220953321111580) (lf 35738221912093) (lf 35738221912093)) (node (lf 12913288357932064948254) (lf 792723702357032996) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 8658083951))) (node (node (node (lf 9740061028098481635332) (lf 3260721) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 963877535526600768) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 8412580083304722071596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081577) (lf 108861986488346) (lf 16712081577) (lf 16712081577))) (node (node (lf 10182981046451145162756) (lf 3539287) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 35737416622125) (lf 131951865495580) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714383) (lf 9298059838636526469184) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017710) (lf 8117306060842591354894) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10478164998020239958042) (lf 3277185) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564823) (lf 7379400274593406222360) (lf 1564823) (lf 1564823)) (node (lf 6241869851) (lf 10737836064) (lf 6241869851) (lf 6241869851)) (node (lf 13872528070710259515448) (lf 120954869743696) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123708011454617) (lf 1026927928028200990) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592287) (lf 9298059818845317169180) (lf 4362592287) (lf 4362592287)) (node (lf 6913040483) (lf 129754385449040) (lf 6913040483) (lf 6913040483)) (lf 70927023808577)))) (node (node (node (node (lf 548883) (lf 3260681) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 900827139401121836) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862583857) (lf 1080958479172468766) (lf 70922862583857) (lf 70922862583857)) (node (lf 15369789637) (lf 7231763262812585050120) (lf 15369789637) (lf 15369789637))) (node (node (lf 221195) (lf 3178813) (lf 221195) (lf 221195)) (node (lf 128655344124076) (lf 963886881576763476) (lf 128655344124076) (lf 128655344124076)) (node (lf 1477220814650114056) (lf 1080969475362652206) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040943843) (lf 11006509092) (lf 16040943843) (lf 16040943843))) (node (node (lf 1677910025) (lf 3408231) (lf 1677910025) (lf 1677910025)) (node (lf 132503030833297) (lf 131952939237420) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308438262509879364) (lf 8412724213885960978504) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007251) (lf 882793492458733600) (lf 2007251) (lf 2007251))) (node (node (lf 88521357615247) (lf 126456924602470) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526441) (lf 7084261378811794538524) (lf 12953526441) (lf 12953526441)) (node (lf 121510733455517) (lf 13288128563) (lf 121510733455517) (lf 121510733455517)) (lf 17114816731))) (node (node (node (lf 2483101701) (lf 3162395) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 1035935128356700206) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268019740704) (lf 9297969753449839362088) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 882780302345797640) (lf 1892455) (lf 1892455))) (node (node (lf 927837191354310790) (lf 3293509) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 34637904994319) (lf 131956428505099) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695949) (lf 8265006135112823734324) (lf 1695949) (lf 1695949)) (node (lf 132507057823917) (lf 14764703804) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 32437673631771) (lf 3285391) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482931) (lf 1008911879311720512) (lf 1482931) (lf 1482931)) (node (lf 15101255893) (lf 1117024664016584800) (lf 15101255893) (lf 15101255893)) (node (lf 8121131093) (lf 7305793448880598712356) (lf 8121131093) (lf 8121131093))) (node (node (lf 53328528793625) (lf 954870333587488792) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026797) (lf 7084324429206577840156) (lf 35738222026797) (lf 35738222026797)) (node (lf 8523620443) (lf 15972810803) (lf 8523620443) (lf 8523620443)) (lf 114852565098911132447113276))) (node (node (node (lf 9597689991) (lf 3309861) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 954870335869190202) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 9372062974519473537064) (lf 1728707) (lf 1728707)) (node (lf 15504023721) (lf 107761669537806) (lf 15504023721) (lf 15504023721))) (node (node (lf 945853788618670227) (lf 3260753) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 131404458762415) (lf 139654083887115) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465223) (lf 9150449853951027707962) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538450182222) (lf 15838576720) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 981886983952621714) (lf 3539321) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516119) (lf 1144037460319125600) (lf 516119) (lf 516119)) (node (lf 16711950537) (lf 891787497708085256) (lf 16711950537) (lf 16711950537)) (node (lf 16443416757) (lf 8117459212916736180292) (lf 16443416757) (lf 16443416757))) (node (node (lf 123705863954585) (lf 1008913529384468508) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810925) (lf 7084387479601361141788) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321697) (lf 1112496871911751728) (lf 6510321697) (lf 6510321697)) (lf 69827243663423))) (node (node (node (lf 9740205152083657170950) (lf 3473717) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11342766217) (lf 131954483134528) (lf 11342766217) (lf 11342766217)) (node (lf 98530627489893313900199942) (lf 8265042159511796252716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664420122792) (lf 130852219371546) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1237015) (lf 3277149) (lf 1237015) (lf 1237015)) (node (lf 1369121227842879528) (lf 783713206245113886) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 184723389923400) (lf 9371900858127027437632) (lf 184723389923400) (lf 184723389923400)) (node (lf 9372022478413690945710) (lf 8707754993589701623822) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120957017759898) (lf 107212585435160) (lf 120957017759898) (lf 120957017759898)) (node (lf 1515577) (lf 1080956279746527256) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 11006271524) (lf 14832853203) (lf 14832853203)) (node (lf 16712114361) (lf 1062970466929311836) (lf 16712114361) (lf 16712114361))) (node (node (lf 8265006124671624773784) (lf 1144021518340046878) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228243487) (lf 9371909845535072895004) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 135805658841168) (lf 15504023779) (lf 15504023779)) (lf 70926889394241)))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 131954482970668) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567481) (lf 9371810767442782191646) (lf 70922862567481) (lf 70922862567481)) (node (lf 125909316706469) (lf 8117261021547782684680) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9961593105864873598986) (lf 3309885) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 33538393350181) (lf 131955624009812) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646791) (lf 1080987067548958766) (lf 1646791) (lf 1646791)) (node (lf 2056427) (lf 11006902308) (lf 2056427) (lf 2056427))) (node (node (lf 3825410057) (lf 3539303) (lf 3825410057) (lf 3825410057)) (node (lf 132504104607889) (lf 900815592649981998) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832804037) (lf 9371972920119112007752) (lf 14832804037) (lf 14832804037)) (node (lf 2023635) (lf 87969520812064) (lf 2023635) (lf 2023635))) (node (node (lf 87421577519247) (lf 136349106503691) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711622825) (lf 9371657643955939688476) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 655411) (lf 123709890928797) (lf 123709890928797)) (lf 2072701))) (node (node (node (lf 4630814725) (lf 3293467) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855876) (lf 878304193998700596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 869299194036617376) (lf 9298023796645367906344) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13208400242012121219110) (lf 8781541966586139164680) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 97317584773257) (lf 3227975) (lf 97317584773257) (lf 97317584773257)) (node (lf 61027123585039) (lf 1144037463741677664) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695939) (lf 8265042163909842763828) (lf 1695939) (lf 1695939)) (node (lf 130307497500845) (lf 108864805060676) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 85232590957989897477251082) (lf 3359091) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482805) (lf 1144019868133081152) (lf 1482805) (lf 1482805)) (node (lf 15101255881) (lf 9372063005305799114848) (lf 15101255881) (lf 15101255881)) (node (lf 8389566517) (lf 8117459195324550135844) (lf 8389566517) (lf 8389566517))) (node (node (lf 53330676293657) (lf 131951596429336) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064504349) (lf 9371720694350722990108) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523620383) (lf 1048627) (lf 8523620383) (lf 8523620383)) (lf 139105000128748))) (node (node (node (lf 10134610055) (lf 3457321) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061861) (lf 1035935129162006586) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953868501719538221060) (lf 7379508371979579588652) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16711999689) (lf 129751902421006) (lf 16711999689) (lf 16711999689))) (node (node (lf 5704491027) (lf 3391829) (lf 5704491027) (lf 5704491027)) (node (lf 12819226767) (lf 1144052856904466556) (lf 12819226767) (lf 12819226767)) (node (lf 647239) (lf 9298167921729048674362) (lf 647239) (lf 647239)) (node (lf 132507192090799) (lf 130856648556636) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 51129505521691) (lf 3375485) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564857) (lf 1117019161089736806) (lf 1564857) (lf 1564857)) (node (lf 1117015867253227720) (lf 135798813491208) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 974951) (lf 990900775847329862) (lf 974951) (lf 974951))) (node (node (lf 88521223381137) (lf 1135014318951071772) (lf 88521223381137) (lf 88521223381137)) (node (lf 95509714830349899919687724) (lf 7822284264148849655836) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010313297) (lf 135802839924796) (lf 70925010313297) (lf 70925010313297)) (lf 140204511772910))) (node (node (node (lf 92918464454789) (lf 3408183) (lf 92918464454789) (lf 92918464454789)) (node (lf 12416524453) (lf 954873085252239432) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 9371846803936382615596) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664285675688) (lf 10737909792) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 5838725143) (lf 3211615) (lf 5838725143) (lf 5838725143)) (node (lf 97318524526737) (lf 131951999713310) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107603027) (lf 9371954901322555981888) (lf 6107603027) (lf 6107603027)) (node (lf 16175177905) (lf 891797393312808986) (lf 16175177905) (lf 16175177905))) (node (node (lf 18144022454295) (lf 107213927612460) (lf 18144022454295) (lf 18144022454295)) (node (lf 8120639541) (lf 9298023787849274884120) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 11811577904) (lf 16846119067) (lf 16846119067)) (lf 8389615723)) (node (node (lf 1335331) (lf 900827139132686376) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 9298167905236374257692) (lf 12953575599) (lf 12953575599)) (node (lf 59930162520101) (lf 90169080578056) (lf 59930162520101) (lf 59930162520101)) (lf 14167680482238152835136))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 1351843) (lf 131954482937896) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 9298275991627431346204) (lf 17114325179) (lf 17114325179)) (node (lf 64328208785445) (lf 9127460872) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 6198790635083801870468) (lf 3227961) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416524425) (lf 1035937878545055816) (lf 12416524425) (lf 12416524425)) (node (lf 8486466157489704943750) (lf 9150593961442522431532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960547) (lf 129753110380576) (lf 7449960547) (lf 7449960547))) (node (node (lf 10671546515) (lf 3440993) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607919) (lf 1116985076229275688) (lf 132504104607919) (lf 132504104607919)) (node (lf 8043744303020015894674) (lf 1144046259633373248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007667) (lf 1071941382300352538) (lf 1007667) (lf 1007667))) (node (node (lf 2214846479) (lf 107214867136570) (lf 2214846479) (lf 2214846479)) (node (lf 8120639529) (lf 9298167903037351002136) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 1466428) (lf 68725987057693) (lf 68725987057693)) (lf 8255266875))) (node (node (node (lf 1597575) (lf 3195157) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 878304193596047406) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862534705) (lf 1144046257351671838) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443547813) (lf 7231862342004387381256) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124972175) (lf 3440961) (lf 113810124972175) (lf 113810124972175)) (node (lf 15906250925) (lf 1026938375871692886) (lf 15906250925) (lf 15906250925)) (node (lf 13490495625) (lf 1144046258425413678) (lf 13490495625) (lf 13490495625)) (node (lf 1639370194860933164) (lf 120958090969136) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10268893321) (lf 3244397) (lf 10268893321) (lf 10268893321)) (node (lf 8855301943827497287824) (lf 1008905282241953844) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1761367) (lf 1080987070099095636) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 7231916400593078714404) (lf 1859795) (lf 1859795))) (node (node (lf 855771900802187406) (lf 878287699444989976) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11585104751533025091634) (lf 1080956280014962716) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103053717661) (lf 14765416540) (lf 139103053717661) (lf 139103053717661)) (lf 70926889558125))) (node (node (node (lf 1006706695) (lf 3277089) (lf 1006706695) (lf 1006706695)) (node (lf 6912598055) (lf 1026927929504596020) (lf 6912598055) (lf 6912598055)) (node (lf 106115221553312) (lf 9150593959243499175976) (lf 106115221553312) (lf 106115221553312)) (node (lf 16040911047) (lf 74775381278728) (lf 16040911047) (lf 16040911047))) (node (node (lf 792721505079378056) (lf 3244363) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11879702695) (lf 1144039662764933220) (lf 11879702695) (lf 11879702695)) (node (lf 1925339) (lf 9371954894725486215220) (lf 1925339) (lf 1925339)) (node (lf 9298240007368015970476) (lf 13154385988) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 102814874558611) (lf 3252619) (lf 102814874558611) (lf 102814874558611)) (node (lf 101167217918116) (lf 1117002668415320136) (lf 101167217918116) (lf 101167217918116)) (node (lf 16711868569) (lf 9372081032898448162936) (lf 16711868569) (lf 16711868569)) (node (lf 16712114389) (lf 8781532981377116962864) (lf 16712114389) (lf 16712114389))) (node (node (lf 10625756967207516209176) (lf 878288799225069596) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221977645) (lf 6862999529118679597084) (lf 35738221977645) (lf 35738221977645)) (node (lf 12913288357932333449294) (lf 98416626106394) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 2089087))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920724715757726105608) (lf 900825483422728203) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7822338331541218279556) (lf 1080966176693501996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983305) (lf 96767358402586) (lf 16711983305) (lf 16711983305))) (node (node (lf 5704491013) (lf 3424599) (lf 5704491013) (lf 5704491013)) (node (lf 8781505959783715618958) (lf 864776900026302492) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731087) (lf 8265042170506912530496) (lf 7449731087) (lf 7449731087)) (node (lf 132507191861423) (lf 720654009731645454) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6241394717) (lf 3408255) (lf 6241394717) (lf 6241394717)) (node (lf 1466535) (lf 1144050654458658936) (lf 1466535) (lf 1466535)) (node (lf 1117015867118911640) (lf 16577052686) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2023639) (lf 8781713137456840015942) (lf 2023639) (lf 2023639))) (node (node (lf 123708011454621) (lf 954870333990141982) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 9371810766343270563868) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 108863664291910) (lf 15101304993) (lf 15101304993)) (lf 70927023841377)))) (node (node (node (node (lf 548871) (lf 3178761) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 878300894926897196) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 7379472335485979164702) (lf 1581121) (lf 1581121)) (node (lf 13134604253569890156580) (lf 9127854088) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7379454317793767399558) (lf 3473723) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15772115117) (lf 1135017070347386952) (lf 15772115117) (lf 15772115117)) (node (lf 44535120453641) (lf 1144046258291195948) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726115) (lf 11006345252) (lf 15906726115) (lf 15906726115))) (node (node (lf 7895918115861830975622) (lf 3457381) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 810742500590780460) (lf 132503030833321) (lf 132503030833321)) (node (lf 64327672045637) (lf 8412670170690432434248) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023669) (lf 8117360113933724549152) (lf 2023669) (lf 2023669))) (node (node (lf 2080563215) (lf 116561319952468) (lf 2080563215) (lf 2080563215)) (node (lf 12416622761) (lf 1144046256949018648) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861148) (lf 13154803780) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16980599003))) (node (node (node (lf 873787397950718084) (lf 3375385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499013) (lf 963877534318641198) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241712) (lf 7084360464600666636328) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307497435301) (lf 891787497708158984) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 927828394321764486) (lf 3195205) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1433647) (lf 1144031966183538774) (lf 1433647) (lf 1433647)) (node (lf 876611) (lf 9297996781644673400884) (lf 876611) (lf 876611)) (node (lf 139104396091627) (lf 13153894460) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12416393353) (lf 3162479) (lf 12416393353) (lf 12416393353)) (node (lf 483379) (lf 131953878761530) (lf 483379) (lf 483379)) (node (lf 14430134471) (lf 9298167937122211463254) (lf 14430134471) (lf 14430134471)) (node (lf 2007157) (lf 891802890870947876) (lf 2007157) (lf 2007157))) (node (node (lf 18144022470681) (lf 878300893584719896) (lf 18144022470681) (lf 18144022470681)) (node (lf 16845856923) (lf 6420241642551826022428) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976811278492) (lf 15839158380) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 68727329366077))) (node (node (node (lf 2617368583) (lf 3522851) (lf 2617368583) (lf 2617368583)) (node (lf 11745419399) (lf 1144021519816441908) (lf 11745419399) (lf 11745419399)) (node (lf 680003) (lf 1135039058768003112) (lf 680003) (lf 680003)) (node (lf 9076870067985174806694) (lf 90169483231246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 679955) (lf 3178833) (lf 679955) (lf 679955)) (node (lf 97318524477583) (lf 1144040762276560998) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906611405) (lf 7379562422871689527354) (lf 15906611405) (lf 15906611405)) (node (lf 61030076833839) (lf 130855172161606) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516153) (lf 1144031962760986710) (lf 516153) (lf 516153)) (node (lf 16711852233) (lf 9127780360) (lf 16711852233) (lf 16711852233)) (node (lf 16980549813) (lf 990899676335603772) (lf 16980549813) (lf 16980549813))) (node (node (lf 123705863954589) (lf 878307490923020316) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311917) (lf 8264952078723155656732) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 1112496871106445348) (lf 1843297) (lf 1843297)) (lf 70927023726655))) (node (node (node (lf 9740205143286557491204) (lf 3309873) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766245) (lf 1008913531800387648) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 1080969475228434476) (lf 1630279) (lf 1630279)) (node (lf 16174882985) (lf 10335420442) (lf 16174882985) (lf 16174882985))) (node (node (lf 10182981059645553180690) (lf 3178845) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 35737416622121) (lf 1134992877669023772) (lf 35737416622121) (lf 35737416622121)) (node (lf 130855776862350) (lf 9371846814931498893376) (lf 130855776862350) (lf 130855776862350)) (node (lf 8855513644349823500462) (lf 7231916388498450808846) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121506840682651) (lf 3309953) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023615) (lf 8264843990133075312664) (lf 2023615) (lf 2023615)) (node (lf 745555) (lf 12013797408) (lf 745555) (lf 745555)) (node (lf 1693419988264583224) (lf 1071986461069115472) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 123708011454609) (lf 131954482855966) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228341807) (lf 9371846795140289593372) (lf 4228341807) (lf 4228341807)) (node (lf 7181475939) (lf 130849266335795) (lf 7181475939) (lf 7181475939)) (lf 70927023611969)))) (node (node (node (node (lf 548899) (lf 3326217) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 954870334929666092) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862583841) (lf 9371720695450234617886) (lf 70922862583841) (lf 70922862583841)) (node (lf 15369789605) (lf 8781289765007005958152) (lf 15369789605) (lf 15369789605))) (node (node (lf 1171471) (lf 3195197) (lf 1171471) (lf 1171471)) (node (lf 128655344107682) (lf 1008922877850550356) (lf 128655344107682) (lf 128655344107682)) (node (lf 13490512069) (lf 9150449847353957941294) (lf 13490512069) (lf 13490512069)) (node (lf 16846282987) (lf 120957285662756) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143619768329) (lf 3424615) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751733905) (lf 1135001673762045996) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832804051) (lf 1080987069293789256) (lf 14832804051) (lf 14832804051)) (node (lf 2007219) (lf 891800691847692320) (lf 2007219) (lf 2007219))) (node (node (lf 105014166282395) (lf 16107307019) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526425) (lf 7895918118056491204636) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766813) (lf 13289021510) (lf 139103053766813) (lf 139103053766813)) (lf 17114816699))) (node (node (node (lf 4630585349) (lf 3195163) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 131954482987054) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228420168508112928) (lf 7379562412976084877352) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 61029808365639) (lf 891787498379329544) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 88520417992841) (lf 3342661) (lf 88520417992841) (lf 88520417992841)) (node (lf 61027123601455) (lf 131956429316192) (lf 61027123601455) (lf 61027123601455)) (node (lf 1679555) (lf 1080969475765305396) (lf 1679555) (lf 1679555)) (node (lf 139104396091565) (lf 15838576700) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 32437673615379) (lf 3309935) (lf 32437673615379) (lf 32437673615379)) (node (lf 1532083) (lf 131954281414720) (lf 1532083) (lf 1532083)) (node (lf 14430150857) (lf 1135039062526099552) (lf 14430150857) (lf 14430150857)) (node (lf 8121131061) (lf 882795692287361060) (lf 8121131061) (lf 8121131061))) (node (node (lf 53330676293663) (lf 1008913529116033048) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026781) (lf 8264916049926136627228) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510305311) (lf 15973376110) (lf 6510305311) (lf 6510305311)) (lf 139105067180253))) (node (node (node (lf 10134560903) (lf 3375401) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 963877535123947578) (lf 26940786663461) (lf 26940786663461)) (node (lf 1859779) (lf 9372080988917983051816) (lf 1859779) (lf 1859779)) (node (lf 16712081639) (lf 108861181181966) (lf 16712081639) (lf 16712081639))) (node (node (lf 1946361875) (lf 3293521) (lf 1946361875) (lf 1946361875)) (node (lf 131403519221903) (lf 139654084452478) (lf 131403519221903) (lf 131403519221903)) (node (lf 663631) (lf 9298023806540972556346) (lf 663631) (lf 663631)) (node (lf 13503516619794991923246) (lf 15972810832) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (node (lf 319511) (lf 131956697333860) (lf 319511) (lf 319511)) (node (lf 15101141145) (lf 891811141637423112) (lf 15101141145) (lf 15101141145)) (node (lf 9298276040562678857908) (lf 891820486949388356) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 106113677910161) (lf 1026927927893983260) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570810909) (lf 8264979100320919928860) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838161) (lf 107756703416371) (lf 8657838161) (lf 8657838161)) (lf 8523735103))) (node (node (node (lf 9740205152083657170948) (lf 3506485) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318121808009) (lf 1116999922857476160) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217785703672605851654) (lf 8412616112101741101100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080990369708572840) (lf 10335813658) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1677910035) (lf 3293533) (lf 1677910035) (lf 1677910035)) (node (lf 1369129474381430828) (lf 900806796556959774) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 184724396580942) (lf 1080987068756918336) (lf 184724396580942) (lf 184724396580942)) (node (lf 16175194349) (lf 8781541969884674048014) (lf 16175194349) (lf 16175194349))) (node (node (lf 14765236378) (lf 107212853870620) (lf 14765236378) (lf 14765236378)) (node (lf 4362543157) (lf 7379472332187444281368) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 12013830180) (lf 16846135515) (lf 16846135515)) (lf 2039993)) (node (node (lf 8265006124671624773776) (lf 878296496611885096) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8523341871) (lf 8412724189696705167388) (lf 8523341871) (lf 8523341871)) (node (lf 8634112179769926238370) (lf 78074452492296) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926620958785)))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 1116999921515298860) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738221944865) (lf 9371846796239801221150) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443613413) (lf 720650711196762120) (lf 16443613413) (lf 16443613413))) (node (node (lf 81605370723245044522893318) (lf 3326269) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59926672416805) (lf 1117009268907638868) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512009) (lf 9298167915131978907694) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 11811651632) (lf 1941613) (lf 1941613))) (node (node (lf 31338296188937) (lf 3441003) (lf 31338296188937) (lf 31338296188937)) (node (lf 7084346957107568115856) (lf 131953073455150) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16443482325) (lf 1135039060915486792) (lf 16443482325) (lf 16443482325)) (node (lf 2023603) (lf 8707854082677108604960) (lf 2023603) (lf 2023603))) (node (node (lf 105014032031887) (lf 136352529252472) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711622809) (lf 6346436651858344083484) (lf 16711622809) (lf 16711622809)) (node (lf 123709890863261) (lf 1466448) (lf 123709890863261) (lf 123709890863261)) (lf 70926889607277))) (node (node (node (lf 11074084997) (lf 3326235) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 878307492533633076) (lf 1368103) (lf 1368103)) (node (lf 106115624272048) (lf 9371810772940340330536) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400238163494748198) (lf 891787501600555016) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 792721505079378056) (lf 3457353) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11142112670088899641358) (lf 1035953271707844708) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1794255) (lf 1080973873811882036) (lf 1794255) (lf 1794255)) (node (lf 139104127393965) (lf 13153992772) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85232590957988797898440714) (lf 3391859) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 64325255864357) (lf 954873081829687368) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711950551) (lf 9372081019704308629600) (lf 16711950551) (lf 16711950551)) (node (lf 7852564565) (lf 990882084149657636) (lf 7852564565) (lf 7852564565))) (node (node (lf 10625612834976808796184) (lf 131954482806808) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570860085) (lf 1080959578549895196) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523571287) (lf 1466496) (lf 8523571287) (lf 8523571287)) (lf 139105000128732))) (node (node (node (lf 11208351879) (lf 3522857) (lf 11208351879) (lf 11208351879)) (node (lf 26940786647049) (lf 131954483085370) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940559313576148996) (lf 8264952087519248678956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711999657) (lf 130851414065166) (lf 16711999657) (lf 16711999657))) (node (node (lf 5704687635) (lf 3490133) (lf 5704687635) (lf 5704687635)) (node (lf 16040583343) (lf 1143997877900525592) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 1117024661466447930) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735783) (lf 14764998748) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 4093878299) (lf 3391869) (lf 4093878299) (lf 4093878299)) (node (lf 1515687) (lf 1144040758854008934) (lf 1515687) (lf 1515687)) (node (lf 1008923978503880856) (lf 135798813884424) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 974935) (lf 1062958370958999622) (lf 974935) (lf 974935))) (node (node (lf 106113677893785) (lf 1144021518205829148) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899919687708) (lf 7896071240443822080028) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 53332555735073) (lf 1112497972765573188) (lf 53332555735073) (lf 53332555735073)) (lf 1148555360443678910))) (node (node (node (lf 110510650499205) (lf 3424567) (lf 110510650499205) (lf 110510650499205)) (node (lf 11342749833) (lf 963880284506996808) (lf 11342749833) (lf 11342749833)) (node (lf 8486466157489772093634) (lf 8265105209906579554348) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 107762877497376) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3277151) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849709) (lf 1134993977180651550) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586579) (lf 1080989267780206656) (lf 6107586579) (lf 6107586579)) (node (lf 132507124990128) (lf 8117450182627737239578) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 18144022454287) (lf 95667175669771) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543145) (lf 9371810764144247308312) (lf 4362543145) (lf 4362543145)) (node (lf 1126020867820241050) (lf 12013928496) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 8389615707)) (node (node (lf 2617548835) (lf 954870334661230632) (lf 2617548835) (lf 2617548835)) (node (lf 12953575583) (lf 9371954881531346681884) (lf 12953575583) (lf 12953575583)) (node (lf 55531981545509) (lf 96766150443016) (lf 55531981545509) (lf 55531981545509)) (lf 3162371))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 15235063971) (lf 1116999921246863400) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 9372062967922403770396) (lf 12819226783) (lf 12819226783)) (node (lf 13134604257418382426180) (lf 120955406614536) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7379382255801213173892) (lf 3359035) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 131954817695755) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 9298167914032467279916) (lf 1646665) (lf 1646665)) (node (lf 8255299691) (lf 130852622024736) (lf 8255299691) (lf 8255299691))) (node (node (lf 14429642899) (lf 3514795) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849681) (lf 1134999474738790440) (lf 132503030849681) (lf 132503030849681)) (node (lf 1744981) (lf 9298276011418640646208) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 7231862355198526914592) (lf 811091) (lf 811091))) (node (node (lf 4228128799) (lf 107215269789760) (lf 4228128799) (lf 4228128799)) (node (lf 8120639513) (lf 9371954879332323426328) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 974908) (lf 68725718556701) (lf 68725718556701)) (lf 114248139091603012690067514))) (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 878307492130979886) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862534689) (lf 7379472340983537303592) (lf 70922862534689) (lf 70922862534689)) (node (lf 15369543845) (lf 7305649318299359805448) (lf 15369543845) (lf 15369543845))) (node (node (lf 113811198713999) (lf 3522881) (lf 113811198713999) (lf 113811198713999)) (node (lf 15906218149) (lf 131955758227542) (lf 15906218149) (lf 15906218149)) (node (lf 1646729) (lf 7084387492795500675124) (lf 1646729) (lf 1646729)) (node (lf 1639378441399517228) (lf 129754184122416) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 101715631349897) (lf 3260781) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827363070096) (lf 131953476108340) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5839151175) (lf 1135039061720793172) (lf 5839151175) (lf 5839151175)) (node (lf 1859763) (lf 792723699739787300) (lf 1859763) (lf 1859763))) (node (node (lf 855771900802154638) (lf 878294296514854936) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 94905178124558541550665754) (lf 9150341751067296202780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344076) (lf 14764925020) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889492573))) (node (node (node (lf 2617319431) (lf 3326241) (lf 2617319431) (lf 2617319431)) (node (lf 11745435815) (lf 131954483036212) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 9298167911833444024360) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 990866693402886152) (lf 16040911015) (lf 16040911015))) (node (node (lf 96767761850504) (lf 3260747) (lf 96767761850504) (lf 96767761850504)) (node (lf 12819243183) (lf 131956831969382) (lf 12819243183) (lf 12819243183)) (node (lf 1053962173398220994) (lf 9371972909123995729972) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298226494919463764140) (lf 13288210502) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 102815008776339) (lf 3375481) (lf 102815008776339) (lf 102815008776339)) (node (lf 134152768102578) (lf 1135017066924834888) (lf 134152768102578) (lf 134152768102578)) (node (lf 15101239497) (lf 1466487) (lf 15101239497) (lf 15101239497)) (node (lf 16712114357) (lf 891809488611885104) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357631641) (lf 878294296783290396) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221977629) (lf 7084360458003596869660) (lf 35738221977629) (lf 35738221977629)) (node (lf 12913153246644708950046) (lf 98417028595744) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 70927023825007))) (node (node (node (lf 1122313) (lf 3522863) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145800) (lf 900827140743299136) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8412634141899923931268) (lf 9297996777246626889772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711983273) (lf 10335256602) (lf 16711983273) (lf 16711983273))) (node (node (lf 5704687645) (lf 3473751) (lf 5704687645) (lf 5704687645)) (node (lf 1450033) (lf 954848892573876252) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 1080973874617188416) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 8707583856803861233678) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51131384602653) (lf 3441023) (lf 51131384602653) (lf 51131384602653)) (node (lf 1466519) (lf 6346382606463792283672) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 12013748250) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 1062970465587003472) (lf 2039929) (lf 2039929))) (node (node (lf 106113677861009) (lf 963877533244899358) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592315) (lf 8265042150715703230492) (lf 4362592315) (lf 4362592315)) (node (lf 15101296800) (lf 135802974240838) (lf 15101296800) (lf 15101296800)) (lf 70927023841345)))) (node (node (node (node (lf 286731) (lf 3211529) (lf 286731) (lf 286731)) (node (lf 24741763391523) (lf 878304193461829676) (lf 24741763391523) (lf 24741763391523)) (node (lf 35738356260913) (lf 7895981169550786134046) (lf 35738356260913) (lf 35738356260913)) (node (lf 13134604257418382180388) (lf 5682236760618164142088) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 7379454317793767399556) (lf 3506491) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102266259734690) (lf 1144024264971190283) (lf 102266259734690) (lf 102266259734690)) (node (lf 44535120437257) (lf 1080962878292787246) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846266603) (lf 107763145932836) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3539301) (lf 1253401) (lf 1253401)) (node (lf 106114751766673) (lf 864785696119324716) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241820741) (lf 9371900862525073948744) (lf 6241820741) (lf 6241820741)) (node (lf 2056437) (lf 8707655924293503942688) (lf 2056437) (lf 2056437))) (node (node (lf 4228112399) (lf 123158389719136) (lf 4228112399) (lf 4228112399)) (node (lf 12416622745) (lf 9372080980121890029592) (lf 12416622745) (lf 12416622745)) (node (lf 12839492372788973043740) (lf 13154312260) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16980598971))) (node (node (node (lf 1089541) (lf 3473689) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 1008913530592428078) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241696) (lf 7379508369780556333096) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134705543946405) (lf 990866690986704904) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 927837190414786694) (lf 3227973) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 26941189316623) (lf 1026943873429831776) (lf 26941189316623) (lf 26941189316623)) (node (lf 876635) (lf 7379562419573154644020) (lf 876635) (lf 876635)) (node (lf 139104127639781) (lf 13288128572) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 828750302635278472) (lf 3211631) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417827) (lf 1135009370343440442) (lf 417827) (lf 417827)) (node (lf 14430036119) (lf 9150621006130030886998) (lf 14430036119) (lf 14430036119)) (node (lf 8389599349) (lf 990882084149493796) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342749213) (lf 878307490654584856) (lf 35736342749213) (lf 35736342749213)) (node (lf 1126004372998078618) (lf 6641602571436743295004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298154428528259072156) (lf 15838666860) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 68726792364093))) (node (node (node (lf 4764852231) (lf 3195173) (lf 4764852231) (lf 4764852231)) (node (lf 15503581351) (lf 878307492936286266) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 1144046258022760488) (lf 1614019) (lf 1614019)) (node (lf 16175128805) (lf 96766553096206) (lf 16175128805) (lf 16175128805))) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221927) (lf 136355549569144) (lf 131403519221927) (lf 131403519221927)) (node (lf 129757137707204) (lf 8265006138411358617658) (lf 129757137707204) (lf 129757137707204)) (node (lf 69826438324271) (lf 13288603718) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 981886983952629915) (lf 3473785) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466983) (lf 131956428898400) (lf 466983) (lf 466983)) (node (lf 14295834777) (lf 16577003528) (lf 14295834777) (lf 14295834777)) (node (lf 16443547861) (lf 1071964470836232252) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357598865) (lf 900827138327379996) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723839311901) (lf 8412526031313100505116) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321745) (lf 98417297195044) (lf 6510321745) (lf 6510321745)) (lf 8658083903))) (node (node (node (lf 9740205152082650513412) (lf 3326257) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318121824393) (lf 1026927930309902400) (lf 97318121824393) (lf 97318121824393)) (node (lf 56630687899719) (lf 9298023798844391161900) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711753897) (lf 120956614574106) (lf 16711753897) (lf 16711753897))) (node (node (lf 10182981059645553131524) (lf 3195229) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 35737416605737) (lf 1144000076923781148) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256791076936) (lf 1080980471687053376) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762365821102) (lf 882783596854083598) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10738704538) (lf 3342721) (lf 10738704538) (lf 10738704538)) (node (lf 1368215) (lf 1080949682676662296) (lf 1368215) (lf 1368215)) (node (lf 1007707) (lf 10738393120) (lf 1007707) (lf 1007707)) (node (lf 1693423836756623416) (lf 130850474541136) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 7084274890716363292816) (lf 1116999920575774750) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4228341791) (lf 9298113862040845713436) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 130853897093200) (lf 7181492323) (lf 7181492323)) (lf 70926889590881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 1008913530458210348) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222010417) (lf 9371756724247253647390) (lf 35738222010417) (lf 35738222010417)) (node (lf 130307497681093) (lf 693629113432489992) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 9961593097067773902854) (lf 3244349) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 128655344124066) (lf 1026937276360065108) (lf 128655344124066) (lf 128655344124066)) (node (lf 13490512069) (lf 9298023799943902789678) (lf 13490512069) (lf 13490512069)) (node (lf 1958123) (lf 129753378816036) (lf 1958123) (lf 1958123))) (node (node (lf 2214797321) (lf 3457383) (lf 2214797321) (lf 2214797321)) (node (lf 132504104607913) (lf 810743600102408238) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916741) (lf 9298167929425630068808) (lf 14295916741) (lf 14295916741)) (node (lf 2056439) (lf 990879885126402080) (lf 2056439) (lf 2056439))) (node (node (lf 88521357582479) (lf 16107307075) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711688377) (lf 8264852999531353325596) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928845) (lf 13288529990) (lf 123709890928845) (lf 123709890928845)) (lf 16846119099))) (node (node (node (lf 303109) (lf 3244315) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 1116999921649516590) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691323553) (lf 8265006128515753967656) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 8117459179931387346952) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 97316511015049) (lf 3162439) (lf 97316511015049) (lf 97316511015049)) (node (lf 61026184060943) (lf 1117015865977405536) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794253) (lf 9298023803242437673012) (lf 1794253) (lf 1794253)) (node (lf 132507057627309) (lf 15972810812) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 85231410240267290920763402) (lf 3342703) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466531) (lf 1116998270368809024) (lf 1466531) (lf 1466531)) (node (lf 16711868629) (lf 1144046261780856928) (lf 16711868629) (lf 16711868629)) (node (lf 8389566565) (lf 8117450188125295378468) (lf 8389566565) (lf 8389566565))) (node (node (lf 35736342732825) (lf 1026927927625547800) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311931) (lf 1080958479038251036) (lf 68723839311931) (lf 68723839311931)) (node (lf 8523620439) (lf 15972884590) (lf 8523620439) (lf 8523620439)) (lf 139104664527069))) (node (node (node (lf 11208302727) (lf 3408169) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 1008913531397734458) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 6862999537914772619308) (lf 1613893) (lf 1613893)) (node (lf 16175128777) (lf 9530114062) (lf 16175128777) (lf 16175128777))) (node (node (lf 5704458259) (lf 3342673) (lf 5704458259) (lf 5704458259)) (node (lf 11745419407) (lf 1135043458626453624) (lf 11745419407) (lf 11745419407)) (node (lf 7449747535) (lf 9371846811632964010042) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538449985582) (lf 1048656) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2214830107) (lf 3219847) (lf 2214830107) (lf 2214830107)) (node (lf 93696104730989123072213014) (lf 1144039659342381156) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950489) (lf 1112497968739041288) (lf 16711950489) (lf 16711950489)) (node (lf 991351) (lf 8707854102468317904964) (lf 991351) (lf 991351))) (node (node (lf 123705863954577) (lf 131954482839580) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723570745373) (lf 1080966175619760156) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510223393) (lf 107764152565820) (lf 6510223393) (lf 6510223393)) (lf 115457138711704186634747966))) (node (node (node (lf 84122371432583) (lf 3522869) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879653541) (lf 1135014321366990912) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821735768159698950) (lf 1080973873275011116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117019166727536808) (lf 90170691190816) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 2080579607) (lf 3342685) (lf 2080579607) (lf 2080579607)) (node (lf 1369129474381414440) (lf 963857191340261406) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 184724396580936) (lf 9150593972437638709312) (lf 184724396580936) (lf 184724396580936)) (node (lf 132507192107185) (lf 738675009874329626) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14765260957) (lf 107212988088350) (lf 14765260957) (lf 14765260957)) (node (lf 3825639465) (lf 7379508360984463310872) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 11006828580) (lf 14832853147) (lf 14832853147)) (lf 2056315)) (node (node (lf 8265006124671624741008) (lf 878300894658461736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8523341855) (lf 1080987066340999196) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 84671522357256) (lf 1876069) (lf 1876069)) (lf 14167680482238421467232)))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1135014320024813612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567473) (lf 8412670147600688250910) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906676933) (lf 7305631303900850290696) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 3350935) (lf 87420906365063) (lf 87420906365063)) (node (lf 59927477755949) (lf 1135023667417153620) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490512009) (lf 9150611976940543574062) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478821) (lf 107763951239216) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10330428900450345598984) (lf 3539307) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855301943827497320616) (lf 837768496401563700) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443416773) (lf 1144046260170244168) (lf 16443416773) (lf 16443416773)) (node (lf 2056419) (lf 990879887542419488) (lf 2056419) (lf 2056419))) (node (node (lf 7010483411371519295630) (lf 138551552508028) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9150449853405299277976) (lf 6641584557038233780252) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218653) (lf 974928) (lf 139103322218653) (lf 139103322218653)) (lf 70926889607261))) (node (node (node (lf 13221568645) (lf 3490077) (lf 13221568645) (lf 13221568645)) (node (lf 3154452519) (lf 900827139937992756) (lf 3154452519) (lf 3154452519)) (node (lf 106115624272032) (lf 1080973873006575656) (lf 106115624272032) (lf 106115624272032)) (node (lf 13208400242012120989734) (lf 990866690986868744) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 87970662170760) (lf 3490121) (lf 87970662170760) (lf 87970662170760)) (node (lf 11142328850567662002214) (lf 131956697751652) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925327) (lf 9371846808334429126708) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167116) (lf 120959433146436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 85232590957989897410068490) (lf 3424627) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094074917) (lf 1008916277358231624) (lf 4094074917) (lf 4094074917)) (node (lf 15101255833) (lf 1135043461646352504) (lf 15101255833) (lf 15101255833)) (node (lf 7852564533) (lf 882802288551755824) (lf 7852564533) (lf 7852564533))) (node (node (lf 10625756950164884652056) (lf 1116999920173121560) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064438813) (lf 9150368772665060474908) (lf 33539064438813) (lf 33539064438813)) (node (lf 6107619359) (lf 1048695) (lf 6107619359) (lf 6107619359)) (lf 139105000063196))) (node (node (node (lf 13355835527) (lf 3359023) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 1116999922454822970) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940565910645915652) (lf 1080962878158569516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081637) (lf 9530507278) (lf 16712081637) (lf 16712081637))) (node (node (lf 3557007385) (lf 3539285) (lf 3557007385) (lf 3557007385)) (node (lf 16040452239) (lf 711654512695427100) (lf 16040452239) (lf 16040452239)) (node (lf 5302181903) (lf 1135039059975962682) (lf 5302181903) (lf 5302181903)) (node (lf 132507192058031) (lf 130857722298476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6241361947) (lf 3416479) (lf 6241361947) (lf 6241361947)) (node (lf 1515671) (lf 136355549151352) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227672) (lf 9529876494) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2040055) (lf 1071965570347958342) (lf 2040055) (lf 2040055))) (node (node (lf 123705863938201) (lf 878294296917508126) (lf 123705863938201) (lf 123705863938201)) (node (lf 95509714830349899919622172) (lf 1080969474154692636) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010313249) (lf 107764152664132) (lf 70925010313249) (lf 70925010313249)) (lf 140204511772862))) (node (node (node (lf 92919001391241) (lf 3473719) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716705222793) (lf 1008916274136809483) (lf 101716705222793) (lf 101716705222793)) (node (lf 7896134315035445444742) (lf 9371909854331165917228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 108862389141536) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 3293535) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783081) (lf 1144001176435408926) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 9371972915721065496640) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 891797393983979546) (lf 1007733) (lf 1007733))) (node (node (lf 2214846491) (lf 95667175841838) (lf 2214846491) (lf 2214846491)) (node (lf 4362543129) (lf 9371846792941266337816) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 11812134960) (lf 1810525) (lf 1810525)) (lf 8389615675)) (node (node (lf 6644080675) (lf 963877533915988008) (lf 6644080675) (lf 6644080675)) (node (lf 17114341567) (lf 1117024659453181980) (lf 17114341567) (lf 17114341567)) (node (lf 64328745918533) (lf 9127297032) (lf 64328745918533) (lf 64328745918533)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p42891 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ec1b842338476007411950ff80ba0b8405750fd83360dc287dc5730e5543e61428370a15b42b4740488386ae22a44414bb997720784637483592ae20d284ac699212917ce33d86790be6193287bc7410f75408622784c9094a00fc81050f584fa429a879ce7b1cce056c75950f188a6131a7a8c44f0082119a7a6cf4d0f4e3d42877c299053a41cc74650ed822e01b2875c2971f070cd47c150e994da29e43f48a7491e723cc49988b0a1cf0e4c0fc50e5804202b2871c7931f0d43863d786a698a3314462387e918a9437e16d837090670ff441981a6875f0cd420183aea1b343640ac81671cdd437601090db85be3e0286cce8321af05847304b3796762ccc3f48b36a1ab177c2c650d3866a0eba868c2df219f1a5c148483386be10ea411c83301d6255441150cd883a0bd2865c69b0e55420e26d9082a193107c1ef50c7840a0a5248ac94d1229431634b8292a18705a4768486f913e21ba860c1f503e242fe1ca843ca17b13fc39550bb85560b7c85cc69720b124f649e870aa16f038c0de50b5804608d2859c2df0d2e4262858c41f1e3542be0b181c0a15b056473649238b16209647788ce80eb248c4ab88ce80e7255c412400180ea00040394827928a209a855c0391d7542a64198955115523964a688e4a14f081411b50a58d361a6439550a39066255442050a185be41f284fc8d7108f227c423509d8d2a1a4c395509b883a070284cc297004602ca84bc3a1052d42561058296a12727140ea89cca1231154395508f867e0f8a846c205051d422e1028230912b255c44a50898ba21632843c393087942162628296a1071354763489992662262840c29f1d9541fe28d85a8908b24cc422505d8d2e0a5c82e829291df255c477507d8d2e1bba83dc697052e00ac26350798d2e131a83bc0b1016641d602980c6a0e70b7c34b8fcea0e3014c05a80aca0df0e84836c697052d41ae247825d20d313dc17b906790da2352832c2050059418e37c86eca0c302e482fc2d5015d1dce28e87730abd20e64998838a0bb0814155505b840a0d0c11b5059840a0a5a82bc03f0115415602c84990901414e1028234a0a31a9c827c92911e9413619c83370059412e81e8f80a093049c04350478c8a125c240504585be02ca821c79b0d4d410616f80ae90db2404436503f91ae23dc27884a90b153ee62668fb8a07b065c0cc83709eeb09047ba4929920224a281dc04108d140e63c987db8ec21f6a7f5c761080a3faa81bc78f0f7540d601f84a308d140ce199838f068d205e40b8955101906a61af835b0351232e46584b0a06322b4467502f87fe10f2408c945102140b64ab8922a05719ac2b143a7865a04cc1d35029865a0e9a813c571031204e2812c1e50881408e0f08440915b255c45650218a36119280fc8f912aa233280ec75b1ee9221e4b18886a037228c21550198c221caa80bc0fb09f214aa3efc7610fbe0dac29850158252021a809c12903e5404628a872a9fdf1d5c1bd8feea01f10243764ff38e923fca802c39307fe0c5c21e48e1a00a23827d1c26306ae3e8c42a500d8e9a0d2243bc1691cdd20264048876a0171d843c487da91b7257c46d50099cfe39f42448e80a00f0ccc1c5874d068d21e61ab876d10f240164b18946900b201444483a49ff30e143ab8ff890b724e442d50038d6a1efa4a5c94d129540061e28ff09fff1d243de4ffd823e201c4a8434b86660d2a7fdc7890f753fe6133876d1fef216c49c894e9feb0ccc1c583469fe71ac43dd4ff1870a1d5c195873504263fbe3b68341034b21c44a441a183420dac0d24fed8e9a1ef2453c809114d24ee1ff8442922f24e448b480b901624ec385487192be21c27f5c7950fbd3fa6405887906ad21664a688589223258c4884fe786ae3e8c416482f8706099c08f885b127220ba7f2c75106912286450842a859f1d8420487df0fc21c8c16783709fc7129c6aac129011520c62448d54900f201c4184fe1866a1d843ca872a86930ccc1a44fdf87da3f763bf83a5865a0e927edc4a701113f6610a82629faf24444b188549fab1e243ee4fd39c0a38042448e029fa31a447e7c20505213f3610182509f9722c4414c93310511f0e2bb814c868b0ccc1a247bf8f861c3c3df47c18e961f02222c3571f462282220c44506b611027e4cd011a7e1f9c6a04fc787fe1f7a7e2c925115f25144574fc386d210f27e0c2c106ae218c4a6887c890311442404865927221927c2c0ad015e02240438109080e0e647c24fbf85961bb27dec93311e53eee2248603007611727dcc691098d3ede34584c69f6b22cc429c90110a53ece15b80989f6300ec12e848b1f5f01240374099812202627d6c2c9015d3eae011801d1f530a0c0444fa7872a110a7d2c95f127922de4aa88b69f47258c43c4fa184ea02227cfc02b004619142404f9d822e06fa7cdc04f01313e6613e80889f2f102c7cac7891f0d3e4e4aa88169f2304841b84f8f92aa20ca7c6c83512ae2062428c94510a13e2e1a88353085d3e261f3832d07660e927c3c7610fbd3e163b1824906e13e0e2028795075d3e0627580b29eff0fac0da84328dcf1d843738f7d849e1932081c531020615927bdc30b05553de61ba832b04320f141a04271850209c41b84d2f8eb61d746974c9187ce0fa46484f7786ea0ec42164f758bd618ea3b4c7570ed1) (q (ReplayFast.packedGroup 6 0x47ae2bc872aa3d302e487782d521fe06640cb903d04e210e419251e785be3f428f2c5eb048218ec39e91e39226240430451e1899a1afc878c7b70f6a43ec878872aa3bf133430e861121f616b42d487b52021470e34582a9238547760c48096a25f0104316912ea3b7139c4b551d98a1e03aa8ebc2a505061bec19051b5854e081413e91b4a3ab132c30f914ea3a71a4415291a6a34300fc8d051d1808218b423551cf8f1a1caa8e6c0af039202ca8e5c4050f2a1f7280cc61d20314726304890d1185471e25984bf0d854716056805b06e1470e37b86c2a2e713948b951c1819624ce40c8835126546fe34586f50d8546f62b888cb107a04e28ddc5170a3e1caa7c8c5690b15049e0938f90a373121c80a51b7842a11728dac03d2367188411a51b18df6188436151af855a3f428d6c40121a546ae3a587bca35322dc40651a789961bec30f86c2a34b143c22d5193a326467a8d1c27d010945d601c9174a343126402c8086962b1efc58a519f8196057c09c519d8f2e0eba8cdcf93012d46661298324a32f17942d651958f4e1aaa8c9d0a922c546460108086a31f3fac379518d8c8a11f28c5c21f10a22494352518988ce119428b874f0c261caa8c3d0d32129461604c9183903e21b4179518180b200b28bfc7a70d4d45f629c847ea12f07ec84b517ba28611728bcc0cb027145de476858aa2eb1a947e29162a2e701147d9510d840e44328b8c91f122545be05d8283064945b6274805f22d70ab405951698d4e12bc2c6462f803a0a4230dc61b0c5e1caa8b3c445085d45960c68882a2c7143c22f4121824209ba8b0c9350da9004e7c7856b002604e28afc84d12cd004e009887ca2bb15ac09ec0cb0279456e252808ca2b300f413a8084a2af1a5c8aac4e722a719143765151808a025a8a6c4e708fd443630a86410be943be05c82d509d602c2859c0450131428625f8290a0cb13a402f9040a08f13a402f80b2a04f191c12850179fd61914379487b84fa022a100c20110f53fbe15b8f9a9f0b06244998f778012025a7bac67f056e1b5a4b6c49b090125ae322848084ff017c454426f84de09fc1b8496389d2017c056495f9f2602624aec0cb1265256602c845120c9255e46e851292ab13ac859494d8402230a4a2c0531f09040e3b281029287134c8864941853e43ba49fc7351fdd24f6151914c92731d7480b49338126409a496c75b1ee918f63ad863c8c7f1d6c31f46398eb618e231dc75b0c75116e224845a88bf112422f445d889211721d4c32d07511dbe3ab876e8ed71d5c3b5476d8eae1db2295c75d0a551f5e3ac87d688ef112c23b413f812604fa09bc093026d04f6049813c8277024c09d4471889611c223ac44b08e904e604981388137024404d434186560d0204ec0910139025e048809688e7112c239490787ce3dda462c4eb214122a62739046909322a4424489191522242433c8a910cd2176454885c913f2534462484d929a2132401c89f1005227644f889c907b227c41e482b913e20aa410c89f104122064ab8880802f255c00b484f92ae213a474c90711d1237648388dc917f241c45f483f920e20fa100c9390401243649c890c917b24e445e491f92be24f23ffc95f0ffd242e4af895c9203257c485488992be222242fc96310bd1e1e4808786923b24044b6489b9202226a47cc93312d50e264a283889003251440048bb928a22ea43ec95510f91ff64aa87fc9193255449648c792aa23e23c3c9590f0d1c2e4a1870a918b24fc38548c392821c2a344c91f0d11230648e86888963231c2584885918a12c2440c8c3096121fe46484b090fb23042584389910a0e221abc88106ad21ee43f8356909b21f41ab484b90f60d5a100c84b0401212642682008fff212410040178ffe005a401c803002d200640080168ffb1ff400b4f9b89be02447cd514f807e119a81ac44f20693f563b08fd4a077113c81d4fc78ec23f1a242c451090911f6228847c8fbb1d843ee450588a61412232c44f08c91f863b087e081a70ce4069434786660d1a7bec7631ef919363b1864c9ef31cfc7bc448388a2120a23fc45108fd17d622a85f488c7113c231446b889e11aa234c44f08d1119e22784669f3f139c7cf45318eca14c287fc4eb21fd3f461538fd09a5f1d5c697514d81720b240c980b1097e3f3a8a5c0b92293017c2748faca28f24c447ec93311f90a2e013828b02a145161518fcea28722b44075141854608d289fc2310ea23fd289ec277046944ee2f2907ea273139c26350fb8aea43ea832c03d20c944de13f826f032a06441b8507f899241fa89ac4b3097a16a20fac0b903261f0c0fa8021019e10dc21c80ab22670b341b84935920224d2898c6130c461caa897c4c9089e146c235512d85460b24102828f1f9e12fc34d83af016144ae3e586d6a25313ac893c2d50dd9417e275905ea24b0ab436a5123817644862539108a23f1e3c14a511d8122203c40c806d012e043c0bc81f0a22b015488a511b886e0b4c19251198c6619d288bc51b0ab9445602b8370a22719fc36b486386ae21f44a68863057d3f5e7eb8262a2233f143524815913e2052887c16d0f85443624684f2a217175427a51098252023e141808d811a006404751078e921eea882c44f0992146c0208464a2071a5c1658290a2031ebc2c64fa586ae1c2c7d2887a8477) (ReplayFast.packedGroup 6 0x4f0641c88d2a77f184487d53bd8eca1d7c2af53bb819639229dcc10700594ede19b820b21f54ed6102803d046d4ece3a98348a6774e8c75a896585363a5a485c407080641b23bcc77926761ec44858964a763147487d53af855600f406053ad89b2026a9d5c4d909e54ea681884f2a74f00e422d53a589e600e49ab4bd5979a2f541de8bfaa7470a7414f8e8ca57b1cd495e53a189a613ca9cfc7630ec21ba29cec03327370114037539980c212029cbc0cb27214e56065815d27214e4e17a92e51f354e46499922aa71f445404544798a6211e42b2538d8cfe135c43e538b8bee11a29c4c1790a4a172a7bbcf7702714e1e9ae8489270b233c9c1c8ad23494e062b484d511014dfe29b847ea6fb13648a8537b84c60afc9bcc85f10a916c602784748b5716ac25b85b0a6ef13140a48296a6eb1e3c99853738f9617229b8c04f08e5251601f849912894dbe8ae80ef077a163a9b6c7af0b1d467e2b5919ea6d71a4414a536989d641c29b3c8f30b1d4d9644e88f6a6c720f447b536188b64d7e479858aa6bb1224977535b804e0a529acc04908e54d5e818845aa6ab216c4615353893a022c2a2847e8d93197c11a46c18d8212e4364535180d23fe2125c02d209a092c1b841b381ee06cc08f478b8f161e3426347d787ea1f5a9a7c2e3033202c29a6c49f00b2476a9a5c48909e14d2622784c9098d4d1e34b9144a68b1e243dc53438e6a1db29a0c3f921a54cfe0f2843ea67b017c27480aea6771de43eb533980b211fc29f8086a66f10243718fd4a66b1b743f0533387d610ba998c141075d4cbe26a932d89de407c2e2532b89564ca646884f2a64f136427992f301314c9634586c4a11315a4844532380820814313913ca64343ec3da85a6a63f173c277531d919a250a896c93d22594c6e9758942a6330a8c10284c50aee15d47e78295058e434a98bc7cb1a6d4c562ed84ee9f23173c7c8531390fa2484353531190b621ca985c263261618228f4c6f923d107d60b681f4a61f1314361530d82da15dc2d4530b9202215a984c4c50b514c1e0aa858ca60b00c48765303a5da13c2980c57702a14bfe095812306e1466e8cd880ca5fb3ef42c452fb832607c297cc75f0ce5486e36486c30f16486a97bc68f0d1a148428c872aa5eb466c46652f39042235a978c87d11994bbe2ee84f0a5db205446b52eb91762342974c5cd0abd4b9e2b58880a37b032c8de52e59f2621a2971c02101154b8634586eea58b1d4496252df8742483e34b920ea55f3e4c9575161a2c221fa96ec00b00dd4b4e245803525a54b6e3c790d2a5b30a7433f92d125214b5e87c80849f6b3ed410f52d587da3f02969cfb10c0645ea968c92910fd4b3e01d860308bd4b3602784df012d4b2e297847ea593129c04652c786de069a962c22f0691475625291d4a5870adc04d52c182223e924a2c4e900b212044a2847e9f6713947d952bf8a1e46944799272a57b0dec3b552bb825a437a95cc8b1116a20a440a92b3a56603aa956c0390092122c95652b78b5a16a43a5878b0e554ad624d91daa567002403652b190120d02957c17922a14ab687692aba286469601c91a4a55306142e99250a54f15ec2bc92a58c2e18a439552a39f7a12c2950d273247a4a7e41088f6a53b1b5494dc935103d4a660be9150a52f146c24a8464a52b189c11b529389c21b52948c60324814a3e26686c2a51b143c939527180a649c2945c10f011543e613990f8a51304b40928370a4cf02dc94451778ad6499c2e98f8f22ed4a2616491d6a50f138443e5133815a44cc0575285905623da941c45914dd4a0637e867aa4ff032c933527d82f249ee86f80b2a4f30b841718370a4ef08148f9515980a602dc8ac413782f20e8409b50df85ae437a93ac52508e144ce20391329f4300f402980b71f4149ce2e98f90a4e302dc7d6526f86e21dd433d526d8c4e40ea935c67f0da92246448870aa4d30d6c0d1526782fe49962b88138a4c70b8c83b461b80b601741b8446b808212dc2bd85790c3611aa87ec19d21f9498627484511f71497e1208fd7125949767c99242a147428c0df525b804608da92ccfe910aa099a92bc3ab075a1f7292ac6ef0c9e1bca929c88311d5494691e81bf249f211440e524d8c3e118a925c03d010e022c13a80c2a493018c1b852479f2648f6271923ca48b1a4415286fb0d85490e02784df2479490633f86a4a28308148a0523f8cfe1a8a91ec185012d48ee8d7809aa4730114036523785220a54123840105c948d62e88588a467191433a5231904e20da90ec7b50e564874321922f841617d2916c5250a0e15828d1c03d2345414e14c9052a457138c0c4809aa4531e3c1d7482d9fd220b408f522787f610f2912c0b509d643fc81e9070a44702d4029922189d64102830c4eb20c1487e0949158a43b1a3c90dc68d0e5548663a8834aa42f11d415686330dd948563cd8588a4271a3c34691baa42343ec395868f098d47d627586f50d1618848fa520f85be0a5a906c5f708b9482e22784cb098d48263a087bca40f15ec1d68150a40b1e3c3de520384a601ba900c2a50d8547fe30e87bca3f7132c8fd51538d16139c37a9152a3bb138c8ee51fd804e08d28fdc62d1ea147e61c88346a3ef3e4c8d78f9aa3eb44348f051f3854e08d28f8c5750aee434a8f7c691054a0a428f6c1930165))) (q (ReplayFast.packedGroup 6 0x53d601894f4834b0dec0d255178e621db2896c0b922594cfe1c5933ea3630aa48d84849865e21223ffc32f0ffd458e01c9162927f0cac49f46f187fa1bc2a52c37b294916c626f85b0a78b1a649e2532385464c8a9a1c37b26854d3e275934ea2bb057c8ae5111a2221172863c691218d48be34c922ea7670e3c9d9510d8e9a40ca349c6932219545625f86c4aa274f0427a5511a6a613caa87c6c708021edc172835d04da54361a38232a6a740c422e4203899a0a0c37d803d236218848e182350406081c25f84a7004619d433d93530c99542e2bb816d0b59542621482f4aa0f0fec17255058d221b12a81c27d011954062b485c6a9ff15a42e786cf286a407c2e454fd8ba24dca807d00f0dd153ee2ed84f4a9f300fca178539011553de26c844901220cc41978045091e00d4279880311ad53d6198832b022e03a2a79c499229d53c6020919ca9df01249e554eda70a4bbaa75c4d3091a505a948c29d252153a681884eea57f059495f4121a9d2021c0908088a9d3015c02a812704de0232a73c64d0ce95396944808aa02b014c05a9014a9c7066487c4fa9807e12947d454e18e9a40daa6fc94b1115491e92388cca9bb00ac14854db89123eeaa6cd3a91f75535e45788d1263d53569d491a4a23b011488e54d3899a16a298fc4d5263d4a3e348928ea9a3017c95a54cf808a48f2a66c74723f1532e2b4858c8f63202c4ad87b0a567131c848c45321213e764228f9ca4ff055c93f4b7781ce2dda81fc4a909e120ae2ee848f006a143c08b8165207e205441592b2a99350744a154c78066531612e9444a9871a5c37c8fbea983233ca1a54bf8a6611f2a5ec44b0ad2136c43e54bb8aee05b489d54b980924c12a5bc61f28314ff62c584d51f7a4ff2a5ac4cb092a4932a59c6910521474626591d0a52f00fc24c8464a33b132494b4149829246727dacfb508b952c614c8290a897061427185d30ad2512aa57c4e3012d4a1e2b49286a68f014c05b905ea4a3061492846f183a24fba375c6f1097e1baa0d2d4a5034a4af2879c2cb268d436686c90f2a95b1d4c819476b870a1daaa55c8871fb952a60348266a94f08fc13154a58e6a0d02a51c38b2019528620487e0a8a31394a28549f91aa13d2a4ec4091f29012e025804d1099526e1fe843ea9330e443a38348a42f137c90b54978ea63fd2a4ac0750d4d524e4578884a923263c016502f872e40baa47c24f05c9451e36c91470b89512ea2585c6a91b208448152e581364b9417a548ba0ce0bd2a44c41f0f561fe2a43c2f306fa0bd2a42c29b2199520e3248fcca903097417953eba7d6181aa3fc9490ed951f602f802ca8f70a6ca0f5183a2e60adc8c15479a31e41b29e1c4d91f264f0a9eac4e327a951de41a919ea8eb177427a547389861bcaa38d1a9260951be024946d891a4c12a35c8d3286951a637186fc9f3b05947ce54678a4a158a1efc41f07bd51962eb84f6a88b01242469444a8c713a402f896308fe05e429285c6a8c30dbc1435445a88a250aa2fc38f068951764688811022e0002a2dc6970de55166142808ca873017c46a9439126a12bc3695451a8a20262a2bc3ab051d43b606b8016904b20942c64817808a454440b90eca5e34bc427754558096060404b545387fe1f8285ac0192169514640f89350dad513e01e9140a89b0164240544b9206208404b5449833209c2a23c4d9008a13cca22d2ed00dd510e4a1944191a2204498243df8f560f7aa1fc0cf03220532a1ec38d068950ee0b3909aa3b7017c8ed543989d223544668935118e17242e281790a4a02cc24282ad0c661b62a1bc0b303ae02baa1ac5cf2867135427a543189aa13ca987c4b7261d50be01f8468a85b135c8d29031262950ae19683ef110550a612094278bd618f2a12c18518c5418e27582d520c5508e26b84f4a18f0a9c86351c98cfe1a1c8e454218d16133487184c6a42f013c7c988b7242e0262a0fc41d05ed44060b385d30ad24402a0ec0750d49506e01a848f08b55066250851b27a545c62f5868322e24072a0bc04908e950563cd86a2a827116c4798588a8231884360540f81a214127a8c4971ea149260309248a81b102c0a9540b80fe0e6409754098f961b4a994c04509b201b44089328a80f254c3b65087862a421a981d30300d9501697984f48207040c2ad54038092122c0364ff784c63fdc3b65401a14e0aaa9ffc31b08814ff646984f0a7f70ff40d1835f087d44e62289138a7f3058c75a53f784b221e29fac2410bd63e929f9c05f09d211fa9f8c16303894636273918ca7df0e5421f53ed9022234427b53eb8eda4fa64808948a7cf085410b83e2a7cb125423153e3891e13c29f0c01924b54f7e26b84f2a7bb0cfc12e8c2ca7b70c3c22053d9804e08da9b8c4df26e14f5e26c84f0a7ab06248a853d38992118a9e8c40b0fc1466e3ab838701ee21325d8c3cb07a20efc6534baf976231645d783b1176531665d883b507763162631c045233601ba62bcd9d18de358426a809697632ec462b83c718c531be6b381891ac1319e9e88c6f18c20ec463353d1a7a2318c1de8c58a7a30edc1e48c56a79f45ec03653cd806a45ec9e5410190ce246a07ec10101fa00b29e5c48f006a01b29e4c4d90131370e02280491b854f1e16c82dd06e14f163098641245d4f0e46684f29f0b3e3c7c984e31f09) (q (ReplayFast.packedGroup 6 0x355e24e955a85870b0c8bc91d91aae356c2458de69aaf123c2448d56a3b313a4aa45179858636843b28763090e014c24184891b3143860ad8035022e032c8ec486f853e4382161c2c32a3221bcabf486782ae45e2161d5192a863b1c7518ed3058622ac7c788b31252121c4338e9325223b54abdcd9d1d02555493f8e6caaab0aacabd486789b636747518e8100a6121c43380eb81d639b2aa1c4872a320b0c45989291da63a8c6ce91db1daa4a44aad8e92aa330b0c45788d12aaa5464a199542aa335554247848709d2017c240863323b65462aaad555058622bc468845728664022aaac2c3115e2344aaa94331d09555624382c32aaa476cab0c8af11a25584a198e78aac322bc46888b3125250cc74392911ced555624395552ab50b0e1618d9d2aab121c24784891a963654635c4512a9e36b46be8d6d1aea476c301829d1b6a555492042c3aac20b0c635957eab0b226449386aaa62719fc989492b913a24aaac1c23b23f9560600880eeaaf343f43239578aaff38142458ec6aafb08248134c6b890e55841618ec709b655f47698ea31cda024c2b880531d0203ac74992d91daa13ac14e860305be1a5c75882ab20ba10747c19255088231aa96cc44925b1108e21485d9038103ae2b8817f0126366c6cf8449041a00f413e808b021e00e40ab80cb24fe20dc41c8f8f104e12c442080eb01d21a0434181bd0a22142c385841d08464ac2abec2c3090e55847638ed310ce3b4c7518e93053a3a0475882ab083a55ec76a9291124e22640b1833f07c61ea476b557b80a613ac16f86971f020a440cd819d003a082487c92630115219e26d8ea31d02014c243803d04fa022c087812d024a219c76a867f040a437c758829f083a058cabd8843125e07140de85bb02f21b4c83b8633097e3f3414b83ab251155ee01c902d00e61a942fb8459276a0cec0785579a1fa028c7e6486789d6219aab1c0930ad651d4a89d38d119908ee136823a993f2354a3a48e3819e054a433c27d2aed0b0e247956108ae0b0c7e94353aa2649fa161c4892ac2121c22b90091d9650cc4678835058649fc73542c39d4250cc46b8847119a231c467902d0bae135402982c309d63b349488e91007a09f40458eaf021e10749f842c39d42014c16192911d2200f413e808b021e049409690df20ee05e40df835182c63aba161cea11b2e364c04a8ecd05be1a5c83b81790336067487c95771d224b3c30195630a22142c25786810d061c2c405891f0b8e1724433894711c614ac3e2835306aa0d4446286f324aa0b0c3b68655193d55de029803d011655d613e805324c60b84ab3c6471f99498e096928921fa498aab0d5612ace21baab9c83524fd208e08b927f02ae032c41155718a1e162a8b0c09322c155be0bf956d8ae2171aaa9c0b3055a554aab5c0930ae2232c41e927e843f54dc490400f90a2003c10f55699112212a8b0c57122c14a360b2928c926f15dc0a7486f89d2121c02f84810c66476c0638e811da63a8c76a933d0cfe0ab427086d5126e21bcab4829f1d6155a617a841d1d61559eab08ed3090e476c2748ed50cfe3a8c02f84810c66556c74984e12522248446495658da61f2c76b5537812654daab0c4e9090e017c240863323b6123cab09518aac7180c14e86a4aa33031c7058e091bf24cf426b867f055a5462ab0c4e9090e017c240863323b61de47548e790bae135ca1994392abf1f2c755477989d2017c240863323b61de47428edf09ae175ca1994390f963b823bcd55b0ef219fc26b84e900be1204319955f2522248449488c911aa1b4c3e594331d11557e26b84e900be12043198e770bae50cca1c955d8f963a6a3bcc4e900be11fc29291db1d0e13542eb9433119e2354466902d10da231caad8e99259e180c14e86a50d5612bc39c85c70b8a05e40c39077055a521417a84290a1e1de2aadc05f09d211fc296852f0902192401e827d12b2022c069812d21fa437c83b5559a05a4a42aabc403028e068aaaac07528655076a0e9432aaa70bd436a88c910d1546636a951928654ec62d693b10b55554621081c0aa9f014c01e904c864f08cc8038326a3fb006c8fe554d8086480c85a554b8172017c4b18197226555263b1876500be1212aa3c193029d512615486fb0c4209dc97c8233066651229afc50f26be4692884c0b92211551605c82d1033202aa854d1a52152467aa24c0b9238e512416682d1238a10e41408326a89302e405780b10642016ca2452018d224802aa1c48f0912387aaa0c763090948462669210aa7f133435f84c50b4d54562599514aa7b13749ac553ba6a65192a9cc4d52a6f15c443e5535822e4c1400480e8aa671beca08413b8ae205fc09d55318d220b24149552f86720cd40a8552d891213caa95c489274143960bc87c50b911f0e0b6819321ca1f0aa94c751206547ae2bd91eaa35b0a548d68290a867175ca19552788b640c681884f6aa4b009c0a55523803e00ac1185521896612fc36351c5a07a4712a8fc76502120dc297cc76325f154767f588c4aa37194c18f551991922332895c4e1225553fe3e58b62a84b535c22e44ab895653fa090c0bb02413ed601d8fb4a31312848c451938072464a009c09300253166271942497632ec462c535d89a64d729e6c48f27994ce624e9338a62b135c98a517782b645da101c2a90405) (ReplayFast.packedGroup 6 0x235443681bd055a356c6ff49a1812654e20dece0b27be235c42388cd116e235443688cf115a225433f84d7018e112499e8e03040a5174021847308ea14940de9077097e0a5c8e58dff13421b446ad49a193422bfc2df8880837b017402d93df11ae211c46788ad112a40b4466867f09ae11240bc90b71a9608ec00c803908ba17dc85a8299037a1a9a85bc19d2a6e37da0dec03908ba17dc9d38507040a352c1b8823b0eea08dc6ff838f083a42dc97481bca8bb081405780ab097e05e47e7829705320e84a2e557b822a03ac06382c32af637e416f9592ab2b247c489892cab2700d46b78d6b09d61b2c99e80af1cfe0064011894309a6511446788cd04a6096481688ad116e506c22e941726b21cf42fb85f9125a13e411a891322e20a6448f86a70f3a3a22abdc2df01d6031c27582c3267a02bc83b8023008641cc8368299210613cc4688811260a235c42388cf115a22541d0817928bb562c6ff4d899222251c3b6411581d6031c1618e851c123a9c08a8e9704ba362476f945d27bd36267048e97006a3a9c12e944520ca3b2a08ac0eb1c123a9c7428dab1b5e031c161820d1b123b7c9ef88d7108e0454765896302f2045caab8ee0822b00d49ef88cf115a117422d873d11a2204446688b711aa24d426b94ef282e4d6431a86370c12047408a84f91212243c44191c9101655d615a87d10dad362627580eb1c123a1406382c305be02bc99e804328863b2a075c0eb1b123682ab0c80b128d362607591d91b623664a2d8db90cfe134c6c08d712a5a235443688cf205a1d7c3b18d89053e507c35282530bee129c33b545b89d61d843b1813585be516a075c13501d63a8a6abc7c50de503ae09a80eb1d26564c1618fbb116624a49488ed511563e3c253957a81d704d46ce8d57007a014c07584a71f3103ae09a803d2b26014c16180eb1daa19fc43d807f010204b401c82051d620a7cab0911081d73b1c26d8d9d1d02014c2759595010255d4075559580a621ee01e84a710f5564e09a8ed2ab2315ac9c65589aa2613ba8dec093237955263019548aaef033c016556f8076180c14e9110aaaf10a42f081c2aa4f089ca1e54e58072498e28795269ecb1bf45a1477989ae134c7b24279a0ce0bca09ac779026a3b2c2699557026a09e474b803b058611742fb926324ea129c7538e972b223ad4155834505360cfc62d527580a6436a931c1351d0a0b0c13c8e9724c6175c7538edf27be235c42381790076116ca7280e124ea0702a72c1c324eb10a4770526385be0b0c09a82791d2e00ec22d850708ba17dc3bc8ecb1d4e3a1426980530892175ca3288cf119a20d4253926306ba0da41398647204e19dc00e808b1dc2110c2ab842919c9498e25388c7116e13ac02980af02f236b47429263050a01fc87e8e712a6e15c4ab7867d0b9214943e285610cd61bba931c4a709d636b4742927f1ce243f493187750cee1584319927490cf18cca72427984fa04d416182791dbe4f7c46788ad007a014cac4427985be13ac09a8e850ef23b2c6d6805305863e040bc827d2ace09e42579465119e20d4253957710ce39c213cc27d007a134c6d680530892519446695371ce206743d1426b84f209ac1b8558b883a42da855c3ed205104d63bc82c3026a3a848558e8b2aab3eec45788d12a5542ae09a90ab2aaa19fc16f8ea8aaab42ac3bc81350586555413e8ea109a63aa4a9688cf115a0ab446a89350daa18cc01c845d0bee129ca72555585be42aa866cd7d21fa54dc73250ab826a09f425380390ef23a8426982c3089254b446788d5119a22b449a88b708ba17dc855958b1d5142ae46788ad04fa014c8554135858604d426990cd2aaa39dcaab8fbaaaab0b0c8669555094e0aac9d186fd18ed561eac38250ab23129c3ba82852501563e6ba958f21fa024c7315555858604d4269952d119e22b47dd90cd1aea20d4253955524fe398aac7cd7521fa54e4731558d883e1ea41ed558ba9ca19fcac3c6330b7b11d423886d3000e16f49c650cd826a0b0c86684d32a5a233c456827d007a014c253808b025a0b7cac350cda19a04d4269952d119e22b413e803d00a60b0cac4c4a7011604b4ac3c20500721174ab0c5f7046e0d1c3b89280a9cb1bf433a50cd826a134ca9688cf115a09f402982c321573e04ab390aaa16f4e9c0b190b707b142ae13e803d00a6129c045803908ba17dc10282370666242c94441bd8786426a09ac779058604d49958e90826b1de473f8053058606f416f81349ab70a7c86647a3894e53920dec7791cfe014c1618d5b026b3b346c98d9727be235410288d7108e21b446788ad112a01cc816867f04fa00f422b84a70116043c85593a70a16144422e85f70bf24ed411a833b05321a9c75787a3083a058c44f82f5037a0f64074888b056a04d41d44d5b8ef239fc0298f8102f250cc83982991d5e13ac13e803d1b2a39fc02984a72aee356c7355557915e2344a965519820a555a945c17f2a31356e46b884711aa21b420e941f02b2094c94581bc98d7058c84d4779858631ac6d68ea7269a127c76f93df119e22b43bc4c6b9ab60b0c6358e8b1f764d34ab0555b9cee4cae7dd803b0c060a74457932b2221552633f911098d7127c635934d1ab655843bc55438212068a892d125208d45b60bc916caa33056484d5179919a50ca6adc4512a9e)))) (q (q (ReplayFast.packedGroup 6 0x3ac0d985e51c1211c49108e0b0cfe31e4156835f06ba09ec3ba927b274e412c283849b0ac949ee459893522563832825c0eb244200e42f28d0da74e117428385f70abe14c4392864d2a7131e626a8449015e02ac0bc81931bee024c2b880cb2a6e12c44558839274e04e42838155226911c601c84d51a92353422484f3119e233446b88ad116e4e9c22e873d0a1611c4010804300be027c8878e031bee11d404985710196200c9c68243257111c626a84f3119e22b49d385070bca352c6a7847103b6073c0958123226a49ea238c03909aa13cc46788ad08ba17dc9d38507119a17946a58d4f089211c4705867f2a6e37dc0c9816d0aee50fcaa3910f0b5607cc1d5801b200e08ec853447189aa13cc46688b71a96353c23882df209609b463ad567209511c6a688e0309d60d7c1ad87750abe149429884710e4218cc62dcf8702692dd63a883468e3752b41a3874d0b5506ce0d995a12b3e2dd438d8c5a96eb35d45ba8da48e37115c38687190e3636a46bc85230c62143c30184a71a19316eacf80eb0252568405a82ab2746129c0468c77050a489437e4c0da34a3a525bad4d71f7506ce07581292b4202d42f2959f05564e8c2538c5b011a31dc6398b7506f20a14139866b0cc6158c63c8c750eca1cc43b6860312a235d4403903d03663032ad4c273094e43e4a8f95a78ebe158aad2ced92b47173ca7255a1ab3e03ac05a812905563a5c75a829b067e316e253808d18b60a141a2559fab3203aaaced34f21fe049c8d15599816a014c09491a2a5bb00f405a80530bca04a40f880850332065c13546a99f8a1aa2402c80510954ae622488b710fa45c423a50658cfe137443e4fcb8cfe13744404fb5806a3eec301829d04ba22d47da881525b90b0e01a8117234a143c0b292b8822b46947e590e081d7045407580c71d020b0c7518ed51dae1bf421487cb166a514c5b1504189363d92161c11501d6031c16184db20c90b0e08a80eb1c0a3a0406382c3208204540758e051da6031c1618fbb1d26566440688b72b3a41968328ec6ab3b505c8c7c4eb0c6641cc34b82df231e42eaacdd36507c55666161811501d63814acc93051d0156660218049256a3b1a820c8b5102a4c14275804320813f5e9c284ee823b24b4120811d1fad479602484d3006a233c46688d1115a22dc408941b08ba505c8f2806eab2f00d4a22559382f25402ac8c88309f61c2a872c4eb05be231487280b2840f081c2fa50b7809242daac7c633090155ee45788d127bd55860499590aab710a4a2ec7cb0ff1510e3228484a5d355843b6525f853e478e3d791698cfe1a9a866c29f0f5e41de0b391688fa7035c3fe41bd8bd6478c31d411581d60b0c08a91d91a9e35c43ea8d98822b03ac06382c3022a06f43e98e8b1f7622bc468907727be3aa283bcfbb115e2344a9590651d411f4e07581bd1bfa39e416187d309d23a843eac049288251923e9c20d01d606f46fe80351cf2045406382c30faa3aa426b867f09e6233c46888ad102211742fc945d09ae13cc46a89351afe35ec05782ad0daa1b5c31987d312da3a823e9c03509ae13cc46788ad08ba506c39e88d11022233445b944526b253bc31b84f901f2047413188551fd21f4c40547d5837a03ac6fe8d7f1af6045406382c30d9643fc16f933d015e41dc750804309a61f5427990b789a600d446788cd11a222b445b881128361174a0b935900de1cf412084f922e11f56365820d09a600d422494451286233c46688ad116e433422e941706e6497a0dec115058606f4aad81bd022a03ac161932b1bf61f5474c93df11a2204485b84e929723a4285bc1bd0586045499580eb1bf61f5474c93df11a22044063945d26563a649ef88cf11aa24d426b8035115a11742fb88cd0cfe112405780ad055a0b5cac786d50c6642dc4b68e90922f245c4a750b7806a564a3eac0eb05864cac6fd80c709d60b7c99e80af1d22010ca2141bd822a03ac06382c32af606f46b58df91ade3a1c01a84d70cfe4f7c46788d5119a22b449a88b72836117439e85f9216e0ab436a86d72b2e4ba427487d51cfd565e08a957b037a3a1c33f84d7058603ac6fc93df11aa24d406390b7055a1b546b6805b00be437cacb8e7ea5d355ec0de8e87058603ac6fc93df11aa24d408a84d70cfe031c85b82ad0daa18cc22488cd05ae02b4974959712da39faacbc633006a3a1c9ef88cf115a11742fb9593a88a094cac5c7752a731bf433952e99ada43f44d08e60a16f4f7c467902d115a00d422e85f711a2204485b8fcf2a9a12fc05750b78cfe0a643538e7b0f523a220ded57b022a0b0c0de8035216e0ab497484d70cfe4f7c46788d5115a21b449a845d1ab61b5436b85f92a7213a4ac55539858606f485b81152af60ab497493df11a2204446a945d09ae19fc49a86d50c6625b4a9c558b8eb600d49ef88cf115a1174a0d873d119a22dc26b8eaf1b061f56a2293590c6e1f443ea852904c213e47d2553981d6031c056817905860454abd81bd216e0ab497493df11ae211c4688811022e53bcaab8ecea5d3519446a886d1ab63ada85bc1bd2af603ac06382c3267a42dc46788d111ae22544568811108e4ba4a2e80aaa5d34ba4a2ec04326094ba60bc8205267a02bc25f8fcf052e0a641d094b92b163aba85bc94327be3b320ded57b022a03ac1618e0b27be) (q (ReplayFast.packedGroup 6 0x2344b1933d050a49ea091c12301d630fc85b95a31d4942de26a8ea7216e3aa48888ea100be19fc2f2844909e6233c46a88cd115a24d4a9b896d2836399431985070daa0ab482c51119d4e42dc754867f0bca112427988cf119a234445688b72a6e2044a0d93591cca53bc283852502da15dcaa3810f0abe16ac3b89036a16f42dca688ea0a16f1b2c2f280351d4e35fc6bd844909e6511485b88cf119a234412991112a6e22b44088e8b1cca506c22e94ef032605b488785070bee043c2d581f30036009c8038236987f048c75380eb1bfa30fc8928ea4a393516491251258252014c98f88cf115a3eec43d8e8a987f03ac0918ea71bfa135461f84f2a2233a9c01d860322220a8474e4c3fa4463aa433f8d7d1b02112446788cd115a54dc7dd8e651d1605b496e41b3a9263eea09fc5db09ed048e26a8c3f00be04fc27988cf115a048c0d94c5b8f5e4c1a091c123027e569462d91c8987f135409180eb027e569422484f3119e235446688ad126a30fc8e491cd0cfe54dc8d29124950f1bf454351259d9239bc4b681930c6644928e6c8ad20dd472601a84f3119e22b422e85f7119a22dc46a891d126a0124a2284750c6641bc33f91a504a63b7437e85d522561f2c33982ed0ece1fea837d1a51db530fe27988cf18b6534461f4c5b89d61b2c01a84f3119e22b422e85f928361cf446688b7009251149ac847504c209643ae84f90a5218cc4968913123646946d18883123e0f943bb8c5a987f22b40d9d1a51d9104fe09180eb036604fc26a80212096017c021932b0bca00d427988cf119a234445688b71022506c22e806f0e7a096461f8d771ae63a447319359012613e42b8906f257130fe01a804309e62344408806f04a6233c456845d0bee0084825805f00ba016c01180190bca553411b8333067630fc83791c91d9941be33f906ea393233445b93590eba11247398db3216e54da61fc29909e6234440893cb021e233c456941b0a0e00d422e88cd116e225482585e5089213ac3498c3f1cd60b7c34b9537052e3abc34f83a107b6410e20f8ece987f4d6423a85250c6615742af875f0cd21dc43ba90fb06e214142f6d09d201d04fe09f84d52656179422484f3119e233481688ad2836141c2f68e990cfe54dc731816d0b564e8c82145eda65613cc46688cf115a506c2838d731aee179422486cb29a23a4485b95371cc60b7c82c413f89aa179401a84f3119e2354456893508ba17dc09f8c3f055a17b433f86d50c6625b4837819302da15dca97943f2a8e443c200828923fa094c11d94451b3141be22484f3119a54dc8e48e6a8bdb00d446788ad08ba17dc2f28db91b6a17b4739819329ad17b66d98db71b6a36e446788ad2836141c46684492a6e42dc76682db05ae13a424d92ff08fe159429785ec987f13cc46788ad2836141c46685e508924164837867f2a6e359c6b491c91cd613a424d933d208e11fc24081cf0332065c61f51c9889213cc4669537119e22b4a0d850711a2204445b88d5123a24d401a944526b253bc292810f0abe1d9c73a85d522561f2c17687faa0df233c456941b0a0e416446684491ce636dc6d995370cfa42dc766820509d2411c14b91cd075e1e3c2d55059832605b489a80b2827f13cc46788ad2836141c46688b7106a0b7c27585e51f0202bc8e681790332064c0e785ab20b253447358571019604fc102906ea0b301249ac84750a4a18cc2ae855f0cd23e54375496d89d225b261fc52d0c9211e42f6c77506e106ce6d78dab0366008402f904b1d9639c4049857109aa00d422484f3288a233c466825d115a220445b91e5283611742f693590e7a149c8e441b389aa179427988cf11a222b4408941b0a0e06cc74b825d1f620004765810f093613a424085650cba195461f41b3841a00d426a84f3119e22b422e85f728361cf44668dab1b5e36b46d885e50892142c0d98edf20b24b7c86995371ce2535e0b68577287e551c88782890036009c8fe90df071a08e296fc73d1b5636bc0c98e712a6e434e34291c8a0b3233c456941b0a16083401a845d0e7a141c46688b709aa36ac6d7844920b202cc82391351d9605b402484751ce217ac8e49536a0b3233c41a88cd02f2064c73895370ae2032c33e813f074241620d9c4d509e61b2c8f294d11d95048e0d98e0902464cac6fd447185560a42091c1b3024611c47034c798d2e51e2238d4e50bb63832091c1b31c12352c6a780eb089213542388123004201748258df7012615c463c92ff269e382c9c688cd09de34362ea8e0c98f3048c02e805b01d606cc70484710bca352c6a78c79207a0dc40fb934f07fe382c70686fd0baa4c5a63cc1b301d638240918021209637dc2b8809300be017402d84710bca112463c8e0b271a22ac686504b8326443a686c77504f600e46864c7980be380c021802309aa179427587c31bee15c40658c79115622bc7c788b711a211cc27785b925be04fa63cc35b00be016c01c93a708ba141c2fb827b0eea42d42af90bb0a621c84869412381d606cc70484710bca352c6a792211c1619fc63c904b0256048c86f504b81d606cc2f28e09007211c49108e0b0cfe31e426a84492096535c283845b115654dc6fb819302da07c2a6bd4d7015a07c425984bd02da169c6fb8dff0f36024c2b89539853e4c4aa6bcd4b1a9e49ee0cb90dea097) (ReplayFast.packedGroup 6 0x2d4ace530784a60cec11952df894e03aa96ec6030d494a060b68936a4d7143c2b4936c826f411c09b828e929b0cbc4a6517582da15dcaa3439f8eea0e7a7cccf990ac91f4e3e9806ca1bb136ca9b50a9a1fa411a82dc69708e1416621481c48387176421481c2a08b0e1c3b64ff58d0e15bc43e4fcd8aee054a7dac7490c613e6627f853092d713a4243805f12d531d626b926a987f04b4a8f47c981c2000236ac38b06e1048e2f084f681d700f47cc40cf819e048c0758ed30f923a8c76a8c3f1cda064c33f8da11b3a121c63a957f00be13a44b690470c66192415684e10daa24bc81682db25fe3ac414f886f2aa63b4420685e502da07ca63ac193202a20ec00d8e93221e180c14e91751da130fe33f8449187e3a4c948869f124130fe049867f090e112441d957f00be25b4319857109c221fc49a9564907700f480a47c98246033c075922329a255fa3c3c19321ba412a3b9c67f0d3f1384a9b43a382ba3ac2067c12301d63b4c75180cf00360e8c156869f0ee63b547da90448ee70b7c1d1469f87460ab40c98e6d0d3e3ed476a469f8746028c61f43a38032006c34f8f8101563b541d190448d3f0064017844902f2064c73680930ae20e8c99e80af1d8e13442758ed520ca22ac22d8507215231d476843a3816a38141d18ed50f0e1f2476343a3816a3814a68869f1d8d033e09180eb1da63a8c1d18ed50ee620ec1568fb51cda064c4b180ce9f6b138433f8449012615c4440892f22563b5a41dc0eb02463b4c751821f1c0a0e8c76a8773006a20ec05880ab00424114270867f0892024c2b895371156116c2838c75234a3b4263ac4bd096617942d3879b2a723ac241dc1231d463b4c075821f1c0a00d41d18ed50ee6138499e8ec70cfe55bc7498da11b3a11240cc8197032608ec73680930ae254dc7e588ab11721174a0b85f70c6620ec02e8fcc9077562c81e477382463b4c75183a31daa19fcab78e9301d6087c70280351b4236743b9805f09d21e1c15684e1093625b423f86330a5e1b5449788ad08ba17dc16d90df04761dd4940478789d2017c33f80351b3a112482394370332064c0e78e6d09c254dc455845b0a0e126c4b685650aba19243ba951e8ee7048c7698ea307463b54075821f1c0a3b1c3c380a30f9239b4067cfb502460e8c76a8ed30cfe3a8c075956f1d2636846ce85e5209605b42bb8027019e0344aa38531080208ec16b90df05124bfc3b982311fea07ca3c3c1231da63a8c075821f1c0a3b1c1d18ed50cfe55bc74987871076008463a90459cda443c7daced1106e3ac263ac21f0f92381241dc1231da63a8c075821f1c0a3b1c1d18ed50cfe55bc74980b3096612ec25e84bf0f9239b41028297005a3ac40a288371da2179482c85ad0a3a40da41bc67f234a3f1443747c989ba012433f80351b36367c22480930ae254dc7e5880d115622e4497806f08ba54f413082590bfe17e429385291dae44ac15a82e911064c4c3ce870a8f0f137433f80351b4236742248199032e064c04f81d7039e08ec73680930ae254dc7e588ab1172116ca9e94170a0e1494319855f1f9a1dd481e43a3a9a20b7c09180eb074613ac05881932442008c012934f1b42367487f91c50eea0d7c97f845720da1e1c1d781490e4241e429884cf0bca158a3c3c4eb0d2e20ec83643a3824603ac7698ea3043e38146d08d9d08ae3ed474994d11d8e20dc0108023004a016c02e80a1013e1e1c26d80491f6a3a4c36580351b36367c2248093026215c43e4887d110a21fc40688ab117601bc036845d26b2505c1308259125a03e42ff85f90a4e244c1d1891a8f9313ac33e895520e60e8414c8eb11f06231437992550c66196411b8ed7282e0cec20f87a9117222541ed47879cda443c267869309d6255483c83ad075615e439583710476189482d43a3923e220c76b83a30f3a1f243c3483b9f06231432b86f2906f048c0758ed31d46087c70284eb0d3e39b40c990448d3f136c7da8e93006a15c416f80931b4236742248f8102f206640cb81d5039e08ec63a8775073e0cec75889410196057409c883b106e20e4102906d113622bc25883a107c21a7c22e52d7a3924d8c8cf41b38cfe06ca95ccfbd11a64c7a8f2d1e5234949ee2929592a3cb22c47de91c98ad6143c0af858aa327049c96b516191564692888c29f0f5e1aaa85bc8cf263d30fe00c9220843f129c80a412381d6048c243848f091242dc26a821f1b0235f46fe8c3f1d4108b687c81270119087e24784892222121c8e4805f09d21204319821f045a381c70585cf286a1f0ea1c87cb1c1908b6274805f08fe14bc8ec80b5025241c443d808d02f206640c990f91aea36946b386030ad2464a10fc4e900be1204319847f0a5e4764224821f1c1619fc116933d0f860ab48b08df6845b19fc274805f09021924321863308fe14b429791d908a208b482382ad0daa24d446a91cd9a1a13d2116cd4b0bca064c05181d5039e40f46fb8775012615c42b292d90a3a37ec069872b04f6081434d839f005a08b4148421f889202d409490710f8621ec046819921f235d46da8d67252219fc10f51c988ae121c2248fd31d9a014c09490150cfe21ec00d8e910c060a74948917512423b24a9b9125a09639aa888c48708ae476c2438fd31b32365405a8129239142de6d88dad1c123b2c61fc0b50252))) (q (ReplayFast.packedGroup 6 0x469a64fd531193e5834b0895bb08da1b2cafa961d9d0a586e1508e7aac330854a2255bbac22123426e846d0d9657d47428e892c2e3a0ca0c85f7248224a446a95baac2f4c5403a95b6abeb493428d8e7b02ee3a0c19f81692be958562508674ac2312340249552ac1b3a0464f80332a62045cb00960c8c5f118c23484b90c5d5836758960d0542474c769560d9d620cfc76881651dae1eac21083e3112e2264413892701e256dc283924d1da5580628d9419249a17dc7698ed722123ac2ad8c17f24fe15c4b08510982c60cfc15087a922114d1e1a587512b61327ea988c9f268d57d630f86fb2b622f42aebc6912415327e8e98c9eab93152433d830b15c156c6a4c834b068a0e3433995878e220d743264c9f811e561c7048e071bf213746ff82a10f5e45a44948c9eab0f023c6fc8e091bfe0a84ad893df119e40b4ac355b18a360cfc0b182a1090e4f4c2fb9241124e2264ae48e0cab0f49042fb9418a49b132c250924caa6339f40478e012a6256160248ebd2aa74c1497693deaa63123475e53f98f963b128acc7752be9203e75e880f268e3a04758848b00763b4408b8163067e143cad891a4901f3af48ac93471da63a0475884cd0092122c0b1833f1fb60a9434883a10df61b143cd93051dae203c210889507b94d1e0478e04a4e3094c33c526796c64f4457d51599d7a4564740515f8f4e48fa8acce93011e381424580491f76450e8a19304a2135614ae45015870a098a2c8c7af0b2110663a6834a811f554c047426f8832457a05bc03f09464052047c08f016e014c7d4408fa68e023c1378ec2a143113c01f904c9fb70a94a984fab867e3312090c03f0946048241ec83d12053e862f084f498bb00fc2518c5c99030a941904c5da512021a61fca0d042e2862614c7210f7524ae01b816312552f3e62e8c29042e3202495c33f01d109be89180b704de0a6485084a71f5509be05b80531f52023c73e826f1d1e3ab40b1833f1d8a379449595c884df02dc0298fa9011e499c7604221867e0882128c0752481023eaa98251011e09bc9a38e98811f121c7d08d751af202dcb05933d2bae023a137d12304a209bcaa98e9284df2f3c13780b700a60a0c7ed426f84a2007401e8e7704de0ab433f946511aa24d48958e9a84df35d46bc8e7709ae19fc2248053016e4cf40558e912ad6519473188d5119a06740cd8935116e09bc253808d2b0e4a225e7d26704a23a5c6d68db122b2575c02980b7015e12fc8a2425184a22f3c61f8487221130fe9a392671dbe014c05b8fbb11563e3c16480ab02f2064c7398571019604e40ae8eb6979f4d1c1288db5016e3b545e784872c1a13a44b1933d2796023c16682d1187d2f3e9a3825124ce3b7c7dd88af11a24d1ca328e8684a3448c14182508e3355ec7dd4251816e4fe4243808d025a04940298089003a0834933845724e20b248a484bf01564024ae182970e32517c2018371034609440a0960109123b4c5e78eb0ac033b2c7578bcf8c060cfc0b18bd10c9e2f3a9fcc20d24ce014c05b84a7011a3eac09292710592428425f80ab052e0a64a2f8403034605049fc9549807655229fcce851d6a4fe4b004cc7867e331a6b4cd691ace0dc2b09c2c923dd574e01e95d2ac2320d447d85c8ac1f12bc2e4560d9daa1224766560b9d26122474855bba8ca56ec7445609a8be0232b03ce6102c6399ab02c5e51a6d56be7f2900d0d81428693882c921411c663af87630e1a1c64ad7513f84ea00f4102913f289d580e28a8504aa5354a41185457858e515a193c2a9064d580619f8bc8abff134c9a555fda18e532c90243278df609dc31083272a6557ee26a95baabf31cf428490d2abef447c8d655f59efa19caaf9c6fb2bc5391e2e785d51c8d57c62ea8eb8abdf0a9436255ed8f564222af5d4990cf544662fb9118abd3082414b55e78f962ceaaf2c7ab0b21450613b9140abc717dc90055e1893e11fa818d03108b94836906920090bf217c15f55df8df657762669200abb71bec8e3537389ca15c40c49372abb34dc42dc92ccabaf0b341689288abab1d8c3af8678aba70ccc19b8230aaa709d47d080b7289e1984aa94fbf8d2e3efa9d5c8af11a24eaaaa9c2c92aa549be138926e8dab0ccc36a55d1859641b29aad35504c54c1e08b9306a0fb0b2c83e530780024c1ca9a520da41a233aae7c2a3228a42d425f80b2ab9b0b24823556780ba559aae5c3ff072e10fa906c8ad241957263d4842107c52d463e28b370fd61fb45a855c7897e0a5a722d5c71ec2122c72255c78912123c71e55c58e1e0d2aae1c335066e0a5a6f2c7a922d135666f2848b1ab13fde1c28ff6ab8331d449a95bf91aa4f7a7e2cfc5247d56f633e82c9228956ee2ea84eea03721c480d55b989c621f2adbc7a722d156d633b95b38eea1dc4a8655b1916220a407855af8c6219daad6c33f161956ae011801d010d487e05d921eab434bfc0fc559f80b2120aacec7210f71185630a95938c8648baa27c275289d562e3b086eaaaff15a42c45513aa264f7aab7c4af0b1155960bc9280aaa70a8c190554d89362d0a919c49b246554e63d48eb0a9cb47ac0a954d78bee117a9abd35709e5532e312874d0465524e2738645298551662d390118a3a40429e5c05f08fd43563d390d4a1971d643ad86d2a12b0a5c84a90caa6db174ca65536380a6) (q (ReplayFast.packedGroup 6 0x16f61ae8369087d1646003800d271913ee2f3856488f3059c2c8413789f6258a08ac111011e04dc70181370222045423c9433119e23bc2de8ec902ca15a486a8ece8b7b50cc467883524fe39ac816867f0a3615dc3d88155094216f23d8d43311ae211c2eb8117038a3b3c2108eae826f04dc23c8115092a023c2eb87b11c0e15a4a11805f09d2120431993cb0a4a135c46a88cd126a231c63a916d0b8d1ec604784950a3644149e98dfb0bee38348848dfe89f70c1c8234137822a11e408b805f09d2135c33f8497090218cc2eb942309f623540b28935026e1b4a2dec4c90b5e50549e9413789d2125c9e5805f0902476404781370b7913eea1188d511ae211c49a81bf22da31d209bc52f08ae15fc09b94190a36173429f853d0c9e194c5c09423171226e44dd8b73119a1ccc9c683850eda13ec4a488db0a2504de321852d026d11e60478e050f8e045c3d88ed1022a044476384e9092e4f2c23c852509c21f0c5cec1bf2a02231c420482b919223b23d8c7b102291f0e0bc95cc8f634d1cb008e9288f3176476b4137889e1324a0c851b0c46194409b43af8ba63daa09bc479025e0d6487d872b0f16169a08ac115022204dc0478e03075e023c02f84d70cfe13cc46a893512da18cca048e0c875f135c24385d72866023c02f84e9090218cc3e14137822a04441d78ebb09ae19fc1738449091e00d438c84f31b2e3a4446788d1022e22b4408806d2836117400385110a1617dc2fc888106a2135c27988d11022233c039902d026e4c1c3be829922d10ebe1d784d70cfe1ec427988d5126a20aa5b3c1651d7d20ae26b805f12da18cc9fc86d28f63017c27484d7090e120431985d728664fe4a1c43af806a123c26b84f3119e22b422e85f90bfe506c28388d11022235449a88cd0e32112402f867f10564c14285800710fa1ec41d7896d0c66557436947b180be25b431986d30b7b1f2c76e43af91a220442fb88d5126a233c039867f075e0a64983816300be25b431994091d710ebe33f88d5126a432c4688811119e01cc81682e70d4e1e6c3be813702aa058c2d585cd00be360c3d8896d0c661f2ca1c4137a60a011c08b80012a6a53d42de4115822a3ac475e8e930c06442476b4115811e38140888ec7075e3ac40b18bad022a0a6475e8ed11cda032c87082c9040a48c409b4115975a0ebc5b38ebd1da204547364b67975a0ebc0bb8eb102c609dc5b38ebd1da239b48cf923121c12d9e27484872796017c0bc896301660bec1818b9d176601a40da8b670a7e2ed25d6c05f23b20ebc13b8bad0532367475e8ed1059218548ac9047290643f4161834326f21caa5d6ceb102c61b2c13b82e7059208141519159175a0a3a1d7c27702224cc414c8da11b3a3b1c274805f0c2a0b241029145263202cca41828f0d360ebc87e83430e5642ae29690aaa6f313a4243852d27950d0e1a1862504654cc613b8eb102c6044436582e7059208148a282a3051e1a6c7639047075e2eb619a820d012a476402f904729064cc487e91cb06e62e745d68bbb047e0fd415e937904c5558687e837105a202caaa9d5611199532e8e98e08a9931eac21087f88367137422581b2a77f18749df53cf8cfe5322091c1231db94f36467902d26ab0a848d8cde51d89203e292850487bb160c8b441118222023c702803100923a0408b880f26463af424583dd0bee4f3a8acc2c9040a0eb414750ab81a2580a1eec1111d020f743e3c1631d610f76407811126463af40478e0509160f74740471b871e1c6a1eec27707b91e0e803831e8b7b0ddc9aa43dd9dae023c7028049022e0b24ae78179260a204c42283dc87ef221c85543dd8bb206fa088d3cd0912203c26e808f0f8e37e48d891591c1200e4047827709124f7c46788d5119a235c8168895115a24d448e884708b61174288850b0bee17e42de86371c1a178408882991bca37fa088c08f1a9a3524119833b1bfe058c21087a9038207141ee87f907ee044408c87831f4916f645b867f09ba112c2de51b1811e53b470347c7a79a554c3e3515984ee11b436582a90c421beca9984cd0466532c80391b1068e0c7c3469158aaa7012424495528f8f4f34407820d05ce56147428d6b1ade00d424493df288a233c46a88cd11a222b448e88b71022506c22e94eb29de144428585f90c6e046c131885510ba3a2440589530f3a1f1c3b685d50fed561601a827709120aa431086fb2a6608cca6583470eea57749ef5531a33e37da9e6c80f279a54c2abdc8d328e954c604793231c014f369e6880f091a4c8cac253cd901e4c8c73e53478c4e506264fc627094219ea407cc9f101e3a4c26e808f091237ec73b8049260a20444688fa11d35203e64f8457101e54c464f93470912023c38c8e090092122426e9305102223447d08ee0a68f4d1c37d84890076137404793cd29da55ec70353cd809200ec08b961927994d1e37d846d0d96023cadd8e0d268e37fc19f842118be2c9c1878cb4abbb012424488cf119a234445688b710221174a75806f0bee18cc1298672ab77012437d848909ba045ca769305279a20442fb88d11f42577476e5531993e1224a9887191d0954c637d8489007654c4abdc4cd240217dcabd845caa631224741942d1d11484e10887d2993f327c9098e92a82b17dca0a5213811e37ec24680492aa639da8d3d24d2426) (ReplayFast.packedGroup 6 0x48562839214a9db52342e254af856e0bd2a45c0cf0181520e05c8110a5ef4bdc9a4547d80b212043298088a19b1774a3a88cf11de40b4866541581ee501ea159406a81306c499953f986824c441324bc58eb617acaca4bb1aa2a1bba5d7cbaf17624fe45e283b3178d4fe61e283b917a54f2e14d8c66a70f3acc0af8e66a7072d445a9537f8d1a17d21cdc39b24914de62a6937ea6c30b7c8a9534b815e101c056525b807a496c045462d8c5a010411a505989d2552a281c5df20b1041e281810701a54c6e02294aea61f4c6ca7552ab87fe4a561fc8798a41f0ab4870c337066a0a8c14750b3808209dc870424b80be13a4240421f8496087c6c64dad89b242ca10fcdad2436087a850c2a904ee18841194b9f89362e7a5d6d2ab1f612e7e3228678843f087c6d68335218e35d401d8b9f091e352a5cfd36b173e0a641568d4b1afa2eb412e8b2b05e636d443695be9f23123c9ef92f322e52eb66be83351ac2431ca23825d1ae92b8e19b833908a251f210fcdad043e006401e8bad15c526ee0b689ba95c7358457190a1269a2e7c1568f9095c70d941b184891b2a4d345714bad80f20ccc05a8d750252129c046920f091236544b68659175a2c9a907cd7506662c8c5d6c33f1b09087e03c8bad043e3582850c36506c62b8a83ac5db1b792eb66d68335218e36b45cf8bad055a3e442448d949f2335d46ca803b09b201e47cd881910363e4c45688bb119a116c9b8934b0a0e14942e68d6d8252129c2ae4d5ba7062062619d12300f130b604780ce96e7132c5b9424b849630b46d64c31894247ea616c4cb0c3e307a615d21b1b59307e250846696e7187c24b846684972dcc1258d61008a13646c28dad183e026440c88ef0c3e4934a0c85071b4a05a47c84c1f855a2e7e34895c296e700fc6a54ae38d221c7617295c2849700fc6a58041007e01e41b28359066e0cd41998dad1aea584c9b582871afa361412e833f160230c461586b518660edc1e18c2d03c22e7a09bc61f2c2901e609b82e700f22b8c0678dad1b1a1c746da8b811a962dcc1568c1f049635d4019825d05e651144348d951192017c27484972b1e31d2125c13700f236b45b982ad1ada092c6c288d510da356a60fc33706660a6414e8d750082189c11c4b7395c604dc1738079019e36345c0813705ce2b8c6b680c71a964cf43938d948e3b2cac571424b826e0b9c03c8ae3019e3634227836306b21c741b383392a9e01046a5824b1286017c6ca4b2b866e0cd49074ae3826e0cdc19a8ae3055a358415b906d1b692b8e6b68d6109b24a5404d8f93119a4c3c27a46bd89d61af47c04959a0ce542235ed075016116563738678828700d4aee40a18996187c35f40799b0a050c26981371ada107419b8691066a0a5c15682e706c60d6421d936100f2307c06380c3014242846c6948b2a5901e60a181371ada10749b582e706c60d6421d86b90d6a1af409b82e7166a29cc0638079229e339c2448d8c8287365409b8d6d083a4dac19b8691066a0a5c173836306b210ec9c38143014616545718b2b02de25640bb4b2b866a0ccc5b98bc695c70cd419c815502b2052c6b34595826e0b9c1b1835908761a449b58d6d083a4e1c0a18337066a0a5c051845109d20ce435a86bd098e4de40a58bdf02b2581a0a1c4e908a20cd41998c1f16422cac4b186bd0776131c5718595028605ca9c3c45126d60cdc3488335052e0d8c1ac843b06ca0ccc06182e5183e2c8459584e70d7a0eec83c8ae326f316540bb536185324daa254c5dd007253b428784a926c14dae19b833526d54c1e244932a9f9b134c9c34c1f866a0ccc59ccb2116560ef459c4715895e163a09bcd7d026e35b498387151ac1256619a83391f991f5646794748e5342140a94221806e0882393c48d0fa91c564ac836306ce0cd419c8d67252a1c542bb81a702a51c5626c8da5253236946d684d90e4e1c541b1872906ce4b3404b91511b2a010c6a58bad214200f46c685231aea18c4301850f034e307a94ccf9317332334a3a495986c60d9c098819f1b0a05646d6817d02621364393871506724c646da937925324b3404b8d4b1b2a010c4ac90a11aea18c40b78d8d0c062e629bccf93261e4cc64669422a6330cdc19a95d0a61f17846de51799f2645e2983d21b1af94a560c28d60a46319442b0521b866e0cd4152936aa3030ab483650e1866e0ccc94a4b9d82a6052c2bb817691a709d4ae94137826e35b2418c48f106104de6be88d306c60d9c0d18d6702fe0cdc19a90e10e460d8c09b904705aa1f746da8dbd0f963092469c5d71afa234c6d28b9d263e233c46888d711de01cc40888472302059401881172a6a4db40e283c91b0946060478d4aa2b30b54275868b0dee1bb2870cd95022236d416a906c973b121c2eb84d5011e0cd419c8d4b091a123c0b281171b2a36349f991db0a4a36d45ce811502f236b40a9813712c6411c30f82fb261d2ed62f3855c91a7023c19a83390aee26ec0a9815502f2234c243808f1a9612342478d951b1a476c28d8db5249a04546d648d38bae352c08b81bf108a234ca324bad866e0ce422891809713134c246804928824bba5c0c05321412dce5f183bd17a52b9602c90a080f301e403e904c95c70cd41998ae315c20ec457249bb8aee54ba4dcc4cd24361edc36047c38292411a3d8c61d2421))))) (q (q (q (ReplayFast.packedGroup 6 0x21da5a5c1691d612bde5a58b4d15fe16dc57b4b4d8b7216ec5a646d5871e1b525bac38f07f61b565ba86d497f71fa46044ae797f22fec3f18bfc8a8730043f18c0286431fbc6004081a0ca0e3c9a0838f068e1c3c040906503d610dc0e881dd1f0e150c573408182aa4e1c040824d0642419433086f123fa518418294ad21be4c2414951fd829647f4a2f5461871e09340408b75060a4e1c86c84370daa08241474b758e1a0d1a040c321071e2dd40404bf1896a13042d4432184ee517a040d065010215643394081a70e41941c78bf10642079c040812ea70f0554a3081eb0e3609348328487061e0be41889461086e0744a7f887790ee4e1aa7fc29902aa4a040a784bd098a438ca2f86ef055253fc0b48eb11d723ad4b0b8eb6a9ff3b6ca7f8edca8c341941c79341894e04ba86fc55520c9433e11f8ff6a1833a1c0888e7ea0cb41941828311049a4234a2f5065a0ca517a856d0ad1d614196819874720ca0e3c0f3830f227e04ba832c2770cf619e41178bf106412d2e5a98b4b0b862be27abc6210cf5303e6078f4d1d69303e3d587a91ead2fce3b083ff0da92fc61fd8763049e1b5243bc15d10ed2e5e3f18c48972b00ac14b424da8be0fe412693ee95cf2b9c5ca8bf10b862ff25cac5bb0b722fca573cb97172a16dc5cd42cd80ba0b34055446b8f1e4d02126c1dd03a2079c0f583f9049a0a8c860424d87f20e3c1a3870d0ea20cccac1824c84d33b0414f8eac849b07440ee838f068e1d441fc870d0daa1c3c9a0826903ce1d1c389900703d61c6ca568333029a12f425b84c50ace11ac3638fcf219e093c86f82d9049a51842ad8485090e303c5738eb51d663abc7568e511d6e4694048906511552b9e573829f1d4a3a7c3d781690a1e2fba573ced91d8205a457354618a861204298426984d20b148fe8fcf098a0532867c3f907160ccc3b091cb0daa08249e390ce8733091c05195d280ff0e64a05807f28c121864448860a2b704a48ad52c982524b227cec1850ba63e74a675629a1f258a2b2fc04f22f15976283816524e5596e0b292a0acb31e9c844565789121e02025c4d9089256c43e5804a902f138c40b55f1abe23ac2b2ad3852bfd594e8078f948c571a4415390c7040a1b0c362862b0c3257dc3c790910e5615e42635481853a5202b28c1852585593e26c88ab115e3e4c45b88d1259a4dc42dc84f0ac9b3fac375564b85964312b24c7910fb5591e12382e4a7231d4c11c4803865e0cc44014fb789d63eda984c4b9261104167f5840b0342069c871810502a1088e3488292843b00cc03540058446001410e47978f2e46b2661ccc3076233e29c6c7250e3e15f2998c70f0e3e18c2981c0ff03454ace1b4835b050d318e0c48c6297934b3497995fe96ef1ed435687b72565259e9c693308f03013cb2046cf87fa10f2128c251284504660249302809705f426c80cb02ae175c93f8f852ad656c49c8883910821e041fa86cf103a06fc3eb923d0232012c4b34b6b96d603845bb4b6b96d6038c5e45645804e054ab14c08d0112015c9445231897258a27c0d23108d10b8e1718f80ab9f15ec2bc9130ab7f05e48cf4fd9847e0ba47ec55bb871a4032653c2472b7d31fe199838d06e110d61139498886310d41a6843098fb0f4c1e08ca6982b07b421d4c11875a4252607cc0f18fa30442e18c88981f31fc60785b7182931fe2dc85bb18fd32b61d983cd078a32b27e4d5bb1f92573c682564380b2126401f91a1011214e4329959eac83491ca325179a2f248f27d7c03304ba3ebaae8c03f0932016404550a382fe428aaddc7c52ba155f63f595baa8130dfca04556783560442136c26d2acd437622590dca0b30b64abe48238062208a7bad1d920b10d0e2728f7484f709ec1a150ab8af242aa4a2cb81128925b602f896caa670aa4a994dc980f237226f5c21f1bd54fde3ab93f6a2e317fc8b8514789c2451aa1cc4e128714ade26292b6ac7f1e442634817830a205aaa5c1172a9558f6477928cac7700fc313827d08d208cca5690569f3b3e7440e5639832602e44b14fa981763ea294cc4d325323fbab1bc627206957667c988b72bb1484e909806ea5eb136402292f527c54d3e2fb82532465455e1569156a38b138c0488f9310fa003491e50ffa1fe4d3c8e250a3a4fe175c0ab811721454a4e33f9292a0cb112c832504980a6489405a9048ac6b43ec83c5529840a54a2b19c49900b209f4313905722fb53cca1784b322f958c602c80eaac5f129ca81562d8066097403747b18c221ec29cec25d273958ae2ee8031022e4c0ab14c6952311535624784d929a946de01a8811115e46dc9cd5627891e5522a4fc929293d5896454801916e54c0e269848d26054b4633f92d12481588e374900f21c5588629993f2ac3f10a475c5619897e1afab0ac2052bed4b0e27292c2ac1b1e9cb03c7af1d71464600d9190ac070ccc1c6903cac031b8c20487dcabeb006c010808895cf143c57355dd87f6101c0fb55d19f92573cae855d3880e0b92ae7c7eb2b9d57463f18d02ab9f1fc46a155bf880e547aaddc7e30fd233e2acac2ff0726489a45fc8bf12a1563e75d804f1ca556167608e9f2abb0a74747554f87f2421aaa5c16525513e360c4919f1f1a4b327f2cfe50d7d54d62e785690b1651ae7de946aa9eb14c42af526b82d249aa3e9c0310fa5) (q (ReplayFast.packedGroup 6 0x53342b2400d9f2619fc43e800d1f655aa63b2876308f95a9e89d96a58ae615d4b51d13128315a7e26485730aea44c423185212d3d5a86319896cad3f12f426290fb0c8617d401184809a7734ec69e87f119f54c9637b9324ad3b0d7c1ad81a6ad3740dc5d756998ae612f43d8569787f20fec836569587160e4c11b54b38bee54429c8c5230c4a4e429b7c6b514e548d631086be9f7b15a43d392349163082416b94b29053032c2b5850f234a22ac4588f8f10523ef49b7569389a612349775691892e14649e9568f848a1b4480e568d847e0bb4131494b8eae252c7f489470edd252e12c894b08655a2e05c904b032600840555689883e0a6c17a559f8f9644ac36c84af0c661714292959ea07f22c44578fbd11a240fc2c456878b9e15a497853fd8ace162288dc5cf0ad24ff202bc6f9050602ec88d8056ad0b016424f808aad070a7474e568184ba460ab1ac6130c4658d29d4c4d9091e4ea24a2d5f70d891ca605a8944858f0eac1638728aceb1dfc12656278726091c14355b992664f5281dc627094240ea491c92309e947068e093d4a7730344a72534b8e9a0d1a98cc8ef21114bf606780c4a437138c15b87cb0db1483e9a581a2a2f700d48bd939a8c97018c3258480a1c3248c27750b3a5fa249a83ad67924814136a23932709e64ca412b825f119a3e4c04b83f301ee218a7d2c5d51981370e2e794229b0b3e0c8364d69812256e2637c1af266501de03b80c698b71ccc27c891e98af0b2406743918e760f241a0422d87221d1ca869498845303e408f41a580fe08340d2422583c605da07ec1db00fe502c112822901f9042e08593b8824f592480586c4810f135ca7d4057810e015c02a822c810f021c0448273024d30ce26c84d71cb930ae1b3828f1b190d9e1b38c2b1af92b962459416919719fc27288ca86cf36746be90b306ce352c5728d751b86589a572cd7d209a35f41b38d611a9601142478719264e483c6ba43679b3a30cc6be43398912568a19ac50720690a3e07a8d7c8297078468140f59b3a03d403c8d95229603d46ca8ae51a9635840a58045051e369419a8c5701ea36547c988cd284636d419bd19d00324ad219ac5d51b790a3e83a8d61029631bc02284d9280a025a0a5c04509b201e44dd8da50b9e0a3c477814b02f2025c7c988cd284642ca0a5c079137636942b485cf043e0cd419c814b18b63612147c079137636942e7804509b203d46ca8329066a0ce440c88cf0132025ca1182ad02f236d40a984c522a903d610f807908960cdc01f8d4b091a0a3c6b0809101ea359c4dd8da5263e15a44678fcb216503d619b828f1ac2024401f8d4b091a01240208d75005e112c23680cb263236d49ef80f5288a233c1078016866f0d9c147c08f1a96123410f8337066a4c641648db5051e0a646b4436788da0d941b38fa518660192859d3191b69413616490e09f8b055483f4fa5889e41326f5c4a11685234e0ec80ac865359d490d8deb11a60ca46e1cd7505423612469c32905320cdc19988d30df21bec85982771bd608c4119802f0bee352c6ce8db51b1a36f46c2848f08ba1ea47e24d699b7a112cb0b8da509ae01e41b2836306b20d9c4dd8d690ae2175404995889a8f13a402f93f30cae1212194cd9d2d0236f419488cf09fb1754a114329843e40b46f28d8481eb087c1948d4b1ac2351c6ca93cf0066370c4a1930f0122112ca22848d0c0217ec467824104be08449939329205a3f2c00b82bb01ea45a43be84fd1f495a065978db4acff09049fc567d8d6a1f8c53b567b891e511ab3acb2f2cea3672b3cc4d7124223247c982b706863ecc04d85c10b2159de20f82f4aceb087c34e86fc929722944a5876e9b8f107c2148dc6ace7268cb38c7eb13392cbeb388b2ea30313648c2501f89aa175427a901f0b8d2cbe5958d9d1b7a35846a584d9008a2cbc7c9910b919a442a597c337066a46049e44b2996520ec45975671a69a0cdc19a906d16560ab46ce8dbd1b2a3584269804f1f364c9c7c98489119a363427a90210bb63692b37c40b02123e1c39085308d2b22a400c8497231a12e434a846508ce13fc898566d891e00d402284d909e64c9c9949447119a08fc1c18f931fb2025c42a966b87e603dc7f454df891e4ca2786d4df0ed922fe45f8f0cacd3114c22784b50b5a148a190cbf706422ffab33c799212159963f18b0897e7188437e4bc38fc62f0a5f7cbf30e5e2fba5d5cba90fc62eaab31c3fb0606110ab30c3fb060a110aae9c3850ed9349e399872f1a4d0e961f683a497631a2c5d84b6796ce39f2ac1ce6902be3afaa7fceab0f4e3a9aa39c6031ced518676c8ebf0c063a529c3c0c7185a030a46dc3fd07f64212383c94f1292243446d860d0e0e144a9a0ced9053a3a5203bc0c300ee02ca083c10701a614042ad4b9197222e8a1d3c4b509861b1a1c7c1eb088509361f783a681030204126838f1f854c264ea802ca3fb273c01650df897651ca842c05301552e465d585bb17212fce399873918092d361c28fd88dab0ba4867424d849a1b541fe8bf3010211040ee81e703d62d32603c7ef0fca301a832ceb11c5612347a54c0990b609925bac027052d22fe2e985cf1e15124e45f8492969b2ba456f85bb15dd093612680810e3707ac220424d82aa1b541fe8b75049a1c6c0a5814f004e421238dc1550e36) (ReplayFast.packedGroup 6 0x3b1476b84511d9e12242238e891d723aac220841d130e299c25380c6a8133ae422382e7083a11040618986a7cb039c53453678ea60d2a941d28314d14c4698883b3076e287a988ca11078229da8f9d1f314220ee451e51f387660ec45064a0fa3e6283c1e98a60a3e70ee41de8a1ea28300e4a88511f894e299a83dc6c30d8a447c80c444788a2465c988907b228200ac00f8e5f019e4d9c310844704a647ca223d19708a2111c988907b1cbe3b3c76b80b52b2e38329b3d197088e1144988907b1cbe02d4706803522823b5c7678eab298a3a6a988ced709123b3a83dc4511d9e013c9888ee31dae136426084b5097613cc99388cd055a22dc83d84750c663fac86f5333806a511c8b2c25904c200d49d4845d009e13644a194f7261e4c9c466875b125a0acc7c9891b22ca4542988c4e522823aac8cb876b1fde3e4c466952d1dad45068cb8447096a007c22880bb01723b5c7228e0d1cbe25c401a845d0bee45049228ee0a2833eec8a08e9aa37359ac42a82629eab038c4db4d118016038c10d497188a2593c767439fa5fe0e7a401c4c11a21111e76b84471c1a3d548dc476b88a23b3a223c4511d9e465c01a8f55131625c422384d300922664a888943288a4c3c9ab8669119a235c3ad85eb0e7a267445b88030ed64d644a389491222316c7fa892ca32f113c7624f55889e11448cb8e451eaa123471952bda99a08da8dcc4a71315465e00f8025237143de4e68a4f078629da82dc0592bc140de736815f1da13e2e264851b27c930a63898c289eff176caf24d11899a1ed48cb4d0fa49e426a66bc1672bd9329e01a848f284932667f78c7ba5e64f7a0c8c19111c510be76885690ba2143ca094355885e058c1aa4c6f8ad2504a620d36722c5307600c801b0a5a141425e847e97db1764928455b8ebe156a5bac5e5017d28de5ba815092a30b24b45494b85ba416a483c4972319229e81688ef0bb61e9cab7917e900f1e2487b47c18b4a46aa3b7c393062e24ea219c38b08630c14913442f86aa05a4741442d94721fc451b43559cf6059475942ff80aa55da174c7330ed9071e07b83eb1fd106e61c19516834b0fec17f844281fb03f40d241b58e76084c1a09311294d0696b6c844081fb03f45bf8b4903aa30740f68d1903c22fb42dc80e11a2214dc687419f85fe589a07ec5571a32151437880fd1a21047e68c80fd8b72307205ecd2119da0e0407e8cbf033e253c42d80bd023e31ec0d2910d1a460edc66b952728be3104106968d2db506966908ced1a321fd475c411f817a348407e8cbf19da34643fa8eb9079a443469140bd9a42067c4a988a719da34643fa8381034a31040da80bd18f60bbc81b8f7f183902f60da81a5188234646768b7f0376348407e8cbf033e254c4538951100e253c42d87f50702047c1748c991a3e0a2466b83b71a461ad405e411f88663aac1f48c9905f62d2205ec38105ce103c1748c9916920a2466b832d076a2fb4155820d017a252c08f40bd86aa03dc1328c1d00ce028c0e480bc836b06946208d1919da2dfc0dd8d21033e254c45387f5070210bc21883e907ce0bbcb6f8c98834b34646768b7f0376348407e8cbf033e254c45383330fea0e041c681a5044e31ec0da842f28120fa460e8c99194e158a0dac3cd2696348a0d2c0fd197e0e341a487530ac9067e6768d190fea0e043b740fd9a42346467687f5257a34846768d190f822dfc07e87350fea0e044a4895310e2229c1a0819f17da06e4637842f183a0fa41f38c9919ae2d2407f81cf2816310410996dc833f254c4538d210f822dfc07e87f507020694b718f7f086210b44838c99183a06ac1f28cd701fe067a0d2cd21070203f44a988a70f822dfc3fa82e7038e06ac0da8b49183a069462082ed1932028c06141c7a66610bc60e83e507d20f9c0e380ff1932335c0cfc141033e028c5a447c181fa1cd43fa8381257a06ec4a4895112a621c440388a7068210c42178f8b07d20f9c08f8c9919ae09741448c4118f63de468f86631a3503f63fa838115220f141e383c9076231ec5f68d2319ae0a243c793751932307495e8953114e3dfc17382ed1692310468f86b501fa2dfc0718d0f0b4a1f0281bc3cd206e348aac4c4d72b1140de1d983cb19ae4dd45f64ffd887a0a9481b42e9870a0b9c17482ed18f62d24676838b258a346c39896bf08820f941fc83fd0356079c66b8c1d16fe0cb407b93f71ff93e9e0ee8fa686130e4c184843aadc70fa421656e18b3e400ab6fccd72dbb0a2463d56db85123262b6ccd1f06362d22a53c2e9294d5b5e2519056adab07b49ed56d388de38dab68c3872a2d186e30d80b2ad9f01a4b63567f842e01a4b3f56cd81c62742b65c0e701c226b24e3c9c71392085c4ea56c5ad8a39f2b64c0df13b15b1e39f821727f15b160ab8e68ad87009c83646e183ce3e9a35bc31b1f8e3faca2987930dc61b8435b907a9ffb3ff43b656c180764d5a35bc6b720b95afe1c5843ca4b30fa411f837d24b15af634586f50dd15aee08781c2a53b45cc15b84e52539183e82c87a28c17182c380860ead730e1ca0a52dba5b60a5ab5bc66b0ac9569e3b295a6ad6b176ca4f9194ad671a2c26684eb273e424487d8fb6ad635a647db56af8f365412b56c5750f1616bab55c5750b5d538e6998d350fe233d20cbd2c9032e538a5b5c50716d6))) (q (ReplayFast.packedGroup 6 0x269a715c253089e007c01281e90116269a714c44705da10346edd4a12db937463f987f515ad296eb7a8ad70fea2ae21a7c22d1bc6111c227834f14b60ccc3a68dd121221e243c78ddb05de3cfc1d98a5f0fd6298a6edcdd7143a1ad45674dd78fd65c4c5114dd19ba6107c6ed4a5b845a094c1d38de3088e113c52d89a71e7e10a47898ac9803e00947f14a5b845a094c1d3834f1bc6111c227841f1e4a0cfc52487eb149a291c52ac6f520150d3e1a783332e2a431ca4c434f8e821d7c11682531bc61a74223844f074e0d3c2a984a72dfa42444d38789083e5c3c89e434f845a094c1d384471bc63d04227801f004a0d3c2ab808b134e113c20f8f431c523c94246833f147d269e79f8e2b04ba3caa1d3c02b003e188411b434f8e821d7c11682531bc61a74223844f003e0094b7e90912e2a1e2489e83a714ae0d3c1d8808b1e7e04a4b8243a7889e1fb45318ad507621ad479f82ef14450d3e22784511502295c1d89064845b378c34e8447089e5c441d3834f15921d7c3a0822d134e152429b854d2dfa4244b8a8789227a29548a18a0094ab113c25d866b0cba5af452a96271e9d269e11689a713fa19ac54d422da932188452d97190459296e21a96fe934f1d7c7a08741089e269c335866f0cba296c848878915aa2a2456387ed08de2ad429e8aa694b7374420f8dd694ab0ec47a08a5114b611bc52a49a793ee450c500855701c6269a8a1c7ed140a4cdc5054ac9874e5c44a4e8ac89bbb151c54d4ac9a2860d3c1d397111bc61a7422384c1096a115422784bb08a25bac19486f50d6a3df49f58a07143a2b2456c866d0fda2a2c55b8ddd16ee3d042378aa90a7e14cc4df8a9d01c629247f695bb0f1e09f4b818a5e9bbb113c22887651bba11bc55453eb87021fac5628acd0e6217ac9f556eb898612d43619713159d450e1a783a7088e1ac48a183a70d72187426184550056114c362cfe105290d3e1d397110d8a111c26184b508a627e4b7596ff069e1d8499b87890d864dac80c434f94ea1a7453c8a730fd21ac4336865914da29bc5338a710e6217ac3038909120224444a487310eda0d3c1c39427135e11bc29f8a6aadd71b149b783a7ae221b1422396eb074e5c24acb86f52e2e5284b3e5717888e5bacb8483a72e2e5c4cb8dcad90fce2b5ab8bd7112dd6111c36297092e2e565a7a0c44f08a23d0420f8f4aadd75c44362844713f25bac50297178dea5282b88c6c52e2227e4261802b05220a5cb8b97198d6a2812b8bc4472dd63e0c50292578dea495ab8ac75f098612d422a84bb0f1e43c490457118986115401584bb2b860a5cb88875f0cd6199cb8491e10f1e4822b88c4c300560a5c14886c5088e5c44b3e8f8324ae1bd4539567d94ea29e4b3e8a72ae23130c0158291088e5c44b898ad9159e1f9c35a8ad6ae271fc43f58adb0d6a2b52b88c4c300563fac14b570f867e3c92b86c4470fe21f9c9e88ad8ae17111c53b8a750fc64f4453c5709898612d433586670d7d5c1e7848f3f2e0b10a47894f09883e1084784570387664192b80c99f2df71fc44ce46c59bc6130c01596fb07265bb21d3c4c3096a1b1433183a6adff130c25a866b0cce1b0ab7dcde32df65bc2b7ec21f1bbd5beeb7d8de30716281422786b513ea548cb7156fb888e282450286f52df6281c3f1945314155bee6f183972de15be6502839314e55bde0f1899cadeb1fc43f98ab6ade726fc3f889aeade3130c01596eda44e5bb421e56ef804a12ec05781d501655bb61fc82969f870d747e156eb94121f9c50556e983da2662b73c7610f1242421c8c37507215b963b783932cc21bcab71cead1d3e0a6c74756df95162a343f18a90adbb10b451356dbadb62822b6cd6d915955b6e4fc87f1140d5b6656487f114e15a2e5338a8b0fe22a3283dcad5159e1fac5394de38df6111c261844f097641ec3b0939f1bc6589e3e58ad4abcb0c3c4cc55e1898212d42a885570b4d4aae26184c1072e4aac21f559795a22b3c3f88a72aaef02fc4cc5413a8262ad283dc6fb098612d483d95eea94f267c0f18ab8a8272b443f78acea0f70b9c615907aa2872b543f58acea27b290c3f68a4ca0f741ec88fc4c300560a9414a507b8df612d4229878f203248024b8cad50fce2b423b5c0691381111e2278ec5227a25c426184b50056114c6de8dc11dc241ec3b5911f1c1a122c01a913d1dc2111c4b8802b003e1bec37a8ee3018e3b5c26e897b131654443368661288a085411a8e9aa27b450c4b8844f0056007c76294130bee180c89e8e9aa827113c762876b223e38342458035228625c4015845d220622bc468844f1d8a1dac88f8e0d09163b8c9ef8ed6a2871dac88f8447089e3b147448e0d006a122c02494130bee450c22e54138ed63aac88f8e0d089e3b149698e9b0092122c01a89710056007c11a825300de204446889431dad447e2288ecf088e113c76b8eb928263b1424494a7011e3aac220841d223d529e76b8e5f089e3b142448781282550261c981a4a32f00ac00f802500525242893c2490c9925c62288ecf224e3b5ca0994091d5600ac2699197091254b472f88cd12e23e4c7cd82ad23de0a8c77094db1d3551c63a68236a827111c7445127888e3b5c261844f004a12ec2288ec51d123b3c2449413011e559c7068ee30092417c18991270c6651c4a755413889e) (q (ReplayFast.packedGroup 6 0x111c1ea8fc31e723f8c0ee8ab515aa16943f28ad09fc70d3c1168447089e1efc6078ad083bb38641ea8fc303ba0d3ca668f409f870d3c70c83d503ba08b422394130f7e16948038f409e73514c70c902f05ce30ac1168807072e0ffc25a83d503c207740e584470982113c79c85370b4e303c4cf4f398ec200ac0128029021a0b3c1b88271204d3cd63f48ace87ab13041ea822d096a1efc2d4874b0f761e3c1a7844f200e275c5238a5d07763ab21eac34f088e504ca66844f13ae2b4452383d51d593cce26087452cd13866261802b1c320a441a784410606266270cc441069e57926f1c02b003e1d24a384dcd843224fa511c2772a45234e0159102869f0d3c4d38440869f234c1a7839706225bc2469c4c30056234c1a7802b072e130c9138290869f37341168447089e378cb77834f060a0fecaca92270716548cac28a1d142e1fa470c86e31445378e6e684c30056234c6f14e198fd21fbc5118fd5143d378e6e6822d088e113c00f8fc31bc65654913950707161b8c845958512f6287451181ed0fd2285a6f1cdcd098653726e6c22d06221bf46e696ef051242ea6e6c22d1b9a079c18886fd0056007c01282ab01825a5c13e808b2d7e1984a004dcd862208b437e8dcd0f7e1794223802b003e009401482ab2d2e2674a48843d0fd25a546ebc9a30f123fca6e6c311045a111c37e8dcd06c20ffc80286e32d7e130c22a802b003e114c1559401052e18947f04dcd889e3b040f6899f0f523ab261fc6e3052d2dde2278a1bab061794b6249a78622130c01588d3860a0a42401c5f728011e66b31829086c30d843cc8abb0fc62ae23ccc7e90fde2b6a1b0cad715b21f9455b434f804a12ec0f688d2845b375c6f184c3005608b41c596ec845b378c6eb8fc316ee200c37a8329098600ac1a786b3045a0d8426184c108a60db41ff83f90f3240621b0c2e5052108b61a7861d10061984359822d04a60e9c6f18dd71f8611045bb8a1b065230fc22384c308aa113c01584532dde0fec913835f06c20a5470c8fe1134e5b7c6e6829b143e28743f18a229b9b113c2288f331e6a1234712434f9006378c6eb8fc3143608b412984c3074e1104194869d0056007c012834f2dde0a5c1fc843d06c21e8c060899d130626449a18217129e2434305434f90061bd422a84511bc6375c7e1864d143608b41298677090e2ddc26184b50d8e0a642208329187e0d3c22782ad07f6489c172835f06c2373412e8e011c33007c01280b52325373622784511e663cd417a906727412dde50d88030dea0ca46eb834f045a094c6f18447098212d422a844f097611443cd86b50d623864a518a331b9a3cd479c8b771f863cdc32685db0cee121c98a88d5123a517250dc8030652130c0158a1b0d6a5c5414a4a1b90061d7c1948a1b0ee2424250dcdd71bc63f8a401c69d089e5bf426184b514361afc30e88031bae1d7c6f190911fc70e5c26184c1205e4a5421e4f43930625cc06f89749007130c25a8a1b0d7e18746eb8de308a63d0c7f1880320320db421e4fe38d3a113cb7e4f4f948e26f406f89d69e87375c6f1836106b24244401c447282613040148441204a07640a6880310ee275a50dc22d04a6378c2278f431c325b8c50d4f439bae378c261802b1e860e5cb764f439bc6375c7e1822d04a61ae497c869d098612d422a84bb08a219cc7a1864d25c20fec91396bf06b20dcc1ca90f1148e2afc2278453042e1cfc305890112923d3c54d8f7d8e96148a7a7c0e30eda26fa7a1c22d04a61ae497c8dd71bc6130c25a845509760ffc3c496bf087a0d641ca90f123563d0652389bd01c62a6a715c9e32cde29aa6ebcdd7089e378c1a78a11045a094cb718e198056007c8d94dd79bae386415394991c560d3c223967d1e7f565c792c4090dc61f82715c34f088e38646eb82a7293259f4acb84c300560a5c92b8f829c53115422886df1ef938661a7936e9baf0d3c51e822d04a60e9c1a7822d089e375c53782171d1d375e1a786b314e535460998ef8987f113c6f18e9e946730fc1098215148928b6237853d14d52896533876b0cca565a4d5c76b2b2e1994544476b8cc2197cb45434f9bc60d3c2278e9e88271dac546434f888e113c20f84291e2608b4177834f0d3a111c4d589711bae5c6c33486550cbe104c416c82d15b61fb455c482d8fe61f9c55d4413905a075c209482d933e1f9c4d14413882610a41be8253089e007c0128a25133e2b6c5468acb13e207a43ac82411382022c03480f71aa220b2512c41306fa094c227801f004a1f9c4d18a91159a2b144f981e90eb6090439b85eb1386022c303806901ee24046a8884a935708b41a7840d04a6111c26184c1096a1154227801f08a6009401489ab0d7e565c56889990c3a19943f98fe115122ad452e81e303ae07a44eb814d13da26f4045813300d238624d5c22d088e107c1a78253089e114437a8e290cd226ac3f98a8d159241924d5c34f045a1bd417689ab294228e24d5c22d069e1bd4714865f0caa111c209841f05da1a744d58a2f15622abcb0087370bd61e543038a57295624224d5c34f045a1bd4714865f0caa19a41948761088e104c20f82ed06fa378c22a84531c561d1c2ab90911fc214f42a48777294228944d58a2b146628c4516832d01f21ce427c875b27e938ae129844f003e00941d38e2b0112) (ReplayFast.packedGroup 6 0x22963fa87ed15b110b650087f5140d0d06248885902fa08b422383410b3e10b440387a50cd628043f68a0a8f4b08b4403817d10b2167c24884470e472b543f68ab4885b0d043a0817d10b2167c0da8491045a111c21687230f7510b63a0875f089e4244403878f227a085c79583b114ae1fb45314341836a1244223842d14960dd439f8fc31412085c5688655159609042f5860d121e202442e8341083e098a216c1b5092221640be8447085a1e94223822d089e3b043d481b50d4222945068f131305229622782171e551e9639b87f30afe291c55a853d042e166c5538391153613e44ab8874885b124422387f310b205f42168a47156a166c54d85fb81c6155c4de442d836a1cdc24884470fe621642bf817d045a113c760879d0cd627dc500832b0b3614f44fe89ff0eba13e428988d911be202c40485fb072106d6248885902fa07741168447085a06d43d28ef9158629143f98aaf0b36155c439cf55152d1e96acb96db0cc62b0c3f88ac0885b1154227859f085a3ed4312caaf0fea2b02216cef9155e1fb44038ac4836b124442c857f02fa08b422381b5158629143f887f30e762afc5608aaf0b3614f454b8aa509f226442898f1311be28cc4048390836b12441be81dd045a111c22793311df2565c760862515ae5c6c52487a92c0210b40da8a1d1e262672312c447045a124477c87f11496440c8008a1e89230774116844708aa113c31287a50bee18c477c87490ea2289453a8a772b2e28f43f187ef1d82198c327934314f21ea44fc8a71128e253c7f88241205e244445e863f04a212423d2c62510b215fc0be81dd045a111c53788a50f4a29dc2cf85a514da29a439e89cb13f219643358a7114ea1fa453c9337144e21cc1228a3d2686251c38389110432407450886cb145b0c3437e49cb83ba29bc0ee817d10b21e9453b85a514d21cf42cf8a6d0c4a15fc4398a3d042e28b44e58a74945b113c31281dd0f4a29dc0be88590b3e29b44398a3d042e3cac452822d098600ac3a087bb0f1e293c8f9829705fa0aaa439c1dd045a111c3a694990f7629d43c487e914f11e96116844f114a3b04312885902fa077422384510e6e1ea43ce86a114221e9453a87570fc61fbc53c8a6d0b3629a443989f923260e14513823f1e5637542fd8217147a517c4d7876d128e2524b358c5b1c55102620486e32c8d21ce31281dd045a3dec4c347a583ba08b422788a51d82111c3d486250f4a19ac4fc47a5889e3caca4c8217147918960ee862514de083442c857f02fa08b4223844f0f4a29dc39b88a51d821ea43508a11145a29d43f78a6d0b3629a4439822713f21c1cae9487394de0834015801f147a08dca52865910e629c44868eee945b1e94452862510b2130425a802b003e28b42d3874523f219ac11b4a2d889e114422381dd0f4a29dc11688a51d821ea47a586550cd229c45168a668f4b189442c857f02fa07742cf85a514da29a43d28a7293971c1c9a147a583ba29bc39e820d045a111c3d28a750fd229e4383878926861eec3a68a3c8f4b00ac00f866b2579189642c817d03ba08b422386250b3e1d243dd8a6d0f1229e43f48a730cbe29d2312c1dd14e6077453b822d088e1154227845308a23b043d487a51e9637643128a250cc6197c32789f914ea29c43f187ef070a09042378a7914da29ac7f0966f0a7e3744527485990b207744e589c514ed40be24381dd045a113c22984510c6611bc33b8a6b26621f7a6e8c9e3282a26ba452c1dd14e521662278447045a303c4e2902f02fa0774223959704623744845844f2e0d08c62238ad70fd62b6c0ee9597098600ac8d9417b943e08342238ad70fd62b6c3b083810eae0774acb832908aa00ac00f8453141208d411882ef0ea242447f0864f0eee2984b6c832d07ce4c44120826310aa21644438fe9114a40a41d2842b2dba05ec37193d113e146ce8d98290842711542278213042a292c56187510c6146ce261802b2c021e5414a519385fa51a28a1c025097602b405786e327a1440e22381dd2b2e08b44cf8f1386260aaa6e8cdd1294d3c266e88ab92b2e3c4c78481e3133d3c4e214842121163a72784c44f1e263c24845c313133d40be4e290272932409c7e18a4b045a3be4561844f1412085c79b902f088e155c2e88ab8a05f113c229902f20cb1d14291502f9382038c54f4ef988aa113c77c50279e7200ac00f94cd1f8608da7f1c0e313813f0e3358ad09e73197c5684ef98e8618c2777c5eb0c19271611687be869f115422786310cce548a0bec1dd045a111c4e6817d069e27644e287f30fda276c4ee8e198e824d124e2c9c513920d3ca6689d8938b274c1a789d902fa113c22989c5134a38644ed87410a465b3270cc17d139708b4223844f181d27161a7855713b10d3e0be81dd139a08b422387f10fea1fac4ed89d313ba4d143a5874d13a2272407189a50bce274c0f4897482fb07744e684470982113c01284bb00520d3c70c89d90fea1fac4e989dd13ae16643b093371f2e1e2419489d1016605344e290911f061d344e589c907623be477780e302fa26944ba81e91e2538660ee89cd069e08b42238e1913a61fb440389dc9c3307744e6834f0b32155c4e889a5299a038c4e4434f888e130425a85ad13b616bc3f8854913b107761a78e192dd207721eacacf15aa1f8c56841dd869e)))) (q (q (ReplayFast.packedGroup 6 0x1e964df837f01f221344458fde83a7102c0e993028f3b102c7c3476b8aae022a383c17b088e102454a865f085b116455743b182f6199c33581b7957e116454d417d82fa533422387f1081a05ec52d81b7045a2a7407096f320661d4456084590aaa5a2a116c44f08a607763a98522836f05542238a5b081a130425a844f08a216bc2f2854b0a8e26fcb4581b7201105f60aa84470fe607740be81b50aae290c0738a9483bb1fc42068a5b1492037c07396f30a962a720dad6cb1482037c4d9417d8a923cca0bdc44703ba05ec0be842d076208b431287070a9206d2383c447045a1c1c0bd83b10fce292c3b580df13811dae0be8447085a08b40ee85570c491c1e0bd817d0762077451e80df01ce26bc2a88a688c4b20b453c8a770fca29b2248c72314e508b60be874102f6055411684c1089e00a43dd878f02a23ab40ae8e68885b0774312842d14ee05f40bd8155045a111c2278491181d18960be87410c1b5b9c21ac3631f2910b60be817b02aa08b426084b5089e10b42a885af086a05ec1d8817d085a1544525851381ce2a7a216c42d02f605540be8491045a113c21ac4351d81124626084b50b5a15242d7443582f60f3c2278f4c885b05ec1d889c101be292a204cad10fe62ad21d8d4cd02f90e463a696e6861b2294874417d82f605540ee844702fa0c3453a8a770fc629e41158f8302f605540ee830d088e05f453b8a750fde29b43f18a79045608b422795971d821e9c3ce87a9098600ac1c889e3187e5c2a1c8ca4f02aa130425a844f0266093477e888f0b5e20fc0b581ad0683152c4d7430d82f60554223817d14b6089c5bb822b898200a41154227ae361fc43f58ada82fb05ec0aa822d088e1304227802902fa089c199874d29c20544b73830d14362292186c1dd088e0ccc3a696e714f21fa4536802902f60554260822d29c205445bb423183d2261a117c7610f120ca4848422782f607742278453044e28f411780e71efa29a2117c44703ba05ec118822f14f21fa4536859927c908c61948a72845f1e243b090910e964f92113c44708aa113c22987f50fd6089c3a585230b32229455a87610f120ca4808422b9fd60542113c17b02aa13042278029036a3e5c0a68f83044e08ac51d80e714a508ae1da8d50844f278407389e4836b2a840738a4c82fb05ec0ee844714ea06d44e28599153a05f4223817b03ba29d40da8599153a443407089be836b229455b87610f1222f419490910e961d3454e817d81ce29220bdc1dd045a111c26184b5089e00ac0be8859092206d4186817b0456167c2d288a50ec21e241178ab7117a0ca499b90911bc609dc113422f888e08b40ee817d10b212440da830d02f608ac2cf88a50f121694106857f07021fd455a8a950e663fcc31287070ed908ae106844f0056007cacb8a5b1d82166c11596db046e548c1be876b0c9e5b64120822f0fe22a7c52587331fee107c49f422fab2e292454e8ad70e721ea49fc806700d25bcc4ce81df0626031a115d5970cc61964b6c822b121e24044048949045e29241c88ad6845f1fc49a18a4a845708ac3f88a9f158617ac399860c84572b0456b87371ddd089eb83930d21d505ee113844709220c34116817d10b20d0452d81dd2b2e06d4227802b003e05ec3a882350812267c227844702fa124418681dd045a21641a0959714b606d4113817b003e00ac3a8823508125bea113c22d089e111c186817d10b212441a08ec1036a08ac11382310fe22b043508a1c82f708b42278447061a07740be885909220d04acb8ec1036a083422a84532db60df41d8822f0c9e05ecb6c87f10f3a0904b8d8a1d1fc20bbc52f826310aa221c7c443b1ab2e00ac00f83b1046910260f183132e0d0ec652d844f0bca5c1c1899700861b06d4015801f061a0ec432f92bc8763124442c817d045a111c1d8859f100e1c8a1d8c30d036a0834248885903ba111c015801f299a08dc81386512bc22b1c52389bd140a26ac120837507921cec03493f8861b124422384c308aa00ac229866b0f4a25c418684350e8e1b12186c4470cd612443d28667036a083442c857f02fa409c3f98a47156a2afc39f83910b3614f443a8a9b154e237427c8512836b06d4a4c81b5092221640be81dd045a111c261802b061a1fc43f583412b2e3c248d98ada86830d04223430d836a124442c817d045a111c18683418b3e1d347fd88a4861b111c116844f03ba565c2488a5b02fa130c015899d03c63c4cb838307052106d6248885902fa0774116844708aa113c22981b50bee0d04216959714b63b042cd875507622b5c524971b0d421ea47f08a1d1e26450c79582172db6130c015830c87630d040da85f7085a05f442c84470922296c2cd875503ba565c116845508a61fc43f58a4b15b63f8453083b111bd0c361868409052d237e2278f2b042e086450488df143d10b61a0849110b205f4223859f085a236655a88bd8fea2b3a216c44709220d040be88590b3e16940da822d117a1fd452488d9042e08642168a1d11bf0c3415548d9914a12d42278f2b08420ec47838a5f261a3e0a45ec329088e22943b0878921221cb499b8a43156e28bc45e8a01042e0bb486748bda66e28bc19487610f124244396822d0cb22ac4122865915620dd43b6894712922444438901d1ef21b2c5168a16914b229455d87eb156d) (q (ReplayFast.packedGroup 6 0x111c3e283611ff20b9c03b8a7701ce038c4ed89c103be1102113d4cd088e089c1ab8549153617ec523435795a21f9455a42278cd2197c1138ac302f62a3422c8a9f06ae14dc55c85b71555089e32f84470fca089c55794cd0aae197c522854910e5089e33484470fca1d6400f802508a2089c15e8357152a154429b89b50cd62a8c32a8a01011603e45588069070611bc12094291aa6246c3e7888286af53342ab854914820d5c10b837686af152429e8a930cbe0d5c1bbc66b13f90d5e4d9802b003e0094228825300d208dc0458e2708de195454c42bd9502152453d4227844e0e5c0bd84590caa19ac54289fb299a28fc10b83770482111c3f2817b08b22a0415e885d01c6098c4d882e70e350af648d968f086228a2113c7c500ee05ec22386250a9229cc534865f0aa629bc0ddc45914cd01de0bd8447081a01dc3e287e70c4a089c4b885530a92197c0beca8d153e1164561407780ee2b6c223817d081a2b5c1c081bb15861cc415e8d89038d0af603b8adb088e05f452d840d15ae0e040dd8ac3057a5a2c29d8aab0e621d5c9e891cb13e229841f5832d01f621e42239597047a19b4b6d42bd95ae05ec2238459153e545c4a389531222071c9e889f12396298415e853315550af63ab80fb10b250aa0e3d5970d961b8c36e96dd2db2091480e41bb8376111c206817d00ee3cfc56d41bb888e10340be807715b6565c32796d915ae0e040dd81c72db608f4b45817b2dba0bb41ab8a1f074a099c20486cb0579102642e895310aa244431d87010ed90e96228848f0916267c1898f4686af0bb41c0845106ae099cb46848f0916083410986fb1e8d0d5e1c0885510ba221c4a9876d08aa114c37f872d1f123f8453042bd8d66422c37e423dab2e090411f96d91c525b720e3c4470cc6565a0ddc17d088e1034330959682fb01dc79c807702f6111c561817d037610220bec077158605ec0be8ab90377154c54684590a922a7a0bec07715b619545658ac302f61154229866b0cd228245468459153e15443a289c11fc206ec53082410eb60f9c196855113820dfc0348537155603e47f38228818b1d148fc4077888e115422887f302fa01dc06281c7105a102437396010cbe2ac43878795155e19ac52b8a01076e0df4120866915021c1c2a889b500d25b1c8fc8a42838f03140be807702f615240e3823d0aa63c941ba423d838e05ec0db823c838f111c206845508a6199c3a186510aae197c4b88a9b140a26f4563853d1fc20df43ad8241154e297427c80f9065a0f9c1ab88e90a5611bc4d540c582fa01dc223817b018a0af42a483a5038e25c42a9865f06e9071e0bd84c3097614f47f593d10f3a1ddc2ab8553038e194432f86ec838f1b2c0e38a8913f629ec5418a7d14a21b7439c84f9065a0ec65e28a84838f06dc36e83b108b228c45018abd136e2a940e38a58876328ac4fe8a9913662a4c52981c785da1d6c03480f9038d0e962a9866b07622a221baca91158a116455042bd888e1fcc228882d081228bcb378aa30cd6111c2048a0106fa08fc17686550cbe19a45588aaf15021c1c2378551284e26d448d885d295103160be8077088e1fcc0628409145e27a43358a0105da111c204882d08aa114c32a866915622a043ad87070aa21d144da8fe101ee01a452b81c7865a4962062c17d00ee071c335817d00ee15240e380c50cbe154c0bd8655057a2a5c51889eb1506280c55e853d05d60df411f8aa501f613e4237852b0aae239c4db885b29510af639b86a1057a11641ba42bd93f628a415e8a8486eb28ac4fe8a99057b0bac1be823f042a17ac98541c780ee111c22a845312e228d44f685490a7a0fa454d8aa70eba0af455f86670e8628142ab8fe106fa08fc17689bd14ba06c419683b7038e228215ec17b08b208f62a98a88818b05f403b817b0056007c01280290aa603144e7865f261211642a489d0818b05f403b8553004a12ec05982bd047a19ac062423d942608f44c540c58a9205ec062898d08b2197c4c840c58aa605ec06283130cbe152450c84591429031600f80250ed60312160c9eb08b2279215ec1e31302078c4bb817d00ee154c0ef81e30356262c4b980f70cd625e4034823f05da20ba0c0ca850cb227ea03bc4470fe2103401284bb13b2565c52d8227058201dc52f87952c0202cc0c08a1d2dee267411ec31301850606261802b296101de1608447081a1fc4261802b07421dfc1db87a52de601dc1be83752db62924a93829480ef111c452840d044e2024a5088a514b6077c19689ef07d61034acb845509761144b6e899d00ee287417583a5111622344448865114610ac0c0823d048a1934b6c4181909a060415e48a594b6077c4f783eb044e1034acb84bb0d961b7437196d92dba09144ce8077143a0bac1d2886190c20afa03bc31300ed1e96196840d088e1fc41138809058227bc1f5959706fe03dc3d2884d10eb216436e86e32db20914b6e4859847a111c22a84510c9a5b641228dda9013111cacb845508a21d6cb6c86dd0c9a0da43f047a5888e1fc416089ef076e0fac4458fdc8583111c1138a5b081a565c3f8845108160734b868feb2cde4cd436586e314be2aa4b6c8d2f2dba3244196877f076e09143d28447081a565c52d822708164cd4b6c824503a603fc09881a7205202548a1888d28162194b6d82ed0581) (ReplayFast.packedGroup 6 0x5ae03b80f302d6130425a8a670a9a169c1a0416b81e601dc0628a3d00ee1524534855701c626ba079c077018a28f42238a750fde29b40b58a6b0a7e14cc079416b888e01dc0ef8a79018a28f439d959714ea0dec3f78a6d1fd6293c1de877f037605acb8581d30dc604c4b6e83ed1e1a40a20b5c1bb00ee29d422380c5147a1cecacb837b0fde29b40b5968b02f6278c2a58a6908b229bc32796d908de24e40eec8e10ed906ee2238077044e031451e8a750fde29b40b589af245a29a40dd85e6838f062473041bb947a166c06f89cc82d715542a380f3935e038c53440c580ee114c22a81df14f2071c7f08a4f065a089c0628a750e5e111c3f78a6d037643dc3b0833321221ddc11587572b2e05ec0b589e32e16102c0e981a10d961b8c36e81a3135e0254b6e96d901e60e1c1f682451106179c7e089610afe0b9c3d9869d019d05ae229845503be01dc53c81c71fc2089c0628a750e5e111c3f78a6d0376273426084b502f205ac0d689af0a960d5a0e3c077018a29d439784470fde29b40dd89cd02f61d4c3a88a6914de1164b45855507f906ee03b844703be29e40ee8a6903765a2c118870f0ea229bc03b8a75088e565c0ef8a790cda5b6c1c2876d128e24440e387da846329d4b45853b14d61d5cacb83330ec2115422990911fc21ddc527832d144a19b432b8a6f2db65b642f5838518b651fa0ddc07703ba06ec53441dd889e114c2cd81dc837701dc53a84472b2e0ccc0ef8a790ec205ec22a845308b229bc3a8866321223f84b6d8a4f2ba6253c42d81bb206626ba0ddc4472b2e198cb6d823d00ee29d41c28757089e01a4a0a826513c60834b8586f52661031603b8a7302f6197c33480c5037629ba113c1df00ee130425a8451044e0be453c823114da29cc32a8a71086226bc12689cd03e616b42c2966f14d619ac3348ac913f2299c03496d2849b01dc17c822714e6197c537817b049a031420941bb837629a2126c077044e0be451e824d068110c632f8a6f02f6154453484590ab2299a1a0ca730cbe29bc0bd8341082729a422c866914cd093603b82f9044e08c4539865f14de1cdc0ef8a790caa29c426084b50b4e05b42a8854d1f0626bc3358a67149e0de44fc83bd2cfd08c603b82f9049a0be403b82270a9208c44e68a6907fb03844d742f9844e130425a82f90a9207942d783fc881310244d689c901c22902204c1b513a2038c4d243fd83ca00a426081d9029a173443b83d485f3077c229845105f20dac1ff83fd157627cc29883ef8b722ab217cc2f9044e0e5c21e4341889e114c83242f983be269c56a84370fc2130c46982f9172a077c4d38feb15a9089e22383ef0682104c11387ef03be10248cb4413863607b4a09434187de111c03b959706821be4b85434180ee089c22387ef14da0d040ef80771fd629e21f7c1df00ee104c53c8feb088e089c3f78077082629b41f781d7130d0fbe03b8413088e089c3f78a6d068306ac0b5824d83c6261a0b5c07713c6293c3bf84470fde29b44e690f7049a04cc445888f107e05ac2c38a6906820fbc19681df00ee29e4223959710ea466a209c447044e1fbc0ef84c10056007c012802907aa05542048361282652441ff86b703aa1b8450b89e9029a26d41eb8f8314ae0cb41f796751116466ca2993350dc62ac41228a2e8813111c3f783d502aa130401481d903da07ac0a68977134625cc2048f83130910261ff8999065a1dfc1e183ef049a222c8cd9453266a1b8c4c9824513010f561ea81e503da25d21eac02b003e009401489d303c252421b6c3f92d7d089e0ef807714ea2b641ff8227071610f403b8a75088e0db42189412844f01dc53a822708260db44ec8a4900ee29d4223941303d61022113c07714ea29241ea8227137d104e0f0899c87ab01dc53a81df15b20ffc85f4227933a0784b6441df80ee111c3e2822706c20f540ef87e314ea104c218c1ed1339104e22387e306da1102204c0df137d0db618d899c86570e2c1fc843e83bf111c11387c506c201dc53b832b153e077c2aa89c106da07941d2c0e113b50db622382270f8a0f541b0807714ee0e941b69024874b111c11387c506c20cac26084b506af16bc2f341df86562a7c03b8a7703be0e2c22382270f8a0f54194836102f65b7c22c8ac30ea20d5c99f837703d610fa1bbc9db153e03844e0432b844e01dc53b84470f8a0f54195836d8636267a195c7c5088e089c1ea832900ee29dc0ef875306ae0d841c5832b08850d5e26184c106da0fe4b33432b83da267a0efc22715ae01dc53b84470f8a0f541b08a4b06f6077c1c983170cb22b2c3318ac32a2e251c488968f14720fec0d2838f03ca270406f89da83bf28240ef8a9f044e292c03b8a77088e1f141ea83610656151c5048ac315ae0dec1b086772a2e38a44a78a3910b62d3450f96d5133d0cae0ef8a9f044e2b5c525873506f60cac22387c507aa0d84327866115965b7c12087590a9614cc3b689c11556251c07c846f12223fa43e6863e83bf089c56b8a4b0e6a0dec03b8a77088e1f141ea836102f60d5c565876d128e24441bb8a0904820e9433096df03be122c209899f0c7e0e540f596630da228e21d2c6770aaa3f8a1bbc447044e1f141ea817b0cc619b456184592dbd0d5e11384470f8a0f540bd864f1586116432b8a8c83bf089c56b87350482))) (q (q (ReplayFast.packedGroup 6 0x38a433b42ef81e60c1c1898a291fb2284a15ec9fb01e60ca42e6845508a61d7c2ab865f0a7a0af406289b1150629f439e8a8d070603e43ae84f90e825b9c3958a910eee1e3c528832d07e20e4453382ef060e0c4c5148a13047e55a47c442ef818a2a343af832908aa114c3a0872b0f1e29441d886b514260bbc1d98e9c87630314546875f0652115422987410e561e3c528832d0eee197c54186fd0d9619541d84391872203ca0c0c1810cd62a2a0c0c0f3063203145468625150606040f58a6683031cc40628a8d088e094c0c080f306320ca41c087eb0eda2a444a38949266e5b9c488887114521d341228a3f203a3de43658a130d6a1bf2312c0f306521d2422396e715221fac5338391863607ae0f6844082d70e4454e40f3933207ac376816b131a266419480f30e965b9c3129673088d1bb62a486ec87232a2c22c8ac082d7141c0bd839103d61cd42ab873702d51cd61c881eb0e6a14f439d87370a0e18940bd844713220dd422c87eb15151cee079845308a21e243ef47378c4a111cb3889991bae03ca39ac3910a0e26640f586ed0ac11c6e4d88459136d0e4631281eb0aa615541c8837f070226fa1c8c0f307221c6c3a489908e3718944cc84470e361fac3308ac08e37266419480f32dce198456247078e921d3452243918e7a18944cc81eb01e60e4407380e3134a26fcb70876d135225244388f78872317dc4cc81eb01e600ac00f8391149226fc3a680e113b25b849a5834b071a08d21c8c625088e1fac1c884470c4a1fac383439193320ca407989ad0722270a383c1eb01e603844d1897513061e242cf8fec8e0311bc71a46c986661d3439546318f1248221bdc7f5088d07ae0f58446845f115422786b10c6107ae0f5822f130e0dec4c7463f91b229ca117c0f30e8208bc4c7462583d6261a117c1eb130e03cc3f68999045e268a1bdc7f513390d5e0678ebc862f29ac2db8a788623189450541eb81e607ac4c6874b0622007c015802500520c5c2cc949106ae0d6cb78435781e607ac4c6874b0622111c21e8359072e5b9c4ce87e913450c5e22784530a450c4617380f302f60d9c1bd874b2dce268c31f8999062e0c44079837b088e007c1ab802b0fd226742a886c929463d0a31fc63f131d1a8679a8ab48c971d04b73463f83d62634079838f889e114c2cc8f7c86f707ac4c6435783d603cc4c682658e960992174c74b2dcd099622784530b4a148a0f5c64b01e607ac1ab89990d9603cc3c4876108aa114c19486dd0e56264c3a487410e9a26444ce8983125a245c9a141eb9346266428386a1131e05ec32580f308aa113c376899d070a0ba43a486b10c621984327820d1316264c1bd8241128e253c488885b04ca122c034863f12e61b441ca81eb2cc22602174c5070d42263c0bd899102d60e3c4c082e92d1e195c4c942e9871e260428386ed133a192c4c8891b122221744a38b4d05d225ec4b983110e350e3e18283fb08660e3c4c180e312e51bb60bd865f0aa605aa350c17b088e1fa44ce89990cbe19a40b5464b8a0e25e44cc866302f619b40b546258c4a16ec4ef46258b6e04244ff45818b0222022fdc0cf1d3d17ce75a89651d4d165622a8451224d04262298451021214c22c3c401218d161612392b305c914fe9f4860880ef01dc0628a7683bf03140ef8ada89533ab43d78ebe886f3a0c3d78e7a84270834109434f8e860d3a218c035280510b63b38bee871f0e541c74413879a31f2174c38705d10ff63138f5087330e5c49d437b8e66574a170c301073109b6170826c86f3139c325435787fe3f52062c79b0189027e04f957886570a14ad442f984c24fda126c67f22e108c625c92b6845757542f94227894a58ea0fac1650951074e26b8fa0822b06ac08a41ad854644fa0d2c4e11fe904ce2258fca820b26ec0fa40f3933e0316062844701e60414a098231063600ac00f8025005226743f79490820b0414062822703be04cc0d2810501e6031411384410ede0b9c188831b060a26744bc898112f6198439790cf042a2642099c4410636268a082c1a5018a089c0ef802515aa0ffc29d81d30eae2a9c11882e7049a291c195933f14ba275c115832d0aaa26f41c380f9026627b49e886cb020a025482f82d5062a28d4502823f25a904ce0d681331cc109360d2824d0aaa26f2126c1a501c6377211ec4c300560d020e9c0f3159d069611880f303a608f40628227004a12ec1268a0707260c540d280af050655da126c0f303a608f40ef8ad5018a130c0158253049a0be41a0c30f05210be6079899c849b11542288594847b03140ef81d315aa0ffc11380770e5e2a2411882e7087e115422883952df226f49a8823f048228d43738ac683a7074c118c0c5044e11020e9c9a7018906ee5198a0313ee08644fa416b9322262c22c898c81fb10b454a40f3818a0e5c11381df01e605ac56a40f3818a089c0ef80f30376074c07e85590a9a270c0718aa083a70e5c49d831b0cd2262a0ddc0c5072e06ec334865f06521d7c062822703be05ec26184c106ea29343a2832b2ccd06ee062822702d70ffc21f40f3818a089c194875f03be03cc243865f02f61c3c3a28fc706e903ce9559090818b077c03b817b08aa114c53c80c5147a03cc539865f0caa10c45378a71135e0de40b5845914d21d147f0866b149e27e41de82412d9d) (ReplayFast.packedGroup 6 0x8a419683f104823f9a15ec4510baa0c4418b87ed13862ab456680690e01055e03f801f004a0af4045866b0cce0bbc0ab807e85df01fc00f8025057a022c33584c30976197437480f3005202ec05a87410ebe0994848878f0056114c13984470922541c84a42bd825200a2132c02900fe0604079845106ce1bb405a812905ce0ca41b283630986007c01284bb01161974374871c845f06dc03f816b0e8200a43af818108a21e24b7383eb0dda04a41948f4e836f01fc0b5874100520604079801f004a11440f081db03c6111c0db86670cbe022c24886ed2dcd06de223802901e6078c0e481db03c201fc0b587410302007c0128451036e022c37696e707de14dc07e822f250506de223807f0e8219ac306849082d701dc260802901e6078425a81ed0b5a079c03f844f08a603140b587470a4603141bb416b93b601fc5258f330a2500a603f80f3018a00a40ef807707320c6c5684029805201fc07984c300560af40b583970f3105ae01482bd00fe1d0426184b5069e05ac3c482ef0d8606dc2d287b882d70d3c0148265063205aa132c26500510d3e01482bd00fe197c1a787412dce4dac403434f888e124418cc59f0bcd0af6223807f01e64f6c18c82bd0d72197c3df88070b3e124218cc4470a921f042d287892006124215ec0f327b601fc3a0844703024a0c15e96e702d65b8431242bd9b8e0d9a0dbc07f0ebe060403b82ef07d60d3c0db416b888e0604079837501fa1fb40db93ff250500a6223802906520d9c15e8dc9085229ca0abc5490c4900a603f83190e825b9c2de816b01e6130c22a84bb08a200a41cb84412cc60c6c18a93db087e1bbc1a7836929cd00a618c807f0e825b9c223816b07ce0c642de8029098201fc3af874108aa114c395878f02a205ac0c080f3098600ac00f80250cd6197c0ab969b06264bf437e808b20b20a5c16e928882af00ac00f823708a23ac42448f2d1e2a3bec0ab89c68b7b01fc18c874102d61d7c0c084550056007c22984510c961cac1c885bd0f1e19ac35886b5046e2ebc0dd8eb109123cb2325c69d088e13041b382bd043e3724a978dc5085227340ac8eb08b7b111c03f83190e8205acb73839107cf12442ab8549036a275a1c8c75f0e821154229872b0f1e447c220431980fe077cae58076845f1fb41ba416ba99a01fe03f80f3088e08bc83d85b703da05ac18a844082d701fc117816b088e16dc079907b03da130c25d845108820c0c92a85bd04550af61ac8363057908be0b5807f03be1ac43df83190bca05ac03f81df0d6208bc9c380f2845f01fc0ef83190b3e00a40b586b10e9208bc3318ff30f1e4c04223818101e6114418d83130df2288c1f386a10c960e442f290ad0912123c71d81151c3d1a8600f80252066022a1f3c9dd13b21fac4e6439196ea03ca18cc07f088e03cc186831b00fe111c18680f307ce11040f3856282d701fc18c816b071d0c6603f80f3098612ec35081ed072219ec18c94090ddd1a8603f80f30d42079c368c0f3088e4ffc2db46a18ac601fc1f3c44707ce16de3508ad487cf03cc2298451063614c41af836b08790e3e186844682d705ac1c783e687df16dc55d83ef13e516de36889e90b6e279a368c5bb0b862a8a364cac5154a170c4f5459588b22a4a1f3c07f03bd05ae0c0862500fe0dd40b580f307ce4a0c18d84470fd207ac07e43e78fd6111a18cc67b0b2a19c203fc6d1063201fc1f3867b01e601dc36483ff062a3052376c8311ab11b4603f83e706f51b2603b83930cf5192e325848b09123902325ce39091e3d72312c1b7030110d631f844687d7115422986c887cf0c6403f8181086a0ba40db4319863210d422143c58dce0a421d9c30105210deea0984468633031403f8ad0835f03cc35b80c5143e283c8028ff1141101fe03f80c501e60c6c1ff86e1035e270418c8a4b01be408c4ed431981e61adc18d84c300560db414a41af81e601fc35b80e3898600ac99b829080ff0ca40c080f306f601dc99b96e705d2110c7cb872d0e9a0b040b5928307020fac1e2807f14822a5c51580e313a206bc18c8a1506261ad437e86cb0dba2a641228d8920390c66175901b1ef1038eb708dcd142901fe0c083c50e9a03cc22c8707127e038c106871b03d2039c1d996e103760c6403f43c58e9a189422c8a41078a0f1c1f38a148c4b1c1c1e283c714320f9eb7083b393a211644ea437b86520dec221807686f70dec0c0832914de11641d98a6886f70ca40c0837b07ce111c52d84438e925b9a1f3c329155e116454a83b385d201da1bdc329088e296c3fa96e70e961d240b542ef86520f9a0c0ca8906520bbc0c083b306f60f9e325807686f706041778a6715020dec54543b394ce2a0454887ed088d0bbe0c080f305de08f41d983ff0dc22a2419496e70e961d042b243b3847a0bbc0c08a8108aa114c5488a890652111c3f48a8b0ebe19ac1cb865f0e821954395878f200e294454189fb0056007c51f8237042e2a1454880f30056007c01280292046489c8fe8a2921be0eec3688f30847b08f4079434186060d0211ec303047a03ca0c0c18115110ec63bf83e720510bbe0628a8c857b0d9c1738442830306044fd82bd15160e140798447018a2a343128a830e621db44a7885b05de0ec435a86fd0cee1b7454887eb2daa299a1d8ca8b13f62a0c5098b4d1452)) (q (ReplayFast.packedGroup 6 0x6f211ace7f04ca0bbc73c8e851286233c4568e831cee0c4401880411286233c7418d6b091a134c46688b726b2234440888d510da2254816930f0eb60124a22806d04a6096413080f90c4e0c5c10290a7046a39ec21b833b05321aac496891b1106103c17a83ed07b50c5e92f8e7a862312348d28e7c861b1e9c3fb42fb8c065442132ce7f04ca0bbea638e7884cb099425091fb1ced099673f8e8304ca0ba601a8e7c84cb099473e42c18a1e5b0215ec03504cb134c246823d8a1e4d5a117d2ed263d08b61a5833f164d08a600f868b09d61334b5891e0844b011426c80332099084e2479510836f15940db856283d7064c25e90711c0a15dc768857b0ace12dc6ce8da11dae08a476384db045a3b543ed87cb044a08bc10980ad0032462475e803503d508be1568ed51da6444c497813315a60b2437e422584523b1c0c984bd20e215ec25b8d9d1b4202cc058801901720892116c193097a41c41148ec70af612dc6ce8da121de0b7c05980b100320896109948b044908a62bb85671dae3b442e88193208e0ab4a68849b12da3b549f986330f9614948a342138aee3b4476b85d10af236746d0857b2032131425b80b51c0a02e475182130d7e1b1c37a82991daa1f2c1538e931d62097420f87ab05ee1fe447c886a84273b5c2bd85772356084a112d1891d79084e2bb8213249a3af2109c0b51c0a00c476881eb891610bc3d58eb083bf1a4414b41bb816a42120dcc32f06621ff20dbc74f217906d61d69188835f0cfcac0822081e3141ca1740ed8cfe4a72001c0f1000603b20c0d2f32ca105f62bb94d282f70e5c3a083f91ff905ae00f90e32c7e3e1a0abc48d1f5d050e2bb8a3681fb12649f940f3aa4a0a5a062c2a12d05020e2468fd280ef1d942ad401f803e05ea012d46708ed007e012801f00ed01fe26995ff25d611d2015c4d3028613c2014c03529bd007e0628029004a007c56b854d004a05aa00fc0250052141c3b3807f010619b42a78a09138203cc3308ac30372251c4a78911121a216c32b8acb048217aca13892d09ba08b40128a0915861cc43b3807f090e00ac00f8a4b046e085c49f90150c1200e441b93571e7903ce014851d0ece009407994971496020c22a8453088e0d847f081ae81071d9c04180f3805215242a3807e805303cc11e81eb0051020e012837a805300a4012808306f500a6014802501e6130c0158341018a2a7c1ff80f307321b840f083a51381020e014802501e61adc18d80c50106197c334817c8107031401284c3096a01fc56b866d0cc21b1c37e86e314122a7c51c8a1f04261ccc36a402983be009601480250106055c07e844682af055c07981e1047a11020abc18102ae020c0128029098212d422385b70a9a16a41aa89d6830300a4334818102ae020c01280f3088e0c3418d9386830306040ab8083004a111c368830c830300a43348157010600940c084470c960e442484181810600942db844682af055c0418bf10106009401480f30a9a14d40c081d507dd06060418025071d055e0418025005203cc223815703ce15641864157888e020c0128029036a055c2db854107dd055e0148157010600940da81f3088e121c3cd80f30056007c33686610636522c06086b52dde08d421981bb03023a4a0dac44701e6075407ec4910cd20c32071d0c11daa559c763408381064d2c22380830052154c071802501e60e2c83d83130d6a06d2071c0830052007c80380250056111c2a9907b083219843368234810703cc04180290aaa151c204408383c60c62012c0250052038c079808301fa522c07984c300560eca0dac4a72915038e01287610f120fac07e9523036a038c26184550056114440383c50ce506d622a844f1f69038e071802581fa1d843c483eb005203cc012866d0cc20c4c00f9400821300e422e91a528c1009607e880701fa00a407980250212020c3b0878907d6007c3dd87492801042607e8025019e0304079402581fa00a425387bf088e03cc187863f09760bec0128f9701662dd207ec4b501fa0b9c37d83670886480207ec02901fa19b433781b5036e155408441b78ec21e241f58f4081fb03f40dac69d05d2087c6ce40fd805203f42ac855514aa042607984470c7e0ffc37040fd89861154015845301fa187435c86c481fb03f43b0878907d61a7426184b508aa12ec0dd81b5043e43c408441b58ec21e241f580fd03761ad42618455097606d48f0835906c60d9c2238eb1087a0cfc20f8a3c836b1d843c483eb0376042608481b5138d042635a80f3044a05dc0f08631086903f63b0878907d60e9c34e87c50052121c3cd80f3098612d422a84bb01fa43c422381091e7a3c9c758850f02d2107c4e8902314d1042622881091e5e3cec794841f09a613cc46a891d0baa1fe20c0c1091d29055e25380288213143c8d285db207d03f610f8dce805308bc03f8029030203cc07e85570a92075c29e81090cbe0b041ba86c90b861652084c1b700fe275c2a494cd036903f603f87410ebe0994848878f08a206040ab81b71c8a00a407980fd09221c8c0f381d507de14dc80381b501e6424c1ea85bb13b903f60c084511c8a06dc014807f01e619ac32f8655021207541f7853705820dd42dd80fc821304240f9854507dd04260d580f3039e042415e89b51546295c5588a01157601a41c1875d01f2) (ReplayFast.packedGroup 6 0x179c18843559d4a3a547d88e06844f42d41134331811239fa160c4a50c4e50bc3a28283086d083e576841915c1022604483310df20b041078df905060d542acc4a50c4e50bc33d8745086f1dd42a8834724b50d56160820f1bf2408419891d51d0a022437c8e771cf610dc0bb8355067e300420c8bd0866302241608331058218948ea8e851d0e4084741855923aa5872325c67f012218fe269844b2d0d18961078df885ff43ec2a7401f803e0bfa306c01f2d59042e00f810a8beb007c7db45bd803e1ec22dbc01f2421156e00f94208a9f007c83c4535803e1e2a263c01f1f710dd600f84c6805b007c01640898582083c6fc83750a9e16dc72580c301120376252862704fa156ca81942f295a4f82044d021094a1a7401f8d7100f202240118055129658a2044ce791cee1294741804f01221a7401f8d7109a6112c03c808904a609cc62e894b03f60374467853481bb00dc14e884f002e086c06e88a71d1116de160820f1bf2153c029803f1ae201e48108e8321b605e42de8273050a43f42db45eba8ee233a2dec05321b605e46b880790c1e06742dbce61233e4f04a1a455b894a03aa2a7c20f1bf2156c1ba8e871cf20b0425291050a9e39ea2adc20f1bf20dd473c8e770ab60b022cac25304e60a1417990fd22d5156e14e855b1d0d157646694348ab7408474185599d1201d6adb8075010d153e2698e8324be24a446a8535872213d21bace85041e37e48ea82c18582083c6fc90090a6a0dd42698e7d0a83513c2fb914086eb39f434e8c2d1c960dd473b45359cfa1a746168e4b009e39e421793072a564c9c7438e77119e0ab434b90b9205a22547e783a1053239ec01e8e790d3a09f474487a92b1a1aac19d880289bb007430744438b9e3c7a160c2c11d0a083c8da8df8858339f42218e851cee137424484d305823a0a221ce7d041e37e42218e848a2750f4b0444439cf639dc19f803b0912134c28986f5094e110a114c01f0dea1a2c2668fb704525a643888641276e17d2289ce7709a639e473d803b053635ac6b7848908963a1ca9696c12a222354466850b0a2217f4436891d094e3a24220841f0baa1f2c53282f70ff6069412d92e889bb0a9424484d300761beca59928e8987176c03f44c18d161224269952b2a2223342fb91c7242d12ee31986f2896b013c06584ad92664772248d55327bd11569c2952a88a70adc99344518f521754a4f86aa889f3e1488544478baa5a2483384f48887544465e85f7287a57aa21fc34b2932517c28e8564886b43e43074433a3ee2332217cfef25e654aa207c4892aa9102600a84ad23150fc60b48e9c878b1ebc43784af02d20f121f7d28501dd0fae0b4957087cf1eac20f83d58b861fe21e2c4d309e6233c46688ef2bb216321d9c4d3091200eca8843a7883e1fe21d2ceab064b021c3d585db10490c5e3cb829485f715a42e7858c852f0bb41ec405b85aa13ac058905f0046242c34b829700b61be4138907d064a1e547e342e98d22251211ad6532d79083e17482351cfe083c17d831686ef128488b43178d960b9c2468d6f1ad6089472542fb9cfe08d41748317041e13ac17d807906ee007c2648d712c6a50621bbc4eb091a3a0c1a7813f1d110d3e1a788cc86eb39f4b2794da85f700cc269848d05f639f21a7c8b706ed083e18b82e91cfe019c1d28375017e392c1a7809100660124246844b0a3650642508e87167a17dc9ef93cf288a4ca4467820f21d90d3e743848d27be0d3c74143a59cfe0ba418b848d1d0e1c6473e43998f5252544a1425f8066012422588cd0372233412f88b70eb653aa1c7c7632b150c5e18b8e8486ef53ac31994c2862f01e411a831706ee0dec72594b71cfa0ba473f8049091a112c74480910baa0d9c9eb437b8d161bec2759159273e1904114437785d208d473f837500ce02fc72582a50df600cc24693ab06ee17dc30f837a862f3a1418b823505d239fc1c786cb0732392c1c8848d27ae35bc6b5825f1d050e66269848d22b218cca7588bb11a213c41c8ce830bb63a221c7c2e9046a39fc0338375017e392c15286fb006612349d583770bee0dee22e8e7c86ef00cca228b13042a2d521bad0c104690d9e01988cf119a2344456881108ba484c22d436582ba47021b0c5d51dd10d662dc9358869f024422588cd1f2622dc7cd94eb0d9a4a1a12fc09100660124269848d0896233c46688d11f2622dc4088f9b259a53ac9ac806f048a0fcc07d825f1106246c31d85ef27010d061ff8f9485d30ba411a8331a64639da197d30f048a1234a229329070646e218bd1d304690ba673e82e9046a0b9c73f84d3091a0cbc0888e4b01224d5ca6f80d7062d0cbe73b823521e63a1a18dc0bf064d0c6615490a12a661bec13b82d50f050c5e024848d0896250c98794452652233c1208383002e098c2f887ff10ad0bbe269848d2a224d5ca95930f288a17ac39e88d1048220449858383086108d673c8e7f298e39fc11a82ef062e4d1c73b4317891a0ba473e8943019e51144668e4b1f263fbc8b242ef85de39e2188c55d0cd2157a177c2ef298e39fa177ce791cfe08d4177912f1ced0bbe34e82e90092134c2468943261e511446a88cd11a21d6c12c8261126a22dc408935900da03e46b58e7d2a224d5c13285eb0e7a13e4869860912123a2489582b51fd10996a8893570e7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x434c74d87cb2ab610a43fd86d30f361d9c31986770d223a3412986c70532507a3c5c80f26b11e0e01986e08edf10bc33f84d309124f7c46a893521961c6401a94f70a1108ae1b4822a8eb31224a9595d911991d262208b308e7712243c083308e6f00cc24688168e03044406746e1822e175c08c46b18e023aac2108e9c8613236c1844625a7da58b22f5c0350d8915ae29281650ad516563d38215247d0cd62fb8334825b1d24096456ba5421b8495444dd810e3b821a9d2cd1f3605e415682ddad86054a09bd0c5052a0b7416c8758825b1dbc1a9812d1c9a134c198876b1ca104b63128053011e04dc01f833106a61dbc03c812d1d16360426e856b0f4a3aa22b5c08f0bba508c467902d0e7513760478d81094a00fc19885dd09a6112c03c8e652ac63aa427592310f1504b63128053026e00fc1a9876f066201e426e812d28b61e92096c5dd09a613d446b884711aa21b446788ef219a129403c8e8d053a04b412885f72cba50ba096c053094a00fc6dc816524e6141c23284b30b2a415c0878125025a49f40df44dd86620d4c2ee876f09a613d446788350c4a014c26e90d90ad656fc86d456b8bba134c27a88d7108e014c86d8179038210a473a44dd8bba134c27a88cf205a23bc22584dd02b615acab190d51dc513767398e630cfe0a748bf8e74826f0d4c3b78331026e393439b8e52826f04dc267862506620d4c3b78c2d0d623b0c275854f0bba3a3c269808f1d3e014c86d817905be13ac27a88d510da0a746c880790bd61e0c2ca9377033a13722f5c5dd09a617ac27a46b186a61dbc09b8625185a023c74f8e8f053a01d4762462586620d4c2ee86251bea1b24726462586620d4c3b786b10c4a1ec43cb87c08f9b010c87247c18662134c3ea88ef220237fa3d8c5dd1bfa1b24745462589a60b9c312479789d60d3cb4947839cd21cdc73146b18bba1ac40888e0b0d923a62358c6b11bfa584475446b189a6189686686248d431c9c6fd43538ede04dc26983311cb21ac4703808f185a3a9475f93410f0636a4252807909d6023c752805306621a8427a88d511ae21b442383530b2a415c0878125025a49e435e81792aae3b721a9c6a106a639ba3c1c3311db63a540478ea5268230b475f8da90f06175c03c84a500a6023ca11825111aa17dc436914f285e12cc2ca90570a964ecc1558bce8b2b014c2ca47839cde1a8433f942321ba2332358ce951cb21ac476d848d0d2e048c024848d119a234445b881129d658b431990631d491ac601981150d611dbe09b833100f2396c76c8db11d2e3f34760876f1c12014c01f87831dbe1e5c3d2d0db033a066c21a479987160d123cbc4eb06623b6474b876f1c12129401f85dd09a639c434b878b85be032cad891770f8a141c92a84688f073b6474b8fcd1d821dbc704808f1d4e129402985dd2846235c42388d510da17cc75a8167083a507c0e28253021e415a192c3251dc11dbe2ee86c88ed70a843d785dd28ea233c477902d20ed1d868bc83308eb34a24ad547378c061cda3a8c07301dd06be01b829b035d004600882208e9f05e44aa4749acbe0cc23a3d243253e44023a2c7bf19151d0e15091e28e7703148f18e9c8e5b0b541c741af82c606ba08ec489009200d408c94eb00de047422e4509809e4f7c46693271f260cbc96641378a121cb409b808f066247547e6958f1f9a134c39d94748e83006c971473ba3aa023c9238e528d87021c76241378a121cb4198873b0df6177403c8741026e353c6fd8e010942187c92691a71bfe05dc0b2851f067e0d2cae48bcc826f1bec24680492d26233446888b7102253ac3618633006645640378253026e590472947418e8237ec7008e0b249a04446ff817702ca147c05f833f06962b823a0c6fb091a0124b4988cd11a23e4c45b881129d61b0c319803300de094c09b8ec3022202fc7298f9b055a320239dc3311f9a1cb239ac8d11022012401a92030e691cde244935d00764d4a396c50906621cb474a86fb23aa3afc01d8489011e3964027828309a6129c0918735919e233445688b708ba446423a472d8a120cc4703871d23a63afa38ec71d2a551c8e01a82ee8e3b012424494408e3705e493a46259bfe3a743128e8c8e0f19049bf4701883a587a376ce532b1e45e2374c2df05211b8e423943a8dc3141c0878bb48dab059cacd936c8da33afc70384a1091a2d0a364c0330d8b045c08c4625ad264bb40ab45098a12134c198862523aa3afc2ee84f5119e22545b38e9f1d1e3ab420e8ec50d730a6c19f87ab07c5189628484d306621ae4a3a80c70d722344408862528de37f2312c8cf11de18942468e012cba4932312c8d11022177436181571c02128431246c3a97237ea35cce071d2a3a9424681571022234409146b78f023932358d4c51d49106601a84188cdf059c0ad8e1688334d7446788cd0bba1062284c03906623f3419885090912134ca9693572a22233c46a88d70e7a17f444a886d108e19bc350c5e11db919be2858ea51b46369c2a98eb28c4b179c59f4553853610740b1833f28f6521484d83d9038a0f8c12d823f07e61dfc96045099f9a3a5221bc09325cd106624488ad08b61424286850708ba17dc45b869d09a6112c02482ef288a4c3c08c935904a60964319875b021e14941328569083200ac33a8553156606e486988808833) (q (ReplayFast.packedGroup 6 0x134ca3a812d023a43cc19881230582134c20c8dfd219a37fa20cc8d1102251bc198431b8cfa10da18cc69d09a6033c37042c191a2204419882c128de37d2160c8d110220cc4096811d05820c6420c42c191a2204446788ef0662048c2ee812d023a0b0418d8419a8de382218dc4eb0d161bd48e880a12416141c3cd93fc85830b040678ec0858304b48f3811c824704b408e833106361064703827d08f2233435086f90246122475f82c1193d1a8606180dd2a563afa23cd25d1cb1106618d8331091a048c72c8331009e1a8218dc12d023a0c6c01e808f04fa014c8f380cf1d7e189c252874886370cc43938e06823b04b4198811d0636597c20c8e591cba1774a118627119e23bcb088df5094a50bc28384791ca11066b2f8e59064f3f34729431b823a04b418d833118623b7c76c8e5b25324c8c753431b86620c6c76c8fcd1d810c6e096811d06620c6c20c91b50bba02fc3c59299064e37f42f58e9e8f173b0c2f58e0a8833083472984190d8b46d46fa431b9db6396475f842f1d4a46d418d46b7a99a19da08ec12d09a60cc435b85dd0d8a04745c487cf2846233c47791010082189c3c58dfe8f9f177470586270ad21294a17850702ca248a08ec69d09a6047408887010dc33a7c8668eac8d8b04b437086c50082189c618878b1c111cde39b90568f633b7c3e78e0a8dc30cc435b812d0f4a1b147e686e08f4b1ec476046c586620124b1586b7825a0cc476d86b70d3a1e9235bced90d8a3b642eb85eb0d6d1cee39d80ce905f00d4a9d4241806a123426994450482099208ec5dd041a3b0c9ae80cf185a233c46688d105ce382c45688b7102204723d2c7011d7e010431396111c0e1e2e252805304fa1d26a17808b0e6f52b485346e1a36a3802362cc311d7d1ade8da8e068d432344408946c8aa71f14375454f82f21f142e5434f89d6153a096c331025a154c39b86b70d420d3c198812d0aa61adc37684c90a3640842508465005e1b84b2f8df482071c4c28e8102869f0cc42758079069e132481084a12832184c31186c51a9e0bfa362c4c90a36119401784eb0d8a173403b82fe869f134c2eb834f1c0213d446a88d710da211c762808f1d3e0a742eb9509055a1af40bc878a869f13ac24694c728ca0d3c74f47378d6e01e436487490f4a3b0439b8e5a8f4b1f04a5b8ec50bc20614921881d108a1e2e7568421215d1d2627584d3045236c476084c90a36408425094191c1211943098623091a012400d946d21f620349a488b70f164272114c4eb04511b263d28e968d6f1b2435b85e1081e3a6a35bc69d09121b2caff88cf115a536c35b95ff11a2204446688b7119e22b461680cf1bf61cee173811c8d93175c03c873b00761224aff96570d92233c44a88ad08ba17dc416882f1cb6133434586f5094e1afc72f879b1ca210843a482830cf652640b1833f27ce30ba3a4c0c30e9120be2758c2d04531a2c37a939f045120b67048df51a9e08a239dc4891d2e35e411486b68aa704b419885532cbe1cea3eac8d503a51cee39d87d50d4201e4416882f0b9a1784418c4c90cfe146c81084a1283201dc2fb86130c4643ec2d3879b0d4624a446a89431c1920be81094190bee094414e882f02221c9c6fa482f8e4e37f2416ce53105a045474f94c71c02129c14e867f0d3a134ca1188d510da24d448e880f9d3e3b1437e87cb08521b4c3fd82f70c661d9c93846a19d1e408435047d59d8640843938e0a8e7712243c084890d3a1cec38087191c991cee2078e988aa71cec2a9812d06621f5474b8ec10e6f408439b8e088fab04b439d87970aa60cc403c87a50faa203c3ef482d8bc23b12407d4b71b221bec266809509da4804401d3bf098d1f5615b8fef103e21b4a4294b71d591e5e3c18ede8e771cec2a94313862631ca2a9c553066204b43cb88031dbe396c76081112042175c7538e09091a1f52401c12d0f8204b43c1833102221f7c40194b70bae203c28e8ec508523ab4220834b02c60cfc5e3859b1965203ea5b8ec50f9610a47568441067e33cc6588809ab8a1f6a401c507249a3b14283924d0bae363c75696e302c60cfca1184290f96175c46788d511ae2254436891d108e0f641f1950928f61fec21181c50e720ac412d94148fbf52dc74f47d5809218923c1d4b71d85154e198812d0912154c72e84ed28ca1e0c46647b38aee131a3c1c8c70bae396c2698e5f0f96131c2b385770b9205fc7244553866204b43cb84890aa61e0c0478ea9094e175ca3288d5123a3aac3e58e9d08821ac467687f923961f6c3f08ccd0e1e0d6c1de8349195d1e0e19887d502221e0c6fe455389120cc409687970fbe154c1d9848909a65b04a9688cd11aa2474436844b0afe0cc425385d70bfa17dc39e82e7066211043588a650f6651ec1298217195e52641a2834b2b0e19da3d9ceb91b06361c28581a52ab6202c4ad87b28aa700eca32953b119e235446b86050bfa2254456886d108e116c2eb8db71b66142c2a98eb68fbf1224269952d119e235446888d72d820ecc44a886d1022211c39e85fd1f6235246a685d70a16154c6ff47d58f06382a3e7d1d51d851f06a5b8e528f631c0476f47979d3239340888e8b1d2e1e5c3d2d4b71d1d1e5e2eb8e97099a35cc6bb84d3091254b42f588cf11aa37ec456886d126a24742538039274e5444288850b0bee) (ReplayFast.packedGroup 6 0xc403694450236094c33b8e9b0a9252642ed8d131976182c06f873f121e3dfc95846d19d1e11b4096802f1d321a0472680b71bf6250c467902d1d2e497c74646819fde181e7c9855c8be31a7410f822888ef23142a790da87cf231c8724097a78a46ea017c46d025a00bc23b846d025a025c2f2802f0992146ca5b9419094201dc31186130be20f9c10f82ff1cb517c62648d7d05fe393a1f3d4bb204213241f38df51a960bfe27582fe812f11b4096802f012e11de7298e8f1b1a3a7c6c88477083302d491282852591025e236812d0832393c04b8ea48b8717c48dd4097816e37f424684d30ad2173c98f88cd116e231ca0b8633012d1066236812d0b86180420c45f1803a1c1a20cc4a1083217c2300d1d5016e396a20cc21f0942106434586f5249a132c30f80a10a3e145c233801d0e0e18042b485cf28d6035a300ce591b52473c2fa44199db2382424684188be33a5c74a868b23aa1bd42b485cf1bf6035c24692b88b871284236812d09a6170c14e94c70be202dc72c80f11cbd17c634e846d025a381c6fa9435119e20d434b85f100460aac37445f185be13ac86d91ed02f254c204bc69705be13ac04b45c389a63a5472694350ad2173c27580b7119a37ec45b88c7091a505c16f86970c66025e37987c51fd61d3c2e4402f812e00bc236812d204204a46c88d8d094e013c2698ec50baa13d44668f93259a47740bc8e690aee05b48879281287e1d041d590f88b1b175476245618bca129c810804f09a613cc4668f93116e4b348ee937102f239a42dc85c325023fac68c40d181a2443a017c0970d9611b4096802f1bfa3a2c6bd8d7f091a0892017c02f1d1e11dea638e00805f1794264851b296e5064250846500ee188c309802f2976134c1c4848d07ce3a5c38e8e7087cf531c1164389a976352c6fb833da1f6032c89d8155095908b66fd82431cc505362ea8f5881e74f1406d91bb094a50bcae7940f2261036e2bd87ce812f025c06d8e9f1d4a4754252803f1b0235f402784d3246253fca1a8825119a05547c98099259a47749e282ad02f203cc73240db812e036c75f8e9523aa4d048ea8ed9278a1a5c2528da91b4a013c2698edd0baa13d446788cd112a3e4c04c92cd23ba0ab40bc8e6f01e6055475987a901cb107c84740db812e053410f804f01221b2c269844b0ad2173c06d848701ca50d446788d5119a23bc9c0891d1f2622dc463867d01324b348ee82ad02f208b476086f5067a0f9c756422da3aa36c473893c501e60554af68eb481cb3b148ea8ee081b7173c2b4804f0122134c22584f10c7e233c46a88cd11a223bc427891d1f2622dc04c92cd0b624dc415782b3031a1b843ad85ef0b861bfc382877b0c7616242c68913123624444808883128e181c07280e101ce036c3fe87ff04b6001417587f90ed20e220a6c097029a08b2078c5db09ea233cb5a88a70bee03c20a6c487009e0244269844b286a233c46688ef27023e4c33e8099259a47741568179029a3ef4b2c850702aa11dc14e96b50bee50bc0b48eac88ef35d46bc8e8f1cc64f14079414da86a23347c992cd02f2134c0278099055a47742258091119e4e0433e88ef0b9e15a42438ec51b7a370473a93c501e60554b03858c81e703cc1d691bb02990cf623b833d0b89154e1558b12829b00fc232942f096e0534898433d8c66154a116c0970b9e11b409684d309e6233c47788d5123a23347c992cd116e4dc42b0833d0252129c1168ec4867b129426984f3119a3e4c96688b726e203ec2d8875b11aa2474467884f11de013c99382b3055e11b409680910d9618fc29386810d0618ec489891b067a36ec094822c867b0a7448f8883067a180412d80048ac33a3c25281291d360cbe2ed822d8f4e14947de85c30a0e1fdc3b3856081af132c30f80a1242a118a04bc0d7012e02540608e011c1237ec265861f0dea0cbc24384630a3e08b46ff432f9c021bd404a80c11bd5097e8dd924c81af025c04a80c101ae3b6437a86d0827f123419740d7891a0244365894304be3a5c74786f51bd5025e04b8095018237f46fd829d1c0e1a741558dff0f5e2c5206ad1bb08c5025e24680910d96025ca63813f1d49025e018848d1d163a5404b932901ae0352100c5072749025e269804f09e623347c98097116e4dc407d85b111a220444679327055e0acc22594c70eb6024401892390372005c08d85f104010536068814c907f05a441bc7af104b15a42e78825286904fe12f813e8f9f0eb41a940d581aa446a1e2c4d309e60f14467478ba75246923b9c3672bfd1d261b393de896b057425a47378d62110461a4243a98e090a38ec25d18c5090e01880490196024c2258943119e233498780170be2090c225884912361dcc31d43c5a05a0f12370cf93116e3e6c2d882af0bde18ec48a88c08203040431d42e9840a0ba2350c3672a5512b602784ac88f306245e44419845e055a197c09109a6097c27943278596592c7c186ea827f04fc75542c18f5e55bc4374241806a012424684d309e64c9c19788cd2bb22f22091c035261e511412e8240823b1c743c140dd825a0474160812321e6037406183198c4e1294a17827d007a014c39b412385820cc4091812d023a134ca3a841908f243cc18c832688f346d472d8c2d1d810b0616083310246134ca3a8419a4ba2332160c3310246))) (q (ReplayFast.packedGroup 6 0x5a489188371c0d0e26017846d025a448c7008d4f1bea50643118613071118ee8918dfe851f448c017412185ce0a3c09040d78b9e15a406b45f1a8b647a2260c2830df60a9416591ef2c960c7c011801d07f2183a1f8c0b91fb6584c1648023015e02aca8a819324510f561658fbf0dd612f440385a6845b200c94740578df20b9c6158283007e575402b41098baa2d3a017c46d005e0424096822d07aa3a94132c48904c90f567278e8b009e024424484d3089654acb6088cd0a0e22dc9b8852507660d9c6fe43b38bca35b2116c02f021211b40968489045a3a94132ceab0bb65952116ce8b00761224269952b07665b0446688d10a0e22dc4088eab045a37f4a22935929de085c292810f0bca157c18894991f4908b6244822c821300bc13281090d3a0f546fd812307aa37ec01a80490d3a35cc6bb846d025a1224269844b2a5a0af498793572a2223344688e950c6a141c39e88b71022182423994ef0bca243474d85250a4e043c18888c30baa2acc0d243d588da04b41ea8e9907e235e46ba841887e3393434e80878072021a1eac48909a610bca968e4d119e02d44568c0d1d3612242ea84a706ab179459f410984ca00bc24480cf1c9a10bc08493331bf50426244952b119e22b4236812d08ae0424244952b119a3e4c02784d323ba398c09484a70bca05b45b593a484e717c472f426587e200bc01d84892656134c091952b26ae2344408826506aa382470586f5005e087c236812d105a17c43ac80c10dd1099601783b30e0a086414c871504ca54ac46688b71f26235448e84d3091200ec9ab86050bfa17dc1f8846d025a112c139873f0122013c3ac8f9b259a16c49b881b9055e0bac3ad84f90c76244c48f84c11db63b8c3cf83d489831bd42604273891209ca382c02f2a56233445b8f9311aa21b4244803b076617f41f8844b0e1a1c54132802f08da04b4a9588d510da134c244803b26ae1d3c05a871d0e091d3e26984890e7e4d5a38ac265005e54ac46788ad0912115c0844265805e0ecc2fb83f109124cac1328299053617cc26691bf1d6d0996017952b119a22dc7c988d510da122401d83b30bfa0fc422582650e1b02440278f9b259a16c49b881b9055e0acc3ad863b01f6246c441825b05ee109420b8eb884cb00bc236812d0912134c01d93570a0e08b413243f1805e1224995803b085e0ecca6385f7029a0fc414c829b043237fc236812d09a612249ab87150e7e09ce05a84a725922c8c14282730692403438695212c0641c239fc50f1cb11c562838489045a39421f8c02f07e21c521aac50f06a91c56a6384d32a5a235448e886d091200ec9ab83b30c0a17f47068dff0f96175420f82f70ff21fec12d87a11a9235343b689470a16202a1f8c02f09124cac217814d08da04b41f884d32a5a2354436848900764d5c21787050e2a02d438ec4a725922d0c58882530cd61ad417b8b450fe22d1a38ad42d1cb11c162878edc87e300bc23683f102591bfe2ea86e98bca2d3a1f8c4d3091200ec9ab8507045a10bc132c4d3091200ec9ab952d0766099446a886d1ca2107c17b8253042e141c2f28129094e4b242b2949916d6078465742658a0e122472f822d816a179409484a725925adc5a1414d819e396a043c48909a654ac4668f93116e3e6c2d882af04c900be236802f010e05340968e8b045a1ba46fe8ea50dfe3a9c9268507091a3a941f8911a8dff00cc2468ea927be5114467902d1d561654b0b46e99d524754753867f045a3a9422580b71c9e1a060488625a7025302116ce8b1d5240846fe9419296e17dc75380c5279d05360438e9e81cb173c0a64087805e11b4096822d010e03946c88d8d0bca189470081290d0202d496481bb850a09cc81e81bb03ee577421e46819d86394c7f782b7103e21b476296891d59189624680490b1a189226ec67f09a611b4729958f1fde0adc40f8f9328a221b446682f509ea1fb476240e5810e08b4236812d005e137481080e50d0212340248625296e1b862ea8ee08d0352dc70440e5a042531c14e84c91a96353c28d94190bca17dc3118613248243ec493907f0b4e22640aa879b106203946ff44dda98e04fe8108e0a810f08b4236812d005e021c7618ebf298e38046c88d8d027e02d4964943504a60a1413988d5207a21b40dd82ad2dc60bca09fce531fde3e4c46686c2810f021c116846d025a00bc09f84dd016e381c24680490c4a175476e44dda98e02dc704924d0a0e173ca1a8569119e23bc2c5815782d237fa09fc46d025a531c09f8157016e381a0abc29d00ea531c236812d016e383209fc0b71c15021e116802f0d02021c76d8ed91cb23fbc8ea881b1c0e20440ab4087845a11b4096802f010e019c30091d50f623fbc7c988cd09b9021e04394c71be9021e027813f1fde114c7c9848d119a021c706413f827e1ec2340c6810dc23b6c72c867f1fde0adc048804f10323e4ca288133119a16cca1146e189a6129414e80f11cbe134c252829d01e2112c048804f1dc619fc7d988191f2640b446686a70b02508a368d02d11de1ebc43781690e290b061608eb68d03531c14e8e0b1c0e01d4706460ba35254f2116ce8f08da04b43058e9520421b24a5d822c8c173a3c250802f1d3211b409686811c9a02dc6fd848d00924c3c4a18633119e234447788110da21a74926861f0a0e) (q (ReplayFast.packedGroup 6 0x3e6c339881b0c6622eca0b410985de0e241bb8108874f0bbc1c48049091a0ddc08484531d4a0e6615e8e9e82130424729438986ee00ac23691b51c02381c6fa82e300563f441568d5b1f350d66021804f243e37d2177c46d066200ac1ac944905de0e24754869d02461e0a1c4c2ef005611b4198944906b212349ef802b0c424d1c24684d3119e235446688d1115a22dc408941726b218cc292820706f611b419885e500561884024848d0d3a087c01a941b29de01bc283810f04a64ef4188855f2a7e1dd43b887b521f61cac282934b00364f621bdc91d0fbe3b143e585d5099a0a9c34886c71d5a1e6c1d342ef85de3b6c0158359091a30c422a8ec286ef30c401542078d1a081a177c02b08da0cc4a2483590d3a0ddc01a848d005608342698943057a4c3c177944526ae544446a88cd1b46369c31a863704c21cf449a88b70c124d6448485290a4e202c7f490d32ae90dde0158c31091a3afc74f85cf263e235448e8ec50f965224756435988da0cc401591b506b2382c015846d05c6133410684d308964d1c2f28e011c1a54ac2ea88cd1a9235349d280390a0e14442859031261a434c34f8df686b300acacc8e0b1c0e00ac23682e327be233c4568c31234a3802171c48723f63f4a15fc8cd1f26477406d8e6e851f39648108e528373382c0478e5c827f3b6c09f8ec2825b064c9b4410185965934b25402f88160b8a015c02f00560404147812d1c9a35cc6bb82e7048104b6015828f091a040401a8d79005e0b9c236812d1856134c22580b923d23a640dc8e950e0a173c2b48e9712ce26249ab9445132a315c334850d12fa433c4cd41b9805611b4096802f05ce30ac6bc91e91d320a3c2468101006a112c2f281051cc6024c2b8951305dd04060158d79051e123401782e708da04b461584d303723a648f48e4d01220d6474a931f0c7e23347c988b71f364b34a0b818f048a17bc08082be86b300ac236812d005e0b9c6158d7923d23934747828f1af21794a0c94bb0c46184c73180cb21f63f14adc41b980560a3c236812d005e06e405c806d1c990c360188508837300ac747828f091a00bc22581b91d2a15a425091d31312544c74b41b980560a3c246846d025a112c74784a129761b244c48e630ae2544a08cc6fb05ce30ac2f284cd02da477c900402b823200ac147802f05ce06e2139cf93116e0d6496641b9812200cc024848d08964c3c4a1875b119a06e4112411980560a3c036c091091a134c225930f128623347c988b71f364b349ac86cd0b7216fc978402b851e1234236812d005e01b401581090232568c1c441198e0a123438c95a482131234ad18e58805701b41478049091a00bc173846d025a30ac225802b021204641bd8db90bca04141ea8e730baa024c3b94119805e11b40968109051e12341738c2b07aa1754aff88cf115a3eec76f8db123d1042608c802f0df611b409680b9051e17940848049091a112c6e081051cea024c3504119851e123438c846d025a00bc024844b1b6217940828e7101261d22015c06d051e0124246802f08da04b4269844b0bca046472e86f9081e396c26682730baa57fc01587350a9a4c34724809306cd046624685e50d961c6472d86fb1cbe17543e5802b1a6e34542a68665201654fa036c28f08da04b4017806d02321234186837687130b9c6158da923d23b6a1bbc37701721bec6f5437785ce30ac1c4430d806602e437d91d30d963b143e58b63288a5284a2991988233474c729406d851e123401782e708da04b461584d300da3b0472d8db1017247a476f81191db24c7c46688b70942505c164898916361b3431f411988da04b401780b9051e123477085d50bca128459f406d851e00cc246802f05ce11b40968c2b00da0ddc08c830d01722d0c25083899b2247a4761430d8232012424684d31ca6396472e931f0b9e235446688d10942247445b8811282e01bc165863304a61bac33c87c51cbe1d9c18641198df2250c76d8ee3119e173c3d3856911de046441280e10b110dde036828f006600bc236812d06ee0e241cc86ff07ab0b9c6158ee31b8247a21ccc02f08da04b4147803300da0ddc2468deb1ca50e26017846d025a0a3c019806d06ee0b9c61580b91ca6359472e84c90bca1284a0c851b0c46184c87d913b03b6159432883d486ef123426986f912863b8c76188cd0baa22dc08c9359021e179428d8525062101b6147846d025a00bc036848d09a64f7c46688b726b2233c8168033288a0ddc05c867f27be233422589a1119e40b41c483991d7e39bc250819313122bd423cc5bf2a250e662ca95b687133b1476e84a1131218fa1bbce5f1cb2165403a406d88da04b41478049006612349ef88d1102201b408784d3119a22dc9ac85250cfe17941bb8ec51d5a0a841cc428f88da04b4017828f224637ea147c38908da04b4017828f007612243748e090e0a37d4b27845b0a0e11e48d28e0688f313342f28e0d261a175423c8df68e0b1bec1f8c2a507e11ba66a7848905ce30ac7dd87192c9e382c8f48df4851f11b4147812c8c770b2c8eb4389805e11b409683892246532c7004389805e11b40968389011e0b9c6158d4f23d2382c31d8e07286a233c81687431bfd18ee0478e0105ce30ac6a791e91c1618eca0c82a10bee38342ea825087130e24017846d025a448c6ff91231c0e) (ReplayFast.packedGroup 6 0xcc409484d309e6233c46a88cd11de22b448e8f93116e4b349b8832f01e7469476240d3809e134c2368fd31a9a3524700932709e60abc46788cd205a22dc6ff93710b6221bc88885270499021e0328109009e01b401580871d4e37f474f86210dea09f425384890cea0af4755408781a63b0403686cb0056083404340d3805611b48da82e302ad0196036802b0d26042402784d32076145c28f80651b5236943958edd0baa0afc27a406581e6019415686071f35019601582050082189c2508467097212cc81d851f0a2e01b4349809508da134c85c8fcf2b863f8414c86f30dde1d8c32c86470e56429c608834706be034c016806501e23e3473a42ef897212cc027802b28624c9c46682ad116e42e42d88fe1097503ce0158041094240ec28b8c3100da11b419884d3043e36c4704827d0252022c7c680551dc239c429894fb119a3e4c07942eb85d61fe20abc02b09a610cc279410980560424246815705de393c72c894308aa233c729903b0a0e1b4472842ef82ae1a74084806d0056463c9874157821201b401586cb02ae393c72d8c310483048c729415782121234036802b02ae479c0a6c14d1d81055e618903b05de3b62084c06d08da0cc401584d30212055c6fa803d04fa04a4253808b04820c3419c8e52861b129c13e8627216a397c14c80f0848300ac6fa803d094e11b4198812904fa022c021806d0482396c72986210dea122433a8e5f057b18cc261415780da00ac2368331057a1a7410080b71bfa50d4467889502ad0af6036846d066200ac12091e70401090661886011c1108060678d8d1b224d8c70041099b5236940844157840a0b7c83689411bfe0e840b483df1c19042672c93631c0d03e68f38df480db03e4015810905ce01b46db8db308da0cc4106934722463b0c7058157048239720abd1231c1600ac0ab931c81f301b476d806d0896134c015846d066204248918e0b091a03e472e82e71b6e36cc106824126463b0a07cc0f9216d0426084806d08da0cc415e8ea90056134c9a38ec30912033ca958e5d119a013c45b84730a4a08041d993331c150af6036810900560af424684891c163b0c13e8627276a533437e8c9e857b01b40848edf1d523b6c01584d309e6233c45682bd234a3b0a15ed03b0a0e1b4475b41578bca36e40828e732b7a437207cc93d059239cc18d914480db042423683310056055c18682bd00da121c246910522463f4a036c37709a619fc9ef88d5126a432c4688811119a233c45682e700564d1c2f2912306b201b445b84d326b2149498786370c6a00ac106844b1abe394c01a941b29de5444a2285070e7a13e4087838301f20c44131885510163fa43bb87d107ca06943ee8ad286b34f7c46688b71f2600ac269844b06b237d4239809108f24b321bbc02b26463b04173820d22461c8c70442bd88da0cc40848157061a0af4236833122460ddc04183a709ba39643b78ebe89bb4f7c46788ad0c9614121d3ce070c9637d215eced906ee3b04236833122460af47044377a64600aa186d12d0055055e084846d0662112c1bb8157061a0e241d384dd1c9e3a7c04884892a56544c4668f93116e4b342df937089bb0e24186850d091209a426e450d89a613cc4668f93116e3fbc72985098056134c094887b008611cc292842fa74a141c1d943a781060e9c2178e4f0ede3a7a041c46d010510be060846d0662134c27983a7119e23344688049115a22dc408845308e6394c292941b29de141c08780e104861794207ce49062205b4575430d80563a9c72d842f268e3b020abc37708960c34244840f0cfe055c72986811d7d055e1bb830d091a103c015862702ae09f42848ea5025221ec85a829900ea3aaa284c02b06ee0c342468487081e055c13e86270a1239647f782b7103e24d44338c748a1300ac1bb830d091a103c0ab827d0c4e010433f84d3089614240488fef10323e4c81688cd09ea160482991688a1300ac313827d025221ec85a829900ea397a0abc02b09a6055c703440f89a63b647538e5b1fde3e4c46694fb1dc10c361bb840f061a1424752864b1c9d14269ef88cd1f26233c4568fef1cb214168d28e52861b0ddc20793df119a22dc0158627061a0e9c13e84a50a0a393c2d886330d6e4ed2282d3df119a3e4c467902d1fde396492f8e50881f396c0278504861b0ddc015820d261e1d6c2078d7b061a393a207c3770092141433f844b08a6103c72c45059d4e114c72d43a79bea32646fe43778056033c1bb83a7090e1234882883b1c010e9e06783a71d824f7c467902d1d3e3ab413491b0874f0ddc1c4d34700550dde067802b09a60ddc243848d1076381c7008157a076141c2e7856902ae248a1bbc377019e4f7c467902d07123afc74f925f1d590e260158389074d103e250840e874f0ddc1d3802b0c4e4c3c3198041094200c4a2282530cee5334853440f950e18921d3d3df119e40b47038dfd24be37fa1bbc0cf00563b6476083771c120e26252883a86ef1234015903b05df141c88d81691d69042601581090c420ddc76d82ef05521bec94742ef80561a747548c311d860bbc0918e0a86ef04241bb8ec305de0af470542efa36a00aa084c02b0c420424266924505de0424266802b0c420a9c7e890c70d22543a084c2ef07120e9c08486fb005609dc850848d0c42134c7e882ad299a)))) (q (q (ReplayFast.packedGroup 6 0x163c2fe88f511da226c7c98d6907c20f8c7cd92cd0f0a105c157818d28561a22041c05102e2475475e8eb102d20a6c19f85690a1e1bd4345808310323e6c1a983a1032217dc35f879b0b1e4d941f0419185360cfc0b491631166214c44d8297000905c68ea80511d7a1bd425984b71d62020c40c8f9b06a60ab47f592e081070a6c19f81690072143c6ce8da100e6225407780c901060e841ef8ed68117174476b408382a605440c881c9032a43e4964406b80a200dc8ea8ebd0a1e013cb2d8e80806f0144768803700d6020c37a868b00a2395c6d08ea31b3a3a4c70284eb01d63af426580a1241614d4926938d237500de028808300d6395c6d08d9d1d2639b481b841923aa014475e850f019600dc7518e811dae10a42ef91c925ae23d4478817910da209c45786bd01de458c156821704320bc2035c08301161a2c0288e571d463a4c70284eb00d607ac9058ebd01d7122c5d6406b80a238140248e93006e3a8c12e8e8102ca045c0358813108a140c76b408b80a2022c72b91d50dea01440298ebd1d02136c2b4928d0ba60f9c476408b825a395a041c0511cae020c702808b1cda40dc0758031091620a4758408b80a2022c075cc311d79022e018804904da13ac0288d9d1b42188437a868b09160b0c8d28e81115622d40f588b7102a01bc12984db08ea18cc33996bd201e1dd47f5819106e1020e0288d9d1b421bd48ea805304fa4d8c01e8ebd1d02143c0b280831cda05c407584871eae022c07c84410aa22f6a075d1e50bbe3b5a041c05123aa36846ce93631d023af401e827d00a61bd495f848701d63d5c0458775024a020a0abce052a963a020a6c7210e1e148a091cfeb218d047690b916082134a9c1ba40f99d621ac48588f0a81bb1884947409fa25a0cc2041d279013e1af2040c7a9219101fe313822680db13b426340658db61b941ba405588822cd2028c0652cbe01441c480dc80a3014402a806d1be90156028806500aa584472e406d805601440368e530912134c2a0406d80a2394c03680511ca6396c03285d7005617ac362405180aa01940d580510d3a01fc76181110246015476180650356044426980810e4e3802040cec32866235448e893510da19fc34e84a70bae3b0c134880e80ff1a7402a8065035600ac10684890e02033c07c85d7029a5192028c05500ca06ac3d280511d860444015862100aa3b0c03280dd1d8a0dec3ea405180aa01940d587a501ba0144088811d01f1014602a806503561e9406e802b0bae57fc2f588d511ae21b449a891d108e01440408dfd0c42175c2668083235e556c89595090f3619f414c86c680a301940d5802b0c421224106803d04fa129c029808b0d62110439b8ce50aae152c33b8ce919c618cc1c287330eda01fc4a780511811020e2eb8ea91dc6382c214803d04fa129c029808b021e07140b18eb680db01940d580c300aa122434e87271bea129c7b2405581ba0e240848065005611b402a848901061bb40d5806c80ab01943c0802b21e601520a6c8cf119a234445688b710221cea040c0650bae17ac70640558212048c02a8e53021201940d5802b0e4e053202ac10900ca06ac067938700ca397c2148065005600e4393953b1bea129c96f962f0bee09f4598805501024f820a6c06d1c01042601580dd099a18848e180650356110435891e701861bd459a40dd80ca06ac23680dc81f304440dc40f38fb21bca036c08f00a600f4102927520e600b4a8c90ba80cb019401590f300d90196236833100ca179403680f901e654ac4668f93259a122445b93710a4a013c99382ad012a00ac269842f0a4a05e40608af71fd642e2079c0f9009e0254032806d08da0cc401585e501e6019c246894301824c9c46682ad1f2622dc85c92cd26e205e42928feb15ed03ce236833100ca03cc07c802b1c0204a4084848704fa1d04762804f09a6175427a88cd1f264b348ee8179221e39a2084c46d066203cc03280f90ac2380207cc0f301f21a7408481238bf6393a084c109091a134c07c8943119a22dc9ac852511a2204446788ad00ce03cc032846d066217940918e530182506ca7782430a0e0384087840e824703e434e80cf00da0424079806508da0cc412187871cd1042607c869d01e60194036846d066200ac1008e531bea54ac46688b70912142207cc0f300ca01b407c814d043e00ac6c091f51c9d03e607c80f3029a019403684cd0d16087c365802b0d26188437a86bf0f6a1edcb59824081f300ac236833100da03cc0a680f90252188413e86f5094e3d5ca66925a81f300ac03680f301f20532079c38900c9034e3d58eb4810f173cabf406580da1b2c0848065091a021c0698ea526663afa069c08700ca0e64043810900ca12340698455078a3ab2069c06d0d96034c0918ec081a701b434b802b091a134c31086f5054e471c90b88ab119a53ec079408782120194036802b00821a4c31384a12076119c28b851f091a0bba032c10900da00ac03280871d4a381c75f827d1dba54ac46788cd205a22547c98f9b055a1a5c8da90b91f9e3b641d08eb305321ea4ac686ab067617dc9da408780ca042404380d304ca3a7a069c69d00da11b4198802b09a6034c13e8129094e055c2448ec529f6233c466902d112a3e4c7cd82ad21720e847568269222256342fb833b24b5055e06984a708da) (q (ReplayFast.packedGroup 6 0x1fd45b244178bb2174478b44138ba217547a4440f8bae22fa1f7cd371a6a1f9c67a43e7a4924b2c1b843df966a2cb41db8b60828b00b40a290c6878b0f1459a43c9a1863ac21e2cb5f0fd62d8a1decb6116be1fc459a42fb85f63ae21d3ccd1196a0ef468143a397ca2f8c3f18be084870654121439b97be2e941768bbc873307c436781f8871b2c1cb328b0487130f041e68cce870b321c64287f118d10dee6288b9718890dde205816a86b3479c041435395ce301c5fd8c04867334ecabe8d390fce33da197c7652a810c9e1938cc319b50c9e19383c9077a333a193cca9076e32ca18dcb3916520edc1e48b1e8473081415382388117022c768430d9a6e34cc3f58cf485f705a476e427384e6319c2098cb707723352139c40d195a319a121d51f24924532117d0f3010508062eb8442833f017c125853b090904b61008c368107020c749808304e6020c0968d9d29263a8c75886f509ce1a2c322900f2d7a4e7c8a992b5093649248c687750a5a2e7c3389019033e0e343c987890f2a44e435d93ca84532ea43f98ba28403311c3f38c4883d7017c99e91ed018d020e01b8083045e3a42041c12d006e020c1178e028233107c2ea9068821315d42b981088107020c34e821f006e00cc1178d990452395410081191d4209749ce880d1f264f5462c8e6b03d60cc2100c48f296e3aea08cc0371caa0114b2083310402366408c422f8106139c34586f50c8a5af4807855a82134a947c54083825a020c6fd8083006e042479d822f1dd6454cb1282ad1e6e36b424793c2845f020c084803726c23cea084c083006e3a440848e4d29aa58947474109806e020c74885690b9e135402f84e70c8a476cb5e8485090e1f14292932c8107020c096822f1c0e00cc1218e59008a454c37a9625055a3afc9e4848f1032206c456881108ba4d3c9cd40d5899604242bd80d4849b14942e2422f845e090e9b08082845f020c273869d043e1a2c121824d0dea5894322822f201e19146b28ca70bee4ad424d9233073619c2126d62502ae1bd41174243825a020c2738df509b2454c32282ad2d7a1f1495a849b008646342e7856927921494a7640d7a56a018406b422f9ca6011426c84e70d16173c2b491550c8a0ab4b5e80990f8a20747c988fd119a171498f8525090e4632080c1692bd9035e92482710eea2e7a041c0d7006e3b24080812d006e380c75084d50b9e15a40418ebb091e4f8c46688d10dea231c40887cd2c59020e09680371c063a8412e8d9909d61a7410f868b09961bd4050861f0f3614d404185690b9e4c7c46788d111de20442c487c905f5035e0968037061a39547648e0304ba00cc06b967b1d75035e1178e6b0dea1a2c06b422f849a090c75d40d7a7aa08bc40c848711de035a121c68b0dea028426c8d990d3a087c117848701ae23b49578242845f08bc9ce430d825a00dc72a8ea11d92380c8e98ebb049b011426c8091091e112476785db06ce4f8a0abc48f089201140488367263d04b69a68273269a04b2056d20f015904b61868157049a0cc409680371cd61a7410f85d702fe08a496b8ec8849b488c0ab412da69a04b40ab824d063600dc0298ec90dea13542eb856924ea43940bc89030dc63aba18dc037011e3a82186c03723aa3aea096c157025a4d341984157a69a055a177c4d52a210b8e4218841106a3e4c7bb415782ae09ca15fd69d293509960b3803b067e4a3428783ee82af099401b869d043e366426080c3006e1bd41988ea102ae3aba15ec95929f50a5e1ae843a84cb4d34132428ba2c623ccab8426584ca09ce01b8ec684cb099401b869d043e366472a81eb1cd63b3c757826d82ba13642274265806e09947508e911d5e3b2410b8ece84cb02ec31d425b8ad205a4870424d899a15dc2fa421782d2107c3d5908926ca1ae2080c6f7054a5474b254037820200dc10b42438c3e132c92684a108ce006c00e870704831d2c8dd878f29c900de01b82a52c960eb437b824109663fac83e4241854a1bdc90091ff2649040602884cd042e15dc2fa8e57009e3ac40808e81247a061440e88451dae089e0b182198bb25542080c03705ce30ac2bb816d287e1bdc34582cb054a4a3c8f78a3704120eac08087630ca60dc421c831e842f00dc100c6f705960a94193964b1f0641f45d895db08d6546a035d5ed26ca0f7a01bc06b006d071e266834b0ea61edc2d7406b80d6014472b8d9d045101ae0288ea300d6013c0288da11b3a07ac7408185247a207442287c7038d07ae2bb84cd0bca05b498691df0b5a145428e91bf0f6a1cac1458706838f3a042118ed6832306140e3406b80a201ac7364171a99a4f820abc41d00a9054612d82ed109a0f641f1888b0efe0ea208ec50b0a22247a075d0f90f45020e24384670b86118a01bc051006e3b42035c0cb074612b201bc03700d602540288ea30182020c0288e051b3a368402786f50d1603ac75e84cb0c3e02840ab8c310942493474984670a3e006c00e870723761e343c78ed71d620d2c0a981510ba20cfc0e68b2481d700c426f86f50d16014428780eb09163a4c8d2811d0c4222ac25986bf04e61e6c637406b806e014403580839f1a39b2035c051006e3a8c8da8e9323aa3af42878d9f1b3a368437a868b0d3a1b2c225806b02e215a47588169067e0a6c04185790af6406435f879b1882) (ReplayFast.packedGroup 6 0x3a7c01a848f2bf6233c456845d0bee50b475284cd02ae592480586be82af17540ab444f8fc252840cc908487af0f5c1e587f8845b00dc76a844f01a200dc2a08ec3045a175475b841f053641ac70580b51d6e083419f85e5259250f4660422d806e08b22a0c5411d3213346dc869d043e01442b08ecc8a833adc2a08eda8b1313542c0c035091e08f20cbc19712c5113e22780d08ac313a4315455b87e20342227c03707e23aa2086c2171d6103460868e57021a113c06885610ab613843e582b71d62107c14d92e51d62083401b8179031239b40b685772502071c8e5842e8ac3034408685610af33ac410b8ed08ac304342adc0dd1d250346068810d1d45113e0868445806e3b52215c29b2d010f7ea029172831f123c8d2410d821a037406880370baa13540c787cb07be1114215844e88f734dca298cf4889f3594266869d043e014427a8e5511aa21b448e86911ca2107c14d82f70ff21fec129825d0f361d9c6fa86bf093e4efc33c837508f6113a215c5d509aa0adc028844709ea235446689351f26231c8b98dff08563aba22fc2b709aa111c7564445806e034406e810d031e133472787cb09aa175427a88cd118e4dcc73285e51a6e402ca8543df806e034406e810d031e1f2c26a85d503563a2c72683df056e13d402888d5119a3a4449a88c70855063e74c8e5d09aa175475480511d8615847668e0b09ea23544368eb7083e111c14d82f7055a094c2f2841719ea007419f81df06da3302086c5d509aa034406e855b021a393c72c87cb09ea235448e94891ca10436222810d0076034406e855b0f9613542ea8579056e111c02884f5119e235446688ef115a21b449a8f93118e486c89592c31f661d6c2f784af031e063402685c50c7a246448d88e91d66014449c852b010e117c384879b0bee220c3608299290d15e60688ea50a4713542ea84f5119e23bc0808e9c888b034406e855b0f9613542ea8e8b09ea235448e8e9529123a32215c49d09750f7e0608b630fc2472ca29900b29424f441f292b3165a2cd41ef8b1d15f62c0c291832d06fa10ac15c818d1b9611122adc0371d3200dc2abcea9045b3b6c10b8eb6821b00dc26a80d10baa3b0c27a88d5123a1f2c75f8ead29123a7a068c2e718560374086803701a23b543e58da11d263ac4266833f0aae0a949478127045a1874276834b093632fa2abc0371d623a4c19f8ed50f96121c2ab8ccb06965264a1e861d0cf5155e26680370aad034601b810d01ba156c068803701ba15e489187cb0baa00ec2668581241a57ea2c0c48f1bfe179419f8d37101233022bcc5d509aa39742b091231c1515860488449091e4f8c022836682af1f2cb0240d19d861f2c06881571d5a0cfc665834b068a52643db838b1f91034676187cb0baa364472984cd05ce30ac70083e71cd215dc26382a5251e545409387b51a6e2d8c80c81d701a1156e08684cd01ba3a3c2ea91231bf600d424795e32061155e15281268a9b0a94116442f867e332a086d12302190c8e8e594a10445055ea2994a122dd043601b8157021a514c0458ed50f9634dc0f68b62821b055c1738c2b006e38140458ed11cae3b546d083e70ad2139402287cb1cda0a94348842f1f26231c98d80990b8a05e415685250646088c148831f23960eac01380231a6e09c40f4810c885f3ac476888ed079257b21f3d3d5077f52349b9415781ba00dc1df842f02ae0f9c6ff8e070a831eac0b4882487cf0a941f3442f88923a6426b8e4d1bf63a546bb8d73012200d4247862526ae57e4a8843e78076135c01b848f2a2217dc360900b091e4f7c46880510f96347c64691b7093639520abce5d1c16055c76d43bf80a200dc2ea84d51d8613d446788d5119a23bc48e8f93118e3ab475f8e011ca6363c6c587ab0ad201143e5931b010e1fdc3fc93c90b8a063c0c6893907020ae492943bb99fa116467743b987722edc62f83bb18c90ee61dc83d1077e32aa1dccbd707722f42186c30d07ce1fd43f68d4087cf0c3468287e91a0103762a08037085e431c1538fd10802591c172835d01ba431c3c782a71ffe4d2c119432f89360cbc1f345438a5a11f22a0c541055203722a0c277085e0aa4afe453b97fe1fa460145278ba23da2291cb03166a0bb458e45158d2248d2286c54317fd0d662c39646845f12ccb0c403786b200da041cb4f16be1fa45b14037810608bc01b8621218e0a9c7e8836d2b2a08ca284d1d92151141627590fe8a0712f4b114081853e020227cc48f105d0ba615382e889bb177ca6444c3853e563202dd45b00b511e6390847880ff09f403f4057894a015a18bc4c5062d1306247917a833f13a40cf408988da0222015c20d0055081e30c820689771384acf404b8bae012a256c4cd21e10036048800c85f31cc417c44798e2e304223ac7572d7111ce24b969e846b02444654123870652a201bc083236a00dc11a8083045e11cc06086f5024511ce04182a70106188437a9411237e471c26686312d7a1974ad941239d9e048c1e2444f8bca113a233c7110e3e1ef222acfeb08021baa227c1290ac5110e6818bdf0786334221dc41f074d10ce2ea8ec68217042c298423588661bd4273868b0c8a08d2219c6f5010610be1539410882f016424e8d54840308042ea8416875f31443f287ef18a5080610083af1e35108e59b8b512706))) (q (ReplayFast.packedGroup 6 0x84e02a861f006e119c92684a10a661524338867b27e6449a101c4670c99057eb24900b0141049e09388251db5049e76d815f1ce5038e01a821280ab038c18184cd045e01540688037088a1f2c75884410d62049c7518d050fc2472cb248424824f133401b81271a09038e18180d100aa08bc10182bf0aee00dc93080e2857f0a9485680371d623b5408884e10f96108426685d9024e0afc736857102fe17241a488fb27f620d45f28c710276167c1e08d0a857f00dc0938cfb27f6308c0bf95cd1dfd080e02a822f0606034415280371d623b543e58421099a049c72b8185040602fc59d82bf15fd080e2668037024e3ac41018e93067e0db4b4e95af293632e21b6cc1b0f32305a1a4c4cd024e2e6c2cf9504862b1494319848282471c2c42e8122860708bc2ec80d10bce0fc411780551d620344768844509c21f2c2ec80370ad2059caf688ed118e17240bc81851cae573407142e9830a533c92782188553126c9f9422f81a20154740422ba3b237a20d8d6490fb61e4c1ba414f91aa233449a88c7097501560a782e70baa034401b81b1099a08bc214805100aa0aa4a1988cf11aa22b4436891d05d21f2c126955b0ff61e6c3b386910a2a1afc2208eaf1d2217dc682947b007611743f08253090e08aa174d43311ae211c173842900aa014426685d5006e3b3427483f108823adc59a928b018e39cc24e857727e6339c1ba853d0a660eecb2486af1f910aa6068814f05ce00dc117842900aa01442578ec280ab030c02a422f8baa0cc411782e701863a1c72587cb056e2d8ca508b1c8363053c17385d501a200dc2f38157082a50cc0d888cf0f9623bc761928d1db508be7438215849a508a0a7c0d1029e00dc75487cb042a13542ea805109ea093475042159cf208bc727414f85d211ec0a784cd01a200dc1eb836d0f9604441a48421042a0aa418187e123965924a29900b06b63f941d343039a0a4f6c5b1421581a2053c23d82e907ae0db40888349006e1f2c2668127191a1f2c2108d05011e13542ea84f516c6233c46a824d062a0c0c456891d1c06313c652941b0ff21fec27c823f0e7208547fb434989aa17541a48eae87af00dc20a42e9829e034401b854107ae0a9417443a788420e9a0d8c5d503610ba626687cb0baa00dc09384d509ea235448e82e91ca21084b5787f885d31f2c0c282e907ca10846c143d7854a00dc2a08e7b099a049c3e585d51a6e32346b88e4b0662135403c84f511aa233448e88c707ae4dcc6018e610b3e42ac36095150b79150626a85d51d0e397427a818511ae211c1138eb688f73a7c01b80d11d8611ec08884af89aa17541a48eba88f700dc0688ec30f96394c73e81851d5a10841f2945327a230621f2cc25057e34121b6c095099a00dc0dc95e309f10cb608b93f0829f175406880370bce053c1f2836d065a0fc622086b119e90cb601b832d1e210db62ea841506da0fc220ac4d50baa0cc41a48e8687cb175473e8ec306db1f2c0d8cd3708f61f848e594530fb6402c2108415081633643bb94e3036230820a7c5d506da1f2c69b847b0fc2472ca2987db20160f942058cd90eee1e4c69a94e318420edc0a781b182fe06c481480511706222c2a2855111ca34ac49c8d24829f3084772814f03210db674384d50baa0db427a443ba9ca009c23c43f1812a06e42ea84d51d0e4f8c1b6c8cf11de3b6c66b8eb6869313d4126c4e900be1f2c26a85d504990cb63e584d50baa0cc402f84e909ea0936466824d2872231c1568633208e4e2424242e989aa175427a88cd118e3e4c02887cb22f20614a2a804d184a4eb42e485cb2d3a526c15d856d0eba14ac68288eb084e220a117c0c3030a499a116c6750cf6190c3b885b70e561ed4117414f82ee053a0abc0c3169d034617483f1045a0cb417381570f96034401b816d22ea472c6018eb1083e34141b683f9087a332c1ca80df17190ba61f884cd065a055c01b8eb105d20d241f884cd045a1f2c0ab832d1d62107c1748d051d623a4c19f879919950d263f091cb28a61f6c805835b06911096805835b08764b1435f43f1865a055c11687cb1da23ac42e8948912d223bc5a595ec86931c3c1a4843a865b055c2ad8ea2837702d42f292c9025206ea0abc22d0f96034401b85d502ae10941f887e123961f6ca50836b07ca06643908777208e14c42f2832c849b13a402f85d509c21f2c46a88cd287224d4463863322561214257824c884b163c0ab822d01a200dc1f887e12396592480594a1089e066482385410849155646695fa884b17543e58051284638dc46a891d291238b2196c47b19b2326c6108d2b083e109419682b10eba03ec402454189c200d424795110bee08bc84c43f18b1e055c11685d50f9603442aa85410f96175469b83f100a22d8c71681ed083e34121f8c3f1284515562708035091e15549ab458f82ae034401b8595099a163c3f091cb2c92514c80594a1024e0d6c0cc86bf208e0144962843b1e9516560ab85d5045a13843e580d1006e163c3f094a10332411c0288f5329f6235448e94891e95163e0ab822d01a217543e58d3700a22d8c0f68d052846107c1f88f4a8ac3014475045559a6e347c5b1855503c62e340708c0287e350e4319819e82af055c11687cb01a200dc1f88dfd089e15046fe444f816a113a2a0c0b516c5055e11680370ab6) (q (ReplayFast.packedGroup 6 0x5ee2bb816d287e12740d4819503aa31b49d7826b0555022e3df83c90116340c60090251a69037e769817b01be0f3c0948ed10bca05b40fc839907264b2206fc0df02f73ac40a5ce6d096a3b1a06fc09b2a723ac404d841f029617940bd816d0aee50fc4dd80950252368406f8c290a62129c1d98563035214742d08775032a42941ba911506e20cac82c84ec81bf16ac5c58d0301be525c664417b82da2fdc0bd8c010fe61f945ef8c0303aa3fac49b417b9d6205b420f829f17be2edc0ea8341126e05ec29d414b9d621efc1e4841f0f52052a1e7ced301361e9c1e7857f07ad0f3e2bf809b1d621efc3d5841f2186052e0a58c0085f7161ca47426f879e1a9a12dc5cf04b508b60288ecc8137003c8ea8129001e00dc04d8059093a3aac43d826f0bca569c7718dbd1d363ae40dd833f1cbe0adc11682e1a72a39d2116c49d02521794ad3805910f642ac2bb816d038e477c5938c8f045a0b840d4426f9dae3b742b485cf1d8a50d446788ef05f655c20cbd1d9016a065a04dc4451dad013627185d30ad2440402688ed0cfe4712026c1850ad244040b388ed11ee3e4c46391c5108e48f4a2a809b0b921a0c0e0804d0fae0fd4137400f801e3aaa11ad1a100b2126411a440b8ec6120a196c41d06590f06275805f0c8a411c24286eb0816550a007c00f0781156e028934d1d75154e2f985528aa300d4b3d400f801e3b822a5c5d703011056708817f1c1d003e0678e5f1dae003c20a8e0d1d1215160229178882b3b5c067800f00a23a247678e5f0bae060420a400f801e033c72f44af80a23952007c00f29163b5c0288e0d095e3b3a1e3c5271d5d003e0078ed7025200f402885271d9d06a609485e502da443c94090132a9e1d02007ced7019e003c0d4948b068b0aac9d18b12835315141558eb927462c4c2f28c830a96304c0d481c903aa0d145db8c6d078e317a2a5c051012213540c485b51e023bdc96c934d1e0915160b682ab27462edc5898545182607546368eb9079e0ed41e38c8b18ca538462f454582f24a047f58c8d0b76179464145418556144cad6452784fa5a1228ad17325e6508a281d63d119d1406b1e94c083030604a11400f801e3b82260c49b085d12be247954c88ef139ca2143d78f7e2d82085c5650216158a1e2d26b11e646921a1c4490427084c8b9410b89fe042a15fc0511d75003e76b8445057e3b5c0078343019e0f141eb94611cb24d0483a934d1db50f5e1e28343019e0afc76b84d50ad250d446788cd205a0f5c20ad34d1dc50f5e948800d1c990f1615f834300b2097c9c392de86870afc76b84d5001e3afc2b49435119a0d0c729800d269a3b0a1a1cebf286a233446385690b9e016426a84e921ca3b0c24f905b0686092a15fced7001e133c1e080cf29160f147038e59091e3e4402282bf1db50f164ca84490c4a19f42e7856912ce3b8c322850322710f060078ec480f301e400643438c6614941e2426b84d6105a0abc0511ec5003e0078ee080f30d0c2e092c2801f3b5c00783c100f24084198805109aa3b248668eae80f3003c01f919d1dba0f040078ed70afe01e40618157234101e62b48ed70b9e12bc007849900b20f0403c84d501fa092c2928633286a2354466886d118e0f1421783d7053a11dc74c43d781fa14bc15691d905e6094c95d95d082af030c01f8379082a055a11ac3d72c8614e411a94f2895f58cc007447f80a2408476443c19dae003c1e0844580a23b3a1e0d6330782111414e8e9a888b00fc26a84f511aa21b420b82530e520bcc9a68ee3056e397a1e0d0210723173c76e4235896611fa007ced7001e014406380791d1238346e08ecf0bae50cc24a8b4f119a179c7c9919d0a363e2ca678c1d1cbe11cc311823486f3175c1c8400f9dae12bc7068e9b053a01447678dc11b7a12541e08edd233a52ec28d8f8b0bca006400e8e750bee15c40078ee309ce0de44a5848125fe19442b243c19c1a3a6c12e829d00a23b3c26a85cf0ad250d446a88cd10da231c17982ad085e030472f8997132a0f046b484451dc512be76b80511d9e01048ce8edd2076141c23dc2fb2a69119e94994811d31111633e9154885f4fcc93d9046884b05a4a9a44158a964ce4259929687e30cfc79e43e591b63e9a1ebd297096600fc24c947d08d1003e270825d0066102400743c589c2231c46485c722da4a4a1e0c67f132e4a1a007d24125a2003c49243bb853a3a4a146c28d05121f0c1ba4349893619141a48b9e874f127cb1843498ce2094c2fb84c0860714049c842bfa2ae4c9a12fc03d04fa105a008c0111255090614e860320e908d6274822fa14a4d22109c8210469057e02a94b7006e01540af80e1042617442938c31249a1f2c79e851f069610bc7584213806e01540af931701c211120ecc68d0d1e097a093c7630ebe19c2070c05506060d2411791d5006e402c15f81270f962d8c0f181e90182300c5c682130b320384694412780a201541818349006e049c2cc94b51d99049e028805506060d24117861f23aa00dc805879b057e1a7410f8ecd249a12845b985330a9219c4093801b27e61d8c3218241018207641e24349806e0c0c8058055057e52dc1a4436d88e652d427492f6869300dc2ea8d370f962d3c02891d50182132c9268ecd235613a429a430380aa1a4405042bfa3a60152117d4b70bcd) (ReplayFast.packedGroup 6 0x1f48ea9021094601fc14c806c80fb4cec036c0511d9e02dc765406b80ca40848ea80870f7e128c094803f06523ac46d08ed11da63b5c1e4829f0f5e107c035827d10f6189c9368693004603a411b86770a3e46eca4b86df17c611e40ba406b9d620aac7498bb9067e144c630406581e2026c0358103006e01b40328eab1d523a84045807d1d49040e032806d185a374c08680868137026c036c06d01e3019474f406d80ca021c0788eab006e3a74194806b1b02393c75485d50a463a940368e6502ba06240659373107a4992036c03700f615dc03640f181e201ac03281291d4e040c745803d0655040e72784d929b103c60358489010e01941478ea080d73a8c032c065010e46d437e806b010e01949a6827d040a00f409485e5094e21ec08580e98cbe05c2032c06500d601f60438329025217940dd84a72b4d0196032807d01d23a3c7298ec308be3b12074c07d00ca01ac04383b3026e0ca40788e5f1cba39446b28e4d186601ec9dd8e490ae2057419f87cb0baa107c01d844709ea0ac446788d500e620d448e80e901de04e409e87fb0a2211d2078c329093e30cc09485e52b4e01ec0a582b702fa03c4081826881e357c40788e6682fb0b8475c414b9d6e3b8c1368e72826f019403e8c33095e01447668e911d9e3abc081c2b7088d03460b683ad26b6481a03ec06500d60ecc0438ed70652395c76a82b709ca3a4c6d0807d00f63ac4736829b083e0624972407d9cae3b5415b80d11d8d01ee26685e502da05f4855950b23be147490e406580ca156c75e806580f600dc035808705561794094869706524b2425382850cd6569cad58137073215944a5847123e2168c032407ba69a00dc03d80511d9600dc99d908300f601447488eaf0c061144767407ba69a01ec758814b1cad01ee043806b006e0aac34b83290aee05b4a1f81290bca065400d801d00fa01ec887894b0522569c0ea82d9278e17943ba839f02060d2a0cac06b010e1794094816d0aee50fc19484a70352569c0ca90f90c1e4e3c01187750215053e3d790b310dd01ae03580870652053c12f834500a2065c7a9434584be053c1a28ec5236a3a3c10b8eac868b021c91186fc84bf053c04d814f019e00dc035825f00a602d4043844f089204a443d92c9094e19ac3318ec91b4e368c76d8edd1d2a12243e595fb151e346c6908b7f119e233430285fd070e22b40d2876d274e04744a4425f829e026c0a7806b00a604a443d85cf09aa3f5c244960b1d9e085c757414f84be3afc035825f00a2394c75d84d9068a3b0c15b849f1d8a176c0a794fa801b1364a1a8569001a23321a2c06b0ab6097e12f806b00a23b2472c84d9093a0d1476d82b71dba05ee2ea817a868b01449a68ec884bf097c8da806b04be00dc1a283bb1c9a397c10b8e508777127c287943511aa233449a88c707720adc2e784bb08f50ee674c85571dc50d16035834504bf021c37e806b269a014472a8ecb0a1e136476794fb119e097c45343b38dfa021a1abc41f1cbd0d160288037088a30cc72a8eaf1d9a53ec15b88d510da46d4b448e90851f4d3437e425fa1023aba035c06b1d79043619484190df901ae76b806b019e3b448da810d1d2501ae12f91b504be395c0438ed70dfa4d347638ed31da23ac420f829f27260ab485c83a1218601aa12fced70af23a4a078c3bf245503467f7881f10da03c4758409b810e0ca40cb4087810e475404380d1013503c6b448e9281171224a1640878116021c753408b813603c4045828f010e126439485d5269a135412f8e5a851f03c4043813f80a23b2a078ced3010f021c045827d0ab1023624996d0810f022c810808b027e126404d80f1011a00fc20b84131d4a13543d384f5119e23bc0438507206a4a5c2598653289904fe078808d0ac103c60468ea2818b014474840b7807e01447648d951b3201d406290491d990236046809b011602dc25180f11c9a0144748934d04d103c604584a3016e04a4046809b08ae019c14e83452ba2094c26a80f1051e175427a88d510da0bcc15b934d027d0d1604d808b094602dc046847f018b014407884d91ca902361dd809b0116408475887a905561d12045c08d1d4e0234062803d011604a4195c5270ac103160468e9f0116026c0468e8b0c063a2c0288ea1269a3aa42ea80c504a109ae269848929d2536a046c08d1d820234045809b185a014472d8ecb09b212749a685d504bf097c76f426989aa3a642ea825f856e05ee0a784f4811b022c04d808d04d23ab46c680511d764d340cb8ec31ca659e46f240dfa69a12ba046c08b0252023414f93a3007a01441e3408d985a022c06f817b013630b472887a9083e014472a825f011a09aa0bdc5e5025201440bd8eaf00b221ecaf882ab190505ee094809b083e1ea40bd8059011a21ec135c2ab068a322c63694a308d6408c1dc417b81361ea420f805109b217942198b4f190633d469a845105564ebc80385f721e9037e045809b0f7e037c75980510f523b24645825f0555037e25381290bb61e9c69a8c8b1a3a0aac244803d2c5e149c75781ed083e340a045cea301160d5c72b408d893a04a42f295a7137605b404680b525f5022e769809b01be016404880951d62107c14f87a91b3a368475e844909c6022c0468e6d0ae24c4c95a8ed4811b179424e812902da05ec1cc90e70119))))) (q (q (q (ReplayFast.packedGroup 6 0x26c05b8e0705220b647048d4f09920a943488495233a146c7c5801d183a4a9414a83ad07650b661df8e088523026c05b8e071c1619fc1488df9092a3e2c88285f71bf650741508dfe852330ac7058d4f0992125ca7884731bf6467428d85e5183a169c706843f2d461e242ea87cb1f5637fa147cdf5032f0a3c705410b8df6015205ec2a104a1026e05b809b021630ac05e819705220b160288d9909925064309862305fd0a4626482d5208e467400e82d5069e41b448591f084f715dc1a7419780a209fc76440bd9856065c05e833100a2151472a40bd817a12bc0abd4bb00a2366473580cb2b720554b5340bd832a01b204dc0b71856055c05e809a829313a4ae68fdb0292131a074c6fb0a9902f675f8ec3017a03a473e40bd8e0a3b0c76080b91b2217940828e690ae202f4243848d1d764cf44b693f3055a3b1431985250f9617548a340bd8ae2024c76180bd1d76112c2c69588817b02e47618f75267a126c21c877529423b143e580bc8137055c05b8c2b013509b62bb816d287e034610282a328ae05b42f28615215608c414880d1058a1cac13d8370836b0ab40ef409b9d7e394c04d85451cf9026e729809b1d863b042f280511d7609b474783a502da42ac16c80511d7601146c893c9055a06d2136cec31d5a4d5449488d504d90e9673493d505b33e4c466826d8b1a508a0dac615046245120abc0b705b209b46158157296e06d419880511d960454766430b897e4b6c2d341b59856055c61580b909920b242f2851b28321284309862300ee119487d8019003a44ec2d38fad01564dd4ae34157a3a6055c764848d1db60444185867f290636a446690dd1cde0b240da430babf63b72136c2d9016e09b4140cc2b09d247642399349092e4fcc7c5852d0c464292136cc2b074a4764274805f092e4fcc1fa828104da14bc1e3830b22650fd68a58f711e3a0e7c7b94281850209b637d826c874b3b6c08a914b1d050b6605b82d9074a12bc1f2c04500a23b348bc8331297639ac9ea8f93119a508c2198ece874b01448e983e51ec50b6605b82d918560f9426a84951f1644142fb820f1cba393433f80151c9650741508e50802b19fc24a91051c9a3e2c2fb94bb1c923944150924112422494a9b8851002a0882107c20f008a0fd475b8e870bae0e921fac0451f1617dc24a910522f239dcb0d83bb04a1083ea5d820f1d6e0d94739420f9f16132428d919d003212542f294bb079e17dc33f84730b4e1e6c351892112523e4c46a84fd041d0f9626a8eb31db63b742ea84f5119e40b46f282a126463a521dfc51b233a12547c585e5183a0efa1e7c76508150f1e30f84952bb65aa48d343bf8c2e18a428d84cb00ee4c8495243b38a3646740b7801d07650b6616c91d31ce23ad41b28e5a876746b4afb96aa85b30b641d983bb8bae175474443b3a3a63a1475a8e5b008a0e9608b816324a10b668e994bb1db102de05b82d91bf90b86250913108c50b6605b856105b25344170439f849a074a170c2e1016e0b64776804509ce191424d918d0a4a0cd634b833485b30b8405b8f45016e15a416c8e9c85c302dc170827f1d5650d41ccc24d1d510e1e0b390d685c302dc17043458a4a0cd626c85cf0ad20c942ae42e185c2393ca1a88cd008a15a42e784d509ce1a5c483864506571494192cf93118e0264184c5c5055a355a170c5691d3a3aa416cc169074901360b3827d009906ee7c981ba85a70144701428f9c1204546fc408d97f22db45f3808d17e905867048df70f5e058441241bb830a06ec0a541918322105211bc6912bdd06ee25593ac816f02dc11b81ba84d32334463826884db125ca5a861f0a6e19ea12fc71f230d08de11b826d092e20fca1a88cf205a3ae4adb829904bd09b68e98eb50ad205a4192425f91aa24d4467902d11de19fc7de915f2256141c2fb82ad0c5d06d60c980ab0162008400c84b3097a06d40a94237846e014412f93231d21097e0288eaf054201d4767411b8236212a11bc05123a63b2a0ddc0b7037608dc136825f1d0e3b8c0b2827c850b09f4771426d816e06ec13f80b7037608dc136833100a20594767827d8f4e2092136c27f00a200dc7654237846e452c116426989aa173ca804237985617c20ddc0b7037608dc12f883f1d6d097e8e98ede81c3038475c42379856014426c85cf032a3b3c27a88cf11de0404757420fa7aa39d20ddc0b71cba014461581951ca906a68798e90832f30ac0cac4e7092a5aa437c86450d2a403c06b417d9dea00dc77940ad89d2017c29780ac82e31bec18f414b8ad2471209ec20d067e05a4107413989ce03c424d96a8821b524c19840f18df2191427392b501ae00841698455201e1bac262940c816f03c4747810d0d86233c8168ead0e8602da09bc8cd118e0b24260410d9d86042e02894931d75040e46382c9085d03c6756816900a23aec24d80f10afe3b04254882481e31bec13b8f57299a4282074c115016f3b0404dc6fb00aa3b12042c05306120f94042408782ce174c043408b853e3b4a043c1851a1e594203fc0511d923954765800d1d9901f6477902d1f7a0cd48ca406d80a23b22035c06b00ca00fc043806d082d01ae03585611d4501b632c866320aa12cca79406b80ca00fc04384a300d6105c32c866320aa12cc8a7406b810e01948ea86fd00ca475481084a300d6) (q (ReplayFast.packedGroup 6 0x37ec15095491c1601440d2d4931c05035e0038dff008e001c04d8457089230ac06b8df709aa06947e9914b292637d470581890cfe08420d4c2a125b906966fb8571012611240d281a921e6544c705421182c246f20d4cdf51bee37ec7dd88ab1f1e05844ae41a5a25a37ec15095490be2382a06bc047000e026c22b80d71c1105860ae8df68237046c0238007013630ac7038dff02c206946fa80910b9e15a4704844900a2259c70181391c15062e70484f1119e22b47dd818a834b026c00380472c72382470185cf04d624f46fd418ba1e637ea0b0c00702360584703411b808e001c04d80e988ae035e37d80551c19027e021832a808f37f4003c09b000e011c26a848f013e1b2c75380e309e6180c4668f9301ae01142a8802922a24c9c11f838307e64dea06bc0cf1c9d027e0678ea91d4e08f47274047800e026c02384d50d3a123c22484f3119a3e4c7278091008a15448a893c906ce08fc15c4047800e01447508007006e3aa400380370136123c755839927bd001e06b809f013630ac003804700a2115c05bc10b1d9d01c62ea8354808f13a48ec80e8800f035c04f809b185601c402880071d96014408a8ecd016e13e2003cc2b0136027c06b8071000e524c76f839f1dc1001e02f848f09aa51942eb88cd118e001c16a86f908ee191482385250a9e1baa003c48f006a519446788ad08b6234440884f90bf217fc30184d5022a13a402f91d9089230ac6db8db31d32045c85193050a1656f40008e73000e011c4b6849b110219249f9856f0a5e1c2cab0885d06e6098a038c1a5066206a42f887791d9644b43708070820b12fc05840719d2e36c42f281051ce2032c2b8809300923b7c6d78dab006a123c22482450d0a1a1c77084ef0f96233c46688d1265e22b400b88c7102214a422d845d03fa08442e48071023a062c08d42458ae2024c247844925e106a60d28331225a17c424782fe834b0694247914b29a23c8426a84f3049a3c8a0d2c1a5091e06a4b1c94d11d0e4f7c112c24d1d1106a602f84490352112426b93df0cfe233411295371cc1089605c933d055a5a84ae041a9844a3a1cade8e73134215541ea41a5806a123c0d2963928e60bba0d2c05f034a06a4112c2d520c21be41e041a9a2963a1a0d2c44927be19fc38c88cd1342398a070c5d706c1035e04f809b1856035c07080bf1c9613e42fb81a52bbe396a0d2ce4b09f2123c01a9465119e22b422d873d11aa24d446680511caa358c6af84d5089217e424d89891cbe2d0c37c8e5d0cfe544c0d287cb225615b448f86d3048a244c31e40e188ae0efc0708e5d00a2524c72a40e18cfe3594247844900a21c649ef8e551c9a233434f826d1c91035e04d80e1008a123c06b81a90df6115c02a8045091e590474440d7808a123c615823d2c823a1c06b83308353590474240e1813e026c61581a908ae1bec02a80511b8203841b28ecf00f639d20d4c05109aa027c04d848f05760c4c7668d971b2608940d44313813e026c2478c2b0bca035c24d8db31b6e3b8c2ea80e3167e3454b3683128577123c365823d027e179424d8ee10f9617541f38d1925ea39c48e595648573136401a848f0aa200a4a7b80e326ae0e0c39e826326162154381966a847b19fc26b848f27be235449a90cb119a3e4c38c80450aa200a4a7b932722a203dc1c182bb05723e8a06bc64509ce1be424d83492d52150c3b885ed01ad040e26b823c816f180c0d4409f816e014404f809b006a123ca498ecf0bb6498a05bc09f292601b204fc0b7013e026c18b83c707ba040c22b81f58df601547714103891e07d426b849b0b9e4f8c08188cc87bb02dc04d809f062e1c141e3c051091e3b2c76f84d7078e3a1409bc5dd026e4bba1e3c05122963b2a18bced90df6115c18b40b7816e026c76d8c330b0107d60fa8330816f026c04f83a5016d0efe72d83b38df6015472f43a589ae160205bce591db202dc02284d7091e46bc63d8098816f39640228091016e3a5218bc0551db902de24784490e91027e04d80b7062e0e940288ecd022a027a1d2c06d186600d4247844900a23b346c98d971caa4f7c048951126ae233ca89966d205a0f7218bc0b701360c5c1d284d52b7a3b6c24784490936173c98f88cf086e4e047398a7f2c72179a1d2c035091e112426b867f022a4f7c9ab88cd0a1e3a0cb1c869f1cdd0c5e04d8c33062e160476d4317813630cc2c0867f091e4f7c46a8935219623347c988cf205a00d4a8885f90bfe4d5c2248da31cb202440228551005259b48a893c92a260e0c35383f301ee0ae43be9590816f026c24780b705ff014476687191d2102de04d80b7006a123c17f8edb1d32180ca1242ff88921c6408a8e951cee1244b1c8e62816f026c619848f016e36cc6db8e5d044a3a6205bc035091e112438c867f27be3a547268d731aee54449ab88cf012259b481688810b061a9a04dc09b016e37f216cc39f1d550a4610282a7218e131c18b83ab23e102de05b809b1d3d0a061cf800e816f02dc148809b00a20a04750422f892e5aa4239822e8523026c05b8291066e1582148c09b1c9e02dc04d829101361f7c753429180a230ac1078ea081e7139c4548497120e1a5432286270d2649b403085330a6e14e48dd86770476577407940b7813602dc752409b8522026c700429181360b4c61581951856) (ReplayFast.packedGroup 6 0x26c17384e9049601ec050865903620ee49f985370d2213a4905821f00f6141c000809b01ca3b7474a825d0baa14cc1bd40e58ace13a42e79423119e23bc074858a800f00047618e53000e508c00080e480531a440148c310c3e564c26a94b50a0e03dc728825b1cb103de26a849716e600641e794b50a0e132c30f8001013613a403d920b0d8e0a6407b8eb31dba034474a40f78ace13a42e790e101d3035443b407b8e96132c27493f3241614d427f91eb0af900a60008ec31ca64f7c003c24d1d89000602880071c0600a40748001093601ea074c00109b2001c7c988cd2399021e27a88cd1f2601ee2738697256a19147cf8043279201c61569478808f140ca3a4029800e01c470540018002001c02382e7019e37d2003c0710002001c173807b00524bf402280e107761d8427386450936021c23e40e1a2f23a1a014c0e9000e01ec26c848f000213cc4668f9322a205e4014810f00a20b9c038948b01c217949ea81f102da39aa070c02909b2123c27988cd1f26454407b8551008a4f2415988d11022096412e94f72752506c01a845d01220b9c0288449020617e408d87d31092246c31c80e08237123c82041038052136424784f3119a3e4c8a880f7008a4f24159855104b20974a7b93a9283600d422e873d1dbe06f407040e9800e01ec9d4805100e203a40c78ec881d3136424784f3119a3e4c02293c90aa209749d482ad091e41bc273818f1d2a038e34b9017217103863228b4116b219a417c8b5a80f7000400382e7019e014403d92fd1caa033c247849b16861bf495a8645231a010c0708087806a123c27b9031167e23442fb853d1022480c33b407b891e001c00082e700f6522c2f2808705ce033c24d8b3f0baa397a043c2e7019e12ba03dc00700020b9c06785891cb101c6000804705ce522c03880cf1bea38246ff829f2cf23794706407180a20b9c0678f911caa123c17386cb2081000603880510002380a038c0370002382c038800100f637e407180871bfd038e0008071286637e2043c04711ae211c2eb8181251637d46fb84e90f6501ee02384d705ce01c406380011c0e37e46ff947502ce177446b8847213605e44b180871be901c601b80011c1601c402380010d3a087c6a780e31bea0adc03d8dff1bee05849cb40e38002383405fc5d5042901c60008dff1c0e50d42b485cf119e23bc1f540018002001c03880bf0662014424780371d9a4f7c46b88471d5e107408b81630bae0712068c25d023102fe01b80511d9a135c07185f71f2239546cc8eaf017e3a44026c69105220a9c25e95212c2a05b4825943f0036013205fc48f006e014476693df11aa21b412e829b20860bda038c00100a200d424780371d9a040c764400181a2000405f800705ce123c01b80c11cba011424d96411dc601c474340d1817e13a41488001006e3adc003848f1d32097414d803702323b8a000c001091e001c9ef88d5126a135c071803526ae1cf47c88d5f1ac639440688e4d1fa2142c1568e5f21a644aa068c48f27be23544368f9104ba0a6c1ab82f6800313a405f829109d2476426b80e30bee02fc266869d043e000414c86910d8e564c2564001891e4f7c4688811119e213c01a84d726ae046c0008006817f02fc01b80d101d102fe01b80bf0b123b6a05fc3a5091e02fc9ef411b849a3a6a074cedb091e00dc3c58e5c81a3001c7c883a51cb102fe1268edc80030974b168d110001013615390c71fa249dc11c88b1080231fa023c0d1008e001c04d804d017e0144716833100a200dc71c90f31c4e180c8798e27006e38e48848e3c817f01340748047185604e2026c051000e380c0038dff0136001c02380d1009a37e408d8197017e37d47058e090cfe175c0c29433119e233446b902d1f26211c0d493ad1bf60ab41518277063a1034857411b829237d47058e0d030a046a09bd29b2225046e0b1810d83a6427c10c40e980a2011c00381a501a203a40268047000e026c224810d1bee37e47058e09012615c42eb8966821b37fc15284d5034202fc6fb8df91bea05642b8817f0bae046c1718af915e207042cf83cd15f903a60288047000e069402680d1008e001c0288e03012a052414740d789b21daa026c0071c0e035c0688047000e30ac6ff80e9026e00dc0868d4d1a9238240268df4826f03a470584d51bf237d40dd8b9881d301440d2819709aa014470182c92c26082c7ed83ab075a0a944588df923b25734284819b026e121c37d8271063e4fbc1cb85e7036e19ea06bc00701a2011c04d80d702e603a408dc0bf0342064456f40e981ae03a408d8197090e01448ed8e0282370254703828f0b9e13540c540e99fb60e8402880e9090e380cae693f3080614bc0d140e981d2233c98f94651c4503a641a8df7027637e206bc0d71c5e388c0ac8e1a81af0e1c3378e1c81a3001c6ff811b01ae05b42bb943f008e001c04d8457185603a41088d4f01a23f4a108c09b000e011c08d80d7185603a410884d512a205b40988457089235346a48d4f1bea38247e98dfb0122179407882a10c060cfc70592d1248215b42b78925124e214445788990442001496781fd03fe141c288811d0b56227c42b879b1116099c1a6837d07520f6a108c457006e25442bb84c709da01ec37d80551ab903a607482111a9e05b42bb943f00a2034470142119c12))) (q (ReplayFast.packedGroup 6 0x45e473f405f80661354000809b05ce030403d8051000e017c7678ec904fa1e9ca7d8155119e23bc7de850720763a4409e8eae80bf01ec250803309aa000404d82e70182005432284e71152241c9cc96a90086017c31383fd24da12e4a5f85370ce219dc194823b01e6038c3ec83bb2dca2d4c37984f516a20ab4466895f1cbd017e00a807b1152010c25084e72d523e7c32280010136001c34e807100fe36949a08e950d2a017a03fc9070a4a22a402184e70c8a0cd2038c07b0942005427396a9120e1494322803309aa000404d80071ac2396472686950b9e15a4a1a829d04ba2354466886d118e0c24179405f84ba01c48c04033802a01ec028827f1b2a0b14003869d0002026c1738051002a01ec13f8ecf09aa021c7649435119e229cb5a85070bee0b7c250903b055618ba00ac07b0002026c02880070d3a00cc00a807f07ca395200ac00101360b9c01980c109aa01ec0038497002a53c41fe926d0966017c33f80c9012201148b980ed0a2a0adca2888190c6617341bc85b31102120423e897f00c614e4aee82e48193001c33f85070002026c72c85cf0ad2053c728405f80f6005424b926d0a0e53c476d953502d23ada00ac07b00661354000809b000e017ca0c85f7019219fc070829d04ba50748c180151c95038603d805f000e00cc6ba820f1c99032603d805f000e00cc72e8db5041d017e0038001013600cc34e80e100be000404d8007001a173c2b494351ac6357c72688cf11aa2334468829d04ba40b44368591102201d4074925f05ee087415882b5019103860038001013600cc17380c11cba3a6476d8045053a0974a1a80e111aa2334468886d1f26204417b937d043a10340bc810f03de0554142405fa6823a54b408e58806701ec028805f1d9a00cc74880e5268e3b22072c001013601440039435119e40b492f8eae8067001c33f80010136014403d829d006609740728ec909921284a0c851b0bee1194a0e92410812006c198892113424492072c00101360974003829d00a2364c6cb85cf0ad250d403a80e9119e235446688d105620ad4816886d0b22204492f82f7043a03261bf8113022e459a02fc07b0002026c17380070d3a017c27491d9092e4fcc12586330c86039402094f10c4e49b41fe8ae30a0e12dc29785370a6646ec08185d50b9e0de40078edb0cb200c410290a7005a0cec064810703d60eb41569547252605543a8892e8207125c93693f30002026c17385330a6e14bc283804129e2092c31984e900be135400384f5119e2354477902d126a0814016810703d60ab494982c11db5039603d8497049613a4000809b05ce001c34e80e50206175400783290c9e4f4cb488521045d040e03d80e50992125c12586430c664fcc29291d909d21354000809b000e0b9c27a88d5119a21b449a88c708ce0ab499e904703d6031c0bc81d70392171c2b38571269216a46b385190461039607285d50721039603d8497049618cc9f9852509d21354000809b000e0b9c27a88d5119a21b449a88c701ca31d4156904703d610bc0bc956d1cdd039674c8edb053a097407240f781a24a4a071d03b0d2646ea043c299053a41cc748407b8002014475d807b0002026c07b8e53008a038c243808702063b0a043c4d91d8a175404341039ca6163428a40e388a64c9c76182ad09ce038a07bc0f700025344761407b8002014475d81030002026c003955d00f63a3c019825d1d86394c273864509b20114a239185090e0ab47cf8c7880f7017c27481030002026c1738ec308ee149416f904703d605e4734807b1d89040e00080511d76001c000809b2aba03dc747825d2306394a07bc001011b02fc7624007811a01440038eca811b03dca5b808c81ef001c04680511d9215a42e79435119e23bc92685070b1605a4757408d800e000415f4007811a001c704408d800e023407b94b7006e000404d82e71c261a440818e25054e08148638fd1246e1004172835d0c420a9c34884cd0d8e1edca8641038002026c01b8e3108be38ca07bc0071c0e001c04680371c8e03544678e0d11de04046ff40d589ea508c26c8e14811b001c10f8e0901ee13a48ec95d7021203dc24a93f3049613a4aeb869100be476423680010c3e52d432193790a7214cc06a8e4710ee05d404640f780023802074c2792845039617980d1855a10ba014c4e90519001e000809b000e00a4760804501a23b7c27386450d2e0cdc48383451db1034602282e71f663e4c46694351db253c42f996811d2d00a60148c31296e00dc17383b9008a3ecc7c988cd1b863acc2158e9480f715c480f4029806e1364761858d07bd001e0008007006e3b0413f8e5a800f000404d82e7000e00a403d848701a23bc406094f10dfa154a068c21f000213a49f98ec1283214b4311822e80f70b9c76094f1092e396c2f982ab1d2e092c63b825d0cb2309a014c007043e000404d80290f82121c26686910002026c10f91d909d20db412584c70522190c9df84ad23c21b1c32c865503623ab474787971d8a09742ea841f0f960dec1c696d5187900a60148e531ca253c4726825d0536046472f402985ce4764274836d05225b8c7568e8f01a23b12003c0071cb63b7c76c9435049a3b82003c21f0052121c003807b296a141c72884251cb101ee5b98019079e187cac984cb296a30c4348821f0002) (q (ReplayFast.packedGroup 6 0x1e2006c00b000246d4006402b800e3b12006c0650056010c019800d0356025400580370002030c116849d00963ada015c0650086003400580370bae0614a19909f00550196019800d09b2175c0c284f51d3a235c42382271d55010e006854b0085012e0d58001083a0cfc28984411641010e019800d09b200042b08059093a175c0c294332abe010a019c033001600dc00381f480670034019800b0356136400386fb00aa0de427a88cd03763b72019c00b099a00cc000800d0d3a087c00382a500ca016424e83cf0df64a3c11b80550c3a18443da8dbf1b761cac02590ab1ce901960058051000e02da019c00b006e001c761800d0002001c76285e10066016426c849d030a1f2c0e9804391aa233449a88c72c1e021a006c00d0662000424e804309b2002c01b8e871cf20adc03a8e888087003400580070df60154744400b801600040218c2d00ca396a03dcc6b056a09540c1815080cb01ec000806505ce01ac0058043066230b4773849f09b24d3479082b700ea3c8a032c065001600040218c2d1cb601ee0058eb502c60004005813f00b2061495a8edf021a3b8203ac17b0001019600580650002448c7424065801600040358f0e8087002c0038ec0805731ac798400b800201d4616802b00d64e1c028800b1c96393c72a9433269a0e9c4678e5d2ab23932005c001005601ac03a8051270e002c1d38561066250cc8bc818511ae010c42391a32d763b3a005c0750056019403d8603000201ac005807980020cc49a68e8680cb19fc03294330a96233c745902d03523a72032c00100d639e41208e768057000403a8c2d00ca00ac03e8001007a014403c8e5480fb00048bc8043002a21ea015c0650bae000403a8c2d00ce00ac7268e510c0602f406f81b8805701d403284d500fa01ec301800b80f600048bc94330016233c427802b269a01fc75b402b805601fe150822080fb000425381850bae19fca119179119e23544668043205a24d4463807d00fe06a475c87cb010f1b4c18a85ca80ff175ca1188d7108e3a340b182191d3501f606281a9005501ee00080c5269a3a62032c06500fa000403d833080fb019403a8001185a1354725809100020cc49a68e871cee180c33f8d6b1ade02242248e7b2c3606a49688921124a15bc4648851115e088496781ff03fa0474489863d0da61f2c7444075800e000426a800d1cfa01d474f943300a223544668ebb126a4d34761805f011a394a03ac007001a39f42eb800100663ab403a8e8f00f700f403cc0150a4d01d6003800100664d3476193cd284501b6150801080cb448c0004033800e0afa006c001000e019405d800c802b09d401e944f054654a2006c001000e448403240078002001c019801500a6003424c914d0a4a1c6c036400d800e00dc006813e802b014400a4033801a001c01b800120423b6200ac00d0066001c365801502f901b61349434801b0054000800d00d60cc4019800700ea014472a8087204201b4767943300fa233a03ac00d0ac100ce00a805109b200340038037000200cc23f401580024d34003400d801a43cc003400d802a003400080f5011e001c01b8195066201b4015813f00a2395406b8e9080573a340158eae802b001c02b8000801b408400040078002408402880071d92014400680071d9900360288015000e0004006808f09ae00ce000806b06623a8475790cd1d950036003800d00d900568ea8000801b003400080070662003e891806a801b0034003822c801b001c2ee9423119a06ec25740078002001c8ea800f001a3a12003c00123aa003c0068edf006600540038280802b003c00a803380660004007800d23aa3b62019c001001e003401991d51dbd00ce000800f001a00cc8ea8e8480670004007800d23aa00040478e5b03761572007c00100b23ea4035400d801a003c00ac0c3046a0002007c0151db60004006849900b200cc925800f054601d2019c0150002016424c83791d2a00cc14190568067000400785f704a20a847594015802a00cc743407584ea00fca9440338bba1354000849900b2019c14190570372043c0c28165037e2114abd4015802a000402c84990506415c00794350bee233c816915f1d11005600684d528ea233c466902d0cfe000402c84990506415c00785f722be052c72f400f80b212648be400d801a1a74000808f09aa001c20784f50732003a006c00105ce00340618234801b135434e82e7000e003c0068edb073e3a0a003c0010932092c07e80590cb2001a006c0010932092c31985cf09ea23544668935118e003414f80f71d6d003600085cf05ce126412580fd0d3a0164006807504a2003c2fb865929f1003617380010932173c27a88cd118e2354436824b01fa1a7402c8e87085e0ab415e82f3001e094c003c64f29f100060008007002a3802003c007002a0b4a003c015001a381c19b8033002a37d4000809b09aa001c70580791a1a035203cc8d5119a24d402f400d8066005426a8001013637d42b485cf000e00347059435119a1a5c038c4e7120e191404f88a880bf3e4c03c4033892a09fc12591d909d20054003800101360b9c34e8e0b1a96135405f800f0c9e00cc70384c908e65a449e983750a424292019c24b0c66001ca1a85cf11aa233449a88c701a231d200ac05100f60054019805f066e39546ca804502ae) (ReplayFast.packedGroup 6 0x1f2c2b484e5000a024436b892f126224d447c810d0f5652243fc800d054a0c8c0628a2110fd031647783cb2bd902ee2b484490cfe4a8c935409d800a040a04cc7bf18c1023643e892102aa035a040d12301c901f600681031ab645ca03cc02b012a003415b825d1602161458b407389ca04dc04e4071808a0adca2840598ad253f2013c295004e2e7200ac059093a0054925406dac8a077a031c70f0e3e0eb421d40578196457484b8800808f044c08880c48087038407b8115020500d604780c9022a0232010c103022201d2009c4e1002500160108005006a037c035808101c9001600280f5032a008402b803501ea010c02380df1f1a01d2023c07d0102011a021c4a10bca146ca0c807701be01d43118613067900d601b80f700c600340108005297602fc03580e5008a010c34b803500ea12542b484e301ae174403892b50132248400c850727164652031c00501ea002c01a80f100e900d601b803501ed010e01b8001021900d601a80d700860034084800b00c600ac10b810c80c7001481d80e3021a141c0314043806a0014010804301ca52ec03690f3021a0a84015406d81ae1e9c018810701fa04c404882cb21e6043408d802b02020cfc47a88ed10a6226c7c994bd07c60f8498d8683083610441d083a9031a41b444581fb109a095c10d4043801603d409480bb0946456c09095ab232244dc1634035800a0084a5d80be8043008401a80e11f3a02fa01ac167004200dc01a80430192011c03c87470219018e368881901b500d603a804f004202fc0708005094615aca254021800a00dc00bc51b0992408407080e501ee00c408b94cf102e20642438073109e4414231802b0bee01b40864005806e00a407b8017000a00d401084e3008a122c03184870a1e1a5c04cc56900ea035c2738645231a17447de8525029e23b2031c48b090e011405b806509ce19147cf8c79055a026440f886d021a0a7cb3b4035802e001400680350043008405f4035891605a2010c3c50219005e0028123002e0b9c033800b291601d408484e301ae05c407080d90bca4ad403180210936191401a816d221e05e4121915102561dd440c81f90aca22b41c9850729ae19da0b8c117030a533c92781c2802f122c01a881701c2035c00b80d981be02061b2810c802f179496982e700ce522c07e848b09be00d42248045012205b488e902d112a22b422e845b0bfe17e4283850b0b561e6c0868001083e1a9c9c98683055a0abc82e894d0742005c04080d90985048e091800d02d3524c03a4123800a003401a848b102e038426f86f921e60b2c0158fbb115622d47c988b7102a2b943198fbf0dd612cc2f293d5263648e406f8179021e05b4a85834103e5001607280050051004622087bf17c500160b3800500ea129c027806b270e003407b801100560a742a0810c802301ac070962f021e04340b18bed01ad001607b816721e605a489182e701fa041c015807501c2013c91e8819205a01cc42788ad1f764b3c288850b021a0a8419f822100221a9400281ff03fa1a0c09141698c0600aa0b3d34d01c9015e02b806a82c31c4cace415b8aee0dd2069d60d01a504e658781391615017e464805e82b3056c06f4157854a05c20aac60322bd054630192cf05421aa20a7c4e30649017e272805e8297107c0a5405b9656016a0a5c1690d71052629a87b8827f402c3ed87930b4d04f644883a88277107414d82f08273541c1fd829681172bcc4198b1880030004045411d80020fc208dc001079103e600080f8823300046f8411380023db2086c0011d6104260008d9c820f00046cd410380023b5207ec0011b3d03de0008ed281e7000478c40ed800237ba074c0011bd903960008e0481c3000474040df800239b206bc0011dad03560008df281a300042f140c980023902062c0011eb902fe0008ed0817b00047b340b780023daa04fc0011bbd026e0008de0811b0004721408980023da2043c0011edd01fe0008f1a80fb0004781407b80023d7a03cc0011c6901d60008ec680cb00047ad40518002379a025c0011ec1011e0008e3e80870004710403380023cf2015c0011d2500a60008ebc801b0004751400b80023682003ce57000300ac000800b006e3b6c0068501000d0036015800d001600dc0198e5c80030004023800b00561a7410f8037008600cc028822b094e012c274824b27e61354321852d0bae16f42db87b70ee214743aa84f511aa21b4014404b801600dc015822c800f00ac0058037000e3b0a023c02b001600dc0008043011e3aa2021c02b001a002c01b8e5c8057010c000806509ae012c173804700d60de427a88cf11de01d41cf802b251a3b72023c00100d600340038e531cb2011c725404b8002129c005869d043e010c173806b00ca01641e7804b09d2092c9f986430a5a16dc2de87710a3a1edc3aa83bb28462354436807500530b9c00584cd00021a448da86c728be50f4358829900525a1417a801d036901d6021806500960004173806b07760894a11404b8002010c173806b00ca129c0068e4b01860e9c726804b1ca10196021800105ce01ac1988051001650cc467883524fe235c42388d510da22542eb8d971b2646d47488eaf06a25214a3d829b067e01ea021c0010086023c0358e7900a20b6475040438016003400383b31c9d00ce000808f00d6)))) (q (q (ReplayFast.packedGroup 6 0x9e014802d0072013c94688f7108e174c00680450026043420e943b021a4a3447a889b0afe05942b485d3051617dc07e8107026205e40c3802705320a9c015833f04ca18142fe86d507b203343bf813c804f1a4436380270e964812027c039005201140b285690ba657cc1454045819e045407b4039805200e40818001006e30b407292ad00e900e60818029006e000461680e512d60b0a016c0df0052174c0bf92d6803f0c0c01640138026000400f8037185a00a200fc04f0002023c0358177008a04340008053009e023c035816f002600a4616805900560a6c2bb801f29423fac9e8806c803f00040098029185a040c086804500be1074047806b094e035c22087cb00aa007c359803880bf0004047806b01c1016601e82050289013e000808f00d603840098029008a04340b1841d00b202fc2878bdb009e00ac19f87991795013e0008013009e00a202cc001011e01ac0708045021a10740098029185a01648da802a80b3043419f820d01c2058c08180d708821f2c5e38be52072071a027d1b518590116000808f001900e667f8ced08b233ca00fc32318e1004eb1b8039003e00fc252846508d212cc25c802b0002023c035803f170217dc8ea805301c2002c00680f7053a013c0818045248219fc059892102f23e3c02c819d02b2004c06f405982f20004005804500a603ac10495e9005a051c8cf80de809f00045c0803f0016014c16f9255005e10d2022c05305b60b5c0754039a04202fa00fd0210002023c0358053206a128c09296d70cce13ea00bc29b0055001e042831a800300040034015802a01d42bf808f0356005c0bb82c91fb60eac0b280e5022e0b9c61591d92b9a066c13881570de208042f38b6c802f06ac00a961304123f6c1738c2b00ea13a4ae6840300c2068a00ac037035604440814005815a0aa2000c01500b202fc00b816d297600a408680010102005402c80bf002e05b4a5d802900f2043400084490bca0014081867f09c6024400f8045007221fc494893503521b5c01582ad009e0a8c7e784b92a15011600a8059017e005c0b694bb0052043400f80010bca0014022900b1a6e2ff402f8c8905fa013a02fc3cb07a233ec8038cc4808b016405f85e500f2001406b87a91a7a472c9e89280807315bc2b68059017e005c0b694bb005201e4086801f008a00042f28005020619fc0058109020e03f42da8073055a00e4027950b0b5612e4283914502a200aa027c059017e15dc002900b009e1a6c3c78a36809f01e434e8c29021a002c0848059017e1eec88387110e9a08c48a2802b0c06331a01cc16d0aee17940d5807900b21e6c3d487ad2a1616ac06884b9120a28dc44f83ad0bd2404200fc00502061f2c06b400180b202fc2f28079000a040c33f869d012a0034060806b0002039402f834322e601c440c85b3205a09bc5744017821a037c00b836501c9005e0c48079000a040c33f8059017e138c810810d0052057422491bc802b01e400281030cfe016405f84e301c2005406f927f10722074a6780e5204200a4224956a802b03840c28079000a040c04a807d001a035c3e5801700520264015801500ea013c01c807301ca0ab401e8205054606b48a2810d003e515cb248421034e306a00ac0d7002e00a404c802b00fa00340708095021a058c174801501c9026603c80e10c06026200bc07900b202fc34e801681334424086407d81c20014081807d01ad02363f98d1880bf01e4a57805f10d1022e262868d0d1e1ab4a2c407daca20adc04c4079813a03dc002810301b2003415b807901be4e540864079800a040c06c800d056e02540608059017e15dc03c80e12ca2207c43684c709da043414d841d00fa022c09d813901ca0a240468253093a57d40a9407980b202fc2bb809501b203040028103041a01ac0b680e5038e01e408640c388822f1a04ec02b01ee001402c8095017e042400584cd0d220a9c061809d018a1884363409d8bca3f448638401040a0a9c39282070c3202744dc82fb049e05b418383052b41030e070800502063f4415680d70132030a062c291054e1a443db87b52c2a1cac85584ec81870614002810309ca48ea045c00d012a038420e818501150306061806b0181027638f86992359026640e88fd103e24d427287cb0bb20614b07912a807300e42458816811b101c96382e480fb097409d406186be0dac030832e80b3027403e80e101ae1f2c0c284e500b223fc48e84dd021901f604e808d00560264156807d01ee0314014903b0a0e035c7de882b0175031604e867f055a15a42728091089221fc49a80d7017719fc895407d812a01f437d80dc80fb0264002809500d60bec1ac80e5040a0a9c316802900fa188424395b48133027427280911fa203dc04c800d2646043405d8028813315a404e809505ce0adc03580c101ca25fc109408d813a031415682b7001a03642b4809d09ca024407b867f013200a4224808c8133027407b857f01320a6408d80d72cb2413cadb4099894208342bf810d05421ebc19f80990696486428f862e818b0274062867f01ee032406cc0d723a6042a064c00d00d60394215810c80f30cfc03c40c58ad20274272809101ae1f2c2e880c501ee1e9c36b892f126223bc099888111fa23e47de844d00b217143fb87f90e660634295838103b9031606b85d1013a) (q (ReplayFast.packedGroup 6 0x417203ec8c5000101ee4aa800080f3004c81140738026031a038c0b30001017602e800080db13ac000406b80261bf2032c2df00010186009843c80bf004c155405b80260a1a02cc0b50001015e058800080a7064c000405183320002027c0a30001011e0528000801b004c006404589d20002021c135000100ee01d8043171e1fcc5be40438fca1fb45bd404180825a5201ed0d1000100be009844080430ce400ec01d0fde1fa43fa8d0a803b00743f687f31a89007668387e51a11001600280008037516c00040138002036400980df0036010c2b8803d00ea0074010401b8df200f403a801301be15c400d8021007a006c03a801d8002023c07280310172136c024844b01b203dc00582e71856004c164805b020619fc250802f0bca132428d941908ca184c3118019003a43ec0579545061500be00080df0ae2024c05f8877096222148de883900ae05e408240218002023c07280290916036407b80b90026037c049805b225a040c0d9802a8037000401e802105aa13ac070807509b6004c06f82e71856023c0728fbf20fa36143198023003a0824059802f008a068ca8f80ff008e505c57284870052006c7c040478026038406f9573117100f600080d9007a02e4a688042808b0d7c93440218042000200fc0010a8e5882009c001003e004c08d810d008a0b9c61585f1017e035c081802b0f56011c07b95ed0cfe0a8482840478002004c00580d705ce30ac2f8801f032602e416696390df601540af861f249a076425080a10a92080c3384045800224f4009401f80022544009c00100a2007c0008051008a011c0098043009752dc02a40478002012c043404580020b9c615896d0c9213a4023805100c2126c00990ab009e014c02285bd0085014e000801f00a30004a6880010df20b54009857700a223147f58f9705b9014600082e718560b5437c838f09d60164009857701ae014402984b90dde44a47f586470ca2196c16e819d0089014e000827b0025014600080130aee0d3c000805305aa1be41c784eb002615dc25c86ef1fd63f1c16e80512cde0e5402f81430b46157a02fc00109720b542bb859d146d014e00082e718560b5437c838f09d6016436580130aee04c400a8fc91fd60b740ce879d06ee09c43bb80510b3a165c1b9805300be325c6788d0718763354399806480bf0dcc02f8d2719be313465180658eda0fb411f885f128d017e6708c05076a0432029c0530fe232446508c4b19ba08fc1db88610761014e029872f0eda33442218c9307ee251a029cc9517c2334c61c83ed078608fc4309028802b538c00a87f30fde340200acd030fea34fa009c0010bce004c37d815f016e005403f40138002004c021404f809e0002009c00100261be44628feb00a60c3cb25405380b60002025c1110095004e00080130df2007e37d80428027000400985e705ce30ac00f94d112da126c9f9852f0c92011c3f083710eea0c3406b404780020b9c615835b05a2142200fc0d70026019410085e705ce30ac0af801f061a538c80581611f2a1e2402f836b0e9653d200fc0010bce057c00982e718561dc400f8feb008e1f6c7c3805f033a1c949dc40479c323fac3ba80130e4215ec3c88053059e14c40288001008e4304173806d022a01aa028c0010f220b9c61584eb22521f64323805080db000432d91290085007e00087710bce057c100806d1a2a128426783ef029213ac00f406d8002179c10080651706057c04780e500d2310c5a7865d06021bac021406580020b2403286f90df6010c00040658002179c04780d700da01940af804280db08042f394e3061a3e541b5835b025d01ae00093f30402179c04480f3022603a408c80870f4e327467c8d2d1a2e01ec21383e908de14a44318d31047e197462340658002023c1ce801305ce30ac2758059025d017e000872b213a1904894405980020d7c1b5819b0c35014e000819b11c5014600090fd0c35004e000801302221cb406a404f8026044406a4047808e0002022c12724dd00f68a4800080772e1c5c287e716f100e61a78000806b020c8059453077900b620f810c801300243f987ed18a9009e3138041183d00962e880d6803f007c8608111004e019200fc089007203ca00dc5071045002661e87e51875001e5b78be900d22e92001c10d01ca000c00380090055004e8ec8050801346d40008013185a146c01440078002000c015803d00a6004c0038029185a0814153801e800f0c64000400381ca04240b180010356006c8108029185a00b40b780070d220cfc01681ab02de00048108029185a13340ad80a5014e00040d59021005230b4266802d02de056c27484d1002616942cd8593011e011401d850700da0e841d6803507b2224c44b88b7104e2144005800d00ea000c07781af2022043c00485f70d7e48bc31986570caa009201ac0010356023c07c402d800206ac106801326ce023c19f80348037039405f8001011e003410b80d6800f058c0728001204200a46168037204200a4016833f041a004c28e834b011e011401a80070035011614d800c8037004c2bb80350b4a014c0558b0d0512054c18d801b0109001e00985a50aee131c05481410446077c00e8006806b03e4061402d806a033a013c001005200e402785690ba6138494692bf11da121c463802701ca031c245946300e9) (ReplayFast.packedGroup 6 0x20c03d80191fd602ac234400b8942145c00e806b0016025a00ed5d5226219ea00bc04b000a132c007803100b2003400b801104ba009c0154017806e001400194a127a21f843ed808706d21c7c32684a10c3e19da002c001001e00c400180ad006e001402580112942514c9e887e10fb6021c1b58721029a14c40118ba717521fc45d040118062003c001801103c62eac5d340058002046c00280310006003c00e802503c2005a012c0310006003c1d181ed06a500760008005003a1d5c007803100b2003412c8261015a00dc00191cb2942514c9e887e10fb6021c1b58721029a14c40118bd317ba2e4c21680fb280d008e0ed81e30abd0076000800f00620024056803700060074a50945327a21f843ed808717c20dac390814d03b6078c2988310803b00c4001800f003a07b40f08352803b00c4001800f17c2005e0f18020800b00b40064003801e000c00281d500450016000800f0006013c006803100b2073c0eb81c900a621dc1cd8669000a005c03482291741005e5b88b690fe62db2002cbeb17b21fcc5f340038002000c00280370fc21f6ca50945306c600cc0318174800b000c7f5807b001e00c40568059000601aca2984a10066076c0028016801301540564003800601f432a80428007003c0018025006200cc0ed81e30072002401d8669003900ce000804b001a0434a66841f178e2f8c1e987a90f562ecc08e82a7017900c60018067001d0096000804b072e0034007810d005e018403c94cd03da0fe45c8802917aa431c12e8025006500a60358bf718021f946014023872e526a00ec069003a33ac0188cec803b007468b87ed1a4500763f3808c802f2e2c68e8069189900461d7837a801f012c00e8037008e008c2b485d1008a005c0078011007a020403a8035005230c401b803e807b4f445dd81cd191100d6245935e802f012c00e8037002e00d40228aee806b007401b94530081005e011801d006e004401e804103ca0e4c1c58397021a00d400b809d046500f601e804180820432022c7cb0205010600e80370022003420f81030646579a01ec001002204340ba80610122005c1d5908c80470004023800d01c2177c21485e70089007600080bf003a0044011806b02261f2c5b18feb29425924149401d8022012c011801d2cb1008e01e8023011100762e887a7001a23d44948935123a040cadb80bb0f960baa008c0010096012404a801d001a002c0848005005204343df805f083e3004102801117c601ac05286270081012e000811a8093000408d8047003a04343d58aed0d6a2baa023c001017d007600080bf003a00dc153803f821a1eac006841f020600ac2e887cb02961fe444e896e803b000400e806d02ea05dc029806500ad0076069800100d60f5a002c00101a602fa000c001000a132405640058002007401f806b0bca0014033802f01462cd201fc01d000200fc09f851b015900fe006801d01ae00040358047009600fc88280a900be043420f8c6d005e0784589404780021284056403f8092000400e806b20fe00fc2b980468097000405640498002025404d851b094201da01cc03907de1fcc3f68d42808f146c89a860d05c100fe06b8001003a025419980ed013e1f2c28d8d291996039c601403987de34143f28d0280631f94672401d8002025401484c9165e006cb52803880273fac03d40058002025401484c9007e146c057846480030004001c00f00050006025800500ea52dc014848b006e040c06b83290f96002c00e808b00620034266801300ce0214000802b04ba3ec440688b72a7a0124292804f00a2011c0e7805306ea0c442ba825f20210126024866d023d00060098067001618840004049809201bc3058c490b72302a042c0d7006e0034a298feb20161f6c3f0870f06d20d6c0868347083e09cc153802b00b64f72009c04b000a01d4a5b8029091600dc08180d70f960074006869d00260214087809328a64f440fb40939692198432b86690cda2d5c5ae8b6516121cc431a904504ba14fa042c0130096001403a94b70052122c01b810301ae1f2c00e8049089600c4218880d116e54f4292808501be024c06587fd03f602645a48add15ee19a40e88422813300dc7f594a103bd021601b84cd2a16014c8058af68027007406b80e100261764022c02f166500760028075009200342e694b70bca00a4070848b260a204c422832d02190016002801d0bca019a00ec5cd0096026429280d7006e040c0428081055a05e43e584e10b9623fc49a86d90c66029a002c04b01321494194804501ae00dc081800b099a02c4042808103620ab4045808f02b60dd431986550c861f2c0028567228e12b49d881cb003902c606b800b00ce012c01b84cd008a06c4194808b011e195432184ad276201ce0f080208097012c06b400380060382033c06700e5016e033805a815f128c072400f801e039201fc03f01c9016602c80e4815b0254014408b8972022a031c71700c502ae036925480ff019403f40a9a676003200bc0170019013602e9058808701b40214009801204b2009c0130d61004600980108003013400040a7833e0002052c5050001028e00980f8813b004c5f940999a8e000204ac0010026033a048c013244d023e4b68000811348840004087a08e0002042d33d0001020ea1b80008103258c000407f8026))) (q (q (ReplayFast.packedGroup 3 0x3fac010866b0071001600280078002174405f4005801a043420f800319f20c9c1c49527299a0e12001c017000a000c250804b000e0054194806b001601b400880130dba1f6433b846102d5004e0188003001e01cc1a94011801e00c4035800d0006078c0eb80130022009417680190cee1b7c5df8bc3178100663278042802b0014250800f0062003400186790cf6005430981e303da007c28686e70735001e0188005002e012c250800f00b2006400a81e303d2001a00ac0310006003c00a81e10641006600284a1001e00c4001832900d6013400d80190aca076c97f81cf06a6101403d40198d2e0194036800f03ae) (ReplayFast.packedGroup 2 0x1400581e103da000c01b94530012046c1a98c310cd60152004c00f001600140f381ed00b2000c1c9805b06de092404780090cda19ac7cc902a8013000c0028393001e002c02c805b048e075402e8071097e0284004400b805e00160008005001e003408685e7083e078c08d8be30f5602fa002c003000a)) (q (ReplayFast.packedGroup 1 0x400187bf0f36003401b810d017e046c003804529124c644b440038002002c0078009000a07840f68003210e046c1fc83ff00fe00a2004c001001e) (ReplayFast.packedGroup 0 0x1ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42891 : (runProg 6 (evenMask 217) (s42891,get4 s42891 0) p42891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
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
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h38 h47 h56 h70 h74 h85 h94 h104 h108 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42891 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z852 u21 21),Z4288,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1590 91),(R Z5188 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2559,(R (R Z6721 u6 6) u70 70),Z2559,Z2559⟩⟩,⟨⟨Z185,Z3578,Z185,Z185⟩,⟨(R u116 Z1033 116),Z4564,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1814,Z5488,Z1814,Z1814⟩,⟨(R u37 Z2706 37),(R (R (R Z6938 u6 6) u70 70) u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3756,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1233,(R Z4786 u8 8),Z1233,Z1233⟩,⟨(R u121 Z2100 121),(R Z5747 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),(R Z7369 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z729,(R Z3996 u8 8),Z729,Z729⟩,⟨(R u27 Z1401 27),(R Z5025 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2332,(R (R Z6056 u6 6) u70 70),Z2332,Z2332⟩,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3390,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4367,Z908,Z908⟩,⟨Z1622,(R Z5294 u56 56),Z1622,Z1622⟩,⟨(R u116 Z2580 116),(R Z6785 u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z332,Z3614,Z332,Z332⟩,⟨Z1113,Z4620,Z1113,Z1113⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5581 u56 56),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2771,(R (R Z6973 u6 6) u70 70),Z2771,Z2771⟩⟩,⟨⟨Z596,Z3810,Z596,Z596⟩,⟨Z1250,(R Z4827 u8 8),Z1250,Z1250⟩,⟨Z2160,Z5787,Z2160,Z2160⟩,⟨(R u121 Z2940 121),Z7486,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4045 u8 8),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1447,Z5077,Z1447,Z1447⟩,⟨Z2372,(R (R (R Z6072 u6 6) u70 70) u104 104),Z2372,Z2372⟩,Z3162⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3469,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z945 27),Z4436,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5381,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2621 116),(R Z6860 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3661,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1173,Z4684,Z1173,Z1173⟩,⟨(R u101 Z1898 101),(R Z5634 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2801,(R (R Z6998 u6 6) u70 70),Z2801,Z2801⟩⟩,⟨⟨Z647,Z3839,Z647,Z647⟩,⟨Z1329,(R Z4863 u8 8),Z1329,Z1329⟩,⟨(R u108 Z2257 108),(R Z5870 u56 56),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2973 121),Z7643,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4116,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1509,Z5113,Z1509,Z1509⟩,⟨(R u47 Z2398 47),(R (R (R Z6100 u6 6) u70 70) u128 128),(R u47 Z2398 47),(R u47 Z2398 47)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3538,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1006,Z4508,Z1006,Z1006⟩,⟨Z1755,Z5441,Z1755,Z1755⟩,⟨(R u116 Z2685 116),(R (R Z6917 u6 6) u70 70),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u10 Z472 10),Z3716,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1193,(R Z4755 u8 8),Z1193,Z1193⟩,⟨(R u47 (R u37 Z1972 37) 47),Z5705,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨Z2840,(R (R (R Z7035 u6 6) u70 70) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z681,Z3879,Z681,Z681⟩,⟨(R u91 Z1382 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2273 108),(R (R Z6030 u6 6) u70 70),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7775 u104 104) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z817,Z4204,Z817,Z817⟩,⟨Z1525,Z5145,Z1525,Z1525⟩,⟨Z2455,(R Z6540 u104 104),Z2455,Z2455⟩,(R (R Z3262 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3339,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4308,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1597 91),Z5192,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2563 u52 52),(R (R Z6728 u6 6) u70 70),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z190,Z3591,Z190,Z190⟩,⟨(R u85 Z1070 85),(R Z4576 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1819,Z5493,Z1819,Z1819⟩,⟨(R Z2722 u21 21),(R (R (R Z6945 u6 6) u70 70) u128 128),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u91 Z557 91),Z3775,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,(R Z4798 u8 8),Z1238,Z1238⟩,⟨Z2122,Z5751,Z2122,Z2122⟩,⟨(R u57 Z2928 57),Z7424,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u47 Z739 47),(R Z4009 u8 8),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1420,(R Z5051 u56 56),Z1420,Z1420⟩,⟨(R Z2350 u38 38),(R (R (R Z6060 u6 6) u70 70) u94 94),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z4384,Z921,Z921⟩,⟨Z1626,Z5320,Z1626,Z1626⟩,⟨Z2584,Z6819,Z2584,Z2584⟩⟩,⟨⟨Z346,Z3620,Z346,Z346⟩,⟨Z1134,Z4640,Z1134,Z1134⟩,⟨(R u37 Z1879 37),Z5591,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2778 u38 38),(R (R Z6980 u6 6) u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u108 Z609 108),Z3816,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1254,(R Z4836 u8 8),Z1254,Z1254⟩,⟨(R u47 Z2188 47),(R Z5813 u56 56),(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u121 Z2944 121),Z7506,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z776 u111 111),Z4064,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1473 u21 21),Z5086,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2377,(R (R Z6080 u6 6) u70 70),Z2377,Z2377⟩,Z3173⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3479,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z4460,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5402,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2630 116),(R (R Z6885 u6 6) u70 70),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z406,Z3668,Z406,Z406⟩,⟨(R u85 Z1177 85),Z4700,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1936 101),(R Z5648 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2805,(R (R Z7003 u6 6) u70 70),Z2805,Z2805⟩⟩,⟨⟨Z660,Z3859,Z660,Z660⟩,⟨(R Z1357 u74 74),(R Z4867 u8 8),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2261 108),(R (R Z5953 u6 6) u70 70),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2977 121),(R Z7661 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z805,Z4140,Z805,Z805⟩,⟨Z1513,Z5117,Z1513,Z1513⟩,⟨(R u47 Z2406 47),(R Z6318 u104 104),(R u47 Z2406 47),(R u47 Z2406 47)⟩,(R u47 Z3214 47)⟩⟩,⟨⟨⟨Z161,Z3545,Z161,Z161⟩,⟨Z1016,Z4520,Z1016,Z1016⟩,⟨Z1762,Z5457,Z1762,Z1762⟩,⟨(R u116 Z2690 116),(R (R Z6922 u6 6) u70 70),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u10 Z480 10),Z3722,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1202,(R Z4761 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1997 101),Z5714,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2853,(R Z7081 u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u10 Z690 10),Z3888,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1387 91),Z4910,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 (R u37 Z2278 37) 47),(R (R Z6040 u6 6) u70 70),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7806 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z821,Z4228,Z821,Z821⟩,⟨(R u27 Z1558 27),(R Z5153 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2488,Z6596,Z2488,Z2488⟩,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z4328,Z887,Z887⟩,⟨Z1610,Z5215,Z1610,Z1610⟩,⟨(R u116 Z2568 116),Z6733,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3596,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4588,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5529,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6950 u6 6) u70 70),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u10 Z566 10),Z3784,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1242,(R Z4803 u8 8),Z1242,Z1242⟩,⟨(R u10 Z2137 10),Z5767,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2932 121),Z7432,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z751,(R Z4028 u8 8),Z751,Z751⟩,⟨(R u91 Z1424 91),Z5057,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2355 u38 38),(R (R Z6064 u6 6) u70 70),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3437,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z930,Z4400,Z930,Z930⟩,⟨Z1630,(R Z5348 u56 56),Z1630,Z1630⟩,⟨Z2592,Z6846,Z2592,Z2592⟩⟩,⟨⟨(R Z350 u69 69),Z3637,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1155,Z4656,Z1155,Z1155⟩,⟨(R (R u37 Z1888 37) u38 38),Z5599,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2790,(R (R (R (R Z6984 u6 6) u70 70) u94 94) u104 104),Z2790,Z2790⟩⟩,⟨⟨Z618,Z3822,Z618,Z618⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4849 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2222 u111 111),Z5845,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R u57 Z2948 57),(R Z7520 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z783,Z4084,Z783,Z783⟩,⟨Z1501,Z5090,Z1501,Z1501⟩,⟨Z2381,(R (R Z6092 u6 6) u70 70),Z2381,Z2381⟩,Z3181⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,Z4476,Z985,Z985⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5415,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2675 116),(R (R (R Z6890 u6 6) u70 70) u94 94),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3691,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1182,(R Z4716 u56 56),Z1182,Z1182⟩,⟨Z1958,(R Z5659 u56 56),Z1958,Z1958⟩,⟨Z2824,(R (R (R Z7010 u6 6) u70 70) u104 104),Z2824,Z2824⟩⟩,⟨⟨(R Z669 u69 69),Z3863,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1365 27),(R Z4886 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2265 108),Z5989,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2981 121),(R (R Z7696 u94 94) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z809,Z4156,Z809,Z809⟩,⟨Z1517,(R Z5123 u56 56),Z1517,Z1517⟩,⟨(R u47 Z2438 47),Z6454,(R u47 Z2438 47),(R u47 Z2438 47)⟩,(R u47 Z3225 47)⟩⟩,⟨⟨⟨Z165,Z3564,Z165,Z165⟩,⟨(R u116 Z1022 116),Z4536,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1786,Z5463,Z1786,Z1786⟩,⟨(R u116 Z2694 116),(R (R Z6929 u6 6) u70 70),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u10 Z485 10),Z3745,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1222 u8 8),(R Z4769 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5723,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2857,Z7134,Z2857,Z2857⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z3894 u8 8),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u91 Z1393 91),Z4919,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z6044 u6 6) u70 70),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7840,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z825,Z4248,Z825,Z825⟩,⟨(R u27 Z1566 27),Z5165,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2503 57),(R Z6623 u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3384,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z901,Z4348,Z901,Z901⟩,⟨Z1618,(R Z5264 u56 56),Z1618,Z1618⟩,⟨Z2574,Z6769,Z2574,Z2574⟩⟩,⟨⟨(R Z323 u8 8),Z3602,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1095,Z4604,Z1095,Z1095⟩,⟨Z1848,Z5550,Z1848,Z1848⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6957 u6 6) u70 70),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u10 Z577 10),Z3791,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1246,(R Z4815 u8 8),Z1246,Z1246⟩,⟨Z2148,Z5773,Z2148,Z2148⟩,⟨(R u121 Z2936 121),(R Z7466 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z758,(R (R Z4036 u8 8) u56 56),Z758,Z758⟩,⟨(R u91 Z1428 91),Z5067,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,(R (R Z6068 u6 6) u70 70),Z2367,Z2367⟩,Z3155⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3446,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z934,Z4416,Z934,Z934⟩,⟨Z1649,Z5370,Z1649,Z1649⟩,⟨(R Z2615 u52 52),Z6853,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨Z387,Z3644,Z387,Z387⟩,⟨Z1167,Z4668,Z1167,Z1167⟩,⟨(R u101 Z1892 101),Z5607,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,(R (R (R (R Z6991 u6 6) u70 70) u94 94) u128 128),Z2797,Z2797⟩⟩,⟨⟨Z640,Z3830,Z640,Z640⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4857 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2253 108),Z5850,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2952 57),Z7529,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z793,(R Z4105 u56 56),Z793,Z793⟩,⟨Z1505,Z5100,Z1505,Z1505⟩,⟨(R u47 Z2389 47),(R (R Z6096 u6 6) u70 70),(R u47 Z2389 47),(R u47 Z2389 47)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3510,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,Z4492,Z995,Z995⟩,⟨Z1726,Z5432,Z1726,Z1726⟩,⟨(R u116 Z2680 116),(R (R Z6895 u6 6) u70 70),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u10 Z465 10),Z3707,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u85 Z1187 85),Z4728,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1962 37),(R Z5689 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2831 u56 56),(R (R Z7024 u6 6) u70 70),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z674,Z3871,Z674,Z674⟩,⟨(R u91 Z1378 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2269 108),(R Z5998 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7758 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z813,Z4180,Z813,Z813⟩,⟨Z1521,Z5138,Z1521,Z1521⟩,⟨(R u47 Z2445 47),(R Z6495 u94 94),(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3252⟩⟩,⟨⟨⟨Z174,Z3572,Z174,Z174⟩,⟨Z1029,Z4552,Z1029,Z1029⟩,⟨Z1799,Z5470,Z1799,Z1799⟩,⟨(R u116 Z2698 116),(R (R Z6934 u6 6) u70 70),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3750,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1229,(R Z4777 u8 8),Z1229,Z1229⟩,⟨(R u57 Z2067 57),Z5736,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u116 Z2892 116),(R Z7343 u94 94),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z724,(R Z3988 u8 8),Z724,Z724⟩,⟨(R u27 Z1397 27),Z5005,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),(R (R Z6048 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z829,Z4272,Z829,Z829⟩,⟨(R u91 Z1580 91),Z5175,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2547,(R (R Z6716 u6 6) u70 70),Z2547,Z2547⟩,(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z859 65),Z4292,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),(R Z5189 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,(R (R Z6722 u6 6) u70 70),Z2560,Z2560⟩⟩,⟨⟨Z186,Z3579,Z186,Z186⟩,⟨(R u116 Z1034 116),Z4568,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1815,(R Z5490 u56 56),Z1815,Z1815⟩,⟨(R u37 Z2708 37),(R (R Z6940 u6 6) u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3757,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1235,(R (R Z4795 u8 8) u56 56),Z1235,Z1235⟩,⟨(R u121 Z2106 121),(R Z5748 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2920 57),(R Z7371 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u47 Z731 47),(R Z4000 u8 8),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u27 Z1402 27),(R Z5038 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2335,(R (R (R Z6057 u6 6) u70 70) u94 94),Z2335,Z2335⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z4368,Z909,Z909⟩,⟨Z1623,Z5297,Z1623,Z1623⟩,⟨(R u116 Z2581 116),Z6787,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z334,Z3615,Z334,Z334⟩,⟨(R u85 Z1122 85),Z4624,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 Z1859 108),(R Z5582 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z6974 u6 6) u70 70) u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3811,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1251,(R Z4828 u8 8),Z1251,Z1251⟩,⟨(R Z2168 u74 74),Z5788,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2941 121),(R Z7487 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4048 u8 8),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1463,Z5081,Z1463,Z1463⟩,⟨Z2373,(R (R Z6077 u6 6) u70 70),Z2373,Z2373⟩,Z3167⟩⟩,⟨⟨⟨Z88,Z3470,Z88,Z88⟩,⟨(R u27 Z951 27),Z4444,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1657 u128 128),(R Z5399 u56 56),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2623 116),(R Z6861 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z3663,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R Z1174 u21 21),Z4688,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1899 101),Z5636,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2802,(R (R Z6999 u6 6) u70 70),Z2802,Z2802⟩⟩,⟨⟨Z648,Z3841,Z648,Z648⟩,⟨Z1348,(R (R Z4864 u8 8) u56 56),Z1348,Z1348⟩,⟨(R u108 Z2258 108),(R Z5871 u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2974 121),(R Z7644 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4120,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1510,Z5114,Z1510,Z1510⟩,⟨(R u47 Z2401 47),Z6134,(R u47 Z2401 47),(R u47 Z2401 47)⟩,(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3539,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1011 u52 52),Z4512,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1759,Z5443,Z1759,Z1759⟩,⟨(R u116 Z2686 116),(R (R Z6918 u6 6) u70 70),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u10 Z475 10),Z3718,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1194,(R Z4756 u8 8),Z1194,Z1194⟩,⟨(R u47 (R u37 Z1973 37) 47),Z5708,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨Z2841,(R (R (R Z7036 u6 6) u70 70) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u10 Z683 10),Z3881,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1383 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2274 108),(R (R Z6031 u6 6) u70 70),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7784,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z818,Z4212,Z818,Z818⟩,⟨Z1526,Z5146,Z1526,Z1526⟩,⟨(R Z2461 u44 44),Z6564,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3341,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4312,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1598 91),Z5207,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2564 u52 52),(R (R Z6729 u6 6) u70 70),(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z191,Z3593,Z191,Z191⟩,⟨(R u85 Z1073 85),Z4580,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1822,(R Z5504 u56 56),Z1822,Z1822⟩,⟨(R u101 Z2729 101),(R (R Z6947 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3776,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1239,(R Z4799 u8 8),Z1239,Z1239⟩,⟨(R u10 Z2126 10),Z5752,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z2929 57),(R Z7426 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u47 Z740 47),(R Z4012 u8 8),(R u47 Z740 47),(R u47 Z740 47)⟩,⟨(R u91 Z1421 91),(R Z5052 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2351 u38 38),(R (R Z6061 u6 6) u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3420,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z4388,Z924,Z924⟩,⟨Z1627,Z5340,Z1627,Z1627⟩,⟨Z2585,(R Z6829 u94 94),Z2585,Z2585⟩⟩,⟨⟨(R Z347 u69 69),Z3632,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4644,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u37 Z1880 37),(R Z5594 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z6981 u6 6) u70 70) u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z610 108),Z3817,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4838 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2194 u44 44),(R Z5819 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2945 121),(R Z7512 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z777,Z4068,Z777,Z777⟩,⟨(R u85 Z1487 85),Z5087,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2378,(R (R Z6089 u6 6) u70 70),Z2378,Z2378⟩,Z3174⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3483,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z973 91),Z4464,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5412 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,(R (R Z6886 u6 6) u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3670,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1178 85),Z4704,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1937 101),(R Z5649 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2806,(R (R Z7006 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨(R Z665 u69 69),Z3860,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1358 u74 74) u94 94),(R Z4876 u8 8),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨(R u108 Z2262 108),(R (R Z5954 u6 6) u70 70),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2978 121),(R Z7688 u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z806,Z4144,Z806,Z806⟩,⟨Z1514,Z5118,Z1514,Z1514⟩,⟨(R u47 Z2407 47),Z6355,(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R u47 Z3219 47)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3548,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1018,Z4524,Z1018,Z1018⟩,⟨Z1763,Z5458,Z1763,Z1763⟩,⟨(R u116 Z2691 116),(R (R Z6923 u6 6) u70 70),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u10 Z481 10),Z3724,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1203,(R (R Z4764 u8 8) u56 56),Z1203,Z1203⟩,⟨(R u101 Z2000 101),Z5715,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2854,Z7089,Z2854,Z2854⟩⟩,⟨⟨(R Z695 u6 6),Z3890,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u91 Z1388 91),Z4911,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2285 37),(R (R Z6041 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3074 u52 52),(R (R Z7807 u104 104) u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z822,Z4232,Z822,Z822⟩,⟨(R u27 Z1559 27),Z5155,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2490 57),(R Z6618 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3355,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z4332,Z894,Z894⟩,⟨Z1615,(R Z5218 u56 56),Z1615,Z1615⟩,⟨(R u116 Z2570 116),Z6738,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3598,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4592,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5538 u56 56),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u101 Z2738 101),(R (R (R Z6951 u6 6) u70 70) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u10 Z567 10),Z3786,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1243,(R (R Z4809 u8 8) u56 56),Z1243,Z1243⟩,⟨(R Z2138 u44 44),Z5768,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2933 121),(R Z7434 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z752,(R Z4032 u8 8),Z752,Z752⟩,⟨(R u91 Z1425 91),Z5062,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2362,(R (R Z6065 u6 6) u70 70),Z2362,Z2362⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3441,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,Z4404,Z931,Z931⟩,⟨Z1631,Z5350,Z1631,Z1631⟩,⟨Z2594,(R Z6847 u128 128),Z2594,Z2594⟩⟩,⟨⟨(R Z352 u69 69),Z3639,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1156,(R Z4657 u56 56),Z1156,Z1156⟩,⟨(R u101 Z1889 101),Z5601,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2792,(R (R (R Z6986 u6 6) u70 70) u94 94),Z2792,Z2792⟩⟩,⟨⟨Z621,Z3823,Z621,Z621⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4852 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2250 108),(R Z5847 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2949 57),Z7522,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z784,Z4088,Z784,Z784⟩,⟨Z1502,Z5091,Z1502,Z1502⟩,⟨(R u47 Z2385 47),(R (R Z6093 u6 6) u70 70),(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z4480,Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5416,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2677 116),(R (R Z6891 u6 6) u70 70),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3692,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1183,(R Z4717 u56 56),Z1183,Z1183⟩,⟨(R u37 Z1959 37),Z5660,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2827 u56 56),(R (R (R Z7013 u6 6) u70 70) u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3864,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1372 27),(R Z4888 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2266 108),Z5993,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2982 121),Z7735,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z810,Z4164,Z810,Z810⟩,⟨Z1518,Z5127,Z1518,Z1518⟩,⟨(R u47 Z2439 47),Z6456,(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3226⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3568,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u116 Z1025 116),(R Z4540 u56 56),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1787,Z5466,Z1787,Z1787⟩,⟨(R u116 Z2695 116),(R (R Z6930 u6 6) u70 70),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z512,Z3746,Z512,Z512⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4770 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5724,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2858,Z7142,Z2858,Z2858⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z3976 u8 8),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1394,(R Z4948 u56 56),Z1394,Z1394⟩,⟨(R u101 Z2307 101),(R (R Z6045 u6 6) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u108 Z3094 108),(R Z7841 u128 128),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z826,Z4252,Z826,Z826⟩,⟨(R u27 Z1570 27),Z5171,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),(R Z6624 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,(R Z4356 u56 56),Z904,Z904⟩,⟨Z1619,Z5267,Z1619,Z1619⟩,⟨Z2577,Z6773,Z2577,Z2577⟩⟩,⟨⟨(R Z324 u8 8),Z3603,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1106,(R Z4608 u56 56),Z1106,Z1106⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5568 u56 56),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z6958 u6 6) u70 70) u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u10 Z579 10),Z3792,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1247,(R Z4816 u8 8),Z1247,Z1247⟩,⟨(R u108 Z2154 108),Z5778,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2937 121),(R (R Z7467 u104 104) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z761,(R Z4037 u8 8),Z761,Z761⟩,⟨(R u91 Z1429 91),Z5072,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,(R (R (R Z6069 u6 6) u70 70) u104 104),Z2368,Z2368⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3447,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,Z4424,Z935,Z935⟩,⟨(R Z1653 u94 94),Z5371,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2616 u52 52),Z6854,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z396,Z3645,Z396,Z396⟩,⟨Z1168,Z4672,Z1168,Z1168⟩,⟨(R u101 Z1894 101),Z5610,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2798,(R (R Z6992 u6 6) u70 70),Z2798,Z2798⟩⟩,⟨⟨Z642,Z3833,Z642,Z642⟩,⟨Z1307,(R Z4858 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2254 108),Z5851,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2953 57),Z7533,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z796,(R Z4107 u56 56),Z796,Z796⟩,⟨Z1506,Z5101,Z1506,Z1506⟩,⟨(R u47 Z2392 47),(R (R (R Z6097 u6 6) u70 70) u128 128),(R u47 Z2392 47),(R u47 Z2392 47)⟩,(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3512,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1000,Z4496,Z1000,Z1000⟩,⟨(R Z1734 u38 38),Z5433,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2681 116),(R (R Z6898 u6 6) u70 70),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u10 Z466 10),Z3708,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u85 Z1188 85),Z4732,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z5691,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨Z2836,(R (R Z7025 u6 6) u70 70),Z2836,Z2836⟩⟩,⟨⟨Z675,Z3873,Z675,Z675⟩,⟨(R u91 Z1379 91),(R Z4895 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2270 108),(R Z6000 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7770 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z814,Z4184,Z814,Z814⟩,⟨Z1522,Z5139,Z1522,Z1522⟩,⟨Z2449,(R Z6496 u94 94),Z2449,Z2449⟩,(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨⟨Z179,Z3574,Z179,Z179⟩,⟨(R u116 Z1030 116),Z4556,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1808,Z5472,Z1808,Z1808⟩,⟨(R u116 Z2699 116),(R (R (R Z6935 u6 6) u70 70) u94 94),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3752,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1230,(R (R Z4780 u8 8) u56 56),Z1230,Z1230⟩,⟨(R u57 Z2070 57),Z5737,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u116 Z2898 116),(R Z7344 u94 94),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z725,(R Z3992 u8 8),Z725,Z725⟩,⟨(R u27 Z1398 27),Z5010,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),(R (R Z6053 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z830,Z4276,Z830,Z830⟩,⟨(R u91 Z1584 91),Z5176,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2548,(R (R Z6717 u6 6) u70 70),Z2548,Z2548⟩,(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4300 u56 56),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1592 91),Z5190,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2561,(R (R (R Z6723 u6 6) u70 70) u104 104),Z2561,Z2561⟩⟩,⟨⟨Z188,Z3583,Z188,Z188⟩,⟨(R u116 Z1035 116),Z4572,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1817,Z5491,Z1817,Z1817⟩,⟨(R u37 Z2712 37),(R (R Z6943 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3760,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1236,(R Z4796 u8 8),Z1236,Z1236⟩,⟨Z2112,(R Z5749 u56 56),Z2112,Z2112⟩,⟨(R u57 Z2925 57),(R Z7397 u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u47 Z733 47),(R Z4004 u8 8),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u27 Z1403 27),Z5040,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,(R (R (R Z6058 u6 6) u70 70) u94 94),Z2345,Z2345⟩,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,Z4376,Z910,Z910⟩,⟨Z1624,(R Z5309 u56 56),Z1624,Z1624⟩,⟨(R u116 Z2582 116),Z6796,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z335,Z3616,Z335,Z335⟩,⟨(R u85 Z1125 85),Z4628,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u116 Z1860 116),(R Z5583 u56 56),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6976 u6 6) u70 70),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z600 108),Z3813,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1252,(R Z4831 u8 8),Z1252,Z1252⟩,⟨Z2170,(R Z5798 u56 56),Z2170,Z2170⟩,⟨(R u121 Z2942 121),Z7502,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z774 u111 111),Z4052,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1469 u21 21),(R Z5084 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2374,(R (R Z6078 u6 6) u70 70),Z2374,Z2374⟩,Z3169⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3472,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z954 27),Z4448,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5400,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2626 116),(R (R Z6862 u104 104) u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z404 u104 104),Z3665,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1175 85),Z4692,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1901 101),Z5637,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2803,(R (R (R Z7000 u6 6) u70 70) u128 128),Z2803,Z2803⟩⟩,⟨⟨Z650,Z3854,Z650,Z650⟩,⟨(R (R Z1354 u74 74) u94 94),(R Z4865 u8 8),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨(R u108 Z2259 108),Z5872,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2975 121),Z7650,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4124,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1511,Z5115,Z1511,Z1511⟩,⟨(R u47 Z2403 47),(R Z6262 u104 104),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3211⟩⟩,⟨⟨⟨Z139,Z3540,Z139,Z139⟩,⟨(R Z1013 u52 52),Z4513,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1760,(R Z5450 u56 56),Z1760,Z1760⟩,⟨(R u116 Z2687 116),(R (R Z6920 u6 6) u70 70),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u10 Z477 10),Z3719,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨Z1199,(R Z4757 u8 8),Z1199,Z1199⟩,⟨(R u37 Z1974 37),Z5710,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2842,(R Z7071 u94 94),Z2842,Z2842⟩⟩,⟨⟨(R u10 Z684 10),Z3882,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1384 91),(R Z4902 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2275 108),(R (R Z6032 u6 6) u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7794,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z819,Z4220,Z819,Z819⟩,⟨Z1553,Z5147,Z1553,Z1553⟩,⟨(R u108 Z2474 108),(R Z6570 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z883,Z4320,Z883,Z883⟩,⟨Z1606,Z5212,Z1606,Z1606⟩,⟨(R Z2565 u52 52),(R (R (R Z6730 u6 6) u70 70) u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z192,Z3594,Z192,Z192⟩,⟨(R u85 Z1077 85),Z4584,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1825,(R Z5505 u56 56),Z1825,Z1825⟩,⟨(R u101 Z2732 101),(R (R (R Z6948 u6 6) u70 70) u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z560,Z3780,Z560,Z560⟩,⟨Z1240,(R Z4800 u8 8),Z1240,Z1240⟩,⟨Z2134,Z5755,Z2134,Z2134⟩,⟨(R u121 Z2930 121),Z7428,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u47 Z742 47),(R Z4016 u8 8),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u91 Z1422 91),(R Z5053 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2353 u38 38),(R (R Z6062 u6 6) u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3432,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z4392,Z926,Z926⟩,⟨Z1628,Z5341,Z1628,Z1628⟩,⟨Z2586,(R Z6830 u94 94),Z2586,Z2586⟩⟩,⟨⟨(R Z348 u69 69),Z3633,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1148,Z4648,Z1148,Z1148⟩,⟨(R u37 Z1883 37),Z5596,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2781,(R (R (R Z6982 u6 6) u70 70) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u108 Z611 108),Z3818,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4845 u8 8) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2198 108),Z5821,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2946,(R Z7513 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z778,Z4072,Z778,Z778⟩,⟨(R u85 Z1493 85),Z5088,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2379,(R (R Z6090 u6 6) u70 70),Z2379,Z2379⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3486,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z979 91),Z4468,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5413 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2646,(R (R Z6887 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3689,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1180,Z4708,Z1180,Z1180⟩,⟨(R u101 Z1939 101),Z5653,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2819,(R (R Z7007 u6 6) u70 70),Z2819,Z2819⟩⟩,⟨⟨(R Z666 u69 69),Z3861,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1363 27),(R Z4882 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2263 108),(R (R Z5955 u6 6) u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2979 121),(R Z7691 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z807,Z4148,Z807,Z807⟩,⟨Z1515,Z5120,Z1515,Z1515⟩,⟨Z2435,Z6364,Z2435,Z2435⟩,Z3220⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3550,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1019 116),Z4528,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1765,(R Z5460 u56 56),Z1765,Z1765⟩,⟨(R u116 Z2692 116),(R (R (R Z6924 u6 6) u70 70) u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u10 Z482 10),Z3742,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1206,(R Z4766 u8 8),Z1206,Z1206⟩,⟨(R (R Z2009 u104 104) u111 111),Z5716,(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨Z2855,Z7108,Z2855,Z2855⟩⟩,⟨⟨Z701,Z3891,Z701,Z701⟩,⟨(R u91 Z1389 91),Z4914,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 (R u37 Z2287 37) 47),(R (R Z6042 u6 6) u70 70),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7815 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z823,(R Z4240 u56 56),Z823,Z823⟩,⟨(R u27 Z1564 27),Z5156,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2493 57),(R Z6621 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3359,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z4336,Z896,Z896⟩,⟨Z1616,Z5221,Z1616,Z1616⟩,⟨(R u116 Z2571 116),Z6746,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z300,Z3599,Z300,Z300⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4596,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z1846 108),Z5539,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2740 101),(R (R Z6953 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z570,Z3787,Z570,Z570⟩,⟨Z1244,(R Z4811 u8 8),Z1244,Z1244⟩,⟨(R u108 Z2144 108),(R Z5770 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2934 121),(R Z7435 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z753,(R (R Z4033 u8 8) u56 56),Z753,Z753⟩,⟨(R u91 Z1426 91),Z5065,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2365,(R (R Z6066 u6 6) u70 70),Z2365,Z2365⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3443,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z4408 u56 56),Z932,Z932⟩,⟨Z1632,Z5363,Z1632,Z1632⟩,⟨Z2606,(R Z6848 u104 104),Z2606,Z2606⟩⟩,⟨⟨Z384,Z3641,Z384,Z384⟩,⟨Z1157,(R Z4660 u56 56),Z1157,Z1157⟩,⟨(R u101 Z1890 101),(R Z5604 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2794,(R (R (R Z6989 u6 6) u70 70) u94 94),Z2794,Z2794⟩⟩,⟨⟨Z630,Z3824,Z630,Z630⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4855 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2251 108),(R Z5848 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2950 57),(R Z7523 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z787,Z4096,Z787,Z787⟩,⟨Z1503,Z5095,Z1503,Z1503⟩,⟨(R u47 Z2386 47),(R (R Z6094 u6 6) u70 70),(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3192⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3508,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,Z4484,Z990,Z990⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5417,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2678 116),(R (R Z6892 u6 6) u70 70),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u10 Z460 10),Z3694,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1184,(R Z4720 u56 56),Z1184,Z1184⟩,⟨(R u47 (R u37 Z1960 37) 47),Z5661,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R Z2829 u56 56),(R (R (R Z7014 u6 6) u70 70) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z671,Z3866,Z671,Z671⟩,⟨(R u27 Z1374 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2267 108),Z5994,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2998,(R Z7740 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z811,Z4168,Z811,Z811⟩,⟨Z1519,Z5131,Z1519,Z1519⟩,⟨(R u47 Z2443 47),(R Z6493 u94 94),(R u47 Z2443 47),(R u47 Z2443 47)⟩,(R u47 Z3231 47)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3569,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1027,Z4544,Z1027,Z1027⟩,⟨Z1788,Z5467,Z1788,Z1788⟩,⟨(R u116 Z2696 116),(R (R (R Z6931 u6 6) u70 70) u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3747,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4774 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5734 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u116 Z2886 116),Z7143,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R Z3980 u8 8),(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u27 Z1395 27),Z4956,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R (R Z6046 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z827,Z4256,Z827,Z827⟩,⟨(R u27 Z1571 27),Z5172,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2537,(R (R Z6713 u6 6) u70 70),Z2537,Z2537⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z4360,Z905,Z905⟩,⟨Z1620,Z5276,Z1620,Z1620⟩,⟨(R u116 Z2578 116),(R Z6782 u94 94),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z326,Z3604,Z326,Z326⟩,⟨Z1108,Z4612,Z1108,Z1108⟩,⟨(R u108 Z1853 108),Z5570,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,(R (R (R Z6971 u6 6) u70 70) u94 94),Z2753,Z2753⟩⟩,⟨⟨Z582,Z3805,Z582,Z582⟩,⟨Z1248,(R (R Z4822 u8 8) u56 56),Z1248,Z1248⟩,⟨(R u108 Z2155 108),(R Z5784 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2938 121),Z7476,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z764,(R Z4040 u8 8),Z764,Z764⟩,⟨(R u91 Z1430 91),Z5073,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2370,(R (R (R Z6070 u6 6) u70 70) u104 104),Z2370,Z2370⟩,Z3160⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3449,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z4428,Z936,Z936⟩,⟨(R (R Z1654 u94 94) u128 128),Z5372,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2618 u52 52),(R Z6855 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z400 u70 70),Z3656,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R Z1169 u21 21),Z4676,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1895 101),(R Z5613 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2799,(R (R (R Z6993 u6 6) u70 70) u104 104),Z2799,Z2799⟩⟩,⟨⟨Z643,Z3835,Z643,Z643⟩,⟨Z1322,(R Z4859 u8 8),Z1322,Z1322⟩,⟨(R u108 Z2255 108),Z5852,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2954 57),(R Z7540 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4108 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1507,(R Z5111 u56 56),Z1507,Z1507⟩,⟨(R u47 Z2394 47),(R (R (R Z6098 u6 6) u70 70) u128 128),(R u47 Z2394 47),(R u47 Z2394 47)⟩,(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3515,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1001,(R Z4500 u56 56),Z1001,Z1001⟩,⟨(R Z1735 u38 38),Z5436,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2682 116),(R (R Z6899 u6 6) u70 70),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u10 Z469 10),Z3713,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u85 Z1189 85),(R Z4750 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1970 37),(R Z5702 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2837,(R (R (R Z7026 u6 6) u70 70) u128 128),Z2837,Z2837⟩⟩,⟨⟨(R u10 Z677 10),Z3874,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1380 91),(R Z4897 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2271 108),(R Z6028 u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7773 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z815,Z4188,Z815,Z815⟩,⟨Z1523,Z5140,Z1523,Z1523⟩,⟨Z2450,Z6536,Z2450,Z2450⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z180,Z3575,Z180,Z180⟩,⟨(R u116 Z1031 116),Z4560,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1812,Z5481,Z1812,Z1812⟩,⟨Z2700,(R (R Z6936 u6 6) u70 70),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z541 91),Z3754,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1231,(R Z4782 u8 8),Z1231,Z1231⟩,⟨(R u57 Z2083 57),(R Z5739 u56 56),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7356,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z726,(R Z3993 u8 8),Z726,Z726⟩,⟨(R u27 Z1399 27),Z5011,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2325 u111 111),(R (R Z6054 u6 6) u70 70),(R Z2325 u111 111),(R Z2325 u111 111)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z833 1),Z4280,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1585 91),Z5177,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2551,(R (R Z6719 u6 6) u70 70),Z2551,Z2551⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z866 65),Z4304,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),Z5191,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2562 u52 52),(R (R Z6725 u6 6) u70 70),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z189,Z3589,Z189,Z189⟩,⟨Z1036,(R Z4573 u56 56),Z1036,Z1036⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R u37 Z2714 37),(R (R Z6944 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3763,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1237,(R Z4797 u8 8),Z1237,Z1237⟩,⟨Z2117,Z5750,Z2117,Z2117⟩,⟨(R u57 Z2926 57),Z7401,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u47 Z734 47),(R Z4008 u8 8),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u27 Z1404 27),Z5041,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,(R (R (R Z6059 u6 6) u70 70) u94 94),Z2348,Z2348⟩,Z3129⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,Z4380,Z920,Z920⟩,⟨Z1625,Z5317,Z1625,Z1625⟩,⟨(R u116 Z2583 116),Z6797,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z336,Z3619,Z336,Z336⟩,⟨(R u85 Z1128 85),(R Z4636 u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5587,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6979 u6 6) u70 70),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z608,Z3814,Z608,Z608⟩,⟨Z1253,(R (R Z4834 u8 8) u56 56),Z1253,Z1253⟩,⟨(R u47 Z2181 47),(R Z5812 u56 56),(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R u121 Z2943 121),(R Z7504 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z775 u111 111),Z4060,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1470,Z5085,Z1470,Z1470⟩,⟨Z2376,(R (R Z6079 u6 6) u70 70),Z2376,Z2376⟩,Z3172⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3475,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z967 91),(R Z4456 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1659,Z5401,Z1659,Z1659⟩,⟨(R u116 Z2627 116),(R Z6873 u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3666,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u85 Z1176 85),(R Z4696 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5642,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2804,(R (R (R Z7001 u6 6) u70 70) u104 104),Z2804,Z2804⟩⟩,⟨⟨Z656,Z3858,Z656,Z656⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z4866 u8 8),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R u108 Z2260 108),(R (R Z5879 u6 6) u70 70),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2976 121),(R Z7652 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z804,Z4128,Z804,Z804⟩,⟨Z1512,Z5116,Z1512,Z1512⟩,⟨(R u47 Z2404 47),(R Z6306 u94 94),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3213⟩⟩,⟨⟨⟨Z141,Z3543,Z141,Z141⟩,⟨(R Z1014 u52 52),Z4516,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1761,Z5452,Z1761,Z1761⟩,⟨(R u116 Z2688 116),(R (R (R Z6921 u6 6) u70 70) u94 94),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u10 Z478 10),Z3721,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1201,(R Z4759 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1996 101),(R Z5713 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2850,Z7079,Z2850,Z2850⟩⟩,⟨⟨Z687,Z3883,Z687,Z687⟩,⟨(R u91 Z1385 91),Z4906,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,(R (R Z6038 u6 6) u70 70),Z2276,Z2276⟩,⟨Z3052,(R Z7805 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z820,Z4224,Z820,Z820⟩,⟨(R u27 Z1554 27),Z5150,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z6572 u104 104),(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3352,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z884,Z4324,Z884,Z884⟩,⟨Z1608,Z5214,Z1608,Z1608⟩,⟨(R Z2567 u52 52),Z6732,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z193,Z3595,Z193,Z193⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4585,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1831,(R Z5517 u56 56),Z1831,Z1831⟩,⟨(R u101 Z2734 101),(R (R Z6949 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z565,Z3783,Z565,Z565⟩,⟨Z1241,(R Z4802 u8 8),Z1241,Z1241⟩,⟨(R u10 Z2135 10),Z5760,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2931 121),Z7431,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u47 Z744 47),(R Z4024 u8 8),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u91 Z1423 91),Z5056,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2354 u38 38),(R (R Z6063 u6 6) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z35,Z3436,Z35,Z35⟩,⟨Z927,Z4396,Z927,Z927⟩,⟨Z1629,Z5342,Z1629,Z1629⟩,⟨Z2587,(R Z6833 u94 94),Z2587,Z2587⟩⟩,⟨⟨(R Z349 u69 69),Z3635,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1154,Z4652,Z1154,Z1154⟩,⟨(R u37 Z1885 37),Z5598,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2784,(R (R (R Z6983 u6 6) u70 70) u94 94),Z2784,Z2784⟩⟩,⟨⟨(R Z612 u74 74),Z3820,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4847 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2205 108),Z5829,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2947 57),(R Z7516 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z780,Z4080,Z780,Z780⟩,⟨(R Z1496 u94 94),Z5089,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2380,(R (R Z6091 u6 6) u70 70),Z2380,Z2380⟩,Z3178⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z4472,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5414 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2674 116),(R (R Z6889 u6 6) u70 70),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3690,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1181,(R Z4712 u56 56),Z1181,Z1181⟩,⟨(R (R Z1957 u70 70) u104 104),Z5656,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2821,(R (R (R Z7008 u6 6) u70 70) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z668 u69 69),Z3862,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1364 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2264 108),(R (R Z5956 u6 6) u70 70),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2980 121),(R Z7695 u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z808,Z4152,Z808,Z808⟩,⟨Z1516,Z5121,Z1516,Z1516⟩,⟨(R u47 Z2437 47),(R Z6370 u104 104),(R u47 Z2437 47),(R u47 Z2437 47)⟩,(R u47 Z3221 47)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3551,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1021,Z4532,Z1021,Z1021⟩,⟨Z1773,Z5462,Z1773,Z1773⟩,⟨(R u116 Z2693 116),(R (R Z6926 u6 6) u70 70),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u10 Z484 10),Z3743,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1212,(R Z4767 u8 8),Z1212,Z1212⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5721 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2856,(R Z7118 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z3892,(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R u91 Z1390 91),(R Z4917 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 (R u37 Z2290 37) 47),(R (R Z6043 u6 6) u70 70),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7817 u104 104) u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z824,Z4244,Z824,Z824⟩,⟨(R u27 Z1565 27),Z5163,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2499 57),(R Z6622 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3382,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z898,Z4344,Z898,Z898⟩,⟨Z1617,Z5246,Z1617,Z1617⟩,⟨Z2573,(R Z6768 u94 94),Z2573,Z2573⟩⟩,⟨⟨(R Z322 u8 8),Z3601,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4600,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u116 Z1847 116),Z5540,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6956 u6 6) u70 70),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u10 Z576 10),Z3789,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1245,(R Z4813 u8 8),Z1245,Z1245⟩,⟨(R u108 Z2145 108),Z5772,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2935 121),(R Z7462 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z755,(R (R Z4035 u8 8) u56 56),Z755,Z755⟩,⟨(R u91 Z1427 91),Z5066,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2366,(R (R Z6067 u6 6) u70 70),Z2366,Z2366⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3445,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z933,Z4412,Z933,Z933⟩,⟨Z1640,Z5366,Z1640,Z1640⟩,⟨Z2613,Z6850,Z2613,Z2613⟩⟩,⟨⟨Z385,Z3642,Z385,Z385⟩,⟨Z1158,Z4664,Z1158,Z1158⟩,⟨(R u101 Z1891 101),Z5606,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2795,(R (R (R Z6990 u6 6) u70 70) u94 94),Z2795,Z2795⟩⟩,⟨⟨Z639,Z3825,Z639,Z639⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4856 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2252 108),(R Z5849 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2951 57),Z7525,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z789,Z4100,Z789,Z789⟩,⟨Z1504,(R Z5098 u56 56),Z1504,Z1504⟩,⟨(R u47 Z2388 47),(R (R Z6095 u6 6) u70 70),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3509,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z4488,Z992,Z992⟩,⟨Z1712,Z5431,Z1712,Z1712⟩,⟨(R u116 Z2679 116),(R (R (R Z6893 u6 6) u70 70) u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u10 Z463 10),Z3696,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u85 Z1186 85),Z4724,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1961 37),Z5671,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2830 u56 56),(R (R (R (R Z7015 u6 6) u70 70) u104 104) u128 128),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u10 Z672 10),Z3868,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1377 27),(R Z4893 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2268 108),Z5996,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7756,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z812,(R Z4176 u56 56),Z812,Z812⟩,⟨Z1520,(R Z5134 u56 56),Z1520,Z1520⟩,⟨(R u47 Z2444 47),(R Z6494 u94 94),(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3233⟩⟩,⟨⟨⟨Z172,Z3570,Z172,Z172⟩,⟨(R u116 Z1028 116),Z4548,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1791,(R Z5469 u56 56),Z1791,Z1791⟩,⟨(R u116 Z2697 116),(R (R Z6932 u6 6) u70 70),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3749,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4776 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5735,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2889,(R Z7319 u128 128),Z2889,Z2889⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R Z3984 u8 8),(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R u27 Z1396 27),Z4981,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),(R (R Z6047 u6 6) u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3105⟩,⟨⟨Z828,Z4264,Z828,Z828⟩,⟨(R u27 Z1572 27),(R Z5174 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,(R (R Z6715 u6 6) u70 70),Z2541,Z2541⟩,(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,Z4364,Z906,Z906⟩,⟨Z1621,Z5279,Z1621,Z1621⟩,⟨(R u116 Z2579 116),Z6784,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z331,Z3613,Z331,Z331⟩,⟨Z1110,Z4616,Z1110,Z1110⟩,⟨(R u116 Z1854 116),Z5574,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2758,(R (R Z6972 u6 6) u70 70),Z2758,Z2758⟩⟩,⟨⟨(R Z590 u44 44),Z3809,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1249,(R Z4826 u8 8),Z1249,Z1249⟩,⟨(R u108 Z2157 108),(R Z5785 u56 56),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2939 121),(R Z7478 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z771,(R Z4044 u8 8),Z771,Z771⟩,⟨Z1446,Z5075,Z1446,Z1446⟩,⟨Z2371,(R (R (R Z6071 u6 6) u70 70) u104 104),Z2371,Z2371⟩,Z3161⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z941 27),Z4432,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5378 u56 56),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2619 u52 52),(R Z6857 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3658,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1170 u21 21),(R Z4680 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1896 101),Z5616,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2800,(R (R Z6995 u6 6) u70 70),Z2800,Z2800⟩⟩,⟨⟨Z644,Z3837,Z644,Z644⟩,⟨(R u10 Z1324 10),(R Z4861 u8 8),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2256 108),(R Z5869 u56 56),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2955 57),(R Z7633 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4112,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1508,Z5112,Z1508,Z1508⟩,⟨(R u47 Z2395 47),(R (R (R Z6099 u6 6) u70 70) u128 128),(R u47 Z2395 47),(R u47 Z2395 47)⟩,(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,Z4504,Z1003,Z1003⟩,⟨(R Z1737 u38 38),(R Z5439 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2684 116),(R (R (R Z6900 u6 6) u70 70) u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u10 Z471 10),Z3715,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1190 85),(R Z4751 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1971 37),(R Z5703 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2839,(R (R Z7034 u6 6) u70 70),Z2839,Z2839⟩⟩,⟨⟨(R u10 Z678 10),Z3875,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1381 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2272 108),(R (R Z6029 u6 6) u70 70),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7774 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z816,Z4192,Z816,Z816⟩,⟨Z1524,(R Z5144 u56 56),Z1524,Z1524⟩,⟨Z2451,(R Z6538 u104 104),Z2451,Z2451⟩,(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨⟨Z184,Z3577,Z184,Z184⟩,⟨Z1032,Z4561,Z1032,Z1032⟩,⟨Z1813,Z5487,Z1813,Z1813⟩,⟨(R u37 Z2703 37),(R (R Z6937 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3755,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1232,(R Z4783 u8 8),Z1232,Z1232⟩,⟨(R u121 Z2093 121),Z5742,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),(R Z7362 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u47 Z728 47),(R Z3995 u8 8),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u27 Z1400 27),Z5020,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,(R (R Z6055 u6 6) u70 70),Z2329,Z2329⟩,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z840 1),Z4284,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1586 91),(R Z5187 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2558,(R (R (R Z6720 u6 6) u70 70) u94 94),Z2558,Z2558⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42891 ok42891)
