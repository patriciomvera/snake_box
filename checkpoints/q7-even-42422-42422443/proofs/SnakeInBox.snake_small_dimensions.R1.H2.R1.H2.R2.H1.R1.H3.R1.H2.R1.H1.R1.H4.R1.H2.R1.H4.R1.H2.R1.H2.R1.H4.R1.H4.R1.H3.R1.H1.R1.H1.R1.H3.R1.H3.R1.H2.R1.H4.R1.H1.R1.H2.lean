import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s34403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961632940060) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 135798813589512) (lf 57727112224777) (lf 57727112224777)) (node (lf 117661167575174) (lf 846753699786342412) (lf 117661167575174) (lf 117661167575174)) (node (lf 2089207) (lf 1062963868517236816) (lf 2089207) (lf 2089207))) (node (node (lf 122891) (lf 8855139800492854706200) (lf 122891) (lf 122891)) (node (lf 26941189316623) (lf 135803645329434) (lf 26941189316623) (lf 26941189316623)) (node (lf 1549304248956256280) (lf 846764694902669326) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 116061638510497148122693696)) (node (node (lf 2214797321) (lf 1135017067730141212) (lf 2214797321) (lf 2214797321)) (node (lf 1515687) (lf 936852088599216188) (lf 1515687) (lf 1515687)) (node (lf 15503777959) (lf 891816085010481178) (lf 15503777959) (lf 15503777959)) (lf 3309863)) (node (node (lf 10625756967207516225564) (lf 9150666019036560490540) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808193998979228) (lf 936823494652674056) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17047617710) (lf 7674692301558441803812) (lf 17047617710) (lf 17047617710)) (lf 3539303))) (node (node (node (lf 1089541) (lf 963862688898400296) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 792710508217499660) (lf 128105521160329) (lf 128105521160329)) (node (lf 876623) (lf 6493992581253686394892) (lf 876623) (lf 876623)) (lf 8389615723)) (node (node (lf 43433863667727) (lf 9298023787849274884120) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416605737) (lf 891800695136108576) (lf 35737416605737) (lf 35737416605737)) (node (lf 70925010313297) (lf 891809487940616206) (lf 70925010313297) (lf 70925010313297)) (lf 3227907)) (node (node (lf 10404224881745549475850) (lf 8412490009113151242280) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8120705081) (lf 1044943977214443590) (lf 8120705081) (lf 8120705081)) (node (lf 13282196222757368004648) (lf 140746079043610) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3440955)) (node (node (lf 8264866511433774596240) (lf 9372062987713613070400) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1581121) (lf 7305649318299359805448) (lf 1581121) (lf 1581121)) (node (lf 17248952557) (lf 8707908128071660404772) (lf 17248952557) (lf 17248952557)) (lf 3482023))) (node (node (node (lf 1543626759) (lf 1008905282241953844) (lf 1543626759) (lf 1543626759)) (node (lf 33538393350181) (lf 1062926485860220940) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178546321) (lf 7674692288364302270476) (lf 132505178546321) (lf 132505178546321)) (lf 114852675792889672658288700)) (node (node (lf 792721505079361672) (lf 8855446045267516456984) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751733905) (lf 891811143516471332) (lf 106114751733905) (lf 106114751733905)) (node (lf 15369789603) (lf 1153030364848504846) (lf 15369789603) (lf 15369789603)) (lf 3293453)) (node (node (lf 51129505521677) (lf 1080973873006903336) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819341499) (lf 140749501890652) (lf 12819341499) (lf 12819341499)) (node (lf 9150666052579047833768) (lf 8560081971703559094304) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227975)) (node (node (lf 88253503491431971867082756) (lf 8265105231896812109908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744817) (lf 8560136001704948105224) (lf 141300197744817) (lf 141300197744817)) (node (lf 141303419314353) (lf 9445669811227397324848) (lf 141303419314353) (lf 141303419314353)) (lf 3539327))) (node (node (node (lf 110510650499207) (lf 1026943870007279712) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906218149) (lf 12013240334) (lf 15906218149) (lf 15906218149)) (node (lf 5839151175) (lf 1152998479011479564) (lf 5839151175) (lf 5839151175)) (lf 2105473)) (node (node (lf 10182981059645553131524) (lf 6641602571436743295004) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1482805) (lf 846773494955343920) (lf 1482805) (lf 1482805)) (node (lf 130307766132901) (lf 1044923081459761178) (lf 130307766132901) (lf 130307766132901)) (lf 3277083)) (node (node (lf 17044242358287) (lf 8855464068462118993960) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557187741) (lf 74768535633928) (lf 106115557187741) (lf 106115557187741)) (node (lf 13429788191944845590572) (lf 8707800039481580060704) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277145)) (node (node (lf 6912548903) (lf 9372063014101892137072) (lf 6912548903) (lf 6912548903)) (node (lf 811075) (lf 9445777875628221857800) (lf 811075) (lf 811075)) (node (lf 7852564565) (lf 1062952873400959036) (lf 7852564565) (lf 7852564565)) (lf 702645114417414168)))) (node (node (node (node (lf 155655) (lf 1026906486611935260) (lf 155655) (lf 155655)) (node (lf 89464347826477860678582308) (lf 1153019920025387016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14027399367) (lf 1044912086343434252) (lf 14027399367) (lf 14027399367)) (node (lf 8121131113) (lf 9445795929609149972560) (lf 8121131113) (lf 8121131113))) (node (node (lf 1206988890263601156) (lf 8264898033328603856920) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12819243183) (lf 129754385448986) (lf 12819243183) (lf 12819243183)) (node (lf 1567320846489067548) (lf 1044923081459761166) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 141304358969569)) (node (node (lf 3825410057) (lf 8855464061865049227292) (lf 3825410057) (lf 3825410057)) (node (lf 1466535) (lf 1044938479656304700) (lf 1466535) (lf 1466535)) (node (lf 66527500755045) (lf 1062952873400696858) (lf 66527500755045) (lf 66527500755045)) (lf 3522863)) (node (node (lf 88521357631633) (lf 9150666023434607001652) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523358271) (lf 1152996279987683336) (lf 8523358271) (lf 8523358271)) (node (lf 62129722695761) (lf 7674737337554715590692) (lf 62129722695761) (lf 62129722695761)) (lf 3309929))) (node (node (node (lf 106501) (lf 1080956279210246184) (lf 106501) (lf 106501)) (node (lf 8560118005452542083208) (lf 936847138179645452) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436465223) (lf 738667310877016076) (lf 5436465223) (lf 5436465223)) (lf 2072701)) (node (node (lf 9961593105864873598986) (lf 1026930676404617240) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11215908654132681343016) (lf 98417028857888) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510223393) (lf 1062946276330831886) (lf 6510223393) (lf 6510223393)) (lf 3547567)) (node (node (lf 33537319477275) (lf 8412526037910170271784) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622761) (lf 1153030368271532102) (lf 12416622761) (lf 12416622761)) (node (lf 128108608659657) (lf 6493992592248802672672) (lf 128108608659657) (lf 128108608659657)) (lf 3277117)) (node (node (lf 8265006124671490523280) (lf 1117010368754810966) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 70922862567473) (lf 8707601867903835865096) (lf 70922862567473) (lf 70922862567473)) (node (lf 16175145169) (lf 846773493143404592) (lf 16175145169) (lf 16175145169)) (lf 3473779))) (node (node (node (lf 11208302727) (lf 1135009370343440442) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 1153057303689166860) (lf 59927477755949) (lf 59927477755949)) (node (lf 131955422724240) (lf 9445579719443640451084) (lf 131955422724240) (lf 131955422724240)) (lf 140754468897004)) (node (node (lf 936845490254913672) (lf 9298185917435860516888) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8855234388183685070992) (lf 936838890433151012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64328745951333) (lf 1153035862406725646) (lf 64328745951333) (lf 64328745951333)) (lf 3244303)) (node (node (lf 6241624093) (lf 8265096200508301541416) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311931) (lf 630578715562180616) (lf 68723839311931) (lf 68723839311931)) (node (lf 1630370142566047842) (lf 7674692299359418548256) (lf 1630370142566047842) (lf 1630370142566047842)) (lf 3195211)) (node (node (lf 88255274414894044026257412) (lf 9150593984532266614870) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 891787499184635912) (lf 141300197728433) (lf 141300197728433)) (node (lf 1007667) (lf 8707908134668730171440) (lf 1007667) (lf 1007667)) (lf 85771571191836))) (node (node (node (lf 110510650499205) (lf 1080989264559079524) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915728511141) (lf 140749501890574) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510272597) (lf 87963077918734) (lf 6510272597) (lf 6510272597)) (lf 70927023808625)) (node (node (lf 5838725143) (lf 9150359765465805717532) (lf 5838725143) (lf 5838725143)) (node (lf 7852171301) (lf 1112503468981616688) (lf 7852171301) (lf 7852171301)) (node (lf 134706081079461) (lf 891802890870751258) (lf 134706081079461) (lf 134706081079461)) (lf 3490079)) (node (node (lf 10805829783) (lf 8855473075661373751336) (lf 10805829783) (lf 10805829783)) (node (lf 139100906021037) (lf 846751500762988552) (lf 139100906021037) (lf 139100906021037)) (node (lf 139104396091565) (lf 1153009474127757344) (lf 139104396091565) (lf 139104396091565)) (lf 3244381)) (node (node (lf 15503532199) (lf 98415417606152) (lf 15503532199) (lf 15503532199)) (node (lf 14228717700) (lf 738667307118739468) (lf 14228717700) (lf 14228717700)) (node (lf 16712114357) (lf 9445795918614033694780) (lf 16712114357) (lf 16712114357)) (lf 109961364504600)))) (node (node (node (node (lf 548883) (lf 1144000076923781148) (lf 548883) (lf 548883)) (node (lf 128104447402121) (lf 720652909616037900) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 6493974566855176880140) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032761) (lf 9445795942803289505896) (lf 8121032761) (lf 8121032761))) (node (node (lf 95118293049477) (lf 8264916047727113371672) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564847) (lf 1112479278651703328) (lf 1564847) (lf 1564847)) (node (lf 2089185) (lf 846766893925957646) (lf 2089185) (lf 2089185)) (lf 9482770506747171700960)) (node (node (lf 101165808427158) (lf 9298275991627431346204) (lf 101165808427158) (lf 101165808427158)) (node (lf 1368215) (lf 1112518862949941308) (lf 1368215) (lf 1368215)) (node (lf 66527500754985) (lf 1044943972181000218) (lf 66527500754985) (lf 66527500754985)) (lf 3309873)) (node (node (lf 123705863938201) (lf 8412724206189379584058) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228243487) (lf 7305631303900850290696) (lf 4228243487) (lf 4228243487)) (node (lf 62129722499121) (lf 9445624768634053771300) (lf 62129722499121) (lf 62129722499121)) (lf 3195245))) (node (node (node (lf 11074084997) (lf 864785696119324716) (lf 11074084997) (lf 11074084997)) (node (lf 12550791341) (lf 76973800652812) (lf 12550791341) (lf 12550791341)) (node (lf 1513271053890756686) (lf 6936768482219049484300) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926889558125)) (node (node (lf 114908697043081) (lf 7896161310237346398232) (lf 114908697043081) (lf 114908697043081)) (node (lf 11216124835161333661736) (lf 1062937480237834272) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101206689) (lf 103360267517966) (lf 15101206689) (lf 15101206689)) (lf 3227913)) (node (node (lf 6241361947) (lf 8412553059507934543912) (lf 6241361947) (lf 6241361947)) (node (lf 12953526425) (lf 1062963873282097232) (lf 12953526425) (lf 12953526425)) (node (lf 132506789388457) (lf 738678305993293856) (lf 132506789388457) (lf 132506789388457)) (lf 3408193)) (node (node (lf 1368227) (lf 1035953272043389028) (lf 1368227) (lf 1368227)) (node (lf 70922862469153) (lf 7674638242969750470664) (lf 70922862469153) (lf 70922862469153)) (node (lf 16174948529) (lf 7674737344151785357360) (lf 16174948529) (lf 16174948529)) (lf 3449251))) (node (node (node (lf 891803995751907463) (lf 1135012668878323776) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 59926403915789) (lf 98417296834574) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 8707754992490189996044) (lf 1744981) (lf 1744981)) (lf 139104597409980)) (node (node (lf 679955) (lf 9372026936926361485336) (lf 679955) (lf 679955)) (node (lf 434227) (lf 135800692637732) (lf 434227) (lf 434227)) (node (lf 130307766132963) (lf 1062977062656868366) (lf 130307766132963) (lf 130307766132963)) (lf 3178773)) (node (node (lf 12617777309) (lf 8412679160297501147176) (lf 12617777309) (lf 12617777309)) (node (lf 68723839311925) (lf 6493884492663606050824) (lf 68723839311925) (lf 68723839311925)) (node (lf 68726792478821) (lf 9445579730438756728864) (lf 68726792478821) (lf 68726792478821)) (lf 3244369)) (node (node (lf 125906229469349) (lf 9298240000213807661152) (lf 125906229469349) (lf 125906229469349)) (node (lf 7121298999747529801888) (lf 936823495458422792) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2007219) (lf 8560181066288524214332) (lf 2007219) (lf 2007219)) (lf 125353990062147))) (node (node (node (lf 110512261243017) (lf 1135039057157390448) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812916909) (lf 135800423710746) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510272537) (lf 108856348983310) (lf 6510272537) (lf 6510272537)) (lf 70926889590849)) (node (node (lf 14429659287) (lf 9297969746852769595420) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 135801497944112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1892455) (lf 1062939679260966938) (lf 1892455) (lf 1892455)) (lf 3277089)) (node (node (lf 35736342749213) (lf 7084360466799689891884) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472877) (lf 1044909887320080392) (lf 139101174472877) (lf 139101174472877)) (node (lf 131957302001836) (lf 6936768495413189017636) (lf 131957302001836) (lf 131957302001836)) (lf 3318163)) (node (node (lf 26940786663461) (lf 806232303356608520) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 936825693675831308) (lf 1630279) (lf 1630279)) (node (lf 16443547861) (lf 9445669823322025230406) (lf 16443547861) (lf 16443547861)) (lf 1080947483117223960)))) (node (node (node (node (lf 1335429) (lf 837761899331797032) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 806234502648332300) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012041) (lf 720652912367501324) (lf 15638012041) (lf 15638012041)) (lf 9445854497302812360888)) (node (node (lf 94568470151309) (lf 8855274908481676066840) (lf 94568470151309) (lf 94568470151309)) (node (lf 62125695688749) (lf 1112485875721568288) (lf 62125695688749) (lf 62125695688749)) (node (lf 1843297) (lf 1044925280483049486) (lf 1843297) (lf 1843297)) (lf 9482770504547611443392)) (node (node (lf 17044376608787) (lf 7084324435803647606824) (lf 17044376608787) (lf 17044376608787)) (node (lf 4362543157) (lf 1153057306910392380) (lf 4362543157) (lf 4362543157)) (node (lf 66528037642281) (lf 1062963868517138458) (lf 66528037642281) (lf 66528037642281)) (lf 3424567)) (node (node (lf 106113677861009) (lf 9150666030031676768320) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819325087) (lf 8707583853505326350344) (lf 12819325087) (lf 12819325087)) (node (lf 70926083956785) (lf 9445669804630327558180) (lf 70926083956785) (lf 70926083956785)) (lf 3342701))) (node (node (node (lf 1351813) (lf 1135001673762045996) (lf 1351813) (lf 1351813)) (node (lf 12483674284) (lf 1044912087350706188) (lf 12483674284) (lf 12483674284)) (node (lf 1513271053890756686) (lf 8560081960708442816524) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926889361469)) (node (node (lf 97317584773257) (lf 9298113859841822457880) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751766697) (lf 792723697793630244) (lf 106114751766697) (lf 106114751766697)) (node (lf 6913040483) (lf 936857579513495566) (lf 6913040483) (lf 6913040483)) (lf 3178765)) (node (node (lf 2214830093) (lf 954873083440300072) (lf 2214830093) (lf 2214830093)) (node (lf 16711622809) (lf 127555362160732) (lf 16711622809) (lf 16711622809)) (node (lf 132506789159081) (lf 6936768493214165762080) (lf 132506789159081) (lf 132506789159081)) (lf 3522881)) (node (node (lf 29139809902627) (lf 1117019164847833190) (lf 29139809902627) (lf 29139809902627)) (node (lf 96718788228421268019740704) (lf 9445525674049088651272) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 141303419347153) (lf 9445624775231123537968) (lf 141303419347153) (lf 141303419347153)) (lf 3391869))) (node (node (node (lf 1188963496369373188) (lf 138551888052348) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879686285) (lf 108863664209934) (lf 11879686285) (lf 11879686285)) (node (lf 761941) (lf 8707800028486463782924) (lf 761941) (lf 761941)) (lf 2105599)) (node (node (lf 5704687641) (lf 8412471988117571960860) (lf 5704687641) (lf 5704687641)) (node (lf 1482931) (lf 1112516662316040228) (lf 1482931) (lf 1482931)) (node (lf 130307497681061) (lf 846764694902669338) (lf 130307497681061) (lf 130307497681061)) (lf 3326229)) (node (node (lf 1302559) (lf 8855446054063609479208) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 630578720796672008) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 68727060930605) (lf 8707755003485306273824) (lf 68727060930605) (lf 68727060930605)) (lf 3195219)) (node (node (lf 8412526037914533249156) (lf 9150666049822886068324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933327044768) (lf 1044909887320719368) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121131109) (lf 8560226102284798001212) (lf 8121131109) (lf 8121131109)) (lf 1080950779504255006))) (node (node (node (lf 7379454317793297612932) (lf 6198808653873847435288) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 135802974158874) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120868889) (lf 129749620047886) (lf 8120868889) (lf 8120868889)) (lf 70926621089857)) (node (node (lf 14429642887) (lf 8855301932278463594524) (lf 14429642887) (lf 14429642887)) (node (lf 417831) (lf 1153018270220443696) (lf 417831) (lf 417831)) (node (lf 15638257891) (lf 96763197653018) (lf 15638257891) (lf 15638257891)) (lf 3227941)) (node (node (lf 35736342732825) (lf 1080973873275338796) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905906333) (lf 738665108095582216) (lf 139100905906333) (lf 139100905906333)) (node (lf 17114652847) (lf 8560081973902582349860) (lf 17114652847) (lf 17114652847)) (lf 3539301)) (node (node (lf 26940786647049) (lf 846775145363636232) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 1152998479010840588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1040503) (lf 8707908146763358076998) (lf 1040503) (lf 1040503)) (lf 774704907478728732))))) (node (node (node (node (node (lf 155653) (lf 954848892573876252) (lf 155653) (lf 155653)) (node (lf 31339370061833) (lf 1044933528968298504) (lf 31339370061833) (lf 31339370061833)) (node (lf 126457260597382) (lf 891789696731136012) (lf 126457260597382) (lf 126457260597382)) (node (lf 2023655) (lf 1153035862406824016) (lf 2023655) (lf 2023655))) (node (node (lf 221195) (lf 8855148807692109463576) (lf 221195) (lf 221195)) (node (lf 34637904994319) (lf 12013240346) (lf 34637904994319) (lf 34637904994319)) (node (lf 68725987057749) (lf 891800691847462926) (lf 68725987057749) (lf 68725987057749)) (lf 116061638510494949099438144)) (node (node (lf 270361) (lf 8855392004271011168284) (lf 270361) (lf 270361)) (node (lf 1515671) (lf 936852084572684348) (lf 1515671) (lf 1515671)) (node (lf 9076843046387410583718) (lf 936852081955274778) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375401)) (node (node (lf 10625756967207516225560) (lf 9298239971626505338924) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592315) (lf 74772964917256) (lf 4362592315) (lf 4362592315)) (node (lf 17047535790) (lf 8560136017098110894116) (lf 17047535790) (lf 17047535790)) (lf 3178857))) (node (node (node (lf 872488965) (lf 1008898685172187176) (lf 872488965) (lf 872488965)) (node (lf 6789194545579406164104) (lf 1112485874379390988) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 647179) (lf 6936714439023520940044) (lf 647179) (lf 647179)) (lf 8389615675)) (node (node (lf 9961448981879698046982) (lf 954873082366558232) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62125695672361) (lf 1112497970349654048) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332555735073) (lf 936845484885409806) (lf 53332555735073) (lf 53332555735073)) (lf 3260675)) (node (node (lf 1286173) (lf 8855211866882985787432) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 1112516664597741638) (lf 3825541145) (lf 3825541145)) (node (lf 13282196226605860044840) (lf 1062977062656868378) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3522875)) (node (node (lf 8265006124671624773784) (lf 9372081002112122585152) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738356260913) (lf 7674584199774221926408) (lf 35738356260913) (lf 35738356260913)) (node (lf 16175177937) (lf 9445777891021384646692) (lf 16175177937) (lf 16175177937)) (lf 3359091))) (node (node (node (lf 2617368583) (lf 1135006071808557108) (lf 2617368583) (lf 2617368583)) (node (lf 26941055082509) (lf 1112518859728715788) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 846753701934104588) (lf 132506252353681) (lf 132506252353681)) (lf 141304224719085)) (node (node (lf 936836693155217544) (lf 9150593950447406153752) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 132504104607913) (lf 1112497970618089508) (lf 132504104607913) (lf 132504104607913)) (node (lf 15504007331) (lf 114355383959566) (lf 15504007331) (lf 15504007331)) (lf 3326221)) (node (node (lf 51131384602653) (lf 1117002670025932840) (lf 51131384602653) (lf 51131384602653)) (node (lf 104466222637234) (lf 140754065293404) (lf 104466222637234) (lf 104466222637234)) (node (lf 9150666052578913616040) (lf 8707655924293503942688) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260743)) (node (node (lf 88255274414894044227608610) (lf 9150548947436481200212) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197744801) (lf 8707709954294892953608) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506789224625) (lf 1044931877553274928) (lf 132506789224625) (lf 132506789224625)) (lf 3178881))) (node (node (node (lf 92919001325703) (lf 1080987065535823968) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992653) (lf 16576643086) (lf 12684992653) (lf 12684992653)) (node (lf 5839052823) (lf 8707908114877520871436) (lf 5839052823) (lf 5839052823)) (lf 70927023841401)) (node (node (lf 10182981059645553180676) (lf 8412490002516081475612) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 4094107701) (lf 1112492473865175088) (lf 4094107701) (lf 4094107701)) (node (lf 16443580645) (lf 1062937480237678618) (lf 16443580645) (lf 16443580645)) (lf 3293467)) (node (node (lf 34636696870927) (lf 9150611973642008690728) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399665309) (lf 720650709317566472) (lf 103916399665309) (lf 103916399665309)) (node (lf 13429788193594314358828) (lf 9445669802431304302624) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342681)) (node (node (lf 6912598055) (lf 9372081028500401651824) (lf 6912598055) (lf 6912598055)) (node (lf 15369674953) (lf 9445795890026731372552) (lf 15369674953) (lf 15369674953)) (node (lf 16980582645) (lf 1153024867290546236) (lf 16980582645) (lf 16980582645)) (lf 756688309945958424)))) (node (node (node (node (lf 286727) (lf 1080949682140479516) (lf 286727) (lf 286727)) (node (lf 89464347826477860678582280) (lf 98415686041612) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15638012103) (lf 1062926485121351692) (lf 15638012103) (lf 15638012103)) (node (lf 8658034793) (lf 1062977062656868444) (lf 8658034793) (lf 8658034793))) (node (node (lf 1206988891270258698) (lf 8855193843688383250456) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1450159) (lf 135805524607002) (lf 1450159) (lf 1450159)) (node (lf 1567320846287667228) (lf 1062937480237678606) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 141304224751841)) (node (node (lf 88520954929289) (lf 9150611967044938924060) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466519) (lf 1062952873400696883) (lf 1466519) (lf 1466519)) (node (lf 57731273498665) (lf 1153024867290284058) (lf 57731273498665) (lf 57731273498665)) (lf 3178801)) (node (node (lf 106113677910161) (lf 9298239976024551850036) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228341807) (lf 6051252706886319079432) (lf 4228341807) (lf 4228341807)) (node (lf 62129722695729) (lf 891802892347424804) (lf 62129722695729) (lf 62129722695729)) (lf 3441003))) (node (node (node (lf 2483134469) (lf 1116985076229275688) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034123400) (lf 1112503466565697548) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465167) (lf 8560027917512914272268) (lf 5436465167) (lf 5436465167)) (lf 70926889607277)) (node (node (lf 81605370723245044522893318) (lf 1080973871933161496) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11216124826914795126824) (lf 135800424202272) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8657838113) (lf 1153018270220419086) (lf 8657838113) (lf 8657838113)) (lf 3383707)) (node (node (lf 51129505521691) (lf 9297969753449839362088) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622745) (lf 114361222529104) (lf 12416622745) (lf 12416622745)) (node (lf 136904835915977) (lf 6936714450018637217824) (lf 136904835915977) (lf 136904835915977)) (lf 3309885)) (node (node (lf 1335331) (lf 1080987069293920352) (lf 1335331) (lf 1335331)) (node (lf 70922862567457) (lf 9445471630853560107016) (lf 70922862567457) (lf 70922862567457)) (node (lf 16175145137) (lf 8560136023695180660784) (lf 16175145137) (lf 16175145137)) (lf 3539315))) (node (node (node (lf 13355786375) (lf 109964048859200) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 16576102414) (lf 59926672416781) (lf 59926672416781)) (node (lf 131956429430928) (lf 7674737324360576057356) (lf 131956429430928) (lf 131956429430928)) (lf 1153060609204256956)) (node (node (lf 7674638256168252833928) (lf 8855473066865280729112) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8855301943827497320592) (lf 1112503468176310308) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 59930430971941) (lf 127550328897550) (lf 59930430971941) (lf 59930430971941)) (lf 3260687)) (node (node (lf 51131384569869) (lf 9150539916047970631720) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 630578716367486984) (lf 33539064504349) (lf 33539064504349)) (node (lf 1941613) (lf 846764697050382368) (lf 1941613) (lf 1941613)) (lf 3342667)) (node (node (lf 88255274414894044227608580) (lf 9150666042126304673878) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197728417) (lf 8560181037701221892104) (lf 141300197728417) (lf 141300197728417)) (node (lf 111830139851395718072385586) (lf 9445795912016963928112) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 92368640958504))) (node (node (node (lf 92919001325701) (lf 1135032460087623780) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390243469) (lf 87964353036314) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120885333) (lf 90162369609742) (lf 8120885333) (lf 8120885333)) (lf 70927023808577)) (node (node (lf 10268893331) (lf 9297933718055750565916) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447589) (lf 96763197677616) (lf 103916265447589) (lf 103916265447589)) (node (lf 15906676901) (lf 936838887815544858) (lf 15906676901) (lf 15906676901)) (lf 3178785)) (node (node (lf 12819112095) (lf 9150620980841263448104) (lf 12819112095) (lf 12819112095)) (node (lf 139100906021021) (lf 891787497707782152) (lf 139100906021021) (lf 139100906021021)) (node (lf 139104127590573) (lf 8707908125872637149216) (lf 139104127590573) (lf 139104127590573)) (lf 3277149)) (node (node (lf 15503515811) (lf 74770213453832) (lf 15503515811) (lf 15503515811)) (node (lf 15302459524) (lf 792710503452491788) (lf 15302459524) (lf 15302459524)) (node (lf 16980549861) (lf 936857580318883910) (lf 16980549861) (lf 16980549861)) (lf 954846693550620696)))) (node (node (node (node (lf 548899) (lf 1008893187614048286) (lf 548899) (lf 548899)) (node (lf 97318121808009) (lf 806232303625043980) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 6936696424625011425292) (lf 128106595147913) (lf 128106595147913)) (lf 113643749955258445950943288)) (node (node (lf 774704907479523460) (lf 8855211858086892765208) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1450033) (lf 792721498770374688) (lf 1450033) (lf 1450033)) (node (lf 17114603735) (lf 891802890870751246) (lf 17114603735) (lf 17114603735)) (lf 9482770506747171700928)) (node (node (lf 101165338640520) (lf 1135017067864358942) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023591) (lf 1153024867290284083) (lf 2023591) (lf 2023591)) (node (lf 66528037642341) (lf 1062958370958917658) (lf 66528037642341) (lf 66528037642341)) (lf 3326257)) (node (node (lf 106113677893777) (lf 1117002671636545600) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575611) (lf 7674566185375712411656) (lf 12953575611) (lf 12953575611)) (node (lf 70926084153425) (lf 936838888621211684) (lf 70926084153425) (lf 70926084153425)) (lf 3244397))) (node (node (node (lf 1122437) (lf 109962706681900) (lf 1122437) (lf 1122437)) (node (lf 12550774947) (lf 135799082024972) (lf 12550774947) (lf 12550774947)) (node (lf 184724396580942) (lf 7305703363693911605260) (lf 184724396580942) (lf 184724396580942)) (lf 70926889558109)) (node (node (lf 97317584773261) (lf 8265096191712208519192) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318524526737) (lf 1062947929088426016) (lf 97318524526737) (lf 97318524526737)) (node (lf 17248821409) (lf 1044938474622779406) (lf 17248821409) (lf 17248821409)) (lf 3260681)) (node (node (lf 33537051025421) (lf 8412580081105698816040) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711688377) (lf 1112518864292118608) (lf 16711688377) (lf 16711688377)) (node (lf 136904835899593) (lf 8560027928508030550048) (lf 136904835899593) (lf 136904835899593)) (lf 3440961)) (node (node (lf 1859747) (lf 1080989268317175908) (lf 1859747) (lf 1859747)) (node (lf 96718788228421268288241712) (lf 792708307382304776) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141303419347177) (lf 891809489417191472) (lf 141303419347177) (lf 141303419347177)) (lf 3187075))) (node (node (node (lf 1122313) (lf 123158725263456) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 98418102239246) (lf 59927477723149) (lf 59927477723149)) (node (lf 696403) (lf 9445624755439914237964) (lf 696403) (lf 696403)) (lf 2089087)) (node (node (lf 11946606739) (lf 7084306414808068325404) (lf 11946606739) (lf 11946606739)) (node (lf 483379) (lf 1044925280483172388) (lf 483379) (lf 483379)) (node (lf 15638241507) (lf 1153051255569743886) (lf 15638241507) (lf 15638241507)) (lf 3195157)) (node (node (lf 103364831715468) (lf 8855401018067335692328) (lf 103364831715468) (lf 103364831715468)) (node (lf 68723839311901) (lf 6936606350433440595976) (lf 68723839311901) (lf 68723839311901)) (node (lf 68726792478765) (lf 7674737335355692335136) (lf 68726792478765) (lf 68726792478765)) (lf 3260753)) (node (node (lf 6641602578041397330052) (lf 9298276029010826690656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933595545776) (lf 8560226073697495678984) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859763) (lf 8707755018878469062716) (lf 1859763) (lf 1859763)) (lf 138548129792067))) (node (node (node (lf 6198790635083801870468) (lf 1144046256412147824) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 135800692178970) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120885273) (lf 114354578210830) (lf 8120885273) (lf 8120885273)) (lf 70926889525313)) (node (node (lf 10671546515) (lf 7084387479601361141788) (lf 10671546515) (lf 10671546515)) (node (lf 1098981675520925874) (lf 1044933531652653104) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 57731273482311) (lf 846773490995822618) (lf 57731273482311) (lf 57731273482311)) (lf 3326241)) (node (node (lf 53328528793629) (lf 8265006130714777223212) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472861) (lf 1062924286097997832) (lf 139101174472861) (lf 139101174472861)) (node (lf 138554573168812) (lf 7305703376888051138596) (lf 138554573168812) (lf 138554573168812)) (lf 3514795)) (node (node (lf 22542605918217) (lf 1112477078017802248) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504854511682) (lf 76971988074508) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547829) (lf 1044943972181180486) (lf 16443547829) (lf 16443547829)) (lf 1116976280136253464)))) (node (node (node (node (lf 1335431) (lf 864783497096069160) (lf 1335431) (lf 1335431)) (node (lf 101716705222793) (lf 738667312688955404) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035209) (lf 8560009903114404757516) (lf 128107132035209) (lf 128107132035209)) (lf 1153058410315284664)) (node (node (lf 94568470126724) (lf 900825488791437336) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737416622121) (lf 846775146974248992) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510321745) (lf 1062939679260966926) (lf 6510321745) (lf 6510321745)) (lf 9482761497348356702400)) (node (node (lf 32437673631771) (lf 900814494748737576) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 936857586157355078) (lf 8120639541) (lf 8120639541)) (node (lf 13282196226605860044900) (lf 1153035862406725658) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473719)) (node (node (lf 123705863905425) (lf 9298239982621621616704) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325179) (lf 9445453616455050592264) (lf 17114325179) (lf 17114325179)) (node (lf 13577380161132188794928) (lf 1044925280483508260) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3285391))) (node (node (node (lf 1105927) (lf 1135002773273673774) (lf 1105927) (lf 1105927)) (node (lf 12483657890) (lf 1112516660705427468) (lf 12483657890) (lf 12483657890)) (node (lf 184725470445649) (lf 8707655913298387664908) (lf 184725470445649) (lf 184725470445649)) (lf 68727329366109)) (node (node (lf 114909770817673) (lf 8265105198911463276568) (lf 114909770817673) (lf 114909770817673)) (node (lf 97318390276241) (lf 806241101328810020) (lf 97318390276241) (lf 97318390276241)) (node (lf 7181475939) (lf 108857825738766) (lf 7181475939) (lf 7181475939)) (lf 3195149)) (node (node (lf 4093911069) (lf 1008916278968844328) (lf 4093911069) (lf 4093911069)) (node (lf 9150449853405299277976) (lf 135805256138844) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 136904835670185) (lf 7305703374689027883040) (lf 136904835670185) (lf 136904835670185)) (lf 3547567)) (node (node (lf 55528894275619) (lf 1117024662405972080) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421873) (lf 7305757404690416893960) (lf 106115691421873) (lf 106115691421873)) (node (lf 141303419347121) (lf 936845485690978352) (lf 141303419347121) (lf 141303419347121)) (lf 3416479))) (node (node (node (lf 1188972292462395396) (lf 1135023663994601556) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15906250925) (lf 114354578415630) (lf 15906250925) (lf 15906250925)) (node (lf 7852499029) (lf 9445669791436188024844) (lf 7852499029) (lf 7852499029)) (lf 17249067199)) (node (node (lf 10182836931263069306884) (lf 8855193845887406506012) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1532083) (lf 1062947929356861476) (lf 1532083) (lf 1532083)) (node (lf 15369789605) (lf 891800691847462938) (lf 15369789605) (lf 15369789605)) (lf 3162395)) (node (node (lf 18144022454287) (lf 9150593959243499175976) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714816837451367415836) (lf 8559919828922833928200) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68726792429613) (lf 9445624766435030515744) (lf 68726792429613) (lf 68726792429613)) (lf 3227987)) (node (node (lf 8412526040113556504708) (lf 9298240002412830916708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602263833815416992) (lf 1062924286098636808) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121131061) (lf 8707800054874742849596) (lf 8121131061) (lf 8121131061)) (lf 864783491928686632))) (node (node (node (lf 7379454317793767399558) (lf 7084252369413516525592) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812884109) (lf 114354578415642) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120967193) (lf 140746078502926) (lf 8120967193) (lf 8120967193)) (lf 70926620958785)) (node (node (lf 7895918115861830975622) (lf 9150449837458353291292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 1153018270221000752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 128108608643271) (lf 1044931877552914458) (lf 128108608643271) (lf 128108608643271)) (lf 3260709)) (node (node (lf 53330676293661) (lf 1117002670294368300) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084401006900703232156) (lf 792708304429334536) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 17047617766) (lf 8707655926492527198244) (lf 17047617766) (lf 17047617766)) (lf 3408231)) (node (node (lf 57727649128485) (lf 891811141637423112) (lf 57727649128485) (lf 57727649128485)) (node (lf 127008023060679) (lf 720652908340920332) (lf 127008023060679) (lf 127008023060679)) (node (lf 974951) (lf 9445777909713082318918) (lf 974951) (lf 974951)) (lf 810733704497758236))))) (node (node (node (node (node (lf 286725) (lf 963856091828633628) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 1112516660436992008) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035945575462789254) (lf 936825693675929612) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2023639) (lf 8707908152260916215888) (lf 2023639) (lf 2023639))) (node (node (lf 1155085) (lf 6346436649659320827928) (lf 1155085) (lf 1155085)) (node (lf 1360121175547961382) (lf 16576643098) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1567320846489067604) (lf 936836688792256526) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 116061638501487749844697152)) (node (node (lf 204809) (lf 8855446047466539712540) (lf 204809) (lf 204809)) (node (lf 2023609) (lf 1112503469786923068) (lf 2023609) (lf 2023609)) (node (lf 1908841) (lf 103360267517978) (lf 1908841) (lf 1908841)) (lf 3440943)) (node (node (lf 10625756967207516209176) (lf 1080973873812209716) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592303) (lf 1044909887320178696) (lf 4362592303) (lf 4362592303)) (node (lf 1974385) (lf 8707709969688055742500) (lf 1974385) (lf 1974385)) (lf 3211625))) (node (node (node (lf 73733) (lf 1026913083681701928) (lf 73733) (lf 73733)) (node (lf 8560118009301034123428) (lf 846775145632071692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876611) (lf 7305649320498383061004) (lf 876611) (lf 876611)) (lf 8523833403)) (node (node (lf 9961593097067773902854) (lf 963880281621315608) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62126769446957) (lf 936847139521822752) (lf 62126769446957) (lf 62126769446957)) (node (lf 70925010313249) (lf 96763197653006) (lf 70925010313249) (lf 70925010313249)) (lf 3318163)) (node (node (lf 2214830107) (lf 7084360464600666636328) (lf 2214830107) (lf 2214830107)) (node (lf 8120639513) (lf 1062958375723958342) (lf 8120639513) (lf 8120639513)) (node (lf 13282196226605860028456) (lf 1153049056546455578) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3195197)) (node (node (lf 8265006124671624773776) (lf 1080980472224153684) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 70922862567481) (lf 738665111853760520) (lf 70922862567481) (lf 70922862567481)) (node (lf 16175177905) (lf 7305757426680649449520) (lf 16175177905) (lf 16175177905)) (lf 3391859))) (node (node (node (lf 4764852231) (lf 864793392700719162) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416805) (lf 1152998479011143692) (lf 59926672416805) (lf 59926672416805)) (node (lf 131956429430984) (lf 8560136003903971360780) (lf 131956429430984) (lf 131956429430984)) (lf 141304224719037)) (node (node (lf 936845489248239752) (lf 9298167903037351002136) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7084346957107568115856) (lf 936838887815667748) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 126459139874978) (lf 1044949469739221006) (lf 126459139874978) (lf 126459139874978)) (lf 3162383)) (node (node (lf 4093878285) (lf 1135017068535447592) (lf 4093878285) (lf 4093878285)) (node (lf 1548349) (lf 1062977067421630568) (lf 1548349) (lf 1548349)) (node (lf 7315742819) (lf 9445525687243228184608) (lf 7315742819) (lf 7315742819)) (lf 3342663)) (node (node (lf 88255274378863047984037892) (lf 9150593983432754987092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557171361) (lf 9445579717244617195528) (lf 106115557171361) (lf 106115557171361)) (node (lf 141303419117745) (lf 1062946276331192368) (lf 141303419117745) (lf 141303419117745)) (lf 3277185))) (node (node (node (lf 110511187370119) (lf 1117015862554853472) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906349229) (lf 127555362160654) (lf 15906349229) (lf 15906349229)) (node (lf 14430036119) (lf 9445777877827245113356) (lf 14430036119) (lf 14430036119)) (lf 70927023841393)) (node (node (lf 2080579607) (lf 8486276978811053899804) (lf 2080579607) (lf 2080579607)) (node (lf 3825639461) (lf 891811144321777712) (lf 3825639461) (lf 3825639461)) (node (lf 15638241445) (lf 1153009474127265818) (lf 15638241445) (lf 15638241445)) (lf 3326235)) (node (node (lf 10551816850933027127318) (lf 9298185926231953539112) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 139100906021045) (lf 738665108095483912) (lf 139100906021045) (lf 139100906021045)) (node (lf 139104396091621) (lf 1044923081460252704) (lf 139104396091621) (lf 139104396091621)) (lf 3178845)) (node (node (lf 88859811084653856798556166) (lf 9372081032898448162936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369576581) (lf 76967558889484) (lf 15369576581) (lf 15369576581)) (node (lf 16712114405) (lf 8707908141265799938108) (lf 16712114405) (lf 16712114405)) (lf 774702708455473176)))) (node (node (node (node (lf 548871) (lf 1116978479159509020) (lf 548871) (lf 548871)) (node (lf 97318121824393) (lf 135799081385996) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512009) (lf 1152998479010938892) (lf 13490512009) (lf 13490512009)) (node (lf 70926621024313) (lf 1153049056546455644) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 9887652997285959254020) (lf 7084324427007554584600) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819243183) (lf 738678303241830432) (lf 12819243183) (lf 12819243183)) (node (lf 12839492374438441811996) (lf 1153009474127265806) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224686273)) (node (node (lf 101715631349897) (lf 9150666010240467468316) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564839) (lf 1062952878165819452) (lf 1564839) (lf 1564839)) (node (lf 66528037642343) (lf 936857579513495578) (lf 66528037642343) (lf 66528037642343)) (lf 3211569)) (node (node (lf 88521223381137) (lf 1008916280176803898) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228341791) (lf 6493974564656153624584) (lf 4228341791) (lf 4228341791)) (node (lf 70926084186193) (lf 8560181053094384680996) (lf 70926084186193) (lf 70926084186193)) (lf 3539307))) (node (node (node (lf 303109) (lf 1134999474738790440) (lf 303109) (lf 303109)) (node (lf 8560118009301034107016) (lf 76971988377612) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302181903) (lf 8707601870102859120652) (lf 5302181903) (lf 5302181903)) (lf 70926889607261)) (node (node (lf 88520417976457) (lf 1117002668952191000) (lf 88520417976457) (lf 88520417976457)) (node (lf 11216124835161333678124) (lf 1044923081459916832) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 70925010214945) (lf 891816085010481166) (lf 70925010214945) (lf 70925010214945)) (lf 3178761)) (node (node (lf 1946378253) (lf 7084387486198430908456) (lf 1946378253) (lf 1946378253)) (node (lf 16711622837) (lf 135803645427792) (lf 16711622837) (lf 16711622837)) (node (lf 136905372803301) (lf 7305649331493499338784) (lf 136905372803301) (lf 136905372803301)) (lf 3350935)) (node (node (lf 2617548835) (lf 1117015866312949856) (lf 2617548835) (lf 2617548835)) (node (lf 70922862534705) (lf 6936768480020026228744) (lf 70922862534705) (lf 70922862534705)) (node (lf 17248952529) (lf 8707709976285125509168) (lf 17248952529) (lf 17248952529)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 1008911879311720512) (lf 13355901063) (lf 13355901063)) (node (lf 33538124849165) (lf 98417028366350) (lf 33538124849165) (lf 33538124849165)) (node (lf 1080987069898621072) (lf 891789698207891468) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 140754468896956)) (node (node (lf 188435) (lf 9150666008041444212760) (lf 188435) (lf 188435)) (node (lf 8855301943827497287824) (lf 90166127910948) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 13134604255219359170596) (lf 129749620588558) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3293455)) (node (node (lf 103914654638221) (lf 9298113868637915480104) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 5903588682303826657288) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129722712165) (lf 8560136014899087638560) (lf 62129722712165) (lf 62129722712165)) (lf 3178833)) (node (node (lf 95119098552483) (lf 9150612004428334268512) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197695649) (lf 8707754990291166740488) (lf 141300197695649) (lf 141300197695649)) (node (lf 2023669) (lf 7674737350748855124028) (lf 2023669) (lf 2023669)) (lf 94567664214060))) (node (node (node (lf 110511187370117) (lf 1080990364070707302) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 98417028366362) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167513) (lf 96760244682766) (lf 5839167513) (lf 5839167513)) (lf 70927023743041)) (node (node (lf 10671562903) (lf 6862999529118679597084) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460773) (lf 98418102599728) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443547813) (lf 90166127788058) (lf 16443547813) (lf 16443547813)) (lf 3211553)) (node (node (lf 1318945) (lf 9150666016837537234984) (lf 1318945) (lf 1318945)) (node (lf 106115557138605) (lf 936823494652575752) (lf 106115557138605) (lf 106115557138605)) (node (lf 138554573168868) (lf 9445777888822361391136) (lf 138554573168868) (lf 138554573168868)) (lf 3293533)) (node (node (lf 15503581351) (lf 74774776856584) (lf 15503581351) (lf 15503581351)) (node (lf 125358554284164) (lf 846753699786244108) (lf 125358554284164) (lf 125358554284164)) (node (lf 16980549845) (lf 8560226107782356140102) (lf 16980549845) (lf 16980549845)) (lf 1008889889079164952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774711504548495400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 720652914179440652) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638077641) (lf 7305631306099873546252) (lf 15638077641) (lf 15638077641)) (lf 141303956185273)) (node (node (lf 85771571798148) (lf 8264925054926368129048) (lf 85771571798148) (lf 85771571798148)) (node (lf 26941189365801) (lf 806241101060374560) (lf 26941189365801) (lf 26941189365801)) (node (lf 2089175) (lf 936838887815544846) (lf 2089175) (lf 2089175)) (lf 9482770506747171569856)) (node (node (lf 828750302635278472) (lf 9298239963929923944478) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361316282518) (lf 1153024870713393212) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 62129454227497) (lf 114355383959578) (lf 62129454227497) (lf 62129454227497)) (lf 3359031)) (node (node (lf 123705863938193) (lf 1135017070146060352) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575599) (lf 720650713344245768) (lf 12953575599) (lf 12953575599)) (node (lf 70926084153393) (lf 8560226089090658467876) (lf 70926084153393) (lf 70926084153393)) (lf 3260781))) (node (node (node (lf 11074117765) (lf 1008900884195442732) (lf 11074117765) (lf 11074117765)) (node (lf 102266259734690) (lf 1044912086343639052) (lf 102266259734690) (lf 102266259734690)) (node (lf 184725470322766) (lf 7674638245168773726220) (lf 184725470322766) (lf 184725470322766)) (lf 70926889492573)) (node (node (lf 114909770817677) (lf 8855392002071987912728) (lf 114909770817677) (lf 114909770817677)) (node (lf 97318524493969) (lf 1062937480976498720) (lf 97318524493969) (lf 97318524493969)) (node (lf 141302345375905) (lf 1062952873400696846) (lf 141302345375905) (lf 141302345375905)) (lf 3293449)) (node (node (lf 51129237069837) (lf 8855301938875533361192) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416524441) (lf 1153035865829670992) (lf 12416524441) (lf 12416524441)) (node (lf 136904835899561) (lf 8707601881097975398432) (lf 136904835899561) (lf 136904835899561)) (lf 3473729)) (node (node (lf 1351717) (lf 1117018065336205412) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241696) (lf 8560081958509419560968) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132507057856721) (lf 8560181059691454447664) (lf 132507057856721) (lf 132507057856721)) (lf 3219847))) (node (node (node (lf 22541666164743) (lf 131954818285680) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879686309) (lf 135801497583630) (lf 11879686309) (lf 11879686309)) (node (lf 6241820755) (lf 936825694481678348) (lf 6241820755) (lf 6241820755)) (lf 14093889002893577470014)) (node (node (lf 3556974611) (lf 7822176177757792567324) (lf 3556974611) (lf 3556974611)) (node (lf 417827) (lf 1044933530847346724) (lf 417827) (lf 417827)) (node (lf 128108474425509) (lf 738678302235164698) (lf 128108474425509) (lf 128108474425509)) (lf 3227925)) (node (node (lf 12617752716) (lf 9150548923247225389096) (lf 12617752716) (lf 12617752716)) (node (lf 95509714830349899919687724) (lf 7305541231908302716936) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 68727060930661) (lf 891800693324169248) (lf 68727060930661) (lf 68727060930661)) (lf 3293521)) (node (node (lf 8412526040113757855906) (lf 8855473108646722584676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933595545760) (lf 8707800026287440527368) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135256306630834) (lf 9445624781828193304636) (lf 135256306630834) (lf 135256306630834)) (lf 774702703288090648))) (node (node (node (lf 7379382255801213173892) (lf 1135043455203901560) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 135801497583642) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120967253) (lf 6174228494) (lf 8120967253) (lf 8120967253)) (lf 70926889394241)) (node (node (lf 14429642899) (lf 9297996768450533867548) (lf 14429642899) (lf 14429642899)) (node (lf 1098979476296319140) (lf 1062947930162167856) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 57731273252903) (lf 891809487940616218) (lf 57731273252903) (lf 57731273252903)) (lf 3178789)) (node (node (lf 53328528793625) (lf 9298023798844391161900) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905971885) (lf 1152996279987585032) (lf 139100905971885) (lf 139100905971885)) (node (lf 138554371768492) (lf 7674638258362913259556) (lf 138554371768492) (lf 138554371768492)) (lf 3375461)) (node (node (lf 26940786663433) (lf 806234502379896840) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027664488512300269574) (lf 1044912086343335948) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443416757) (lf 1062958370959097926) (lf 16443416757) (lf 16443416757)) (lf 1134990678645768216)))) (node (node (node (node (lf 1335443) (lf 109962438246440) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 792710503654096908) (lf 128105521225897) (lf 128105521225897)) (node (lf 1044949476249747592) (lf 8707583855704349605900) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1121531563521933496)) (node (node (lf 25840603750407) (lf 8265006119719660945432) (lf 25840603750407) (lf 25840603750407)) (node (lf 62125695688745) (lf 1112492472791433248) (lf 62125695688745) (lf 62125695688745)) (node (lf 8657838173) (lf 1153011673150554126) (lf 8657838173) (lf 8657838173)) (lf 3162371)) (node (node (lf 10404098780955983101962) (lf 7822194198753371848744) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362543145) (lf 108863664390214) (lf 4362543145) (lf 4362543145)) (node (lf 108807751488355205487820840) (lf 127550328897562) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522871)) (node (node (lf 123708011454609) (lf 9372026958916594040896) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819226783) (lf 6493992579054663139336) (lf 12819226783) (lf 12819226783)) (node (lf 13577380161131920359472) (lf 1062939679261425700) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3408241))) (node (node (node (lf 1006706695) (lf 864790094165835828) (lf 1006706695) (lf 1006706695)) (node (lf 12483674274) (lf 1062926485121556492) (lf 12483674274) (lf 12483674274)) (node (lf 132506252353737) (lf 9445525676248111906828) (lf 132506252353737) (lf 132506252353737)) (lf 68726792364093)) (node (node (lf 114910844559497) (lf 9150548914451132366872) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751766673) (lf 792723702357032996) (lf 106114751766673) (lf 106114751766673)) (node (lf 7181492323) (lf 1044943972181000206) (lf 7181492323) (lf 7181492323)) (lf 3244301)) (node (node (lf 6241394717) (lf 1026930677478359080) (lf 6241394717) (lf 6241394717)) (node (lf 1531963) (lf 129754385449052) (lf 1531963) (lf 1531963)) (node (lf 8855486620552901755048) (lf 7674638256163890004000) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439)) (node (node (lf 55528357437477) (lf 1135039060915486832) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691421857) (lf 7674692286165279014920) (lf 106115691421857) (lf 106115691421857)) (node (lf 132507057660081) (lf 8560226095687728234544) (lf 132507057660081) (lf 132507057660081)) (lf 3383707))) (node (node (node (lf 9740061028098481635332) (lf 1080981567977685078) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12684992677) (lf 114361222430734) (lf 12684992677) (lf 12684992677)) (node (lf 1999061) (lf 1044912086343974924) (lf 1999061) (lf 1999061)) (lf 17249067199)) (node (node (lf 10182981046451145162756) (lf 9150341751067296202780) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1466531) (lf 846773490995847216) (lf 1466531) (lf 1466531)) (node (lf 134706081112293) (lf 936836688792256538) (lf 134706081112293) (lf 134706081112293)) (lf 3195163)) (node (node (lf 18144022421519) (lf 9298167911833444024360) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899516968988) (lf 8707493781512778776584) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13429734148749317144620) (lf 936836689597956128) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3211609)) (node (node (lf 8412526040113757855876) (lf 9150666050922397696102) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 581699) (lf 1152996279988224008) (lf 581699) (lf 581699)) (node (lf 8389566565) (lf 9445669817824467091516) (lf 8389566565) (lf 8389566565)) (lf 864785690951942188))) (node (node (node (lf 7379454317793767399556) (lf 900805697581842456) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8707709976289488437388) (lf 114361222430746) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1549291054145634328) (lf 738678302235164686) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 70926084087873)) (node (node (lf 1253401) (lf 9298023790048298139676) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 891816092325429308) (lf 1515699) (lf 1515699)) (node (lf 15638257863) (lf 1062946276330831898) (lf 15638257863) (lf 15638257863)) (lf 3309861)) (node (node (lf 10625612834976808796184) (lf 1135017068803883052) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697948) (lf 846751500763086856) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139654084739246) (lf 9445525689442251440164) (lf 139654084739246) (lf 139654084739246)) (lf 3424615)) (node (node (lf 31338833158153) (lf 936847137911209992) (lf 31338833158153) (lf 31338833158153)) (node (lf 118210990497927) (lf 738667307118837772) (lf 118210990497927) (lf 118210990497927)) (node (lf 974935) (lf 9445795924111591833670) (lf 974935) (lf 974935)) (lf 837755302262030364))))) (node (node (node (node (node (lf 548869) (lf 1008892088102420508) (lf 548869) (lf 548869)) (node (lf 57728185999369) (lf 1062947927477813256) (lf 57728185999369) (lf 57728185999369)) (node (lf 126458200121478) (lf 76971988172812) (lf 126458200121478) (lf 126458200121478)) (node (lf 2039929) (lf 9445777915210640457808) (lf 2039929) (lf 2039929))) (node (node (lf 1206980094170578948) (lf 900812294651707416) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1360121175480778766) (lf 135805256138778) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1567305453124878364) (lf 87967104499726) (lf 1567305453124878364) (lf 1567305453124878364)) (lf 141304359002361)) (node (node (lf 2214797321) (lf 9150593952646429409308) (lf 2214797321) (lf 2214797321)) (node (lf 1564851) (lf 103366106251324) (lf 1564851) (lf 1564851)) (node (lf 62129454243941) (lf 1044938474622779418) (lf 62129454243941) (lf 62129454243941)) (lf 3457327)) (node (node (lf 88521357631641) (lf 9298167918430513791028) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592287) (lf 1062924286098096136) (lf 4362592287) (lf 4362592287)) (node (lf 70926084186217) (lf 9445579732637779984420) (lf 70926084186217) (lf 70926084186217)) (lf 3228009))) (node (node (node (lf 2483101701) (lf 1035920282936459304) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 891811141905858572) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1486246156383567882) (lf 7674584201973245181964) (lf 1486246156383567882) (lf 1486246156383567882)) (lf 8255266875)) (node (node (lf 9961593105863866925062) (lf 1008916277895102488) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62126769446953) (lf 1112503467907874848) (lf 62126769446953) (lf 62126769446953)) (node (lf 8657838161) (lf 1044931877552914446) (lf 8657838161) (lf 8657838161)) (lf 3326211)) (node (node (lf 18143888236557) (lf 900818892795314216) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 1112518863621029958) (lf 12953526453) (lf 12953526453)) (node (lf 132506789404901) (lf 1153051255569743898) (lf 132506789404901) (lf 132506789404901)) (lf 3244349)) (node (node (lf 8265006124671624741008) (lf 1008923977697722454) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221944865) (lf 8560027915313891016712) (lf 35738221944865) (lf 35738221944865)) (node (lf 17248952553) (lf 7674692308155511570480) (lf 17248952553) (lf 17248952553)) (lf 3424627))) (node (node (node (lf 10134560903) (lf 1008908580776837178) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350157) (lf 1153019920293822476) (lf 33538393350157) (lf 33538393350157)) (node (lf 123159329702032) (lf 8707709956493916209164) (lf 123159329702032) (lf 123159329702032)) (lf 141304224653501)) (node (node (lf 936845490254913676) (lf 8855464059666025971736) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8855301943827497320616) (lf 936847139790258212) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1876069) (lf 1062963868517138446) (lf 1876069) (lf 1876069)) (lf 3211535)) (node (node (lf 6241361933) (lf 7896161319033439420456) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026805) (lf 1153049059969204328) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255283307) (lf 7305757417884556427296) (lf 8255283307) (lf 8255283307)) (lf 3162443)) (node (node (lf 88255274414891845003001860) (lf 9298167936022699835476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557105825) (lf 7674737322161552801800) (lf 106115557105825) (lf 106115557105825)) (node (lf 9445818463007429755056) (lf 1153018270220779568) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3309953))) (node (node (node (lf 110512261111943) (lf 1135030261064368224) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906218125) (lf 129754385448974) (lf 15906218125) (lf 15906218125)) (node (lf 135254360244374) (lf 9445795892225754628108) (lf 135254360244374) (lf 135254360244374)) (lf 70927023841345)) (node (node (lf 5838675991) (lf 8855211860285916020764) (lf 5838675991) (lf 5838675991)) (node (lf 4094074917) (lf 936847140595564592) (lf 4094074917) (lf 4094074917)) (node (lf 16443613413) (lf 792723697592205338) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 10551816850382935736334) (lf 9371972902526925963304) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 103916399599773) (lf 792708304429236232) (lf 103916399599773) (lf 103916399599773)) (node (lf 132507057823917) (lf 1062937480238170144) (lf 132507057823917) (lf 132507057823917)) (lf 3195229)) (node (node (lf 11745435815) (lf 806221308240166920) (lf 11745435815) (lf 11745435815)) (node (lf 15302557896) (lf 720652908340822028) (lf 15302557896) (lf 15302557896)) (node (lf 16712114389) (lf 9445777904215524180028) (lf 16712114389) (lf 16712114389)) (lf 864774701003046936)))) (node (node (node (node (lf 286739) (lf 1134992877669023772) (lf 286739) (lf 286739)) (node (lf 128104984289447) (lf 98415686139916) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035271) (lf 6051252709085342334988) (lf 128107132035271) (lf 128107132035271)) (node (lf 8658034745) (lf 1153051255569743964) (lf 8658034745) (lf 8658034745))) (node (node (lf 95118293082253) (lf 900814493674995736) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433767) (lf 738678307805233184) (lf 1433767) (lf 1433767)) (node (lf 1843415) (lf 792723697592205326) (lf 1843415) (lf 1843415)) (lf 141304224555201)) (node (node (lf 87971199107208) (lf 9298239962830412316700) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564823) (lf 1062952874139287612) (lf 1564823) (lf 1564823)) (node (lf 62129454243881) (lf 108857825738778) (lf 62129454243881) (lf 62129454243881)) (lf 3244337)) (node (node (lf 106113677893785) (lf 8265096210403906191418) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341883) (lf 6936696422425988169736) (lf 8523341883) (lf 8523341883)) (node (lf 70926084186161) (lf 8707755005684329529380) (lf 70926084186161) (lf 70926084186161)) (lf 3178861))) (node (node (node (lf 9463472261) (lf 810742500590780460) (lf 9463472261) (lf 9463472261)) (node (lf 11745468579) (lf 98415686680588) (lf 11745468579) (lf 11745468579)) (node (lf 1712209) (lf 9445471633052583362572) (lf 1712209) (lf 1712209)) (lf 68727732019293)) (node (node (lf 97316510998665) (lf 1135017067461705752) (lf 97316510998665) (lf 97316510998665)) (node (lf 11216124835161333678120) (lf 1044923082466983968) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 17248821457) (lf 936852081955274766) (lf 17248821457) (lf 17248821457)) (lf 3211529)) (node (node (lf 4093878299) (lf 900822191330246696) (lf 4093878299) (lf 4093878299)) (node (lf 12953526441) (lf 1044949474772582480) (lf 12953526441) (lf 12953526441)) (node (lf 132506789388489) (lf 7674584212968361459744) (lf 132506789388489) (lf 132506789388489)) (lf 3375425)) (node (node (lf 1351843) (lf 1135030264822464608) (lf 1351843) (lf 1351843)) (node (lf 70922862534689) (lf 7305703361494888349704) (lf 70922862534689) (lf 70922862534689)) (node (lf 17248952497) (lf 9445579739234849751088) (lf 17248952497) (lf 17248952497)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 1116998270368809024) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723173) (lf 135800423710734) (lf 59927477723173) (lf 59927477723173)) (node (lf 12470386349580669698066) (lf 8560181039900245147660) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 140754468831420)) (node (node (lf 221203) (lf 9298239960631389061144) (lf 221203) (lf 221203)) (node (lf 8855301943827363070096) (lf 90167940186148) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 13134604257418382426148) (lf 140746079043598) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3326223)) (node (node (lf 10738704524) (lf 8265105207707556298792) (lf 10738704524) (lf 10738704524)) (node (lf 35738221977645) (lf 6051162634893771505672) (lf 35738221977645) (lf 35738221977645)) (node (lf 68727060930667) (lf 8707709967489032486944) (lf 68727060930667) (lf 68727060930667)) (lf 3211601)) (node (node (lf 125905692598437) (lf 9150666047623862812768) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197630113) (lf 9445624753240890982408) (lf 141300197630113) (lf 141300197630113)) (node (lf 2007267) (lf 891816086486958140) (lf 2007267) (lf 2007267)) (lf 105562780491840))) (node (node (node (lf 110512261177481) (lf 1117024658647875696) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915728511117) (lf 87968916439066) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120967255) (lf 103358119755790) (lf 8120967255) (lf 8120967255)) (lf 70926889590897)) (node (node (lf 10268893319) (lf 7084360458003596869660) (lf 10268893319) (lf 10268893319)) (node (lf 846777897163571364) (lf 96765009952816) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9003074085041039229092) (lf 1044925280483049498) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244321)) (node (node (lf 18144022470681) (lf 9298239969427482083368) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557073053) (lf 74772964818952) (lf 106115557073053) (lf 106115557073053)) (node (lf 1135039063399366828) (lf 9445795903220870905888) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342685)) (node (node (lf 1384489) (lf 135798813048840) (lf 1384489) (lf 1384489)) (node (lf 15302557828) (lf 891789696731037708) (lf 15302557828) (lf 15302557828)) (node (lf 16980549813) (lf 8707800060372300988486) (lf 16980549813) (lf 16980549813)) (lf 1026904287588679704)))) (node (node (node (node (lf 1106053) (lf 810740301567524904) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 738667308125552652) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399305) (lf 7674566187574735667212) (lf 14027399305) (lf 14027399305)) (lf 1153058410315284712)) (node (node (lf 94567664820356) (lf 900818891721572376) (lf 94567664820356) (lf 94567664820356)) (node (lf 35737416622125) (lf 792721503333777440) (lf 35737416622125) (lf 35737416622125)) (node (lf 139653010866334) (lf 90166127788046) (lf 139653010866334) (lf 139653010866334)) (lf 9482770506746634698944)) (node (node (lf 101165808427144) (lf 6641602578033813061672) (lf 101165808427144) (lf 101165808427144)) (node (lf 1515577) (lf 1153024867290767420) (lf 1515577) (lf 1515577)) (node (lf 66527500738601) (lf 1044949469739221018) (lf 66527500738601) (lf 66527500738601)) (lf 3408183)) (node (node (lf 123708011454621) (lf 9298167925027583557696) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 8560009900915381501960) (lf 12819325103) (lf 12819325103)) (node (lf 62129454063665) (lf 8707800041680603316260) (lf 62129454063665) (lf 62129454063665)) (lf 3309933))) (node (node (node (lf 1155205) (lf 1080958478233501740) (lf 1155205) (lf 1155205)) (node (lf 11678351522) (lf 1044933529236733964) (lf 11678351522) (lf 11678351522)) (node (lf 1513271053890756686) (lf 792710506405560332) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926889492541)) (node (node (lf 114910844559501) (lf 9150539907251877609496) (lf 114910844559501) (lf 114910844559501)) (node (lf 132503030849681) (lf 1112518861070893088) (lf 132503030849681) (lf 132503030849681)) (node (lf 140752589553824) (lf 1153024867290284046) (lf 140752589553824) (lf 140752589553824)) (lf 3326217)) (node (node (lf 51131384569883) (lf 9298023796645367906344) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622825) (lf 1153057308252569680) (lf 16711622825) (lf 16711622825)) (node (lf 136905372803273) (lf 9445471644047699640352) (lf 136905372803273) (lf 136905372803273)) (lf 3506497)) (node (node (lf 24741763391523) (lf 1080990367828803686) (lf 24741763391523) (lf 24741763391523)) (node (lf 96718788228421268288176160) (lf 8707655911099364409352) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 132507057856689) (lf 8707755012281399296048) (lf 132507057856689) (lf 132507057856689)) (lf 3375485))) (node (node (node (lf 9740061028098481635332) (lf 136352864796792) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12685025453) (lf 103366105989134) (lf 12685025453) (lf 12685025453)) (node (lf 7852499029) (lf 8560226075896518934540) (lf 7852499029) (lf 7852499029)) (lf 1720444884832141374)) (node (node (lf 3557007385) (lf 8264898035527627112476) (lf 3557007385) (lf 3557007385)) (node (lf 417811) (lf 1044925281490239524) (lf 417811) (lf 417811)) (node (lf 15906676963) (lf 792721498568917018) (lf 15906676963) (lf 15906676963)) (lf 3277077)) (node (node (lf 103364831715468) (lf 8412724196293774934056) (lf 103364831715468) (lf 103364831715468)) (node (lf 95509714830349899919687708) (lf 7674476113383164837896) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 62129722662957) (lf 8560181050895361425440) (lf 62129722662957) (lf 62129722662957)) (lf 3342673)) (node (node (lf 8412490009117514285188) (lf 9150621013826612281444) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933595480224) (lf 9445669789237164769288) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2007157) (lf 936852082760745020) (lf 2007157) (lf 2007157)) (lf 756690503801831452))) (node (node (node (lf 7379454313395251101828) (lf 1144052853481914492) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884133) (lf 135802302988314) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510256153) (lf 127550328356878) (lf 6510256153) (lf 6510256153)) (lf 70926621089889)) (node (node (lf 10671546503) (lf 8265006121918684200988) (lf 10671546503) (lf 10671546503)) (node (lf 1098981675319574692) (lf 1112518862144634928) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 13208400238713586335782) (lf 936845484885409818) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3195173)) (node (node (lf 53330676293663) (lf 1026930677746794540) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905971869) (lf 720650709317664776) (lf 139100905971869) (lf 139100905971869)) (node (lf 16175128751) (lf 792723700545093668) (lf 16175128751) (lf 16175128751)) (lf 3391845)) (node (node (lf 31339370061861) (lf 806241099449761800) (lf 31339370061861) (lf 31339370061861)) (node (lf 12027736546106338197510) (lf 1062926485121253388) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 991351) (lf 1153030364848685126) (lf 991351) (lf 991351)) (lf 756690508969213980)))) (node (node (node (node (lf 89070240841860) (lf 954855489643642920) (lf 89070240841860) (lf 89070240841860)) (node (lf 128104984289417) (lf 806241099718197260) (lf 128104984289417) (lf 128104984289417)) (node (lf 647235) (lf 9445453618654073847820) (lf 647235) (lf 647235)) (lf 1153058410315186360)) (node (node (lf 43432789794823) (lf 8855301930079440338968) (lf 43432789794823) (lf 43432789794823)) (node (lf 62126769446959) (lf 891800691847618592) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510321697) (lf 846773490995822606) (lf 6510321697) (lf 6510321697)) (lf 3195139)) (node (node (lf 10404224882845128286218) (lf 8264916056523206393896) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4362543129) (lf 135802974339142) (lf 4362543129) (lf 4362543129)) (node (lf 13282160193960349040680) (lf 129749620588570) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391803)) (node (node (lf 7084274890716363292816) (lf 9298276011418640646208) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114325167) (lf 6936714436824497684488) (lf 17114325167) (lf 17114325167)) (node (lf 16175177961) (lf 1153011673151012900) (lf 16175177961) (lf 16175177961)) (lf 3441009))) (node (node (node (lf 4764803079) (lf 109963243552820) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 1062947927746248716) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 7305757406889440149516) (lf 123709085524113) (lf 123709085524113)) (lf 114852675792889672658419772)) (node (node (lf 114910844690577) (lf 8412724187497681911832) (lf 114910844690577) (lf 114910844690577)) (node (lf 132503030833297) (lf 846775147242684452) (lf 132503030833297) (lf 132503030833297)) (node (lf 15504023779) (lf 1062958370958917646) (lf 15504023779) (lf 15504023779)) (lf 3260685)) (node (node (lf 33537319477261) (lf 1035937876733116456) (lf 33537319477261) (lf 33537319477261)) (node (lf 11585104751533025091634) (lf 135805524607068) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9150634525732254580904) (lf 792721501521838112) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211591)) (node (node (lf 55528894308389) (lf 1135043458961997944) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 846751502910849032) (lf 106115691323553) (lf 106115691323553)) (node (lf 141303419314385) (lf 8707800048277673082928) (lf 141303419314385) (lf 141303419314385)) (lf 3441023))) (node (node (node (lf 1188972293469052932) (lf 1135024763506229334) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11611185293) (lf 135803645329422) (lf 11611185293) (lf 11611185293)) (node (lf 1761367) (lf 1062926485121892364) (lf 1761367) (lf 1761367)) (lf 2089151)) (node (node (lf 10182981059645553180690) (lf 9297915703657241051164) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1466515) (lf 846775148047990832) (lf 1466515) (lf 1466515)) (node (lf 15906709733) (lf 87967104499738) (lf 15906709733) (lf 15906709733)) (lf 3244315)) (node (node (lf 34636831121423) (lf 8486529186987256873000) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187757) (lf 9445363544462503018504) (lf 106115557187757) (lf 106115557187757)) (node (lf 13429788193594314407980) (lf 8560226086891635212320) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227993)) (node (node (lf 3154452519) (lf 9298276037806919712880) (lf 3154452519) (lf 3154452519)) (node (lf 680003) (lf 8707908112678497615880) (lf 680003) (lf 680003)) (node (lf 8389566517) (lf 1044938474623041596) (lf 8389566517) (lf 8389566517)) (lf 1080969471201927232))) (node (node (node (lf 106507) (lf 8264843990133075312664) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 114357195898906) (lf 1433647) (lf 1433647)) (node (lf 1549304248285167640) (lf 792721498568917006) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 116061638510497148659695712)) (node (node (lf 1677910025) (lf 1080973872201596956) (lf 1677910025) (lf 1677910025)) (node (lf 1564857) (lf 936852081955274803) (lf 1564857) (lf 1564857)) (node (lf 15504007367) (lf 1153018270220419098) (lf 15504007367) (lf 15504007367)) (lf 3326245)) (node (node (lf 10625756950164884652056) (lf 9150593961442522431532) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401632412) (lf 891787497707880456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16108011694) (lf 7305757420083579682852) (lf 16108011694) (lf 16108011694)) (lf 3457383)) (node (node (lf 57728185999397) (lf 98415418245128) (lf 57728185999397) (lf 57728185999397)) (node (lf 126458200129735) (lf 792710503452590092) (lf 126458200129735) (lf 126458200129735)) (node (lf 2040055) (lf 1044949469739319376) (lf 2040055) (lf 2040055)) (lf 864776900026302492))))))
set_option maxRecDepth 524288 in
private def p34403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c6e74e8f0b0526354c77b87950f361dac79e83d71ab60ea477dc64f10a13a767688f0b08423bec1d38f1b01623d5c13f8f1f01423a747a887b50f22157c6894f51874e1084376870d02fa0ac47ad855f0f2a1e6c394835906ba0cf411c825f02023d4274ece9d0f6a1b747924e9d874e108438682b11eb63a742af4f5b979a07e46c78f5984be249278fc421197e2dac2af87910f2a1ed43cd870d0e520ac41ac81f9067a3c7c6494f57874e108c21082ad0e1a1c2c3da87b30f221b142af8cbf179a00f4796c0a302b6344a78dc3a7084237bc2af87910f2a1ed43cd870d0e520ac41ae81ef05c20b9c7994efb9da23c2c6a98ef701621e443ca8b910f6a1e6c38687290a560ac41ae81ef03f20b847868d2c8a570e841d48d5b0b5a196425784450d3216042bd827f0a560aac1028d569da33cb4795829308423b441d38f570f6a1c34156827f1df6157c3ca879b0e523c6a77dcc511df61b043b8872b1e373c6c1ac4f57884610843c886bb0abe022c6284f558e1a3d4e3da87249ea30b9c5d04f4f8abe3d363ca8f4b8f361dac7a34f49896a3aba7a3c45909153d1601280589e87092c0148ec89e8309fc1d082ac9e273c4c5e74f3f8b5a112c24c84891b9d3cf62d6844b093212246aa4ed3884610846f78ed318953cee11f82451cea35fa79cc25f1ce93a762118e9c9e6f11442454f3584be362a799cd891e1b00d40d78f0c9d3b1e3c3d986db1d393cc61738d8e9e5f12bc2254f2d828a04ec60a4f2b8492091c6284f2989ca0762768c4231dee3b4460a4f278e5a1b0a77dc4231df53c962118e9c9e47097c04d4f218f361bc278fc25f04713c7638682ac9e370cf4772c23d1dca08e278cc7b50ecd3c5e2d385809e1710ac7858421197e32b42af8cbb0f2a1e6c3b58c71026e126c2444f15827a1222789cdfd1e02314a788c4a908753c3e3ca8e5909113c3612f81d29e1732fc1248cac9e13128421d4f07895a10ea782c14309113c0e01b84e507d53c060118ec89dff0cf411e4efd894e10ea77dc13f01153be63b5879b0ea610ea77bc4211ab2351c124855e9deb1aec3c884210abe2f346288ef380460222778c2b11ddf1c443aa4ec988423b22776c1af003d3bae04386b90d761ecc3da86db0d5e0474004805a9dd3008c02d4ee7824e3b040678e9a8dc31e6c3704ee5835e09f2771c5af0b013b8624d8bf29dbf00cc03c4edd8c8a175276dc04b081a100a732c1fb1cc93b6612e8ed7835e075a764cec901113b5631e825302963b4e2af8ed19c32022a767ceb70ed93b361e183cd06293b2e16f82dd003d3b2670c855e9cc7008c1028e629d8f13f420584028e231dc43884ec58ede121a761c96b08053b0603f80290272021a75fc07700ea0cd40884ebd80660faa75dc1e11c253ae6014808d1c32157275bc7710f2d3ad601c83ec9d670cd408a4337866e08aa758c2d906560bca757c5ad08953ab602c8eab8d8a1ecc356474b8e96109a754c0891d4f10cc752c6c30e5a1d5a735c5ff1cd53a8e02d86b18f5a1ac230fc5ff0c3d3a863da87909c870ce47214e9f832e0f5a74ec0cf02393a6e08e8e999c3e1ae2735c53b1cd53a5e3a087ad0d913a5609a8b769d2707a428144d189a217523dec5eb0aca19221cfc39f0afd082610482fb0f7a1c0a748c5ef05e93a3e0a48c068ad315a432747338e661ebe3d887ae9d1b35e46c1824718550bde16c82f69d1711042e34e898ace0762743c13117f53a1635d87a18f6a1bb239cc5ef0c991aa635487388eff1e843bf47a38bfe17a419686188d571aac3d185ca9d0712fc28147158d561c5417d492d81f60c52178c2d905e10bd616c82f4867f0b4c19f4925835e08da45fc8911182155c45f46d78f361b5a177c2d905dd234e4698925069624b2740c5ff0bca22ea73fc5eb0ca1252e2ff8e7e8e5f17b432843db85f61ef439741178bfe252a087c1170606043a1ebc3db05fe0f5a73fc3370bce187273ec335022a0c441144e7b85fe0c3411449e19332277c33389e09cf300dc04a4789866a08aa352c6a50f1139de13c8e75806a025a739c3330c3d39c601b83ea9cdf17fc7354e6d806e025a735c3370c3d39a61978335034d25563c887b50f0922f613580968e0f1e84383422d8cb21602113c227060208b245dc3370c3922de45d88b7117a11a4461494f8672187a4a5c3390c3925264a3895512b611a44a54947928e253c2358948928f11bc23a8946917722c445d846b116522c623784751161399e2f286169ccb00ac1218e63811239861558e5f8d761ed43864e5d851615fa72dc6bf1cb31e6c3b54e57804e080402d4e5583661752729c2670ae139462de844a8dfb1dc437e4e4f8b4615c270bc02b1c2e0222726c5a90891022603f80889c970064724c0b71c7d391e0fc8e45807e016a721c5e30c35390604080a69c7f096404b4e3d866a089271dc7bb0f491cf63d9873c9c731bdc71bc7b50d5d1ef63de87149c6b084c03b4e33803638c627e84029c5f04040bf4e2d80320faa715c045014d38a610c80769c4f168c2244e258d72388e3d986c49c43042c18a4e1f8f661b6a70ec0a31c371b743da86c69c331e5c3b886c09c2f071470ac6bd0df31eb437c49dd899615724b5c60303d20c52283c39b0685087610e89dd0a2a25aa10ec5070a1625b2107c21d041e0c52709c4b909ed) (ReplayFast.packedGroup 6 0x186e2ff861a85e70b6417945038c06140a740c261124914d629a8e809d3701fc09680cf1d3602327e0c28b0d7709544924215842a075a1ccc6bb0f6a0e627dfc4ed07dd3ef6305886e9ddb00c47764fbb89a63ee627185d49f6f132c2b140a7808a02041ee86af0d8e1cfc02c805b014a029c1fa80e70722077c7d841a181021abc3638059014a03f40ac81a09f67011c7d94fb5877e0a341664fa180fe3e827d9c04906293ec67748059064608227d7c1ab1f353eb617d87190f623eae38282849f3b00947ce4fa9805e02527d3c46d00b13e9611f82511b023e8e0d78f9a9f43008c7d046b78e5a1ada7d0c0870d871b0c39687570869213e0c7884e9f3f1aec3da86af1f3b041402c407d843e01ee03d801700f93e6e14582369f3318f42444f97807e3ba27cac107093e061271dc03f1e9d077617d85cb1c761c5a0eac1dd003207523b3c7670f6a1bb40c0422184420c527b3c02d05ce038238ec2fb0e761c724bac8eb032625d236ec7b50db91bc67b386f09f2712240c287a18f421d9a3b5cf670ed53e467c88c13180204ac6214f919f22049c0a08d049f23352c09a8cd89f1f081402f4f8d8d5e3e2e3da86ba9f130ec44254f87839e089a7c2c0251c893e0e01f8f81804a3d3a7bfc03907d53df60118ed28a0f0b6c2834f7b88ee122a7bcc023040a022472f82b09dd7008c77549c788b2271a1ccc6af00b107360e6822486870b6c1cc834282533de409f81290286301a7bccf79029604dc5fd4f79983204cc66f4f17884218f478b4eaf895e3aba7bbc4a509113dd616d83429ee718dc31e8cce9ee318dc31e8d689edf0e9c1564f6d8d761ed43578f4f820e01620bec17d085a10a4657817d085a10a47a7814919853d3e0be842d0852331c12484211e9e330a7b5c3a906b13da612f8f65835e08ea3bec7b10ef93d3e31e8f4e9e3b05140a48c548e271cb43894f179e1e157a769c2051c891e963d285ca9227196478b47738036075a374c7730dd11e463c887b51e39062e263855c82fb05f40c58dd31da6244c6e786351baa12d47b28c3f016a3aba7b3c79b0d653d9631a8dd5096a18a412585ad0cb2112c05d8bbb0046022436087110f2d244e769818b1ba605f431482931b9e18d46ea85ad0cb212bc34b86910666244a7b1c4991ec311642434f5f840a3d76083805e9eb7040c0c24f57890e3d4678c874e9e87054404a4f41898e3cfe22883ee9e171e443da874e9da7062c6e6842b19591e5e34b8f410b01062e0be862905261e5c785818b1e7e18f47698dfc9e7f37dc769c4af0cb216b434b869108960ccc05a891387a20e54768418b9e1618a4795818b122612bc32c85ad0d2e0e842118ed3055a1c343da86bb028a022a79ec0cf1e770174799c0dd1e631abc369c7b50da516fe20a85be9e5b03f40d34f23882e3af248ac0b112293c7e08180dc9e3716a422246d58f5a1b5278ac10500bf009402f4e1d835e07622dfc5bf08891b6e36d87b30dd51bce39686f288cf1814233479782fa1e5c70e4f0b8c6e3bee31c8df49c3b37bc31e8dea8f2f05f42158cbf0c7a32ea0c5cc510c7a31320bec4211e1605f46e98dcd1e8630fc0c58d47016a373c22c8e1d09161db43b887971e76157a70ec1311a01062e785817d1b9a32b46e98f43187e10846e7818b177600bc0588097012a08fc091855f0f2a1e6c3b584891e7e12946ea418b9e8630fc211803d031608fc1228d7f0a5606bc4928123047609fc19e8d0102b6387408f418b8842157c3ca879b0ed6127c78a417d9e1605f40c5823f048209247958def1b1e02d473a418b82fa3bec0c580b50962111c22585ad0b52193c79c84170526089c4168f1b179607e46c64f1b840a07ec5d04f1380b638de71b87909df73c2c2108def0abe1e543cd876b1bd63bde0a48f469deb0cf411d46c5836608f2157c33d0471062e0be8f0b055e062c3628e9d896224521c9c393052208f24cac5cf0ca1245620b84469227108c2108c531bfa3b546fb46c583163c2c0be82af0846108477a87b50e1a12c436282b1089616a477d82051be6313c76a8df88d8b3c2c0be8e9d055d062e785817d055e02ec77a87b50e1a1b1477b82ad04fe0284768864f1226062c4cd84411329244e48a844112253bee211842116aa2f3476a8bc89def05f478582af01763a7625883a107523a747894ed384fe3b462d6822c9d3b16b432c87258d2e1a642f186508d8b32fc5f78f0116d50abe62581451da505f6768817d02460abc12082490a56363a157c17d02760aba295c0351e450abe0be81231da23c2c6a98ef70f221ed438682af17220d5e01780b101290abe29582ad056209fc0fc8f591a5905f67688f0b084605f411f8241049232fc6f78d591b1e0e9c01a8e75035e02c45e68925047600f413f833d1d3a1ed4392835705c2074c0f782af0e161ecc3628f2c9d3b249413f8e7501622f3401e86c71e5905f676884211d3a3c6c1d38f3902fa1ed43c887250abe3cc41ae417d9e163b4474e8f1b1e3e09fc1d38f3d014205f437681810932112c14985ad0e530f5c77d417d874e10846f7855f0f221e543da879b0dda1c34394817d05620d641ae80fd03de0cf41708f33047a07e400d801900e62f1a79ec421197e3ce42af8c930f2a1e6c39482e706b93c7e1d38421055a1c343da87910e4a157c1ae8f391e61)) (q (ReplayFast.packedGroup 6 0x1c5c39f86a70f1e1d940d58fe11ec6377432c849708be0fd46e6804b08ca034c00f4fe18c6a163c2af47d9801a31043e58bbd0fab02b41f047cb801a310468180cf1bb600f401287d91b4e1f2c047818d1fc23bd408287d49deb033c0408fe304fe390436386dd0d3e3f1c0d58ef49fc708dc11c81ab067a1a8436f81209e5b3da479689249fc309146c081af046e08ec796c27f067a390470d81208f971f646d3803d00a6375c0068c411a06020401b8e6d047e097c6c081f91e5a09fc7f083dd0f96373411384fd08160fac298857e9e5b009401e8e410d8e1b343648f190e221ac47b18f2d05513f8601280cf1fbe1b747ed869e9fbf1abc02d4fdd819e1b943538fdb9f8e3f660d58efe9fa7009c0fc805a9e03033c08e47dd8eb21da2354c0350d511f660068c410fa302cc1f047cf88a20fa23d8cfb300e51aa612f809287c309647364043847e091404d80351b0100366eb8ddb0f623f2c6ed8043001a375c6578421085a37342a68da7028e0f822a6c5850b1e162c6ee8fa31bb10f8635f8e590d7a1ac43608eb70f6216147e985610916131c22883e10a9a376410f84fd082614f22a6c4c7099636042068eb487c32ef4011803d07c10b3609a808a801b376c6eb87b11f9632bc6ed8dd700861b0435c86bd0d7e1bf4711873d0d62396400681470a9e15342c2848909161aa45de87cf1bb20b346d3858f1bba19642c0857b04fe13f47158dcc859b0a2c05c821f059a1f623e7c5850b0e162c6ee8da70e63196435dc28b0b011aa63d88585004600f43e3827f0afe3ae46e684fd1bb2162c6d386bb1b0208041dbc1cb01b2015a006c6bf1cb21af435886c11d6e1ae46ed8dd700861ec403f87311b9a1c5c003800d076e15841f08451028e122a1f0c4c70d5237642658d811d6a10341f08bbc8d533b1c205801707d90f8628a805a876f376c03f86b90e62373438b800700261b0437e80430f6215541f083b717790f86025840d00663b1c6ec858b1b4e02e403b81ef042607146c043b79bb6010c2aa807f0d72375c65787171c461ec404280530f8e3c041c883b71b4e03142c587cd0fa23764272827c876f2c0c57f83df07c218bc31d85cb0d521c2431a8ddd02da0a4c1e783b70f9e1f7415d87db03be0a12398c07f0d720f7438b4043808632ba38fc3b50e3e1cc27eac583092e13c422f83f89d7313c41fb40439bae376c042804308421ec47ec8fd502b2340c09a808b0d72388c70f811f023a0cf40048eb901453f563d88fcb084210b46e68fd91b4e1ec404286c10d7a3adc38886b10abe15743148635098e377425986590f2e169c6ec84cb1b0200e41f5840d177a0314011803d1fa93f663d88fd30abe1e647938fca9fa718d47e984b31bb9010e0218ddb0f6205643d38d02859b0f3c2d782cc8087376c3d88dd700863f2a391c7230f81010e6eb814700851f6624e8ddc80871afc72c8dd71e8e1f646d38ddb04961ae470f8e230d821c446eb808502da2bfc5818635008609fc772833d1f8e340a7ebc4db09da1752021c0a91c820aac156804300820e1c18e83db07693f567bc82051e5b0e8479680568fb3375c6ed81470fb2375a7d2c6a90b951f6603f8fa50fb2151c2a28d030d7e39647b18fa50d72387c3608eb715fe2c0c3d38fc702c60cfc3908fd30ac6122c2f084550e593f4e31486351bba0f3c2d78fd18cb21a5a7e7c10b04191f6614986c11d6e3c9c0b68aff160615742af85dd0c6a18bc6ee83cf0b5e1d2c1f083df0fb21f7c2e583870d520eda7e6c0330096103403b4fcb828e022a7e4c45909193f1e06781209f8b172c7e1c723067d3ec601180869f4713f47d0c6590af53c065de8eed807a0292773c24b1de53aee12587ba9d7309fc7724e9b9bb2384e27e857e916300f402c41bb83761a723e3c03d1c811f1630589808f7700a404447b981120004720421b80120292106c20d04360c523dac04507e91ece0258eec8f6308fc128824b1b023e8c6d347ad80463ec23d5c0831dcd1ea603f8eb88f4f00a474d47a588523e823cdc42908691e361258f008e9317ec75d473b88f622c232bc5fb1c2513de2fd84f68c2717dc30945f98bf2195a32ac5f90ca90fe61ee83f88243020c090411f8106047a1f9c3dd07e50fde1ee83f6823b020c08e40a9810202a2051c081014502ae04080aa814b020405243f587ba0fd2043c07f010d022e03f808a811b01fc04647238e761c8a384c73b0e111cb63d887488e031ec438046a78e5a1a9a37fc72d0dfd1b9639686e48db31cb436c46cf8e5a1b3a227c7b5089d109e3da84268d3f1ed434f46f78f6a1bda3c5c7bb0f491dde3dd87b88ee31eec3bb471f8f761c7a0f2c77103c91e1e3b887c68e571dc439547618f361f123afc79b0ec11c663d687188d431eb4350475b8f5a1e1a3acc7ad0ebd1d063d687408e2f1ecc38b469d8f661a722e5c7ab0b951d263d385ca8e8f1ea42e545498f1a152238dc78b0a91113e3ac844e8e331d6c22744278e92109a38bc747084d0bee38d82fa8e031c6417d46a38e2e0bea0f2c70103c9005635180148d3f1a7c00a46a78d4e0052350c6a100291a7634e80149c5710b40408e2a9c8717fc7214e938c063a4a741c6031d05253e2ff894e9ccf17fc7334e738bfe39ca45dc5ff117518762ff861c8c3317fc30c46178bfe185a069c2df01a5) (ReplayFast.packedGroup 6 0x402635e86b11e29401e6208caf1bae2ef4802c03d0731400e7c68088a0033fe47be4fff807e0e627fec5b30c990e660118147020a0e640434ffb84da1f6a7fccf8d1de53fde12d80149feb08fc2b8441f801a107c0aa8ff3805e3fc60568fef84ce025a79dc6210e5a1c6a3e5c2610f953b0e7128e2a9c3700cc70d4e7b841a01ca580c40d09d63af2085c5a50172012c019840d1c3601dc086810b1d86197c1468580910b099c736441f995e3fbc6e68bbd007a2c0468180cf001a107c09180371fd6369c79d8d8103f2099c04b818d1cf604144424fef977a00f458080251a06003409183dd085a099c77a4fed865217d41794feb81663a8e1398e6c96032ef4620841f0246008c0068b0104b6369c04686bd0d6209846c081f9063e32ba3bfc6290ad9137601c84eb07dd134626e84d085f71dfc17d4b01883e00343e58b011d453fa611b827f05553a8e5de8da71b0207e406288151cf7089c582c4df1fbd2c0600687cb1b022ef46208023083e048c04686c10dfa3e6c2d281ab0ae2131c26f81c5040237623efc62909151f6e2d28570883f08fc73d841f084700bc0568096883f00345de8fe91b0239ec0128d03019e020c11f812316022c1401b8e6d014202cc0c98da7195e07e401e8ea30fb6107c7f182911eea108a3edc23f1dea390414c82970fbe1f6c2cf82269d4700f40128ea30d913fa673d800d1d023f960dc8f689fbf167c2b84f3b806a009427583ef1ce211442058dd9040a041479d4e21821a388274dcf27010d39ee620823f001a376c6c082431b4e0a2c00a85a504723a6c16582c7017239ec7ba4f138d7a1ac47224e9b877e3dd26edc23f0f9700e42758713814215d42b885a10c99153613f8e808847395411d40a189ce15d42f683ee813f1cfc7c58086808717b432640158b6e137c2b8400d801a310400a809f016602b45de8caf0142153402180370846026a021c0a1001a310404f80b31b4e010c6ed454d802a0034620809f195e10b46e680b31b4e15346ed4423885a373401e8da70842376c12f8d81004e1f2c0fc8f130ab902866ed8015001a310404f8caf085a37340598da70a9a02b45de84210846360412287cb03f215743c787991c3e1c4c74d80a10555108e0068c41013e023c7b4892503730a447ba409f801a310473c8caf002a10b46e6800d1882340c06781231bae108c210841f1bb639b411f825f04b236046d3802d0f9615342ae878f0f261e6470f86d50e263a6c050809f0d4206e41554e1b881a012c03a41878b4e3e8207bc0cf0262047200ac015195d03ce18a80f301ee007a00ac01502b200346208187015a2ef40598da71dda1b24358803d0312386a0c3c00d1882061c73c4fdd9c4602920c3c01502b2003462081871d361b843658159006e3bb45de8fdd0076011403a840d1b993f760ac8f638dc21b2c0524e9b82463c046814e1b8a563f4c6c04b039d422bfe31a858f0ac51f6605982590fae006404947d784b23e6a38cc4fd07fd0056657800d188200dc6ed8015024639e404d80b3015a08fc6d38bbd007a14ac6c0802703f21c64009842507ba37343e581c50dea1be471187931c82157413f85850b163a6a3e5c4c7099639c42058dd88e33003462081231cf202cc6d380ad177a376c2958d8103f21c64681474583f2009c18fc03d063d1c66013803d0102016c35a86ad0d4a388c39e8e41014a09fc3a281190a0e1c643a5c1ab04791d162c1858109e216141fb8dcd09fa3764187c4cb0a3d00560068c41006e2c0458280151cf202cc0568da7177a14ac6c081f9061e1f5c1ee82271b9a102c7dd83ea8b97134c2ea430f861e340a18fc10500ad0c3e0068c41002a39e40598da7015a2ef46ed8dd7006e026c11f803d0a5636040fc802702da2bfc58185cb0e8a1d2c13f8e410d8e1b34364830f0e221ac400781ad05560aa402b811d0242163c1c1831f076a03941ed474b807a3604013874501021d2c0078fdf061f1bdc78c830e8e971c647ec81208e8b3a8c36f4719804e1b8e34e86ad00b5172e01e8081084e3f7a18bc27f1c8100560068c41006e1f2c5de80ad1cda1f6400a803b008a37342068ec708060fac03b80750a02073c71e4015801a31043e58bbd015a39b401b825f002a0f746e6840d00963b1c20184ff07d60ba61f481638be213ba00ac00d18821f2c5de80ad1cda097c6c08dd7006e1f646d3823f1a06376c5808aff16062c143a5801502c507c601685ca82c7151c2a280cf03e2058c08e8e1b0155058e0d681ab005a033c0b08163062e048437186df1c3e1bf436a876503720ba42e5c1cb1e820382174c6d5005a0b94174871d0b96115424380dd08e21c620dcc02d03721a9e22c80e0862f0cf419f823d0e420a441478701062e3ecc18a810b00ea01cc20c822483e3151c01680cf01021a9c34e869f0ede1bd436380ab02c2058c7f281f1061f071426385511e6e0fba00ac00d1882376c3a585470f962ef40568e6d04be360401687d91b4e08fc68180cf1bae020401b8aff160609fc14182811fba1d143b78f63061e06ac00a8fe50dc2058408e430f847a141c7ba8fd5061e37340698fe78096007a7f2c02d019e1a7400a86f50dc23f1c19f87210e020b940fb81c08e97003462087cb177a02b4736825f1b0200b43ec8da7047e340c0678dd7010200dc6ed84270e96))) (q (q (ReplayFast.packedGroup 6 0x144c4bd5107817e3d22877c0cf005243bc090510585ce2aea39ac5070b0103be383873481d703bc075801e837306e411d510388563902756c42b007a3ab47205101807a00fc52c49c9940e27244f450ff851e0a4418a50fd83f6258227cc4d309f2131287dc58908691b8621a86e10ea543e604485890d8543de0fd82e7039543d62d08572a1e700f40228b54930b03d400f40d781ae2612878c03f1f3943be37086bf011943b630186010b0526a612982511ae1269e4d38dad049a35ea4d3c24704863612452c8a5134e229c23788ac934f11cc23889ac914b269c452847b1351239e17e861c8157011421680aa91c71ebc47388e30aaa23aa3d7c24b048a0924611431b8bb60c6a3cfc7af0f3d26e628c850f137143ae2158ca0a1d3180c300857aa1cf011401e8baea1cb04cc04550e3885610d2026c04d080541b601e90a49393164485249c38616014476549c1855a05f4388906c916f388c715473b916e1cec4e0847108da27124e0c9c308ee272239dc4790e7611cc4e050e18a523a0a592ca671c562c924d9d0e121c626cc28b89baa1c7145428c89b4a1c325044a185131279437e2cb879aa1bb02ec7a450db8b5a111286cc4592195435e2c88436a1ab153c38b50d3828e366a771c6591dc543463a79078a19f051c61550cd826a0472865c147211642ba864cea71d81431e2158eeca18b01141fb50b7a16e3bca861c49b08653c960928f24a16b3e2c71190b5010d430603a807703ce38f26e6c02f1b9942fe19a82289cf7388473d50bd84ce08ea85dc6e50edd42e67528436a16f008c01e87c7014a3ba402c839101ca0a540ef87ac9cf702e473d50b580020292859c74f21633e2c857c029215b051c04348bb807e0fd229dc53b1175104e209903c929714d44a583eca1571a6434b85e3117541ae01584cb20d542a66b58d6d0c6a3592178c5ef1eea0bfc1cb8e8105e126c64d88943127e142449e49b1a152145c28889b0a15326e428589b4a14f16443cd50a5885610d483e8e40a14716d42224215807206bc2728214a14300ac1288088a13f10842ae509d84a2426e2658e16a1331e6c83e8e2aa12f41dc3cd50958c5215ca45ec0351179424e13f8e2aa123184c39983b2a11f4224846cea520f1422e7938ec4a113008c843c141010d421683884329fbb3f743565083805204b406780870d721af439e86d521030fd4829847101b941fe7c5907f0e9e10ca83fc03f0d721af439e86b107ea11c402c507b8946056c215907b086541f63678756a0f71d347118eeca0f3128c21946ff8dfe1e62839c589004e40d43cd90718d6e1d5a834c42920e61e926d3c429004641a46d39070a0ef1d043a85071807e1abc39f9070a0eb3d442465073807e021c35c86bd0e7a1ac4838c3f70a1e3e5a837cea10ab941b63aa8434a0d7157470c8088a0d3008c833c79b1a933a940444d039c461c2a5dec4bf080500365de800d1a92049468150638402418a832c00b00b5418e01384cb206a38e671c81c4a0c312fc2ea505f8b160aaa82ec045085a0292812c4192049416e1338236a05b18d4252848c86370c6c3094caf81ba002402c4c419dda40b43644bbd988200dc5de8caf081a0fa482cce711e9f17c422e4dcd815e09cc04b4caf995e37342168045001a3d3c6a447438ebe1d0a6ebc3db07652ef65de8dd7195e340c0068d490202033c24f86daa0af135c27385d49e9f3d3c68150558d9e1dba7a7c0cf1ec53c96012803d1e9e1abc35686dd1c463c92829c46907e94146216904f82b63bb2826c0372097096404d4e3f806e02bc71f422184220882824c6d90edd31066208caea08f3e2c0148086a08b1abc7c58fb0a063008c8188e3a8db7056c08e86db02fd31060068d491882340c3d5c15b0f553db601e8f6c9ec7056c7b1811c8e07006c0ec420b8e2a1c0c105504388b23c7a365c17f1e421b2a81cc0c320714106018807500f2084c0634f2582b63c94052503f819e037281ec04b1c6140ee7938ec0a073043c3f45037808a10b40ad81271c4b029471280869ff713ac7fd503584023912819c107116140c6357902f9f163b02816c6b11e9d107e01b826d84ce026a006c41f04da0034815c037013540a601780ad01290036006826704d9409e13c80350135408e36b86bea037090c04444c5836613120ddc1bb01c1401e2f4901a84db0034803826d2046409626f8ebc80fb02e403e502384da1064803502188ba0fa2136c00d04da401c01983e91d7a3fd6273845c9bb313c428f4da79f1602226c0c5f305ed19d61fb854d84fe13c42bf426d995e37648038c41001a10346e68dd704da369c022842d028e00a422c80870d821ae435f87111c461cf472c8e4107ee09fc2a684f11b0215fc12181fb0b0a168433a42f38c521212136cc41001a401c1368d810056375c657840d1b9a011421681470b4a0bcc04686b90e7a0fdc2788e5c85e7169411f8ff51f360a2c0d8902084db02e401984eb04da084c1f781d503ae17d400d8073021a0bca33ac48b090e0ac433a8ddca0433a0c2bf501f8c1619fa80ec25b0ae1384e2cf8e12a0370cb430d5019818a089c40e501789d63dfa7fcc24303f23fe47cb5015865a0bca809ce230a9a38aa74bc3f71d2e38aa805c24303f2402a808c24303f2403e7798f8d1dd13e7e7cf8ef2a01b096c11b500b9de6) (ReplayFast.packedGroup 6 0x1aa46f48201057943c627883f68d531aa4878520188523d7e358875121851aa63548dd51ebe003421486b10ea241468618de29ebf1aa46ea92011892481405a8d51196e3d7c3568e2320a2342a7afd2011892481405a8d51006e47ec6f38ea31ebe36ba902d201110a3122751c0b71d4543c635490f11ba948069008de2a147105485152018d523ffc6ea51ffa3721af28fdc41509be0faa898ce5922611aa68ff8c491bc647ec006849b0d52137489b8d8709be379c100920524023542902cfeb1b5e45ac901d0711e29480635484dd1b0e009c8fd800d22d232da354cde323f6003424d84510d523b1435b86d9004a041465746a9a3fe31246f18123027a1aa465b51ff9bc647ec00691fd893643628fdd1fb0b4615c42b984e70c9947ee1338409202e361c8fd8daf03f208fc0138c4901121af4358831f196d47ee2de8273089247e662480bf23e632da8fbc4df07cd46de019840d07d11f6610091b48d53354420fc037235a003420f8de90fb21aa48db8d868fb31f6488651b79cf202b40598bc5236e36ba354c41f1bd200d40d786a904be46b411b80ad0166003413f8bc5221a41b28fac2051bcd47ce6a88de321121af43588d51004640ca84ecf8b0e9e1ae4711842b21c63904052829d0722077c7d65065885641e249ac317046d238e2d482bf8962111215ed09d04a200ac04486c11f161d3c35e86b10d72388c388800b036a152c04288e304fa32dc15e805b17890af683282bd017202f415d82bf1aa200342158589014a10dc0bb8934a0cb47cc6ea804b20c947ce8f7800d23e316243cd51ef8b6247b620b8448a0cb0a2c7f48ddd0b6210442c0844d20bf124c2004fe9885643ea789c6bd0d624192471c1ab1f5e08dc6d7827f20bd1c8e7898088876f09440da854b010a0a4c13e83b7082e10545e282271bce07e440a858b0882248a1dbcde3028e1c8c6f18085036a152c149827d04a200ac04686c10d7a1afc38886fd0d6239641db8de703f6162c0e281ab1fd10ede2d484450932121c22883e9002e00cc7638bc51baa07e401f83b68e47152c3278de3010a06d4149827d098e132c6f385a9082a1124222814711c606540ab41b9837208da32ac24b048637a480b8d868c4b090c046441b8162106c726438f871e189419f87230ca947ae25a80b508953e46096813118bd04a60948f90a3d317d475851e79c32022a848c31d0a32176c33c9090a3cb179c29d50458bc6185a70ace1503913a668668e9901150ca6011803d208a016a0e8c3290be6074417a51e38bd20cb430e51e1885a19d28efc5bb23bb191c2b951db8d62015a1fec0f907fa119a8ecc27f0471475e09c808c8dd702c437551d58c1621928e9c5e7022d215e42b91d1929e39bc03d51cf86de0f5a8e6cf190911472e0548d039a060ab28e4c3a90c721a028e3c1231ec147160a0808aa38700c4175821703a5470624d8436a03700ac80d517d885600f4102917ca37f09fc8b951bd848245827aecf5d0e1d46ee13f8f58a3731ac47ce51b783f246d60139180a367340c15551b1816a46be1318098a34f00d48d351ad816a02528d5c4a3086d46a601a8275012d469e13a809a9c5f04f471751a583ce08aa8d1d0710875467e01f919ea34312c4223519fa2fe1e6a177c32b05dd3d763588f5ca33b08fc492519b820605fa8ccc4a90861465e19e8f68a32b3d442444c41807a3102020c04102ba02927eecfdd00b1464e24d8852a323056407e81a290b3193c42c518f8c7221628c6c03d1f013d1601e8f44a05f40bc3a7518b8c1612744d64773802e1dca81ac0272069462620891878096100a8c2c05d1e62036a8c1d0b308694606215803d086a45fe838805aa2fb10d48388ee8a2f71e6c8388f96a2f31e6c730c7510d623e0208fc15b023d1bae0178096830339840454093829a09bc04940a382b6060437686eb0dba388c0518009023945de19482ee9e5b097c796517584c60534049517384ba2492274ce5b0115136627484d90ba945c685c90aea2df00cc1f6516d85a60e3438e516b8b2e10ea8b4c4a9020e44a28b3c5b5089145961308f649fbf138413c8fde8ceb0114711873d0cea39028b1c27b013145861d382b0917b02dc45e515f825604728aec4a70865456e20c8ebca2b310241f343f7807e0fda8abc24b011144ce1d89132a2ab1084128855ca2a7092c764515188120fa28a7c0b51e71453603a840101e23afa74dc4891d361dba8a5c4af0b7211128a4c5ed08b9451e247844687ab12a408383d5087515be323856ea28b422c04551438b2e398a8a0c40b1efd44be01480871d4a1e6a896d12f225944fe2c9843aa27b06147428ec08873129c21c513b8b86150a89cc1450272353a89bc03707dd44d670e827ca25f0eac897513389560612898c753086544be1d48d42a25b353c1d88dac9d4f3a9c043512b8b3210ea406c03d1f390f56838805e86630cc41ea41bf81e2119a0dec1bd037e0d72402c80d100611ac4025129807a10ac893d08500b1449600b8702a2470fdc83b8434a24310a488fc4a9086544763818072a23714e4113511980660fba3dac42d0f69445e2158432a22b0514889c24d01194446395835ca21f17b432443258bee0c940728700a21b16442c68daea2173f5c4dcc03907dd24fe4dc89430a1a24fa884c03d1fba016a4bbc97912ee)) (q (ReplayFast.packedGroup 6 0x485690a8562a437003c07052198256121a90bc13b030948561588ea10e19484e0968139028e337a908c135091135266a48434a41f2e6c2508b94a3f3051c6b244078c06101a8f7c4512289471e0d781b8a33704b404342f183b60bc42ba517d8c16120287bd0b9010d08a616482cb065e08a2877cea52355195605c8654a12300b487b4f6382563d8a36dc12b0db50a9e15390908f7310ac3dc4e99826a3a62872c42920f1431609690eea0d3008c834506b84a241aa76ac07f1da9342e0128d0a9387165c8be411f8256047a4d4c25321c9113e12589a887bf0c244e1436587be113a15ec2650579024e059809284ab10b4862421584aa0852178c36505e11d260988fc68a17142c3a450b1806e0fa2176c5d505da076a81fc5a50ae5394605f8e509f9f12c47284fb5817a32da7d9c4a9222d38d610c807a9bcf08fc7cd4de385160b2a169c2d705a604821cfc39f0af537762c98daf894210da6a8c4e51d69342e16b82d10202036a624c40d1d792f1621483f68cab195403a8fcf00ed195602480471c42083403d423584ae0d041448234857b0d0411c41e984f6025a085c1e9178a042c6ee8033082e0fa422882bd1892378c05d80bd1aa236bc32a80290272040c04686bd0daa03740678d0a9bc7042c6ee81e9178a105c15e91a11bc6379c0ab88009bd31dbc79390ae9bcf0af40a38c489bab002c1fa4cb78b7a112258cc0311c692c5605e91ee86730ce430d4b138b22092c8d5841f9d4a4712085ccb716261d3c0f48bc521c6042c6d7910d0b2e40fc6f4410b96261d3c871858503d22f14019841f1aa22c6458a80b90216379c20c821f00fb01f403b810d1f6a3eca085cb130e9e438c2c2842b0e7e1b1c20f8d5103d22f1458a85891bd2042c6ea8e2b0a9a4312828c597213140fe8128de696272c4c6f14fa78856430a589c2bd2162312220fccb70856447c15e902f18910af620f81e9178a0af420b8ddc857b0af48288b130e9d3d76254919a96273c646f18f5d1626471c73c4f5d8936378a589c1e916262f1220fc1e9178a107c589ccb70162003421580ad1aa212a42198d0b03d22f140568d51196e056c058800d08561d3c3a686dd1c460294004915f1bc5107e58991a11626378c006849b196e10ac20f843302461d3c77fcf191ec12c4e6a88b13001a12a46c3c4b710a52c4e0f48bc502a20d5a436c0b1005e012c208914c90d3099c37547b7835609fc77f47ad9f4e0fd236cc5a30895068601e81a08d570e440ef80e50f59190635587b70c811b1613c85748d533b1435b86d9195d07a635481e91a151aa6362800d057b10ac65b41e983d20af4354874f0e9a1b747118de310d2354465b81311f8e00f420f8e41067a023c8ec48698d521d34711904f196d2176092903e8d5307a43548de90d8a003415e84350866443405984a91aa107a642e88690d8a00343548de9221a07a42e3885490d30af401b81e907d239c42f88b19162a172a42ec3e1057907a615e8e6d04b21b1400686a91bd22c4c2058de70b120af473680531b5e171c1028829044e073c735886910de142443683fb03d221743c484730fe12c4e15e8e6d0d5237a4362800d1baa09646d7910d04be361c01381f9233d1b1615e80370d8a39246d7494788121122362c6c5196d238e2f386168d8b2c4c6f3820511c60af401b86a91eba39b473c823f0246251c6ea840922a2111c22884991bc639143868fe5055609fc3624e459e32121a4a3cf5d007a2c4c6f3820511c60a4c15e86a91bd2014c21680251c8a1ad435686a50e7a3f941fa8d87044e117c2658829103a2094292843d07c6251a7aecb131bce081415e80b51aa23d748fc5205a37638aa8fcc03d1626379c10288e3057a1aa46f48fe51b0e009c12282ab04fe1b14204844100b637548fad1e10d591b1601b8e7107d217c427784bf0d8a47ce28385829fcb3f947ac509d80160712589c2bd082a39c426984e316322c542ea48e3857a1aa46f48b19162a162c6f38415076f3eec73842bd96260af462480230d5237a48fc8daf22ae1af435883b71aa2041c02f820503f2379c49a8d86876f312401186a91bd2455c35e86b1076e37545898409196e00f447191f51dd12c4e5898053018a0af2589c6a91bd231240118b1323e60222589c00d0d5237a41db8dd51f161d3c35e86b1162616246f38ec700763e72589d0e3196d0ede6248023076e36bc84e800d08522c4c3548de923e70944902509d876e36bc8fc82bc876f1aa46f48c490046455c9048f8b1bce1d3c8538ddd126a0edc6c34935882a481a15ec6a91bd231248f9800d126a0af46ea8b1704a2361c7e0824b1b5d2c5e2148023162741fc04442bd801a1aa46f4840b1bce0af46c38b170b1245f465b4935a3e6003462480230d5237a45898dd5213a481c6c3825101121ae47118e331d8e13f49068cb7007609f42158934a41b16ac72e509d801a1aa46f48de70b120af442a8d871f82171a589d1f3001a1aa46f48c491626379c83992091b0e2c5e7e08dae962747cc0068429007e312401186a91bd22c4c58b92071b0e094404486b90d7a1cf435888bb1dd201640fe80e7213a32da8f9d1f31891481e2728f7ea3e7481c65b91a123e5482e2d88448a40f1aa46f48409082a37546f39209240e36ba904c0231efa3e348ab5207857a48167e08d86857b) (q (ReplayFast.packedGroup 6 0x10ac50787b901521b047c587110e9e0ab40bb8436941f1b1c3668e231f161c443a6808b055a05ec21b483da5a616443858a13141610ac41e80a91c461d348cc483d9416056c507406b955220f2031c06b00c6007a512c4df0ad920f638592d305ba0b6c8b2823d04fe20f45128abf20361ae4711884516122a6c52b8e2b0f8e2bf420989f8953710ac52b48458b2e399241ec70b25a60a4c2178a9b074e0b6c18382fd07a20b64063883d108a0d2c96652f7847e4b3a54dca9b155309949674a9b8e164b4c149842f018e1c2c5098a9b15524b4c149830705fa0f44966c15725994bd679490a493830b6c7b4470b93821c2a978c1251eb94b8e2c8919e9383098c967488d804a21ee2cb8205233d1f9e3f3888d10f5246616d82d9107a21141a6885091a727ec0fc8ac08e1742f496992f105260c1c17e83d125da00ec16e82db047a09fc3858b0d0b22429452b470b85ba0b6c11e827f047608fc7b492ed00760a4c18482fd074e246411188d313822b6c2c88f6f0e16388c8818a5093830b7416d823d04fe00ec0fc8a070b223dbc3858e23220627a248cc27f25ca24642c88a6725c62c9248cc3a7085e2702469c2db05b22464469808f10354bc697892d325da00ec16e82db0b2208f413f90a514994bce0648f38a5e342f455952ef84fe491a85ec2dd05b642f2969d27925a54bb601b8ecaa1f3008c87c50b58e9e42d43a64175804605d2109c26b04254bae16e82db25d33ca472041c9805a0722973c26f02a14b7e96f874d20c94b960178fe68a9f3c642158081094604ac8d584270a9e1222971ce2325c31d347d9527985ba0b6c93c52df9c46387c10d52dd88e210ca96dc63d10b54b6616e82db04b608ea794c27f04790eee16e82d91e5103960728fac8427084c1dd4aa9828e2aa296bc2011e293a9e0148ea69fcf0b7416f8fe6a5ab10a401f8e6120f14b4e9698a53152a27dc0129168a5a72bb454a85d105fa0c2c22e811108b2040c45180610fd523ce47e834d11e54b4602592aaa37300ec00f4069a3721d42030c06100d23b2a967c2dd05b608ea966c2db05b21ff43fd83470ffd4b2e13d809aa593033c7b1488d811e2232963c4c708a20fb2958c143256143be8779088a58b102c9034209830a05fc18e838704114b0e72d848c883f107c83c47618d0a1d843a952c184de39b28bcc03f22f14afe01d83f4a07718d4252848d20761dba95ec4a322e14aee314848ca57341fc04452b7893642e47e550858952421295ac12b1eed4abe01392aea5670524958c63d091917be2f782f6a55f38ec1289002a3af00a48eb52ad8dfe1572890cec11f161d3c89052ab80663b2a954c133222700ac88952a78c16273a952d0c91a65447e88f808883a307441c052a388a244620e4c2e70391432625490c89c2b05141738e1501194a8628f875b0ea10eee01883baa53f1b5c37d42ef85de01ea942c12d1a091a6e0a0928480db01b434d42cf84e216ec167529d827204b466d529b84ae08da946d0b901113a569468c87027e32c24dbce950282049c5c1493f927e26ec4db851112814a66253917ca2bf12748be421b82b6086c8af529783561a7294ac429086501560e0800900aa036a949ce2325231d348ae40ab82b202aa947c25b0ae540762de901ca51b05040a58c80a0ff10a483f528b84e215ba944c1b104794a1e31c848ca50b049c68f4fcf817e3f3a941cd67026a338a88fcf8b0e9e447a940c11920b93a5674a8b94a46313c4918527f88d21ed22ffd0070c3617940ec45418c0617fc2a042cf87920b3a1ddc2d905ba074a144c28907760b1293ec14b171d49ee2078448a4f30a2c11e527783de0ca293ac5af0e6105d60448f8b0e9e1ae4711842b24c63bb40ba91168b83170493a4e859d0a021a93ac3c9058d05be215874f0e9a1d447c58e230d623ec4776816f116149ce2c68f069d2307bc162437f86fe3a441bd52718516095c163526f84ae3e6a936cfc1173d13ee72c848a89ab135427d84c4815709fc0554315940a280c18a4fdd807a3f72935c55d084210c2934c63510e1499e31b8870a4cb163430a444d896211326f1c2570b56378a906c4f12419498e77992619f1a22c258cc04b1631474e7158d8c8d373b2c710461588563522165c28b05950a368e9869a809b170427e8615009a0a3410746158b821852718c15901550b2e12b82ca8cb704b4639461589fa38c42a0804d009e185418a828d851a196c2be525f847e378a92ec1411eef18d47bb48a791561fa422188a68cbb197434c47ad807e1eb292dc58d1df9496610c8ed8a4af16547315255824e05fa929c5a70cb20f2c34b525183ce0cda927c3b10309242628b8908a49b090c6c7524b8796069a924c6c30f75491e16d82dd047938a60188e28a48b1d942455243820a04c406e5197a32e1d22767cecf0ac549067858430844338841108072a47f1e0c28f523d8c0a180424b523b849218f42b152398442388403d52378c7a04dc24452359e16158a1cac39507a548ce31e87a0a42f040c90b523184fe15f2917c4c50ba948b62149085a10a38ea915c49b1acd48a62c8824922c1060e0ac81829daf00d412f8ed6a44f18f478252258f161dec2855223835e097417581daa4430b6416e81d89edf09247b7521f84ea0032780c1251e011e860c287a1091948763b68eb715fd) (ReplayFast.packedGroup 6 0x364428818f0fe9435673f872f07dd418604b801903710dbe6cd8ad915aa0dbc11f824b1b4242bc7c5874f1626190e82b857086df366c67781230146022c7c5874f0c860dbc2c284351b2a3abc6d08da30c6a1f3624e8fdc86df190c6d081231b36022c35c808519de020c20f8d330526028c83090ef0f9a0dbc7e88da30b1e49a27e8c4b31fa11f363e6883721aa20e2877cda11b0609f431e8838a0c3368404282930c523f7424c844b1b2a164441b837904f9190e0918d9b01163e2c3a786b91c4633bc56c8ad5162641442b686291fba126436c8d950942368c32c86430af616042ea8c9904fe13fc8e9505195b22b5482b4b13814616142d185a11b2a36bc6d147e78cb2168487a85710af6190c830441f96263abc6d183b1083e105c6cd82930fce30ac3c690511b411f9e5d3810702da39b473c813d047e473c08787e69627366c394c0a31b2a41e43a7874d0dba388c64c80a3043633ba20fcd9b0e52365405192251856107c5898da0883f107c9128c2b0e5236540518ad915aa47146d1859921de2e9c82b8ebca38b028c2d086470ae608fc8e286b91c46387c927ccef1d1b086c64c441fa44a30ac3948d950526028c746841ea417128c90552258e52365425180a31cda099c1318da11b06482e2c891ab0e9e3c6491351f984f6475e32390f48e5305b41498eaf1c4e368c6d083b11b3618d43c68c2b0e5244061318e6c8f1b092c8e286bf1cb24972051c421193210ac6ca91012332368c0518c2b0f1a34cc8eb8e27241636846bc824b1b363f8470c91c4a3af028c6159101193210ac6ca91d71af216c4222849921b2366a8ebc78d014632642158d95220210b46c682930182012c20091d71b42168c2478444a3af32642168d8d085636548c484ff0a96425a3c6c0a3185632642158d95220246646d184b12342111405d80bf0b0a168c5d38d791b421e3431a8d9a8147440464c842b1b2a028c6998767816a4682051cc990856365488091631af246646d183b11b361294677815b02561d9c0518da104fe168c22284910b01466625790da8ecf12941d887671eed458e05b920aa20332642168d8d085610246ca50979892058c8db50518b462b6456a844b0932366c82b8cef0ada18a47ee502f826a3ec27eec13524221d943b78e1f1e4e2a2404580010006008c09090cd174e3f746ca8c99067a08fc711842b23b239027eec4171932056c69980bb2341237e46f808f1059130e011808c83d707ac26185029f3f056c82e4ead8bce1172296c52d1ccd30062fd84b924492cf62758f22964b310c0988c0096330c44180811295b7415c6244abfa0fa10ea54dca9b23f2306a54dc13d02723172381c0310e0601e2544c135010d04ce09982470119299e01e815b1ec6000c7ee4a4d894a493a069c0f501a5284e015861493f7425c5e248d3881a2c6241ec47701b51a9e2c4802b04a241ac2108d48823b1b7408e467588561f1a1bdc20103f627da030c14d22c5015603092ef00aa01ac59e837b140e19d451f90af0d72388c7f38b248ceb0b6c0568fa925ca048c0a68b2515122c3436380cf0da63da456d82e7005a1a9a1bdc37b25de019e01281051d5901861bd805500c2019c01e842b06120b7418582db05be459496c90bd259e491c00f823f04fe014472081770d8e1b247c586b10cea2b5455d89c3143119d601e80271cae022451b406786120c1c17e82dd06160b7c46989f525b242f4923801f13ee279c13f8051108a05dc18a406186f60154030867500ce4b649238fe7157609fc8288ac08ceb409416d916515a901868128061217a28dc96c902500c22bcc1bd805520361ae4711870b1fce2c82030c37b0856015441e840d25b2018497b802b1a9202242c285970d7219d4572406186120bf481281b5044a27ec0fd8061081a0c2c23385d1204a0bf430e82dd05be2084415801f00ca11cc3f1483d86f6015496c8ebd036a409418482fd044a20f44fd81fb0b2e25042b392ce93f742f450f483da5ee00ac04486b91c4618542cb8fe715ca1c2e9778e2a86f701541bd8a6714a620f44f4902514ca165c85e8a0b00ce29449778e6480cf405c3858067255520f641e90bd141520f652982dd05be4bdc41e817714ca08148dc900e907b014c88092f7201e07bc3858b171079234e16d9164907b234c572470b85ba0b6427581d886f74b64533417789be102c1f5405580aa05dc5548a6682ef015401c803300d60b6c16c842b02ee2aa45038adb25de1f1c3638f8b20361eec7d88af5047e048c1e3837a82ef015401b8aa9147d015601b802102ee0154505810525de3ab202ac177007201545288abf085605143858fb080ab05dc01089fb01121b0435e86fd0d621b5441e8a5705ce05147ce800b00a920f641e89fb8486093456f92d9161920f60bb803d00423e7a385c6b91c464bbc3e34177807200cc01b8021002e10bc4f38a0713ea27e412682e701121ae471192d913ea27a4184830705fa0b7418582db05b2088c4fb80c5102e07ec11e831504fe3b1c71589fa81530b9c48b406ba5de01ac38592d3259e08fc0bb8a3f1566299c21580a90b2e2d1441e86c71f16475a41eca67164a1f1c2098a0682ef4b4c967823f0b2220f40bb8a0f14991ee63a7874d1f16388c3dc4a0fa14a000430a4177895205dc9698591087505de817883c8153))))) (q (q (q (ReplayFast.packedGroup 6 0x106478144838e9e120c3a64d958b4215c26c6c04b081a312420184c71bb1360e21a907111610136205804c9af3009c71c831e82ef3b1c00b817699df08146774d338b2245e2677c59707a932660fc92e2988310a489344bb804a126c08284ba985709140e24bbd882a39325d3c03723f52c4e12f86ea95b30ec40854ad78176393256ac4171c4d2b4e12c89e59c963e6a4f1c5cf08b9269e93090ae933f01141cc485f882a3c6a42dc023188120ee30587f2906f092c926483184ba3d922ffc5ff0a8511ce4dd84731155203630589ba9013182c2c389ba9007052c88947d3805602223e6c60b093a19fa3e4c47b0a49113e22789a68eeb006c00c80768e533b0c80d47158486092c6ce4673877a2784334c3bd0ce5199633289e1077a1c52332c6690cda19944cf46738ce627921dec6790cd60ef238ac6690cc6266a1dec67113c50dfe17f83bd072e0dfa370c42d0d5746cc72046a99e4e421a2f9c26320551786624840d00962ef484b44c1825a3a9a198c6b1101908262639136814744dc2b6845105e5008664c8021066235e42608ba7017202bc61582091b2a028c95244c1841236546cd83311af200840518053007a430c260875101661ac47c08d328413366c1988d790042028c5698ad7017e02f405b8d33174e30ac0a09089093e041c01e80230d721af435f8e230d623c843e3804100ae077c10444c1974e00f46cd833101462b4c56b8c2b0046051c04383290d721af471186b10f8e029435588b08663366c1988da10042130461585e11a6602d46ca8591014610d43a886b1015a2e9c4068c988bd7160c2bf86590b8d17862608c2b0662368401080a30bd636540588ba71932178478c8cef209e04ac3648f770e82368c25790db0b5a1964204857b21e236322f0c6c70dda17822f5c3311b42028c2c891ab0e9e1d3436e8e23249d17862608c2b0042028c0588ba7193200f4720827f020204f47688a4d1b4513061988da1049613046ca859101464adc6cd44c189822e9c20b8021017617ac69944c1898217822f5c3311b4246646d1878d1b3517861988da104963bcc7c5874f014636542c8843489830cc46d0824b1de61afc72c86b90e7a388c3608eb7014632643e3827f19de3b446cd8da3026a2bfc31a84c709163f74228927f22b23632198c02101460cc435c8e230e7a13042f08d33017612c464c8ba70f8e09fc2d1857f088a13c420482551b1917866778d9b06621ae470f8e2301463a32260cd951b360cc47c5874f0146430a198cd9b066242bc6154331866200842f08d33015a13022f0c3311b36000c00080a319de3d8c64c44c1804a2e9a198cd9b066213048568c2a898336543948d330982053413d902a898300840568ba7193233bc01e80a304ce1304363874f1c8209fc58987350471130636e8749067a08e413f80668977116435444838dba388c10d4331866230ac01080b1174e326405a8d331e4a33ba20fd0571ce10cc6869808685c71ae45444099829a46ba010cd9b05c600846bc90cf0246026413781491b050b8e0108d7905c630ac20f8d951d5e16c46d1844b0962366c6998ea31b424b0431a8d830c9e0eac43888511ce621d433488770cbe124c198885f08e61fd220fc2e3185600846bc8ad915aa107c6d082730b4a1f6c2b985eb0fce4b04326441f804235e424180211af2107c93a8da2883f366c051863509420dce8ca843685c700846bc80a305c636841b9836f1b2a12ec7c5874f1b36107c2c68dae883f00846bc82e306e60dbc6ca84bb1f161d3c20f80a30b0a16bc21c8da28977022c7d8823f174e425c62484c11f350dce67780211af2363425d8d95162a0dcc5d386af1b3615460118f8b151112ee67782e31b4200846bc80a30976022c043823f00060a2c7cd823903d60cf472e81210b0a1b8225dc0211af2028c7c5874f086a120e2c2858d083f1cc46d14373804235e42d88b1508962e9c25880231c7634ca1b7c5b1128d0b8e0108d790b4a4a3c0108d7904b618a417180211af2169456c8ad50fb61fe441b85eb0fce33bc6cd864d1b463f741b9867d10610b8e0108d7915b22b54117c23f01b3415c3ed40918b4a1cc2010cad915aa366c06c8c2b028e0084677809120ae08bc045823f0aea1f9c31487cd1b4508be35f8f8b1cb21d3c2458b130efd02466cd8091083e34cc06c8c2b028e008440187c900fe0a4c0518da10496022c3fc91450d721afc13e84990e2e396424586290aa218d44048da30be219641e581a9022e1a52010cd9b01b230ac0a38cef08a2366c06c8c2b045e1ae40458a89049600846d0905107dd08be6cd80910f920364615807f083e34cc0518ad915aa387c38b822f098e415c6d0824b01161b0475b8aff1b463d242598d95100e16442418562845f11441498ad315ae202488c85e109762e9c11384cd0fee1d2407b87751932080c0fa838d02c21c5206cce7901230dbc615841f1a6605346778d830246366c830809104ce368431e80d9052608bc3b28f46845f028c7118e1f0e920cf411e8c9904fe3904715803b007a36345d3840d218103660a68d831b36099c6d0863d0122020c09180a315b22b5c56a8233045e06cc2ea8c990bae43543e9884910760a0406c84510be217d4245886b10861d941718e1f0e2e03dc2a2816122da1de426640d9a26e216c2f98843068e) (ReplayFast.packedGroup 6 0x415c6d4811b205a466408545bf895e16fa77acf7b24213bae24e86352421299e5d68c9f007a299c61883991b513a5e24a857a94cf2bec5d68da9193e3a5c00680b5081234e46d28107085a299c6794e97975a379664f898f1b51130684184c09b8f10b47b24dc1808a10b474b454f8c2e399c2f1856c802310ac0ad8f63014a00443638e230e9a153a6dcc1eb046d36162148f6523c2042c3a685930f3535f694b823c99ff0a2c11c4cab8b4611124eacfd7221617542fa81da8397099c58241c3894641d483c4057804e015a002c1cb000a070a4b4c9691aee36145d2496992d2370c0fc8bd892d307ec1008bb292bf1714797459d864219e42ce450f8a1e258a309c95f0c26258428489688c27145c28889d48b3b1674309495f8a321434289895e9883098c11b417f82561b6c0ad800302fe1bc48194bb988564b7a4d3d05d20fa4a5204fc023013e09523cfc49b08750ee62c0857b03da140a10dcdc70f3e086c1dc8e4b1b810ee6620879f043640a46e38123134e37047b083b9216211443cf821b19fe033c814814d0216048c01980ad012e1da436a825f1ece35f21dcc79f043632ac4d38dc119fe371c01980ad012e05b42068db907ba01141dc8de4934f1e7c725821a8f3f371c5dc879f1b82263c655479f8f3e086c4d387671879269e5dc8105004a269c6554d45819e0094842479f977200943cf8dc1081236e467f803f1b8e033c7ce84590d5e1b4c921479f977232ac4c78dc68437371c22c8d45043630f409c879f1b823b04251908a8f3f351410d8c3d02722be45dc81010f3d086e10d8ec59cf239b413181509c8f3d3c8584de584be35f26e5c025208531068fe8c3c8dcb04f425d46cf807e310210dcdc71b9637046a284a9195604f422c842b1d8a1b3c372821b19fd372e6a28af9177200946e58409088236e471d91f51955372e57c80c115f741648584af98066105c79189e19e9e0fa24cec26302151ebe081885c8773351473c8e6d0246053411f810b077218f41338dca877300bc57d8af91ec20b9c067802d01061db43b287690dfa1cac70f869d0daa0d6c1ae80f7035a07c41c6831d077205841ed479fa1121af4399c6b10daa14822cec79f0b390c6e1d9873306350ef633289e1077a2672227c11b0f5e113c61846e387ba00fc3714de1804e391a6e9c033081a012c03c4d4f9a9e36b60fc8d85840a00826a7cbc103f62e7a332c6530cc93426014919a8513095c1444cb58b1241b2657c0b51d390eee01c83ba988f16ec94540f581ea119a552c06b15492cc602a8b30978704c477a40a7885a029a586c0831fc506ee01681ba90af020c7754723804a4612290c025195d060e35286b48237215c856852103063ea408d800d021e466408583d7225a226a290c7230306046c3b3800c83073ea4391803710ae2f0c8568dad0236003420484151ba6379401f82051bc2060c6a791ad0246342401284591e79060e08d800d1f5237848568dad10ae2f0c20a8de5040a1c8c24f805f0d6a1acc3528f210ebe2c3422f81830902114489b84c70a4a14842c2859509e23e8408541838c0e182c08584af0b5a196434c84970742060a586c8571786046c00684091ba610546f290ad1b5a08147d4805f0d5a1cf43da8cb48e4742b46d688571786046c0068723126a37941028c47161a008c04486bd0d620c7c65a47238e46131c6238b0d10ae2f0c01190ad1b5a36140fc901b1e26385a7d4c857020a2f0a726c1f90046406c70b86bd0016476a588c4b101811c8e62390ad1b5a215c5e1872320163612391cb0d10ae2f0c01190ad1b5a046c00689351efe379420482050e46374a586d0ad047e113c01c81af161a0fbc0eb8fed03b52c36856844f09b613b45888b0d0ba9215e08d800d215a2c445868033082e3c8c1f485f110ae08fc3758c47089e2b5e26d85d490af215c623811b001a02c47d484171e4642b47268449122a37942d68e9f0216399c30589931c9644b242bc0330236003420b83e908a2215c6a791391bc2127c8a2485795ae046c00680bb1bca105c86e885695af046c006841715ae046c00689351b0a00ac6a79139011a1af436a811b001a24d46c2802b0066105c1f484510206217468448578216182c42b50ada15a434c6e98d4f023600348608bc321aa2b4c62350d5804638ec3578f8b21123782869c11b001a0dbc08d800d215a353c05b80bd188e32d45e180231bc2433e7b69088a15b32d48608bc3215a311c8678dd3133e3782867c11b001a02fc20491a0a183046c58a800ca15b046c569800ca10b11647b0904924853d8624d8f60a0c300cc272821907da07548f48edea0a3048c25d4b0f9f161d3c86149919f161d3c8b5411b823626445e18b0ba36e3d3c62449919bc232d44c7c02509360414894498d8d5a3e7208dcde11ba610a424d84330e9a1cf465a87b508c2095427880451c46440c0f1827f014a02043a786dd1e32414462383dd085e2c3c5858d090436109c6a784bd0b06141c32c84910216116424384850246046c3108633205226344c7878b083a0f8c3bd85050cae2642828d1fd1bc1413e011907f1f61410e21490849fbb1cf493f4f65808a196474bc5810af609fc2788e969e8f13c47d04e9d8962112a746cea51f4d392e05d8e9c9c7300a430a4dd9848635226d1c13d208536868dd90989b37)) (q (ReplayFast.packedGroup 6 0x8ac183830b16721c3418a89e714124bbc732870b13ea27e412e92ce8e1b0b7416d870d14ca3694505470d85ba0b6c3868a371dce1b0435c8eb71c461f1c2ae470d807a0b7416d82051e521aac155842120de1c3259ccdd7167236a62638309060e0bf41858315099636a44fa4b3985ba0b6c6d58a371dce1b0435c8eb71c462ce43e3c4211e521f1a6ebc4c714ca132c6d48a50967336ac5a38fe1167136ae26384cb1b520b7416d8a191b4b3ca4731443985fa0c242d883950456168c217858514a62bd45798a1f087200f477986c10d723adc7118da520d6157455d84c71b5300e49104da585ba0b6c21092e89b0b152c2d2805515cd360e2a5805505ba0b640f781fb158e00c474481d2904f20ac4138509104935c62e985d1160e27042774b078ba2117489b4a0780aa27f42d18a0694d336b4184830705fa0c2c18a81fb13e910e64fe85b113ed0e562c285ab0b3e16a41ca85a7087229a45834d399e521aaa681ce23220529a62c285ab0b3e340c16e82db14d24bb401d8f29139129a62c285ab0b3e16a45988d030b4e0c241858d3914d24bb401d805108163c0c528925b03f2009c8bf4d398b0a0b7416d803d25e9340e184830b14a627dc976805108163c0c55d8027168304145334a579c46295a583c3950b5227f42d38b350b562b9c2c2859f08720b7416c8a5d25de00f45838e410d561b340f781f90e222b1c15680350752487c0e94b078b5216ac5738a5d072a169c59a85850b3e10e4598842d16362c1c3b68b2b0c6a1274242803708161f3a583c4211d6e2c1a21ccb3108722b9c5148b3513fa2974779803d0d821ae475b8e2325d61084583cfe1165510e621c8a471416279c01e8b071c461d3492d4b0785ba0b6c52b44398872294c3c8c9f708561e4252bcf29220510e616e82db047a09fc52b89e9141210ac3dc843894af3bcc36086b90e22388c15581ef03f219d41dd8a508f23008c6a44395872a1ca610c83ba8e1718dc1d487910ac50e562d385a90b3e16ac2c2872908260e5410d8a5315ca2b9c2158aed094210dc3a68e230e150e562098b310ba20bf416e82db047a4b3c13f8263072a192c0be8a5716362cd452e800d1c560ea46814a5785b60b6403580ad14ae2c1c0858b41123218f4424c843068e2122583cd0915fa2c1c71584a11c461d3486b4a5794d2295c684c3a91231327e78590d68e5316142d5859f0b52169c019841316620b7416d823d04fe1ca464f8a272132282a64fc7bb0d72388c64f8a5319e738ac5724c9f8d72388c16e82df193e29648dc9102993f10a435c8f8b1c461d3c71590d714d21284530472995ce28a458d8ac70e52297261ec03d08561abc39f874f11624b741fa42c3858614c41ec830d04492eb69098bad180e049460c4c31987a18d461d4bad827a3a1a592c13117fd1a6e34d928291d300a44744add9f22347a533c42b1b051c5638a8c5f048a30a24ecc02f0135275e5a88c3904023082474c147215e408c07148df90d621d428b88de91cb0524006483b828a32c2309c321029604dc5ff45118a22184c0a392848c272c94288c145025e3a3a287c8e90a12239210ec613043a276428789d6889f009422c9242889b182c4a14321889a2eb41908de500190c8664f83211a7212c453384470812369420a8dab089636a422c844d175a00fc082802514ce267c6188e79024633cc06780dd0da21b5c369873d0d661d7412a805d0a2212042d6849d021511361908d39089a392c006444d993e11342c290e30e9e3e2c41d8c311a1233ca226c3211a72299c2278dab15ba113400688550b26042c25991931b512b7656e841700192b7664f844f1b5610346c28da4889f106456e90251076299c2274add94ce086403d803115b9113e13e844f10652b8e3cd90770f6920ee41d8b0b1b4920ee64f83211a7236a45338e79024610b4725800d09363d843b28e590e7a1d4c12a843109e216142bd8659021644342c9811b204a36aa3b7c42b219105be011816e864336a4190800d0ede105c3b78321001a05b45338bad093e041c20a8dab021e11643f687eb095e238c41d810a90b3008c867476f864200343b7885895c30d5c3758123047e3b3c246485982360c840068a67088e12bc085863510b11dbe5338e268d531aa43b743218642327a56ece2909ca086475a801b23d207621edc02b1d510c865718da5008a04f421584a315c22b748328ea70e9e1d343a8875718623c64711873d0d621d643798e2b20ba01047c08391175a0f6c8588451091a4174715839108560104081832103090f6e09e810308b20f6c0c24ae3a0ca1d443588dd715c610346b84dd78076012c7c08bac95c72b8c6b8c98f17592b8e0b68a6700664532533ca671b5235c43a78f8b15c602b48578c3095c736a4571800d0936327c2158d710eae1bcc3a887590e9a1cf47118a671a72031c0208459027a040c7ae818502be0f6c57d43219c56095424081e30ce20c846eb43db95c22b742068419090236946d5860b0c2209541d984f507b52b8e53380b101762b8c69c4d71993e299c6b88d39017600347d38da89ae335c4571cc3102da031c6d48a670066105c1f4845115c62cf408d8141233240ec0854d71993e36a453380b120ca0032571cd7102da299c0198da915c62b7c04281410056031c8438f23082e1afc1f48e5908a2) (q (ReplayFast.packedGroup 6 0x14140288abb05fa0c24185822b03a608fc2c48790869700e4765430b80a22aec16e82db00623f9c572823d043a2b9c02a8a5300a22aec16d827f259e3da411f8a1f0f7247c43948af285bf01444e08aba843b014455d8935043a0bf4184822b03a600e4049825f07be10244a38b11088908760288abb126a2bcc04985d30ba20c2417e82df1e46105c96787b3039e0d2a028c05114a600cc10e8a1f00564b3c11f82dd05b6022435c8e23047a3f9c13f8cf2843b4b3c1318adf217a2bd402881b50126174416c811515ce01ac0568aed0ca2441431e8842822b02c48f64051843a2bcc08a8a1f25da024c184830b00a2102c183c4fd1d2e1c6208ac11515ce27dc01392cf047e0b7416d8085060e08f452986b904fe0d3601e8d02860f022450f42238cca19cc4d14115844610bc10e82fd13ee024c2e8830706160b642228499095e12c430d83d9152a045408388a7112e22b444d85db0b39088e10e841515e5087618481b505fa088c96780930ba61744185850506f60874277856b0a960154573834d081243841f1861d08ce25241e9c4910af50d3628285d10ba613bc2a5805506120bf4111809305b60b641e98927125e25044a289430bbe188c1a6866f0b3618fc3bb879c87a71744473434b8a06187449f421d8a0a0c240da82fd0446024c2e8834b09960154573821d0c3a26ca10ec5050126174c2e8830905fa102430e850304390d2e1bd8309036a0bf41118093060e0b6c16c893112520ff402a8af515ce2aa42b68adf068e0d2c49988d907a61a3c1e881930db10ff618481b505fa088c1bd809312c213342c382db126214142e882dd047a0e3c4b3857907f9133616c8929036a44121fec61d0439024e97b809283a70b7416c803903a50e560598e6c86fb05348d84315804a467a13ac5d108b9084e3bd877109990766173892a8127076485e809303b20e542e985d106120bf416e82db04262cc45038b450b6216b457a822b0c32081418a84ef047a15dc41384411361084e93c809303b20e542c2830905fa0b7416d822b042609d45798a03165e299401e842b062a29a469c431585b23c3213ac21305fa0c240498395045607642c285d30ba20c541be82751b52270453484ef104909d62c281d90126084c1ca831506fa171c17e830904560b6c16c8205102a205c40c83fd0c9609d40068347069a206c346882c8c97174c2e884ef0d9a2b1a1fec2050ba617444e084ef0c96375c412437d8ba20b6c16c8ae700d639e40a68aed0ca22b7c31e88431ed2441218ac2dd05b60c544fb8ae70f8e294a18ac2fd061208ac16c8f0d05fa0c2411585d30ba20b6c16c8a6909de39c4976803b062a0ff456384cb1cae248449489310d5e1ad40478ea10e2223642b182b1069618a41d0837d00190ff697683fd007629a42e882fd0c3a192c6eb8a5112a2258c72b846f2345192e16e82db0f8d0c564fe92ef1391084e049839503b2174c2e885ad04260c5422089c10dc10c5617e83090456174c2e883150c9646a42778abb06f61b3626588248c97086c2e8830705fa0b6c16c83d30c962b7c31b884912310c5617e85d10c320c24115830705b21b348d483d30c960c54102882b102e206c41683510ce2042a366c5d30ba20c2453484ef104e140c204881c8427084c0ec85ad072a174c2e88af316421c2c36691a909de1c362048e708d9b1744366470b872a076422089c10ba61744370c4ef1ce11b36325870c862b282468489f884270fc4049830903b20c2c02892ec81270764385831503b20e542c28093042649e4529421385b60b742168f290d99024e6c28b3125ca00bc2e985d115ca2c8458d80af0b5e084c0358b2909de2b0404984cb163a192457e863910d51b367158e230e9a10d493c8ae6862b076497283950b0a0c544f386cd0a9601545978b1b25de360c02286e08d9b4b9401782dd05b22cc44fa80ad00d62a9458d92ef008a10b47158a190d561b340f7871103a63dbc90f49f5a5ca00bc16d89f502fa4bbc7b48a2700763b2a513d0a514332cbc9778ac703f61aaa4fac5d30ba246a42778b0693cf1c2c0ec470d85260bf418383d3168e3424584470b8ba21c2a18ac1d9072a174418a8a5d0e17105c21cc45d21610c5602a854b1ae107661ca8585062a10e4385870d03b229741a992d114b10d4e214924883b316141ca831508721c2c38682df13ce2cbc97792cf03b22c6c3d98e65158d07662c282dd05b201142168e2b0d561b1c36681ef1b0607ec7c58ea10e222cc456382ad006209740ec808b001a131c1a9856293cf16141ca831508721c2c4fa870d85be28a451b8a0b08564bbc84c8a2713ce1d5438882ab0f661c324f3d0fb00a91c2e18a839505ba0b6c3858a2913ce28dc50580550f8f3ca465a470b88720c541ca85850f8e0154503870b165d1f1e21c8315072a16143e38b2f25de398c4fe47c7872a10e416e82db0f8e280c5328ee7007a295c35c47c78b0a0e5421c82fd06120a4c11587c713d227d69778a0e8f8f3b9c01189c30d8235246eb8eb7213d10e618a8585087249e4573879194a61e4450f4439862a161493c82dd05b62b9c52992d115ca3ca484c4315872a168c18a85d30ba210e42778f228e1b07ec50c44398062174420b9020862b16b42d185b1072a161421c8315147e2d14503870ba5de398a18ac2fd0612) (ReplayFast.packedGroup 6 0x33942ca85668bcf0fac2b8844101910bc68b281af09d600e417841f7863e3aac902411583ee33745388a6d0c96102408a8f23230e46dc27f81538be2175208ac1f719ba192c204811517f6179c671815319c20c1c66b8b770ce63dfc66a84cb020a3932339c11517f6179c671830719ae3b9c35e86b102a633841028a7114da131c7eb8cd51c2e002c774464b83ee337408a8bfb02a633842f38ce3060e335c66d920916ee105c66f864b23323392325c1f719ba04545fd830719ae29b45388f23098e179c6718aff0f323c9c7eb87d319a9179e63481f719ba29c453685a30bce2ddc59e8cd50c96478456d8cda8c9704545fd830719ae1ae480d45e783ee3374634811517f6054c670830719ae014c10280230182251c2778cda822b07dc66e815319c20c1c66b867319b6045420b8b77040a31a42f38ce30b4647843568f148bcf054c670830719ae10b401f82050b161aac13f8f5919aa418c2658e5703561abc35a82371d421bdc38882630ac600142f382b08c33443c4ef456799c23394733860b12d904562b381151ce242c432586188acf04542c290b108a239c426381f719ba1bac2b38ce30b5a24546728cdf093218d457045e786a2336208ac1f719ba054c670830719ae045410281fb16ee2c4c66a411583ee337408a8e710ce6336c0a98ce1060e335c5bb803f0bce162c671901719aa395c8fa8c688ce700dc0fb8cdd02a633841838cd708124544738886d16ee081430c864b0bce162c6719017044e099c48d464b83ee16b466e461996ee054c670830719ae081467288e30c16250c7c3897a8bcf25e47c38940809f013c280840283ef0c1c66b815319c2179c66a81fb0b2e192c8b587550d4a07dc5bb86191b1a336a30cc30719ae054c67085970bce33540fd864b22d61d5438882ab0c321d34634827f0e7a00dc2178a7114da095427885eb04ce08dc0508e548c97126c66f463f9eae10c230dc27f20b518660a98ce117f60c1c66b85970bce33545098c688bcf054c670830719ae165c2f38bfb0c320d4c66d4619860e335c0a98ce10bce186467185970c36062c2f387bb17f5062e3608f8b1d6e1d3c21a84210316312230cc5e70c32336c580861b97f6054c670830719ae2ddc4e18c688c330c1c66b85e717f6054c670859706a517a63a68e232409179e63481f716ee054c670830719ae165c5388a6d0bbf10ac21a874d1c46481466d91b7189217c456b41f783ee10ac63441f7860e335c0a98ce1040a165c901843482a707dc66a815319b624d466e84290bbe2fec2f384350e9a388c9028c688bcf0c1c2f38cd68bbf054c66d81f719aa24d466e85df162e2dda2f3c5911fbe338a2efc1f70ad633520a9c41302a6102c0fb8f0319a9054e0fb8cd517f624d45bb815319c6008c66e830719ae164430a8c6882a70c1c2ef85e70196102c0fb8cd5106609dc0a981291001179e0fb8fdf19a9177e0fb8cd5060e16d493d8fdf018107de0fb8ce3204a177c66e81f719c60c1c5d380c11779177e1838cd70bbe2fec80d86bd0d62179c66d841316ee1d1463445e7860e335c2ef8bfb203600ac0fb8ce320fe40945bb45df83ee072c67141f7860e335c2f38cdb03ee2ddc01381f90bbe4b8c66e45df8bce336c0fb8b77007e0c1c66b81f9004e016c63486ad085a388c39e83f71c5613c413f85a90afd07de2ef8bfb03ee106c66e41f7a2b6131c2f38cdb0a0a0c1c66b8a6b14de1644214843518d21d3c3aa874d008a3a8437b87111c461cf4852855d20ba1ed412a82830502151407484f70f021c740fb800506320ac22f3c5df17f6102c7388a7114da3eea2efc30719ae00ac2ef8b771de607e435e86b100b63e5c01d8ec719b5177e015830719ae104c66d85df19ba164483345df8826336c01585a918d213361858088860f13345bb8e3f060d174e24d8ea88b7b02bc2de430797f60c1c66e91fd19bd044607581108ad7106490340e5a302429421a8a6703e607f43a68e23014a0e4407244cd99be31a4183898f19b90d2e2c487d886470c8c7d64307899a338c7e08cd5060e336c1a5856b19c22b4c5fd8251082e2ddc2e8c02b200640d22dece6d25ce39e22b5c41506970d2c2b5459b84a23bca1a5c59b19c2170c1838cdb007e3f0466a84cd19c60d2c5fd825123fe1f4a183c5b1060d167679184bf212d0c1e58a840916ee166c1838ce08b37458c5fd8fc119aa133467182510fa61af43588c690af300f472b44cd899a33848518579099a338421f85bd002a137c512827105660aec1f385430b021a1c0214579899a2ef4670456b962a2dda277c03f23ea016a266cfc1162a2ddc7518c6919aa08045fd8bad06510ff6250913e87b310541f543cf826a126c03f83dd08661d3c7c58f19084e022c2a99210873b080469a4377896e0ce62d0822c81e70e74079432d8bce0ce217ac3770e7108462f49014841317a419682f481f303e44c2407786d63dd203ac4510411012603a8049008e48e203ac07500ee084471043bb879e3f421bdc0cf0db50d2e05b84488617478435c4309895e111216fc49b24210b760c9899a85b32a2435e86d5043b033c22741d3a4f20146529805115760d2c16f830b13ee00f450f81d315e6014455d801705ba0b641dd84e503de076c11f900e83a70c2c0288abb06120bf416c850504563c3410e8ae700aa)))) (q (q (ReplayFast.packedGroup 6 0x304a4a8c02d12a10eee2d783ba92c709c48ef466d8c021752334c66d0cd125860988d4485e309dc17847d3882e1f4a053c0191fdd01b601180a680cb01940364951849a385249fc41920c119a62c286689267090484849318a6e238a497d0e50ea21ac48c6431b86320c6a105c4a3041524ae8f0874c9253478497048f5801e0702023c04b008e119a479cc05026231521a3c8f3068e0d4447a49278066278475e491b82623d8248cc5930435239e7e38b82913707b4741857a912f37a4245486da0ae0faa38cd0b11ce211442638ecf0915195e148823d046e0d0413e43d188161c621d9cf19094218d424242f989721df439682f90cad0cd60338b25186d0c060d7825d23850bfe006849b1a950bf669f849b1a79044e17f830105fa0c141818e7a81d7278c0b14063866a03ac031811285730cbc15c83d086db0e141d94327864e0db41e846c38d86022a435cc110b2230720f6c57b03da1602424c4eb0ae1210e0159114863b07ac00f420b8856120c21b41df870a077c18e820a8317164431a84a10315206e2cf857a903312949434801848e046a3e9c03307d11f1e2508c9f15fd1ee609b824f1d9e12223c8c49b08563aa22f3c42b2519062e8a9818a86ff09942ba42cf91a61782144d0b9203508d6253916a834b16441258d488317455c75290d680e30f2c7e840678f72019c0968147170634540c58d1d00e233e40d28591204a347a038c147025a062c68e8123027201dc042851100ce2e0c3dc8d1500e22a1454180b9043e00cc0e8c2890ca906960a3812d03163474042806717061ee468a8029204a2b748ab8f8b0e9e104c3cd8d0e8317048c0968147027201dc042851100ce2e0c3dc8d1500e200a40d281d119f2062c68f901719da3af4422824303f6131c13f8e170356099411b418b99f2092c8ab8f8b0e9e1e6c0c58d0e83a3051c033812d1706048c09c8077010a14443dc8d15006601c45428a830caa074456e86a719da06bc11a41d195062a140198655202e09c41bf82bc834b165c2c4859319f2347c69080b9078e311c138864703a20b3a038c07108323472038c1a519f202e403841a58052165c2068d0f20ce08fc121824b19da0bc468f407180520f1c63a842b034a12642198ea90e9a08fc711840d1a1e4174715815904fe067c03882c4834b31d41e381a502b21034687864b20ba347c71187910bcd1ee60a3812d027201dc0338e4b17051e76302860307fd1dee13082f080cf019c09c812d00ee051c01480851a2a1dec67c81050f3a2b74125926318e91e760828cf900a631d43ce8d1d040a3c5435685a323c2343c4a38409088a405c0cd8227110d1e7625890a28ef7051c033812d1a2a16c409c812d00ee051c0338d150eef02fc74e4067825a051c04285110eee019c3bd879184e22c148ef8d1d0b263482033c12d028e33e40338c748eef04b40a38029010a2b745428a830a2204e403b81230f2216342c885891a4233e468e83c9009a343c63a84290f3a3aa424c87768f3b09447e08cec8f2304b40a3877b80522d0463a477781121ae4711842b007a498c8c880a480cf0414014806714ce0a6493147718c8e099487a47398c161a0a394c23f1a911c2e12d903e861b0c3417f822a86cf0d9c2ba46e18b46153a36dcf19212a1222366c10309011a3e013904280fb16ac10f80b900f919ce12283208c97417483e91f08bcf1d3487142ed80723f5c17645df840a4602270cf5721ad08ee08a8c1d0476046c1208fe51a69047608e86c68477045460e823b047e34d403b8d6715f6033c81581231cda116427086eb173207e42b2cf151e62113a270c29319163584064842b0936106431f83978b2e35aa11dc115183a08fc1cb81af006a076c11d836320550456121824b048e045408d8d3509c2159403b812d00623b6410c8d6b1e4635842cb912f189235622b3c0d3080115961258115173208fc123811b048634d427085671ab200fc2b28039126a3b646b081ef22f63e5c14c86ad1c46440c6454567a282159614989250072488c8d28ed889c3092c08a82431a6a0e5e5598ab71fad045611f8115048613ac9678a9120ad07de21e844110c9045611f857503ee090c11f8247022a34c43238d370c52051c0148307893a3a6a0fbc23f05e104568e38d2a80ef01dc2b281f719c204541838cd71b36409466a824519c501de2b281f719c2045411f830719ae2ddc03b8cd5048a338c5d3856680ef15941838cd7022a08fc0fb8ce100ee338c1248cd90a5600d40d78f6906c613940ed4077a2ca3a0481384e1072e01dc2ba4565822a08fc1838cd717f6090c1258cd505e2338a0fbc115060e335c0fb8b770aca33542f38ce30496162c5fd8115047e1bac66e8a7114da177c63445e7822a08fc2b282f119a915961838cd703ee2ddc08a823f04862fec3758cdd18d210ac2cb8cdf13b2048c21a874f1e323d820fbc30719ae081408a856519c6092c1228bfb19aa00942f38c690c9610240fb8cda8c970c1c66b81150aca338c1228cd504962fec21cce7109da10e22f3c56519c60c1c66b811504962fec11f85668acb045411f830719ae0814029850505e2089c66a824317f639b401b85e70aca15cc2d18115047e0c1c66b82f119aa090c5fd856799be40ac09184bb19b9159608a830719ae08fc1788cd50482336428285650c8e) (ReplayFast.packedGroup 6 0x2a7e17f842f1aaa321c6b380450b222a7c54b4a9584fe2a5254fcd4b04921644643915b098e10a421a874f1d42158c7b88a938b4e371a17fc07705fe34ec63f8d3f064204dc5498a679506086a17fd02500ee01ac54f82ff1546351c6418d57026e10ac2cb849b0c7e0dde2288a5085ff40940178a6704ce09b409182ff085e2a4c54e859721be2b8c84c874d08be09fc711823906ee41742838aa982b2125a54eca831ad90bfe035842f153a353486f82ff15431d3c78c905714b1299e03b90251902322409b90df0e9e099c3bd8c7d14ce07ec51b8c8d0936168436d4a9fa04a35546438d4b1aca10a4022859704ce1dec698824103f61aac13f905b047207ac8f94a97a14a09fc4fb8a9589e217aa549c63909422a468ca9116951f371c10d4a8d8f361d3c3a68f1909163f742444a838b42371a1b0c24906c129c621a8a6d8e9e126c8e64a6b805e05441364a679902090463e4a51a0ae44da51fc4cb03f628fa1b0c63d086a1d3c78c8ea1091601d42b142fd89362e52103c4cb0f71080e36986f703e103fe3b486d501bd039e07f820705fa41cc0738c89010210a41b08d6481cf0bf4103802701fe039c101907317ce3064527c081143310a41b0c3a32185039e07385ab040e009c07f89fb04de40ac03b80830fae33fc0d5836124e207bc06786e28747009c01f83dd074527ee2d5896784b20c5467f43a38e9a0b541c5c74d03fa1cf42fd8bc4862b141c35d42fd862a03fc17e838b183a35ac34d90688717081c07380ff0b4a0e2c1d18967040213ba4b3c429155e2ab46b281fd086612846e38d6c87473224100906922f63a542c9896319190e2e60d8be7206a1f642c986ad183e19641d142fd840e03fc214850507160bf23c0c41d21610c5618a8207004e039c07f87811ad640d410086ad233e1cf42c28593178a3d1c6b74781885209cc3ed85a50f02259c49590c292cf01ac52790568f031f6c0358aab20ad0c56282820701ce03fc214821505fb2ad45588d671916430c0fec081004e00fc21483dd0e9e1d343a88e230e7a1ac4715905d178a22ec02d81e3072203a40fe871d0f0213dc25e8426842b09cc582420785fa0854073829301fe2a345478021062a303c63e89671a6a162465a917b13f6078c10389b092cf2a44035822f1b4d0c5610a8021151e2a34073829301fe31f44b38d350b1232d44fd81e31362081c18a4967952221ee035827301b121ae0678b0c842b039c07f838b042a00fc69a8a510b0a163469b8c7d0cb226341d1c03f1c461cf4881923117890e2e7fb80e686ab196444d42fd9f82039a101d07f214101a603490a683eb0ea415840e781fe10a42178a1914ce039c01381f51822350c12882fd1d5107d60138ff903f221ac8cf40e781ce30448fe8d3e81cf29ac853874f1f163b9c60780250072429c3a78f8b1dce2844214874d0e7a22ec3a886b10eaa1c447a98ea10b2227ec2fd803f10f6467c02c8c1b03de07d410180e709ca06bc76c8e1d03ae304c4b382e1047e158c28587810e3a0e8c156838b06a929ae2148c1d0476359c01185d294cf286407f842914ce29ac6a18a6d0b0a163410d8a6f08661d3439e8f47178929be21782fc94db2a5c54980e518fd29ae01384291bc207e4358919f0ea21644915843294cf299c694805314d310bc9794a6781fe2864029842f14a216449798d34943303fc50c8a670d9f009424d86ce94cf306469f8023022a4ae250cc0ff1432009c0e58a671a8240d410086ad233e1cf42c28593178a3d1c10d4a67804e37840fc887b0d5a467c39e85850b322f147a38d6c943303fc5338a69111a014c2178a191a5129a6029842f14320082533c4291fbe167c26f8d310936430c3a78f1901451b3e08286ce94cb099c52cd13708a240ac2ba81232575295e7af8de094a300fc034879a85e7052c7cc41f3982a47f46aa41098b1a3c2207fca5105260bcc696802715422a7c641842b007a355424d8fa722521d343a8810901fe388c35880a51c82016c1c881f31f59294e36980da81cb00f4215802701c929461798d2d1a7607e45288c15022a403c01e8c8294a30bcc6968d3b03f2009c5288d590b2246046414a5185e634b469d81f900a610bc0e58227083a032440e4a3f8ac600141a882b0946f165c1fe83a91de1289e17b824101510bce7e08d3b144e305408a8ef31f161d3c1798d590b221e7c6aa42f3944e30547e08d3b022a3bcc35f8e5900a610bc26e901708a210742cf8d55144a126c1794a279aaa287e828852a943309e480b8b0508390b5e06187f885ab0b5416b869c94131b5490d4a078b263c1a174c2e91d791ee631e87b890eb0b9c90d81c88cd711448b746678c6a163433384510cd6157c21084371ea21212335c7951cb21212333c58d226e131c91a927281c7199c335887481bf038c00180de940701142168f63000640da4fcc4cb254247c24fbc429224527d68fe8b4e93cf3c8c07587d293c310b4020905d1c56057c7d649d99b6e1a9c6b949c9943a26c62c4864b15c6426407483911f5913be01184ee8ce7093c339413f827e094c04542b5856a4942160c06f058208aa4d1cb8717b62e645dc8b72930b129c24e8d928e3f313412a8bf286db0154563429f853e0db22b4c3790ad1188e1c1871f0c4525ee18183110455188e311838306920cfa4b3cc190c7a)) (q (ReplayFast.packedGroup 6 0x16cc5a9432ba3c22fa210ac01300d609cc3ed821525aa281482b41c3824611441e74179814605e46e6902518b905e6051801302f231746148b590b6e009c71d86ad23c22fca0bcc06b04e61f6c10a8b3b20ad032e7c18b6e8147004c20f80a3019640940b8cbf517723022065c0cb01db00843478b5a819710bc06584a30b3e2c1451281c3068a191c1ba836906e20de425b884110c62134423880702f20e0c0b887ed102603b47218eb310ca0a9c41141c38b3e289431484290656050c22c81c286572d4c190832b1845028e00984a3085201ac051902520f21d3c78c888504f6296449f8bb9150e415a49fc91b18ed22160098885194e2ee467d48858026221421490790eae1bcc25187fa910b32cc5dc8d06814710bc051841d1ce23fd485840a38026128c214859f20f21d3c78c84df0145107e009841f18ba30a461b859f204a2d646f081f90d5a0f5439e8599178a3d1c630441f8026107c25490251b86332c5418d1d1c1a3e7c2cc8abe90331d3421d441f80d610bc0e58b3b083a107a2d9d0790e9e3c640a1881903862d7c31485b314491fee1d392168f5f00b43d74773874e2b6234dd0e90ba90f3e31481c2865743948388de085fb0904173863906b90b8e78c812b03e63cec24441f38106109a073c773127d004e00981f305fa3f0417e80e70852004c19588850ff62b841e786a70d360b8a1e7cd3508520f3c5604ae1804235ac015825115bb419c50ac5850999221617e80e7107f1694145900d03d615fa34dcd67005616142d78d6f09421a6c87b47fb98fa32243538c8a86570a4c50a8a1118362f9c6078045065630742c491f1099642944fb875509e2078c352883f183e26c430581ff0a490cae5f385a506550e5e21485d281cf0bf47e082fd0b56039c812839705c6221456e802b099a1fea56ecc7d1a622b1e4958fa6910b10a41288d31079f0f3c03b47fb8852174c64342e3991634d401591e100ee0b8c6b340e785fa3f04073839717160bf47fb8b9904a222122f7c80f0bde1fea1cbc01305fa2f9c2d5832ba3c22a7c60c42fd86560bf463f80450852130403b42fd8656004c07382fd072e10bc0638111085e031c56d8ac70b2204542148b63141e1b0c13f917324fa2e5256dc26116092b1e0888b9885fb0cac17e8396953b056413f8fd4872f04541a983970b2e166454e8c88910b10a45c58b9509360f6a17ec2fd204a0cac08a8885065604542148d35005648ac75442fd8656039c014811508520bf47544ac19aca1a9c6984a8d89ca4962442c59106a50cae00980e7085e2d344428be7018e2b02088c0330832139410c8a8d1c6a1dd4892832b02212b0660880450b22152c2178a97183230442c8842f0832126c55ac8550b4e361a077c3b501de0a1a546c4191c5122160098c1d0ef6004c0738b4d204a306c019842f110a1dc41328c1f0142031c30b8a37894e182c25b8864910b004c0738b4d204a306c6088c0f03f6304c4428be71506306451b8c1e94e33a945444a6f8116404c35c49dd8852430a177d17705dd22161268241182121ee2c489dc8e4f1be4393483f8b5e397217fc2f7107d004e00983e105fd0d863a78fa685ff004c736826305fe34ec538887a85ff004c7368263002639e409182ff10f622145468ab506c229ba55ac87b14e234fa546c88510f6359c1b08d4293f73f0469842ff80260f8463f8adb18fe21ec56382fe910b21ec01780131fdd21ee00980e716c62e445ca83e11cf2048c7368885173221ec1318b8e90f72e3431e85911519004e0738013015e2e441ee8b63008a10ac5ca887b04de01dc7e08abb171521ee00980af01ce2e545c88b8f10f62e6431e8fc11716093c55189fb172d2a8e2c491f1099648d243dc013015e039c4f9887a952301bc76b4425a0261d32009ca91002634ec63f8d3f07ba10a4022807704c640ac09180cf15763cb46944013952210bc0648ac715b62ad46aa8d590b222a8c215802f00d6098c815807702462b046ab80131a5a3da40d7809d86c63f5c0ed4013848a00b426581fb00262aec00581c50dea1be470f870f01ee027415540138026109495681c4958310ac5704ab5958201141ee842b15ba164455a8ac104c640ac091842b07ba011456e8ae1883242c42288adf8936138256ec263205601dc09180cf17863cb40168d349583359c2c880770856098c8158123158210d256dcc83190e01dc6458ad78b2210a455bcab708692b1e1a2802f00d609ec965812300ee40948fc8ac715ae2a8c6418d571ab610ac2cb84a1154210da56bd0250a962b5c214854921be10d42cc8d6c8a930f74041874f0e9a1b74213873d0e9203dc12a838d0c4e12f47e1854895af10a46448c8d0b2e128422c863e958f40946aa8c871ad2359411a8ac18e9e1d3436e8e231f8e38ac19e91d8957700b45e14ab78e9e3c6448d42af855e1d22558c5e91f4d2aae7118a9f8e9a3e9a548c42f019201dc17f8a7118fe350c69f8321026e29be69f83210c7a29bc5484a7185fe01dc54f83611a8e356464181370b2218f42158a7086c301dc214836115562ac455a83978b220e5a55ac429085e10d43a68e230e7a38ac559ca9504a92ac609b84192162114424d8f571f4d2aae03b842906c20114217811b0b222a5c2148d9b22b634ac26382450f8e2a4c08543619902322c09b859106c1) (q (ReplayFast.packedGroup 6 0x263c6364875864217ce0a685f290c3052425d8b7a90a70534965484d84ce2f0a1b0c08507e204441b08781109a214c056809918d631dc3be8c6e90a731ac5b0817918f121363c08361109a409463b484d8f020d84635842914ae2d823c0c4290e37126c898891a8cbf0b9c10186ae86c302141f8811106c2197c38d80ad013221343c08cf0909b10a42c884350e9a1cf43da845f04aa13c4711905d02b20114852827f015a0264017842f00c91e06691811b0efb456c20c82e705ff138c17f471b806e263c2148b79170a2e1c1228591086a1d3c1b48a931711197e04283f102223fcc1b08267160a00845c2802d03f21e048c0436186c22b5c21483dd0dba07cc3a48627153e12f6711873d1c56095414084bd09ee1df438d4221815a3ce2032d2470bd6160c30085070cbe08f49448049003a006c03280fb0441212e14e831e86cf0dac1b348479fde347a420cfef1b8916ce7cf85970b65029e13380a703711e062c28e53098e37840fc86ad1c4638ac13f829920b606ac6bc461b9c4606ac30d8e2a8e1f2dcc81a8c9a8d1f1c3c38886b10eaa47c46ce903517b519b68de92291b39199e25192268bd3486422887808bb347c4839874f0eaa2efc75086f70e2228fa29cc5890b2e371229bca8520ad149e82b8a648a172a0c32644b98b2236821b4cea115fe3d041d941a189320682109c3d701da212a0e1ceef1e2105c601f8025020221047c041118146004c0e18527042604440b840318062139410c85e88427004c29380a3038612e41098b5b20f63022109c0a3038612e4009852706d2084c02280111695084e009852721ca1d3425c80a3038610bc06184a30e7a2f1410991e086d310a42858b5d160a137413b845106d1142e872907b0e9a404c60544b98026149c21490790026028c0e187510d621a3a109c4e5036a10bc2d384b710a6218429b85390972219441185d90426142a088cfc1085e031c08845278146070c2938bf28bd3106433341c383862ac47e08013038610a483c874f0dba29a46cd8f69067a1d2463b41c3838617a47e08da10b0a16442c68a8e8bd3004c6658d9b1b962dba10acb831a6633e20e1c0130386085421485e920f1085610a8e0b15063474706815b095a269a10acfdf1b362f6c2548215087616140128370838710a400988470cda334481384eb09ba070c362466d894610a47ef84330ea21ac43364847999a3f7c66548419e6221723b9c42520f11a3e7c18b488cdb366c7c18b728ccf45bc03c83839db247a470e4179804e3262076c77304360eac19040a38026028c0768179008a0e0c33380110cda107c604466d808a19b425180110d1e30245a58bff08322102336c04500222ff2333c179014603b4293c0131f661d347118f9f180d0e0e0bc80a301da004c62f8527181505e605180ed17ea0e0c0bc80a301da19b43334841885e0a4c2c880c7156919b620c842900262f94095866d17d616ac83c874f1e323ddc409c73117f11d4e7718f7717f119b6214812b094610bc149859121ae031c3a78f191eee2fe42d388548ccf004c05180ed16921a3c5f44383814603b45f9417981462fdc076c0ed02f20e0c333866d00262ee43a98e3f19f51d4e2518429085e0a4c90590d71a0e1d3471182631c5609fc6dc85ea8cdb004c07681790706199c20c90b122b6138c2698bb900d616f43368a750ba919b62288bb9094610a490590d70e9e3914091902b04c629dc2ea46678706004c0bc80ed0cce19b471f8ca68cdb128c21490d70e9e3c6449f466780261064858845122b6138c26984a3085201ac33385bd18da486472c87532356161434d46678946435c3a7813d1c8916de31e84a323561d3c78c8f04870705e4076801307062ee4691806b0832456c26984e3094642c422885b71f3e415490c45b795161752293c42925bd0e0e0bc80ed1936334400984a3083242c4228802d18f2486406787690daa368a0bcc0ed002605e41c18e0b0a4e38fc6e145278b2216dc68e438380d60e0c8ad84d309c638fc2938af10ba9149e333915b09c6134c03582450d36164421485270b4e138c269866d1f76160c5a18a8504fe0ec40ad91ca879f1d3c36986f7079d199e8ad84e309a6199a403ce3f1aed199e568806b0ba916de2d98f9e87070e0c71f8dc487070e0c2c285991b8e383a1c1c3830b67388c3a68f10879f00b412083ce87073e7c68f417981da332c6668c971c7e32940098591048a1064858845122b6131c21483830e9e1d5475087110ac605e46588f6f1ee609fc489417984c631d48158123005a05e21c1c4a921ad05e606786d31e3d03b600980ed004205e41c180450d1e2f7c0088b84870700845b880130946009c916417981da0084009868f17b103b600980ed02f224bc1c189a3008a004425184290b662df4127920b0cce2dec93a8b888b6710bc1318e6d0192107e2d58ac687072ea4022801116f105e600980ed25aa05e400984290706434436e8b6704b233fc19e874916c10e0e0098429085e0a4c90580c922022da20bcc01301da4b545b940ed802605e4076868f07063eca1e7c13b10e90e0e3a68e231f3e2e0a1b8d1f51c7508560228e6081db367407685ab125103b60768ba482f3325c009868f16dd03b66998d768147004c051817901da40946e6817081db004c0bc80a3042a03b47fb80a286d3) (ReplayFast.packedGroup 6 0x4c04e808323e216243a687511c461ac40658f9f22f22e0a041c08300ca01ac04e81711a3e33e413985370fb505c604183f100ca01ac0098037013a05c48258151039202141f8811100262f6c5b789631f3e2f74711874d140d05c65d98dc515e20ddc0b841c982e23c942288ccd14c62942041c08507e201940888013013a0a4c041821523e21d347118f9f0ea21ac406540838526019421792f300ca0a4c04e8037085e020c0e3c263019239b2041c08507e20444282829312d2165c009815104da046c347866c80cb020c0568e6d04be027404181c9100e020c0568e6d04be027404181c7039202b4814814d006e019464b41c9838e020c0569029029a027421481b50392341417382ff1a3a43ec265874f0dee24cc1f08cf88393071c04180ad20520534091809d019e07c471f802d036a39b411f842906420b9c17f8dc321f6132c3a7874d0da61bdc39e80e101b607242368dd483e3033c0e38083015a40a40a68123006e02742148591086a1d3c3a686d30dee1cf40f88cb100cb10a42c884350e9a1cf471182930a9610bc715905d04aa01943da41f1805a00dc17381f101c2036c0f780fd08da4afc03941c7810602740e380ad1cda099c12f8d9c838f020c0568037013a211c0418e3f010602b401b809d1082020c04e80cf036a02b4736823f20520534091803704ce046c17382ff1c1607ec101873f199a382c2cb8429085e011455986aa81071f44041809d038e33e41578b82838f027404185f3038e0a1c1578fe51aed0abe01f8068850f10a45d98ba50b2210d43a68e23240a2dba0e3c5f3005a071c0bc8321025e0b9c65280cf020a294c61e41c78ce600b40da80cf08522ecc5df85910bb204bc173843517b21d3c36980e101b6114489b90b109c614bc29982f708f22622041c7d1006e02740418d1f10a6341467c80370ef6099c1578ced0142089c4b48a2681ab0bdc48b408380aa02740418bdb1b8a17cc0678037013a046c09780d51fca3672041c0cf006e0274429877b1fde09b40c981230106329464b8b6f01aa32c2041c2af12d200dc13380a105ee033c04181c715a20a1a0e3c267005a071c18f86e30c361ab2157c03704ce028426f8e531ffa15d2143d0570a1615d20e3cbb3177e0904173897107522a0c5ee40d583f23784120865e80cb09fc0ac84f108be019204ec08507e2027406a8287002604442de82af056e162421490790e9a1cf4711874f0dee0a4c96a89eb13da2d8484c825504fe13d47ac87d713c22de40d581ff05ca00b426581c6856f4b545c342af813a0a1c21483f1002641e43a78f19010a044428284a30b7a10bc2f442878fa2027206ac09d07e203547f5801325aa09cc2a580551b9a27bc06c40d5813a09cc21483f11fd639b481580130246128c83c874f0dba1b6c15b82ae813b10bc06a84b90a0a027431d82e3085211543a791f1086a0ff41438ca8813b12e406a90df0e9a388c25d870700d614ac0a89205149600d629581af04be00d404e8f688e0f437c3a68e23111a097c73680ad240a2d8231dc77b01a912ee06a84b921be11543a744b981aa02141f8811109721e0467d83611b36218419044b98f021dec12f83611cda40ac0568123097612e431d44bb970e046c0a484ba8c7712ec5b044558dba465a1b0c14d234d035621783610a0a03543c0845505c733f42c491f10e9a1cf41718c6c88ab03543c08ce7005a00dc53a805106c210a41f882671fde11545bd80ad0026128c550907888ab29d40288201233e1614169d0571ca50a1e10d85851b8d03561b08505085e165c86f874d0e7a03541698781050e0b8c6354287a1be1d54388874f0dee3a842cb83f103f61d2c00984a3027a23d463c824509962a8c31d887b13f2391415882ab000a18bc2a285fb09ea11541c282d1050e1c1c3a348f5a1be1d3439e85970a0a10bc171474ba1be1d3c78c90290c4f048c7b045278946004a169c88d21be1d54388874f0dee3a842cb82d3170e2de412284cb005a07ec51f82ab038a2df422dc27f03563102169c88d21be1d3439e85970a0a10bc1698b6505c72acc84c42d3a1be1d3c36e80f70e920e341ee842903e6189c09882d3019e00dc3aa86a50dee1b4c78c859707e207ec0f882e30026128c90c845108aa116c89b84c70a4a147c2fb84f31f890b8e86f874f0da61bdc01b80cf03f604c40f8802d0dba1d2419e8083111a0b8c2f98b6885c7437c3a7859707ba011484c869f04fe1d2a06ac36121be1d3c78c83f10a960154171878101aa29cc7f980130946149a06ad0df0eaa1a943a78f190b2e0fc40fd8ff30026128c09e8a6b14ca131c29280d523f2182c63d40d583f600b486f87570de61d3c37b859707ba0204022909904fe416c0d581c5038e1a7c14b80d503090b8e44690df0e9e1bdc369842f006e0b8c5bc81fb0efa2df4442c1e910a603223bec02d0292090417388f503e10b8e44690df0e9a388c3a786dd0e920cf41718267047209fc7158b6485c7437c3a786dd02620b4c1ee8429019e00dc2a5888d0eaa1a9437b86d31e32165c1f8802d03f61df40f888850026128c90c845108aa116c89b84c70a4a147c2fb84f305c522164298b6883e3090417381f08efb10a41ee804510990d8604283f102220d8444280ad01320c843c08ce70efa33ea17fd15b08320bfa442c78116f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefc191839b057a31943268c450c7221440718876872f388449641e3836e01b4032807d17ea31747d3874d1c4638ac39e825503c613c43da846320ba0e4413f87550f0e126c0328a3514720a4c14285831dc64784382865318ca161438086350c1e19fa03ec1b700da019403e8b49083e2d6203ec41907e206dc051807d00d906de0db83970783008c83f83a38046019c04343978042115420c892683a3106403e41b7836e00ac03681d104a209341bb91fd008a01fc21483dd1c16377c4b18e0d1a3a45743a7874d1f16388c0438e2b20ba046413f84bc86ef47f466541d180562b740e84323896616ec1e041d1872e332a0dbc473224201b41f88013036e116c0e883a31f4d074611f8251049a07440158ff71f4e1d3c7c584b883a3409410f80b902360f1c19182c4836f0fc4009806d06ee094412681d1095a3fdc12682510056046c83f83c7010e347c0db8585097506de022802b00fe10a41ee8435036e467a0e8c29303a6409410f8033083202e459f81d1023514be250858d0bcd12f634f81ab201912ee93881ef09dd0e8e03f83a288e701b423991fd162e09447fb8ccc89732a245c344ad9fee2f6a239d1fd00560fc45b7902508323334128847300fa004a1e0c3c10cb906de3a68751036e388c94086a080fb16ac14981d3043e00cc2a0807c88f3019c87b44738852447a236c3490c45116e015839688af128c0a090f686a718f4245432b969240945fb406d86a60cac0368429191e329c01584571d52126c6524457847e09445828ca888ab47f45d24353865601b4214835300563fe480d82431f161d3c22a84570ba6332a22bc429204a0694754849b1999115621490c316dd0d4e8fe8c96865701b40328beb00ca2fd41f880a300ca2fcc0328be90852126c21987510d6237845a4902508322fdc2c88245055e2fe42d384b3135505d62cc8dae80db05d4195806d1b860084015824315b901b6195817500da0d4c0288af103c10d4e81280650e2a0d4c6ce83778056285450943538b220194812871506a50cae8fe8174864709fc5558e2a85ff3a3480d42f9848600ac2cc84a10bcd0b9686280cf067a35f20bac06d00ca05d40288c39144607820bac06d00ca05d462e8a2f146607820bac06d0102019421483dd02ea01541718a3b18c600cc24d8fa70e9e1d3478c8427097a188482b8f3f09090b8e02a8065204a290c0f042b7808a388c39e8e41153a4172157c4a121ae1d3c3e383b303fb131c33541758b22152c0228429085e10d4852874d04fe1cf412a84f10bd6164421484350e9a1cf412a85fb09e21ed43aa87870e9e3a8402290a505060fc4051806d00ca126c2308175048a05e431a83b30f8e3f8422b846b0a8e0be433f87bf0bf105e62c88429086a1d3439e849b0f6a09542788045214a09fc032841902f2291c52481e19f76456a0bcc5a710aa15f44d58689033611ca0bac49b04fe16440c38583185e194c31a867f08d60eca036c06d02ea05e40f08bb3173a2ed45db8b05005608fc3c841e182f205d403681e117b22e945ed802b0486167c26641e182f242cc7d3417982ea01b40328b5d00ca2d6c2cf8b5102f216645418b5e82f310a4495843482eb0114040842907ba05e4011817502463ec4194809f0f4a389435c86bd0bf60784711873d05aa1ac472088bb00b20e4414e80e9064505d60bc802300da10bc03280c508520fc415781fd1b8a370c582823f02e907f60228ff903fa36740108b05047e403c779829d1d850abe1578fa700460114040842907ba1d3c3a6875107463e2c71182d50d622af485b42af808a07f414acfa70e9e1d447c586b11de60a8c77441fd804610a48bd879b1a921d3414a88b682f301b4032842902f230ec6108c37143a28840fe84330942299a0bcc06d00ca05e462f8c5d1852167c8fa874482f3293c0108a4f02f216640328c2d150630ba0bcc08100ca1e6c3a683a3185a167c195406d80da05e415b82af17662e7474690a0855f01b40bc82b702460a1e21481a18496164436141798246413c0408065050e05e415741759de605d47548f8b0342004a036c42f00ca03140368429056e0b8c8fe8bb285c700a40d242b780ca2d645a88ad7169501b621483f100da05b4088908f02ea008c0d282511aed0a1e6108a19186d01b61f880130852009415b81a500da094414390a080db35dc55e8ab9215e3e2c03642b780ca0abc0bc898f186d0abe032898f18510a1e7548f8b0341070e0e19160842b0b9c2f741f1894647c43a7813d1dfd072628280cb885e17aa04ec98f1b39020e0fd877c80cb02740328083019616f467c83f1002632940b8cf9f02b61b1c36e8f00819702141f88065022201ac009809d019605c454281c9006a33b20e4d1f10eaa1c443a786f70b2e091426581fb005a46f40e282ab08b634120b8c08507e2019408880cb23e21d34711806b002602747cf817114c600d60d7825f006a06e20b8c3f100ca004c0428111019647c43a68e231f3e020c2de809d23e21d54388854b0b2e14142178c97048a07ec4fc8a950555032e04283f100ca04440358013006e02740658a851a3e31d482b8a8307de34842288a07095a182c0818751024b1d6424040cb87e201940098085022216cc01b809d199a09b40a881250ee2333c50383b1095a1d5c3798f5a810702141f880650222) (ReplayFast.packedGroup 6 0x10d43a6873d04aa13c43aa8787008a429413f806d09ca0fc4009849b05c6086420c81790a7e18d41578607052e1a12171c06d00ca160c0c391730ca62d7c8e48b52850b04640658065050a2d648128c5e850b01b40328fa70e9a388c71582e304fe3a045ae4119819601b4032842917d62fcc24d832b09ca00e42c891c10e9e3c645a48219083245bc22892b31db22fb2065c065085e07fc02280cb18ba30dc2cb8a970ef601b2065c04500ca04642a580cb187247c42c4909913ee126c3aa827f09e21e1c2c186530cb2086c618901e819710a42c884350e9a1cf412a84f1008a429413f854b01950466032842902321c6c5ff4119808a0194217811918c6165c54b41ff80ca2fcc214871b17c907c622c92b2823301b403284291d0209fc7158e230e9a05d486f8a8318c903a67118e2b04fe3a04036c06d00ca046406881f1185a47c43a6873d0eaa1e1c3a78ea10b12285c50d8be9008a192c8528ae304aa0e44074827f09e213d42c186530cb230a461784a10c6a19fc34085090c1a158c38082971f5507c608c806501a230a403280d10232152c036842917d201145418c2f0b260ff4250909913ee1d543a6827f09e21e1c8f085830b4a194c61091c90a922ff2068c11900da01940689073050a317c0f8806d01a240d43568e2303fe38ac13f84290e7a0fdc27885a50afd0a1603680d1240240d20ffc0d100da10a481a86b10ea2046403290c317e507c603680d100a60fc42178505083a0804032901882cb164c77e40d1885203440b2849b08661d340f885a523c203440f885a503fe01b40b2811900ca0a142c98812850b019408c8a0d0b4a10a424d84330e9e152c02a83f10716004c1428be4871701b424d811900ca02e443184b30a0a2fe42a78fbc870b1164366437f8c2218240ee41f181a20dfc0f880d102ca10a424d84330e9a1cf412a84f11c4638ac13f81ff00ca160c30080330a96015482b9119098a11442ea863f01420994288437f823201945f5806d0b2e03440ff81650852126c219874f1e3204640328be5141a152c02a90572232114431f8485026e18a41bf8bec86cb131c95142859e32486411ac45120ae44620ffc16508520464032871b169507c60f8806c82cb04640328b5901a2059408c806d00ca07fc61b85a5046a164c5418c60846b04640328a8318c24784253881883ff00cc08c80651466152c02a806d0a0a165c0fd8a8318c221b482b84a70c1608d41f787550e9a238c3528e230a4638ac278827f0b0612440ff806f12b507fe25391d483e3165c2c98a6682cb04640328bf281df181c34a40d1823201b4032842901a203bc5fb8fa70e9a388c39e905d1c561ed412a80e904fe0e4423084f109e613d42c186530cb2319c305859317ee3e9c3aa87870936290451e867f0d0618cc316878b0d460ebc24d8a41147a19fc316872d0dce1c6c0b240ef81a2046403680650b1247c426587550e9a1a943c3873d093607fc077829303e2011432590a515c609541c8827f0bfa13d414289b10e1217243e08ee30bf2291431a901e83e304640328b4900da47c43a78f19023201941f8828b03e2004c5f2812b0ea507c6032806d0b12132c8f8811905161d54352849b0f0e02e47718bf90c6a182c55186850a4a08fc1d08e9081df01b48f887550d4a162426581ff01a21d3439e811900ca03bc57182550bfa13d44e491f10e9a1cf412a84f30b122b8c23085fd008a429432583910eaa1a9426581ff0e221d3c37b8ea1085207ec12281f10f8e28fc2928aa305620014304862f076a0b447d240ef80da47c43aa86a50b12132c0ff80d1023201940368beb0b12132c8f8874f1d421d5438886f7085207ec12281f10f8e28fc4fc82ab056213d41c280ee81a3046403280d118be0a4c08c806d00ca0fc42c491f109961d543a686a50e7a07fc5168a3117e61c7c27a89b083ff07fc308852481a304640328c37023201b40328c5f03f6165c8f884cb048a2a8c4fc874f0eaa17ec2798ea10dee1c443528a3f0aba0014292854705a2176c305864108c2114c0688364823347f41cd806d0a0a0fc441f806d071601141cd829302322b3c5668d9d051616248f8864b214a3b8c57189f70eaa0e446cf846109e213cc27a8787094e182c2c182850ca61c1433f862b0c621cb21cdd1fd07160e6c08c8d770a9601b402281190b2e437c84c8ae313ee1d5413f8281050617f423184f109e61a943c38acd1506367c2c184a70c16194c33f8683075a0a6c38e85250ef21774267439b871601b40228505085e14e454b438b992e04668fe806d02320e2c282839787e220fa1c5c06d085201f46528045098233e2191c3cd0c390466015806d0d4e01fc21483dd06463334022828b1dc6383c2c9915d094e35243a7874d21ee08fc7118f9b20ba06ac34f81191a3d0c8e214806d00fa1a9c6e242bd9f5e1a720f1c4e709ae1a6a0dbc5a10add04760f58e5c80fb00ac2cb8dd880db019421481b700fa01b40108a3518ba430c1c58bf481c7047482e406d81c601f401f806d0b56044e8f0898c81c701f403681b700ca10a45f990c30e9a1cf490683f681474a4c630407d83c60fc40db80a300da019403e8b5b18c62fd462e8fa70e9a388c39e8e2b20ba1ed413f815908be317405c803314760a4c0e9825b04724034050801d003606c4089861d072e)) (q (ReplayFast.packedGroup 6 0x21242d081b7019201bc17a81d4884b01b4149803101960bc421241e3818a078a212c00d048e052c537420990a6357c9648d1680db00c466282090a96016c0188cc300da325412181fb2036400436086bd16da1bf436a803308a61dc421244539992153c2ca860b137621bc037896c80db13ac26e806d109215b4228800d047e18a40a5841f811613ec35f43e59f1a3f4a104c5a10a96016c0188cc3199207a624e90d883c7089c142881c80cb016c06585a303c601945a88c3923c21ab481a8c2100da1f2a032c1e300b6032c0f48b5b0b4601148f086ad1fa60084130806483d3032c2d18dc123c2194c35687c303d215b454186290b460f94104841f16be40d4617441f8b2a1f321f2c06d008613720f4c0cb0b4637041f881e90b460e2e874835787ca09ce1ef9056841330a481a8b5883c7078c02d41e9892232aa0f1c3c10197078c0188c3518ae2d5c10280c518aa01141ee8025063e1abc3568e230e7a38ac12a827f09e23a046138227103a032c40a8265001a0bf417383e5102e082441340cb847e032a0f1c03118ae00c462a8c3503c607a4006877b184e09cc5418c5a85fb1b4c37b877c84e707ec0a481f507523d5417e41e983c600c461a8045085a0f741788c2703f600b413280cb0ee209fc62d85950d55078e0188c3503c60034120877b184d078e11f8031008a0f741788c27005a032c13f8e2b0d921d040188033014228a4515825509e2044682b922e81973014479886a80b700c40658bf7198e00dc7248ca9199a33440888b73040a009401f838b00b504460188cc7199a1bac1ab80b1082e11242d6856919a6044404c918f023504466698ca91916473c7c440cb8222032c13981e28197044406581e884ef1bc47ca41e983d221a401b83f107be099c13b41e98062328c6618cc5083e2db401282051da600dc35786b50da61bdc38881e90192214c006877d03ea3254664827909d636520f4c0371cee07a464a84258efa003220fc02f1fe200c420f8cc485870cbc161441f9986321409e84590206127c1da8cc90b4247e400687fb074e1bb43d086d30c52037c2b982e704f232521dac49f020604f43058a4d076a0e121fcc9cf087e26ea088c11107df096c0f1411197e62fd45f581111692009476986af0da608745f24111806204421e0cf231fea1f4a0fac59503e90ed63ac86ee8737353c1904285850a0e6c5e943af91b6236428988dc87370a145d881fb17450a166d68dbd040235d2065c23f0062032c0f18bf713ca331a0f1d279039316940f187da819700c41f880cb0392014c1428cd1199a1c3c1c5c6af0da6087463c4285847e0a140e98ca314aa415c7274285847e0a14736803701420b8c2d18e4f09ae0dde1ef869a85c73254064824110a60032142c23f17e2282c13bc5a303c6393a0e4c23f006207245fb8b730dd6331a0e4c23f0062072413b85a31c9e1bac87489e920ad09de11f80370142297452f81ffa0ae17544f1913683932d24088cbf114163c8c2d181e2819708fc01880cb00a607240328bf7195233446668e752056009405a81231da608ec35981011e42293466985ad021e3e5424f8110839308fc5f88cc71cda03240dbc3610f95044625782a51181032e11f803101961dec66340cb819601945b940cb967a1bac5fb406589d6393a018c065078200c2036c277109100c606581ff006206dc036879b0b223e9c5d9406d83fe1d347118e2b04fe1d3c7c58065022201b20dbc06d00ca00c40db81c9050a1e6c2c281ff005213320dbc2850f361614214843303fe00c403681b709420bc46e38be2850b07fc3a68e231c5609fc3a78f8b0062019403690af1d022f6a0ffc03103fe2dba0e4cddb050906de0db827717b506de5ed81c909d606da143c25304960c82142c801176d07fe03290b313b907265d9859917b905e65d9859717b104fe846813e8063032c032806700da15ac0bc803100ca07248f891fd1b85072603290470e9d05e6018828700c9046631b8f6a81cf139407340e982960c82018c0cb0062019c0324031823203a40188dc500ca44bc8578585061500c608c80e902f2019408d824701161ae47c5874f0e7a011403684290392139420c8219006245bc89285f504223ac429f854309e216141fc843708be126445241c9a1be3e9c7054179823201940368029010e1ae471191bf1c5504660748ca901d20194033806d0ad60194897859719a103a60e4811901d20c84032814500da13742758065085205e42f6850a81d34094074874d21be1e6c2cc8fa7150638320e4c1c900ca47f465241c98232072403291fd1075072603684eb023210a403281c909ba17b4812864d0b42212411f86c30b2e0dda0e4c065085215b42ba8585047e49220bcc56d0aea161411f86c282330bc40364111924a08fc3dd406984fe4672032c06d1f8207fc022806502f20fc4034816d0222046462f858913ee13c4852827f039105e60ff83f100d205b4088806d00ca05e45418c61084a281a0bcc1ff00d201b42148772823301a421490790e9e3c6409e8f6080d301a4065cfc100d901a60328119007e05e4065898f00d1032e0bc811900da032c032898f15b6317a0bcc179023101a60348c3682f301943678bf2823301b406584e500ca04648ad8b5082330a1408c80cb00ca05e45198a2f03c22d620bcc5910852) (ReplayFast.packedGroup 6 0x594630420985be01f410480c5084a0c5c22d817717e9116e18b8177089e30e218bc5050402089c18b8beb0b2e20a42d08bf9094244ac3a886b125ad0c5e1008027085600f48c0831f06ce0c5c356442580fa0b7c212817716b5109603e820916a20314282859703f6089c41485a116be1164305881f103a24c4415420984120b7c2128177131e2fd2212c42508a725845f244258402009c2158f5f063d0bfe2d286bb04b6141c67f420985be01f45a4842b0b4a43a42a5805502ee2d6c5a5849b01222d7c1048b5301b309c406c4209826e0822154c3a105510b7e03e805b084a114c80d86bd0d620b7c5e4874519750b7e02d901b0d7e396417f8c7108b632f42cf8a250c520b7a22dd01b1f161d3c42283fd04fe0ce4660445397de31345aa844f8856430c8388744884b01f402d842508b62f2465d8db3089e114a22dc07d00b647f421244559d1a40ba229cff71be5113e01e82010fb2403c2c9824d1bee258c6e7442598662d545f7844f007a10ac2828e570fb21ab421283179c460c5c19c444f9fee313a1dacc570c16316a13cc41304f10bd60048e2483ff090c2f340a7820611f203ec235204a029c03e805b1aa632e46f58d0d093e070e081837a80fb029c009805b089e20fc053801300b601f46508cbd0b2e07ec254916b0e9e1d547c58711203646f45f78cad23f232ec1da8cc080fb20fc053801300b610ac03e8db50386313c13381ff23f237cc6fd8d11090605d20ffc05b1b6a2c8c2a580551ba2090417a85990fce37ea0e1c4a9085600ac1218ea880fb029c009883f0a96015402d807d04ce114c2cb81c3005e02840ff42f58026152c02a805b03861f9c1eb84a901da12dc4b941c3963e082c53c407d814e004c41f805b018e01f413281c308aa090c01980a123ae185c51b8c528387004c8eb84a9096e20d203ec07d05ea30cc1208c3e80fb10ac22d81fb00fa165c0e18c3e88b710ac61983db89520f6a22ac01300b6114e6d98bb919e9113e6498ce91772362a212cc4f0b26314a053cff3014d0fc62f2861c872f264480d43678b2e246217ac2f51ae6091c6bf435b848e185217ac24d05e9029e0538235a36e3fd462440a780b6029c11a8db11b12312c6f5805b204a37b40fd803300b600ac12180890d7a1b5436086fd21b21df424e800d00e237c211ac05b204a029c11a8d8b197631346d98df3085601f211ac05b014e0d6c2a58055204a0d9c0108ac31ae6324c67485970856126c09a82350c7d0d9e1ad902500560d9c80d8f8b0e9e0e5c2158cbd093645aa1cbcb0f20350d9e6508cf514e23e9a1adcbef180610ac38d42f584860c8213cc40d1c363f340278e3c814f49e401985a504b63e6c05081b30d35018603080a684c3182c456423985ce210c4a88a090d79085601682e712664a7c07042098c7246546ee40718b42191c03841c184fe38c424b406da102121a02dc05b1fee01b20dbc67711f5044609a8ef481073df47c6813280db016c2cf8031010601b46dd8b05204a28945e88629198604441308d92822308fc014803103f20994006814505ce023436086b90dfa1cac71181c106b61edc715406d8222020c02d90af0d72388c715827f028e02142cf803100da03140db81b5160a28941328629001a055410a41b78052011403f83dd1d0233ac582823f05c9044604190af0d7a1b54018806d18e608745b6408380b600c404181cb18a9020e041805b00da04440e5805a8223167c0188b57180a033c22791e10da1020e0188cc30062020c0368ca3192a2db463981f90197033c2b2408380b600c47ef8bf080db409402dc05b006201b41cb8dba80cb2a24843807680b701b402d8065072e0114040803107ba00a485786b90d7a388c7158cf704fe387c06787491fb21a82032c39700da016c022842d0a9600c41ee806501062ec4012884d19ed020e018803701063fc469e4083806210b402292c919ed016e0188cc50a96016c01880cb001a020c7fd81b7006232540888b6c836f020c7fd854b00b6032c018800d192a09340a5808505ce096c01980a105ee20bc47080b902ad044612685d0819701b40e9803101061694138857114be415a041c06d0062328a036c031010601b401b826701422cb459581fe80db01b414980cb010600c46ff877b1b26090c01581fb022200340a2808d0d821ae43888e2303ea38ac701827f0671044603682930196020c01883f1165a37fc3bd8d93048607ec5958045085a09943b88e030b2a1aac13f8237003207ac0508110810701b4022842d0526152c01883dd010606dc0328037041208e401082671576345a11cc3f1202e409c73b841d015a05420dbc04501021dec010802b0486406c35c8e231c5609fc0db41e3893a47ba0dbc03107ba0b9468b4083810606dc036803704ce028485e8239006e099c05090bd008a10b401883dd03c607fa11cc031159607fa0f1cabb1501020e0db829300620fc4041841d03c5020e17a803300da06dc14980cb006208e4006814b01161b0435c86bd0dfa388c36a8e2b04fe020c018833904f108e617a803300da06dc14980cb00620fc413287710142185c13c81fb20361ae47118e2b04fe08dc11c81ab03d6385c2638367028e143a17ac06d036e0a4c06580310486091c006877104f336644c290d8836f0a4c80b84eb084a409c73b82790d8a))) (q (q (ReplayFast.packedGroup 6 0x18f425dc08b1e961afa1f9c6590af613c41f943238a06173c4ca83230e490fce31e808b08fa1b0435c86bf1d6e1cf472c848b08a211a41f98421097615822a7c659096610b429f808a8a9310b415b4541843638246f88c5b1992346c12582e587ba01fc0148fcb008a1ae4711909305c914fe15b86b88a731cd477245378056189211cc4c7047114d66df80311b6d144e28983128a6721fc45983e3011e22fa28ac0311ae5143e0188c32880b180c202450b9b5a2502283c03117dd139e2c584e68a03162c23944fb820a040c5cc44f3889e0082273c249147d135e2e6845c87ab36b41ea44cf9afe113c65644cd992e132c66544c596e2132c5b24075a47601d495944c383f6132c615432386461a42260c4cb213a395a25ec4130bc112ee26391188973081480484c288fb052c23e4455815a1152256c0332162278c174447d89d20bca22acc491cda11547e64473899643f222dc0c7072d11560e78278884b18a49084239828a08e2108c41909ca45bc10c80330706106427282190a8600cc3818ed90421101e29a915a87fb116462a43ef848a092c61343c59daa052c1dec4210d850ebe4c88ee6872f00cc025840d22990e1612581fb21350db601982e8869b48ec37f800485fb0bf43574349a46e414c245434781c20cee824848a84ef00fc0a183a704ee3f4a197c03924b10936328872f1f7d01f603e819d04990ca6273856c863f00ac74d4317875618e43d041ff894e00ac0ff411984920462189c49f07090b6e16d85d483ab399c0ea40e78432039a182c60502a50b0619782c085ff1b8402d40d1836a034214dc03913a9077e14d81de85d7016c2f542e38b3a46220c8c195032201ea0e4c1470391016e3bd805a85bf173c326422b860a0c4c11542c780ce072210bc0131aa503a661980e91b6507266268131180501e602581c9009e388403c410d842e0bac1e2810d067509b62ca92a683ab1e8c73781d4836f09b40db890d0cf623e20dbc67d036d09b648389050cf223da126c86f10e6198c43842238cb21a4a0e5c34711da23c41a488ee8393181420340d5894e126c70640a99e3a0032050c65909661a62048c3af012214644844091921a1454485407d8cca088c1de86690cde268202dc1cb049a01f404889fd0392093403e80911746016c006803705fe089c1428bb104820b9c13380a101a9024602d809100fa0b7c1634091849a0244565854b06da09b402d409180b600dc126800d00fa0b7c14282270122099c0dc806101421c4c0d582f7098e02a4013831f1af21abc12086d31b76087467b40a999460b8c05442df8526074c0e482fe85933c9467640a3804a028a163c037110909ee251920e849b152c02a824d0393016c13d807d006e0724442429d8436182c6e1426d806e415c13387128397072c02d424d80b60bfc2a5805500fa00dc1338fef04da1c4c0648195031248f482b4177970a2ee45cb416f894e086a048c0c91e85016e048816f184e364c0a3807d012205bc5d18c95049a016c6c48177050a0ca4613424d849a05bc0488d93184e01f45d1802304e2258c81f8d990c5233ac09a89851d350936048816f184e364c03e8ba30046016c6c4800d02960bfc04386bd0d6205dc142831f192905be048807d00b609345e38027189605bc6d8824303f20a720b7cff702dd0a7604486bd0d620c7c65c424d82ee05be048807d07de0a140b78b5718aa009c5f88c05063e1abc104c6d3043905be03e83ef044e024414280c5049a08240b78bb084130314104816f1b750826062816f19ee04d4104424d80fa0fbc1138091050a031403381550fed08be0058fd284130ca4651416f848605ba0d1c6bd0d620c7a0bcc6b9053a0d320b7c2651029028e2cb85de812301f4051809113ea2e92048c0a30122325c215805b1b1630a40b78d771386008470984fd04fe206c33a86591c464a446cf416f8146024464b8c290b4a05bc4c287311b3d05be011842b15a2152c02a822f1d5102460518091131e2fa2048c0a300b60244649845519d10246051807d012203140bb8021044e05e46d68597138620a42d0816e82f3323c7d3874f0aa2339a048c0a30b4a008c03e81770042024424d816f08563e9c754874f0eaa1d343a8823f1f161e1c71186b11f6219d418f814b04fe07bc1648581058e030c32983a1078e042c2c9873882df32741fe874f0aa231aa051c07d05be028c104816f03461414015824d176605e4121861516dd09362a58055140216945b7842b01222f742c990570e5215c20d1c17717b105be051820900560b7c03e8317085600f40b7850504021f6472b83292212403c2c285930d5a1ac40918159047e093471187510cea445c13f849902e615fc280833906ce35a408583c7034505be01e901102de05dc6e1416f82de05dc2d284a70e6238320b7c5a5085600ac88b8ea90e9a1d440b7823f049a388c3588675063e09fc0f78e13058e35941e38dde862f028c10482df00fa109418b85050402089c65280c50b2e0e5c41485a1094e333a18bc2df04120c5a212c317040214142d290e90a9601540488ccf0a9e164c305896d10de415c15d87da862f05dc66541a3834642fc1634209a3fa028e16f807d04122d645f9803d08560c5c62e8e1309fa09fc40d91030cb2028a18bc03d0856395c35686b11c461d44720827f0672) (ReplayFast.packedGroup 6 0x65e017858f0ae905960b285cd0c9105960d7825d259e19242e782ec80df00bc330806f015a026432781650b1a065c2e443699e2e0dca0cbc02f00de02b433080990c9e059422a84a70b1a02b404c817d1cda08fc330864f006610c43a783690b1a00c42d94165815a39b411f902902460264017800d0c6e05940288d751b760b9c0cb85871b7a13e48ad83b589c61a6a0cbc6610e32262c20c90070b7636f20b2c02f015a02640068637205219842c783a91336063c0cb88cf13a2059420c89bc82cb39cc23d89de80df12f40b2806f0a1e0594037851502ca01bc01783b38cc205bc2c682510056179c0c6c031194105960378c351aea36ec017849d0c6a4284084c6bf1cb2051c7e4406f831a01bc017858f021230a431a8165081a104c33080210c1626ec82289bc82cb00c46124109831a01bc0178109048a163c0b28bf30856129c21b87550d4a0ecc2098c5c8767163c0fd860b099614920b2c40d055e07f4215874f082605945fa4109848a0634037802f076610641228031189a313c08484cb16061d3a1d9c18d00de035c01741fd9d4207f41d940d78062035c626418d897a00bc037818d006247f46c5418da0363e2c3a7858f1df9035e01882af08562fba037c02f076a035c20c858f0cc2364c6ff860b08e639ac03740d7876a0fbc017858f12f209f462a858f1b26035c03388ff031a215206bc0290b1e035c66191570d821ae438886a50a3a47846f543b5805e0ed4017863507de163c33085d107fa26f488789a4876b10640f483b48ba7132c57f40d7915625e406b89bc8ba3107c7e584510d8245bc75b84c715fd0ed61f7858f0cc2309c62b83b503f6132c292895515fd11ce0fd84731cce25b21bac49d06e90aa601982a886eb18d480d86c10d7e3adc72c848503fb07f457f40d786f20dd406b88fe8a3b163c0258dd31d8e461c0f78dff09e20ac426586710a39172693383208b7b1984327811b00623bec43845bb8c16277a2d9c8710c6e373a150c6350c6e32c20eac23f03aa26ec4e782a110dd01be037886e8b4b43fc8b945a18c1609740ea886f130226ec4e782a180de06744b682a11331167e01492648b3b45cc13f8a0e8afb129c305876102c9107e0a38635083d15d6330800d0c9e499a274c4e91dd50c8e16e887082333b9419e811885eb243c0ca89d085bb0b74487402f805e0bd4056902908aa048c191821b00c215ce2b98ccf1982334c22c842915bd15ce21580311bee37f4270c49b08b213822b8cab718f115be55b8c6e86470bd4056806105ea02b422a828d0966026432c822d051e0c8c2bd456b8b2e164466845658b2e1644705456187960c82281c5970b2237e217ac05b05e908e6228823885eb0bd401780310a062c2c6194503961612b6018802900ce33d404386bf1cb2246c6d942f5805e0bd401884ad16163142256cb0b08d700c41e6d1fd1be90d6e1ad811a85eb00bc17a8b0b00622fbc2158031189a0726018849b08b2072427042f5805e0bd458583c3806247f465d42f58496164471c41d7826a3a6400182f4806b09242c883c4805f075c056802f00c202b404c8dbb1b7e02b4006863d029239b467b80cf04be35d401682e708b20d1a017c1d7015a01840eb80ad005e382459b8b35199240a422a80990246346c6f8800d019e00d46cc81e1044a381a017c1d7015a40a422a80991cda048c006828d005e37fc7008cc31a2a37ac067822504be364a112c58b099624cc0fd82150dea1bdc39e87850f6a11ac292402f851a02b47369029024611540178225198e37bc68c8e05019e097c736823f013200346cb82e703f6080c39f8f4704a9089614680ad1cda097c112428d8832391c8ad4225815a02640068225226e39fc22c92da844b02b404c9029024612b4006863d096600bc22884d707c61cbc583850309161d9470f80f702b20a341e183cd031e1ec411281e704590a3614681a68a07345c675858b0996276a203c1311a31075e02d81d687e7116484190ca83af075c61a83f3028e36ea1f9c1d707e6086a1a4c63d07ba07cc38b873f0eca0d221f9cdbb161630d41f983cb1fa218a422c889687e736c461a8dbf001a0a1c1f941d783ae316c4798407145628a42098561079602847e88645022e140a2b0cc59080e104c62b858b001a316462a83fd02aa18f4481872f121d140e2098659009612cc2068dd30802013c85584651d99101e62c8bf1189610b4259865918aa0ff4203800d07963f4415b86292489101e216863d08b2122c15b876483af019c58581d719923824125808b0d7247846f842a9880e252a148c14b01161afc72c86b90e7a0d4c829847c83af075c70081d70cb212cc28184130552092c14886c10f750a460eb85030496196425990e90e22012c95582908a73330c033854e8a07330c03382118496153c6f541d78cb212cc0eb841304220aa61e580a11fa242ac32281171ba508460eb8659096643a400680a9048e0844598808b0d821c44148c4130a7207b413f82911c42374c0f782a92155084600682470152022c35f8e590c7a075c2458451236d075e32c84b30a06331c6f78d19026a153c11f8247048600346cb8033079608440d783552156075a281c24b0a060f2c7e886290ac215746868135097515861258c73026a0f2c7e886290975157612581470a9d140e125800d0152)) (q (ReplayFast.packedGroup 6 0x161401a80ad205239c409182110a6215cc7b9807b0322129c1d4818f132d00d6812841900a600d45f98bf90656126c124843103fa1d3a01ac031197e00d465d40e780de007c0178585204a05f42d380310832039c085811b094e373c8b882af187e08fc21140e7805e169c8128093006210640738197164e0edc628419788324094124819701ad039e0188323079a00c401a859f1bed01be017801f0b4e16148128419001a01bc6638cc90c6e09241108cc30ba21c645f8406f803e01bc01785a70832024c07381979ce2046685884e309a6135c2ea40e7a04a0034110803307fa316462a8c5b049218dc0cb83a9093a086427280e7091a44d43b682e1222101be0068221005e007c2d38419204a0c8c0378df11bde17446f5406f8646022c35f8e590d72388c360872b010a00342d3858502fa0114715827f02320214006829102ea127422c806e8233380408c8e02828b00c4656401f803e0514017858500b605f40e081cd0422080c2b78cb0842315c46664203815a39b411f9029024600cc0f88c75019e097c0f88ccb192e133401681fb05ce0d4c10a82030df61d3c36b883d08610736017858500b605f40a2801f0a0e070601881c1015a40a47368123042207346e78ab71a0108466fa8ab71a25073611f8031039a43ec3a787551d421bdc38884e71e6a07c631e849b06d1073601884e11be507060188c4d187e31447d3849b0e9e3c640f840e38eca12cc32c80739c461cf412a87b509e2117c0e082ea803f051402d802f032a00cc1088c59198e37bc05690291cda048c68c80cf01c612cc32c8159092e03d40df8467008e007c1818311039a01ca108c00d028a00bc2c28221044a08446618cc517e202b40ea8e6d04be3252112cc4b1bda37ac05681d51cda097c6c44221824640a478e4211805e16140a2800d00b605f40ca82250442084462a4225805e16140ca805b02fa003415b82111b2634540678224856f37fc108c4b30cb218f415b878f0eca48ec0d2c36509150516017858500b605f41918211006205140d28cac828b16140a286c2834b00a40d24353899624ca108c00d010a00bc0ca835319863c7402d82111c010d4e02d800d064600bc0ca814b01161afc72c836708b20d4a1b3c05b198e153c6f7435b829648ec963835281af00c462980d718a1065e00681970c9e316462d80a904fa18f41d48975107101f603e8dfc869b10a4875432d8c6e18e46e24323848e092c08d41a5885606941ad42f98062313a17ac5850c290b761f7810d18b107be795811b049630fa0eac24905ce07ec265834c8337169c0174197848209246cb419580b6171a0bac05b0b4e3822086c3ef0486365a017c05b005d01be00680a9250d0126014901b010e051c6c9402f805e01bc0248dbf02ea104c20686611b9204341b3880c82eb01bc0248534821b103422a4049821a150c024410d8092104c2f08049805e01242cc806f032a0434017804900de198419684a70b3219840188c51197e37d46fc842b02ea182c3a781d51f160b34689410d805e01242cc806f021a065605680990b790436017804900de01f60188c51197e363c17c8df4809301bc017810d0b2a3814330832d00de00bc08685951c0a10646f78b33166201f41db803300de2cc4017810d0b2a381420c8b330092365c62c82430056406c32b86c103561dd437e81ef038a131c75e407d80de365c056807c821b01bc6f7806f005e1984700810d015a40a404c811b0c9e18e41d4899b1d3e12744e8410d80de3804017866118b204340a38195065a12742d08e04832b01bc700802f0cc2046c327863907520c8a086c06f1b2e01f662c901b0616331a037c06f044201bc019802f0cc2043419681950b1a01f41b981970c6a0a744374197805e198403e81950b1a21c428a802f0cc200cc037832d00fa0dcc08681950b1a00c4437860b1b6901f6086802f0cc206540b7858d00de0cb4018807d0c6a0a746d9840d08e626aa03ec19500620434017866102de1634037807d0a8600c4330816f0b1a0b7203ec02f0cc2193c4e882f5033603a4025840d1ba60aa403e4195805e1984037832d021a00cc61a8dbb1b7a18d424e85870c16051c0ca837313be0594327419585ea41144e7819512190436037802f021a065c31a86370a8600bc2c7819d8062067222ac94f08a901f682f807c8a87103402585670f6511ce4dd819b08ab0aa46e9419d9b9e313465d824b0b39065e017806f033a11540cb419d832e00bc330806f0b1e0674239451d89da192228ad10f236d06760b2819c88e704340188197005e1984037858f094e0b72196c41906590b760b282c705e9065e017858f0cc2193c438802f0b1e1984327810d032e067620689bc832f00c4330864f0b1e129c0be89d1086e06743a7899b1f160ea475d8c3e821b00bc2c7806f0066198416e81970a2a18d462a824b0a3a10641b9810d04ba11ca28ec661065a47447de8dfe8a2b065c16e802f00de115633081650b1e21c21b9c94f200e39bc733911c832f065c16ec02f00de198416e8165005e0b741b9806e865b08642728d510a86401c196870286e7163c33081af060209741b9863518aa092c239841908a911ce330861f0f8a37fa22ac033043213942ff437384ba163c4c1824b18aa127447982f485bb163c330864f001a18dc1d480a905b9) (q (ReplayFast.packedGroup 6 0x2d3421585b683372dcc2c48b70831f062c0c7819b032e02940d2819d16e506960a582530b12022c35f849b1cb248dc5c2419d97be164c24d8fa717c61d3c1dd8f19084a2e1a0cbc0a5032d066e08d8589014a2f020cbcb5d0b122d6a0c7c18b031e2d245b48b7302963b5412983bc831f10ac24d84370e9e3e2c0c78b5302364284936418f8856126c21b874f1d423e2c7e080a5031e052c421808b04a62ea20c7cb5d169e2d6c31e824f1f6d062e217805a82eb246c03b416b82de05d421b874f1e3205aa0bacb69171e082c5be416f82de2dca0b5d22702d505be5cc820b170d05ae91b8076828b4af45cc410d84d60e5207fc0b3013103e67e0802081ef0e746b540f58e5e39fc89b404d931e0132079c0211bf6094429740ef8b1a314a052c5ab08160f4427e879d08ca0e7c1078fbb0a790136052804c81d318f40a4824f06d10136026842f00b647f45fb404d83a647f40188bef093603a45fa804d0b56102c1e884fd0b1a26ac249857a81d316243cf874f1e32246c5f240e784020c3a026ca0d17ea01345fc40a58fa20292070c6390b260eac2be40a592c2029206bd21920922172056c05b197d0296372807680ff102c73884d321620c141e8407d827a03fc958407b88b2228a039c27f045901260678f2c806b42847c5874f0d823adc2c484cb22aa46aa017c1fb0996485200fc0350826007c0568049005e143c61a402f806a007c0198a8d00e600bc02480a5006901ce0cd8034805f012401a9025003e02b461382dd0092007c0568c55006a409462c802f0826312c2d38c5b0c6a2fc4022808107ba301447980cf07fa1274242876d0eca1da475b86d50376035a024c03500921394197801e80930124039802f006a169c10d8413204a007c056807b0a6901ce024803508324094019802f0b0a35d46df8dbb005609440a3808d0d821afc75b8e5900e618d42d3821a80e7158c2638f3707d9012601a801f00662a3401a8413009200c48128837003e02b420c802f0b0a169c03e803100e6362c65d81ff1bed01ce018807319263304015818a80e700c421582af09360a246c84049806a104c00f8033009237ac5468035204a104c6f7824b083200bc6c485a706ea37c2024c035003e00cc5468035204a106400f80ad005e0b740398035204a012435c8e231c5609fc35e8e1f0d823adc0148045003e02b416e83dd00fe03840338d15019e3f6c35040e1805e00d42d380e103d205d2070c03508261064812801f015a00cc06b84c707da114420f854081af2bfc2a040738b4e01ca052c4130832409400f80ad00623144612824501ad01ce6638cc30ba2332201ac02f0b0a007c056803500e62c2c0188c4d17de300c2158ab680f32adc5f2407380e6150c03c84ad006901e60398543005e007c01a805b00e602b41a2858508d606741e1842b039101ce02d85e100e600d401889d91b6901ce01a803100b620dc017858500e60f0c215918280e7362c5098cba808f09fc27882ea806b00d400f80ad00e6312c02d85430bc100d601a8073161636c201ac03500e6007c017805b22e620c42bb833d1db637bc686824b218900d602d8073006a17846c4403580b601cc01a85e1197100d6070802f032a1964259805b00e6007c1e5803301261614732827f05d643b4023816b014a37ac20684ff00f23b7401a40a582b2406c35c8e1f005e161402d801f015a0b74052842120d603dc68c40478cb212cc01984970bc203d4023831c814b406c35c8e2303ae029468c800b0709038602d80730bc237b2039c0e1003e02b45f88a2b005e0654019809309661964074801f015a038401781950cb212cc02d8c5918ae30d41e58585184e0b740fd84cb00e61e3c3c185630a4a18a407740e1805e06540708ca31b7612cc32c8ae9003e00cc017809301ce35d4074d173060206bc14780f30b4a03e424b40e780b636fc21682510a7e3f2a056c0ad0131038602d801f005e06541e580930b0a039c259865901c2331c6618a5f0cb6092c7e584590d7e3964245910b0c523ab434a40e180b6011421680e1049638041f98d1881c3038429c40e780b602141a2810d005214e40738cc7198a296c32d8c9518e6132c29b81fb019e43143d384590f521b0435e838d0a8e1bf435286d5067e071429280dd0e4206b419240e780b6021408680e180b6153c2ae840681b700c4626401f9616007a03dc03118660ecc6b9401f80b6007c01780db0832169c10d80e102de01ec73880e3a162138c22e407b803e14d40188db3064200c403d8c3281c30c8420c802f0b0a36ec6df849d01c2366c7388cf71aea131c3dc40e1893a36fc190807b1869036e02d801f064200bc2c2819501ce02b4814812301c60d3406d8dc5156e33f206dce6d01c6196425980e9194a36cc67c80cf04be370c736823f1aee132c01682e700e61e3c368874d01c2036c23b926a81d308fc0f840e380b6328c6dd8db11b7e18f422c80e30915039e00f802f00b60c842c2853501ce0d340748c37238218f43098a6c81d30a1c01883211b6603a40f840e7805e065402d801f0cb212cc29a83210b0a328c6dd8db1015230d431e828700e61e3c3b281a50ac501ee143847c803f2c2c00f406f8296091c04586c10d7e3adc72c835a806b0aa434a401f805e161400f902502fa169c03780e7204a193c0a28419204a) (ReplayFast.packedGroup 6 0x6e406a800700aa1644149842f038a36b40108027230217cc64441c586c203248d441b9800e0a4c217816d25e6001c06a81b883830094799805e83771d44358874f0dee08141228027098103a624d80e8837301542c883d4835b0a4c113850a81cb08bc0e240d581ca0354072818b806e01fc205827507d103960c5803101ca2fbc4c78c4c81cb06b4003803100aa164465d803d085610d4852875104fe1ac43a280e4835b065c00380550b22152c217819b0be605f40d6849b00eb0154003859121ae1d3c78c8ea100e906b601884ce83370d847f24197800e0a4c21780c91d89062e00380550496008c0448f8b0e9e021406a80310b2210bc0c58085000e0154125802301123e2c3a780d5006216442a5843502f210ec76484990c52494c24d8efd1bed062e788821681ab10bc0038293018a0154205879d0b223b1c00b885507d6024c7dd405580aa03540c581ac81ab001c0188055031637d406a8a1f0062363c217844f015903560038031031601542178c5101aa37e44e180ac82f310bc0be819681ab001c02a818b01aa139401c803118a210bc05681791db20b1c93b4179807a10ac01881ef032e3bcc0bc900e81ab062c003803100aa314441b8ef30d7a1ac46c7842f0e8a02b202ac18b00aa2f6c5b9842b0e362e1a02ac007052610bc06a8055013b06bc12f8e6d019217cc0dc4055800e062c02a81bb1b5a066c8da809c833736b40cd8ccc80ab035402a807e81ab001c0c581c101aa318c0518bf68383001c0c580d5004607045a091fd199907062b58565007a0a520ddc56b0b2e13cc2b2419ba4061e7a06ac007052610bc0cd80c50316035462f844f258a30b206ac0d5081601540dd879d047e090c0e08d9d09aa06bc17641c18376090c11f840b0f3a015401e84f91c6608dc13f82ed220633c42a886c681ab035408d840b18be13f40c3864f231e319a06ac023064603520ddc02301ab3bcc35c86bd1c461ac406a419b800e10bc02d8bf71d8e00ec217805b20224b1464d419780460c8c6a440e59eb2362a06ac615109619d2034c5611fa1001e03480d5000e2eca034c06901aa001c2178ca500b637140728dc3196a0d2c13f8f591aed03960188db303a601fa034c0d5000e329461b842f00b6371421580e51aee065c6e190f900d232d20cbcd7700624b146d940e5885e016c6e28aef15d603942cd85850b1a1ae40cb821a823f47fc42140d5800e035408f819a835b00c45e6419b80622f2208fc0d5000e047c5b787d1172a3ecc3a786dd04b2413467f8123067a239a0c7c15b25e1047e06a800703a62d64217805b17b602945ec8fc10d4e2e9206ac00701aa063c0cd802504b20e5408f419b806232ea0c7c0d5000e074c0c7842f00b633340cd8d9d04d60e546b381a59e4a347a0cdc42f00b602947058ccd0856009c100910904b20e5468f815b1acd063e0e987d1031e3f044fd82c9192d063e3e880a504b2413467f8123067a063c63a834b1a39063e06781210dbe1ac40c792d71995063e1a58f251ac903fe100801081ab001c0c780ff006210bc02d8cbb1bea03542d5819b04a23f046c5419b806210bc02d8df500463bcc93286b91bee065e711819681ff074c05280d5885e016c06a8ccd085e016c7058fc101fd065e039867481ff10bc02d8d9d0fb2164c93a8e0e81ab3f0406a86a70b1203fc64b40d58046332c010842b04a23aa493a80d4831f001c0e9842f00b6036c5f98c5f014a31741a58fc1185105de0188c5082eb131c28b89b908a211fa0b7c3310d79051612882531afd047e8b4801281ff008c5a0404d8c0a101201ad1ff07450046067812f05ce1c8a003c011006a001c5b3842b085e016c5db81d300622ebc03f849b176a162487d874f1e322dec105923710ea2e32003c03500222d44217805b176e2d9c0188baf009a10ac5bd849b08f210dc003874f1f163c640d2404d8b0a16342c4821b1f462ed201ac011131e25846364011809a004401a803116d62dfc08f8bbb01fe2ee4009411f885e016c5e6825919fe0e5419e80130a4e047c85d9226806b00c45aa8b6b028a128401a4145885610bc02d8bcd028a163401a414596fe04d487b802b1f822e8201ad275179d004602681d30022029401a849b028a2dc42c48b6102d73be448d41458fa200d4052816b04de40ac09181450b1205da0a2c49b014a066c21584370eae1bcc3a887590e9e3c640ba820b020611640c28481253212341d08607171218a40a2416b88561f4424d842f00b605ac2c28966828b16bc11140358fa210bc02d89a2802310bc0e981450316063c0618197014a00d40b78589172e2dc4251814108562e14008815b0002075c2ac8e9a833b1554246416f8b0a02945b98b9917be10ac2c98be307922e1c0ad925f03ad00d60b7819d16c62dc401a81ba833b10ac1458fc124de095c0d882290b5e09ec21b84790e9e00ac78c8b7917164ad45d5419b972e082c5c2419783162d240cb8b4d04162d2a0c7c1d30316063c0cb80a5033602940ce85890b1a06b20cec0a50339063e8fe818e83773f045b241a5a4220b342a981f2831f2d242158ab7169505160c5818f028a06942c4858d014a06b693a8be0834b02945ef859324ea2f8a0a2c14516a62da45c7842b08ae00ac9364145834a0514129847d24ea09ea0a2cb73085605120d2cb4916ba))))) (q (q (q (ReplayFast.packedGroup 6 0x12a4018842b000e006c01980ef1d7a0fa426384511b66362c6e783cf21ad03be05784a9006210ac00d8007083210cc3a787551d421bdc3888db31b16373c2738df280ab02bc25480310856006c61990d70eae1bcc02a40e1a08203c406380331d7d02be21780070036007c0098b0b000d01360038edb09fe104c206842f00b60db200dc01b23fa013203cc03301c1006e7e0801b000e10bc02d8079006212f465f4079885e016c00384bd00f2004c3b7804c80f3001c0e8842f00b61784018801b085e016c6fa407582b6495200dc007085e016c7e084bd00f201d405780ef0062006c65e40ef80ea001c074d27903a20072057c07900ea49bc0d98fc1009a10ac0748013015e006e009803124de006c02680070832087c2d58edf24e212a407e83a1253a44f2057c42f00b6001c019802104a202bc17440e9809a01e403a8fc1000e074405c83c700420b2c015825105e901e62828fc1000e10bc02d85e101d23f04026803100f103a6079804d1f8203a400986a7006210ac674812702b642d47f440e98a0a01d4074800680eb001c077807481e7001c077c42f00b6104c7e085e080eb00c403a804d000e3f0407780f3195a324c65e814b2226074435f85271cb23e62079c0ef009a00c47e0814500ea03cc6bf802b0a5e0652079c04d08563f04003813f00260744010802b24ea03ca077c04d006201d42c48fc1028a0f143538d7e815f001c20c83db004101d60268031000e00cc7e08075015e32b465e8c93083200ac8ad823907d102be02680311f8205146c5802b24ca49d46fb4075809a3f0403a40798d4e324a03ac0310d4e362a026c007015e01d4217927900b601e402680a502ed0136217805b000e02bc03a807918be2fdc0268c1d1772302a03cc00700f202bc03a9279014a141c003807903a202bc03a9279014a036c0098031000e087c12b828b0b8203bc06840799f8201e2053c459014d01e6217805b000e178400380af00ea013400980db05f21624057800700ea03445f7842900f1034610580311805013600380b9015e49e407d840d0096013c70d804d01a2388207dc007015e03a693c801d851643b400e40e1881a1954068c257068233fa00ec3c70172095c145926f19fe0b1400e801b03d606c41a0820d0b0638840b480fb0926069a057cfc101d2001c217927900b638fc05780a50026036c068817700622fbc21585b724ea03ba057c42f00b603a40578c5f18c6046c60e80e124ea319a057c42f00b603a400381791db613c40be818b184602bc6228bed09963e9c3aa86a50a36182c0cad2750215062e074800702f21034217817d0c7a04a40ab818a80fb1164173810300f9062e02d890124ea193a0becc5d17e6310c6148c190b123ecc12784cb0e9e3a842b1863724ea31820bcc01301b603440188bef189e10ac2c485b681a3308c0688c3e81d310bc02d8007017203a446981d10bc1034e31e806382aa144406981cb11fa23c40318233069e23aa074c0071c7e10bc02d8031000e07446268c5109363f0461f863d189e16245f7842b184a093c26592410ac502be08d85891889028e6b984cb1b6901d605792c080ab1fec61f404784be39b45488e70800f001c21580a316de47f40234007808e019c023800703420152023c047014600c45aa80a300622f2424d81b90062028c02a80070b22152c2178bbb02fa01d206ac5f3038d011e02a80070146011c5a4842b16b2126c86b874f1e32028c48d8b4a808f001c149842f013a028c02a818b008e03a4215849b174a2f6487d80d50ea9011e0c580a300aa001c2c881970be605e421590d70e9e1d5475086f70e221a940238075174a139c5ec404781462e7c0238bc082f32dbc5b284c516c21ee45b440e98146126c5b740d58e221a94023c50500aa001c2c88293085e091426581fb0a3e011c15540a3800e00c402a85910a960654051824b01d2270c353914302f246fc64940a3885e028c0038293018a065406a803100aa16442a58bef189e10ac65a87d9040a10d413f8c250eaa1d343a891730e22388c3588c3f03de431c02f92290562056407e80130742067c09181f11899065621780a3000e0a4c06280e9040a01542c8819504963b9c7bc89c3075e1af41d084990d62017c07e81bb034e06a40ac812310ae126c63a41bb8952126c6434195885e028c0038293018a03a406a81bb038a072404981950cb212cc0e680d5000e0a4c4bd830d00aa16442158cb5086a09fc3a685831c4625ac86381591cd10736051845317e5072621780a3000e0a4c06280550b22072411684b304fe218c65a8ee0839310bc05180070526031406a80550b2239bc43780a30c1631844c78bf8838b10bc05180070526031410280d500aa1644414881d032a196425988231dc210ac65a843504fe1d342c18e2307f62aa486341bb800e028c6778be7131e3062074c0e900aa001c7738f8b0e9e008c12580d50b22185421d849b199503a605180d517ea263c62e40a383723f940748007014606e40748007040a035402a8591038a13346588c97049206ec8b58435084221ec3c986b10eb61f2402f41c5837203a40e28055000e09242c881f10f3e04dc0dd8c6a838b001c02a8591192206ec3cf41b98be6001c149842f038d03a60dc8fe50372035400380550b2236b401080272302332c0748cb28373) (ReplayFast.packedGroup 6 0x47820efc041004a041c2d881950b7e056c8fa88b082b7314c09e8459231a1dac81640758c7a18d41b2405183be026c083805100ea107457d903880eb127c08380510082141403a81c302b610b41a2826f2056048c22c918d06d21abc359815f1e321b4c790875f205a037c7ca831b062501d60cf85ab06e2009c03a4051832a01440efc18d093e040c1b0419d9f8205aa028c05101373c940e44051813600dc0ce812300a106760ce8fc105b90676792849f007a07f422c8e571c8a1aba0adc1512099026e24f81070186043c3f687e9027a11648c684b70fd61abc2d783e31e321fc40ce87ee80eb3f0409f40518136050c137800c808301d40ef8dc503be01d457b80510082056c10f82791b6e280c67e427986fe0b8a10fc7d31e4617c457b80510b95056e0ef807510b22eda03ac041162a087c0ad81df00ea01040ef8409024e021408784fb029e21f203ac279093e01d213ccbdb1bea10b442d4075940601d45e6421f80822c540ef8b8710b2347a0efc04103be1eac58a87d308a2105c09c8ec10d7e39648cc821b205a33e20efc0410f56043c042814f175a077c5c1849f08b2040c760887f0d7e12bc72c902d171101d6093810700463a1403a41df80463db4043419583a60292020c39f008208547e0802903ae40dc25e8222808301041cf80851f82031c0dc8397005240dc0ca41bb83920dd40cb404180520e7c0428041018e09e40ca9037037101061cf802903a601040c285e10376065a0c2c49f21b101060198029083201040528ec10d7a1b540c281bba06e07220c2c1a103761f3c3d74041843e14140148053010a020424f8141210e053c35c86bd0d7e388c36a8f211cb2104c2d581c307ba10b40228a031c560b5402082af039a040c22c8da304a20614246800f03be385c2aa88da8387127c0e181ba873f040c0878085018604e41cec14f0fc10e562cd8f8d0af10e36444843f110d0e0e081815686ff10241b643098b8a0c221bac029206d0dce3f988c30886233217bcd8105ee17d489b436d9fae3dfa1b4c6cb1dd90d9e4548555115d055e0ab88ab118210fc3f841578b0a229c21e84410fd904a60ab812910fa21fc21f87e086cb12bc085407d893e2f7c03e8bc086c3060c1bd81c486b7116410e904909190d3e2f9800c869b18f477b434b843a0732178c7d5003d05961788164805f0914017424d80720932187d2d9061d029e24f80a683ab162c0ea4055a5ca01521a3c86900b50d06727805a867f32ac02d43318db2016a197c5a300b50cb62fb837e865733f45448dc4864b2c643c483828647238c73389b8863b31946048459093a18d418243118172234a187c4d120390c364de8649221e138c1f34305843a41242424301888a26bc3de86490bda0f9a112c60b03ed010e2e18015844a0054512827100850a16282841d05090be6245905309110bd6088805885d30514802816a850b0a1480c42e184a602320e0c0cf03810b760e68f2502d50b3681284150182459a165c4171f690b2635b8520858f12ac8be4225882a47da018c027006102a67e98224800f001c0544285800e0a12162c00711e50ade00388e4855f001c53f42a9800e29ea14ac00715010a460038b32801b001c006428f800e3162144c00715890a1e0038ac884f7001c5ab4275800e305a135c0071809095e0038c5a8473001c5534233800e297a117c0071c0908a60038bd4844b001c6cb4223800e37ba110c0071c1108660038d60842b001c6df4211800e36ea107c00718a908360038e008417001c6ff4203800e380a0ffc0071a7907f60038d1683e7001c6b141f1800e35720f7c00718e5075e0038d18839b001c67541cb800e29f20e4c0071a29071e0038d1a838b001c5c041bb800e34320dcc00719ed06ce0038bd28363001c6af41a9800e381a0d3c007178d06860038d88833f001c6254197800e37aa0cac0071b61063e0038df0831b001c5e8418b800e2f5a0c1c007172505f60038bb082f3001c6ba4177800e36620b5c007174505a60038d2e828b001c6c9413f800e309a07fc007186903ee0038c5681e7001c64240f1800e3312077c007192903860038cc281b7001c52e40d1800e2db2057c00717e102b60038cc680d7001c664405d800e328a026c10501fd00c63058201099601740c1852480230414008401d86420cb410d401b819e0d1a009c3c70526074c6f1801c800f001c04280d10062004c026842f0159001e0188013009a10bc003801b003e01ac02d8bf700aa02b2009c007015e036c070842f000e006c00f80130b2200c4254804d02d631c2070c031009a32ea06dc01b031a0136003804d015f10bc00d801f00d6116c02acedb09fe012c20684011ce20c14858404d809a10bc003801b003e00c402d8b271b6e01ac02a804d085e001c00d801f002600c402d8df50416344a02ac1e10a050136026876f015d013602a8007009a103421c805501a30134003804b081a1004217801b003e038202ac05501a202bc254842b01b603bc86b874f1e32098c313902a81df036c05780310856006c077848319e903be7d980ae81b702bc25480310856036c86b87570de6063c68740db8062006c6d940d1815e00c400d8c330b22034406d405581de3f9402a40ef81de02bc018842b20ca2ee43a78f1901e2482c68040f18036199c19040ef815e)) (q (ReplayFast.packedGroup 6 0x11c01b807f042e011402a816902a607fc0ae818301aa07e400682fd1fa5057627c8239154a3ee48ad41538082031c023805502d22a9403f8217008a10b41ee81f11c7e060c013825902b901566cd8fc125e5011e063804103e2016c10c81b102a607fc023818325e6032406a820502d2089c00684cb104a18f473f882c808f031c020805b043206c40a981ff03e2015410b83dd085a0114023816903aa00b4006826302bb2f0c03b40478082016c10c81f1018e06c40a981ff00aa085c2c58239154a097c7ac81af008e09fc26384db1c561b1c750923b05da00320a9c0410362031c0f88fc102d238fc0c1803d1cae1abc369821d00ed031e02081f104ea031c8028182818f01040f8827504722a940a980c7072e42bc10b86b9085a0114711873d1c8209fc0f08eb905d5054e02081f108b209d402d82191f8249d40b481f304a2107a01ac03d006904e6305859510dd0366197834106f215b2020c04101b2047601b834700b60cbc87480a7226e454413941198922047206cc041029e2eb40218139021e04ec17f815d01b2030408c833081b30bfc385815301b1057619780a682a70a4c0e9805b065e43a482b864307ce0acc21f8581023b125439d40d98526074c02d832f21d20cc44a380d9023904ee02d832f0672452c75786590812030444d82b3068104e61e0805a8087016c1978415160a2ef426f82cd2146289415d913b0d16010a08ec2df09220ee208cc48f100903b6197857b0ada1a5c348852906660fc2058c49f08b204f435786b31e321b4c790848d01be0d447ca40a7a2920ca422e4097871e1ff2017c58b005d01060208103012e029c0768119093e04f422c80370162043c09484d713c6023c08e83df0272054c738413986f604f420a81571a4e29342ca86ef17be1ac47a2411d9e9e1c32047c5ad0b7e12bc8cc8eaf118221fc047889105320a8c1528895111222740f382c08233029c0768097008202c40d28bda81db029c04b810300820a4c08c813d01d904661498c5f027203b657c810f01820e72053c0970206083424f837b03ad025e0818041012e029c058810f01da127c09e845906f6046403e811d177a105401b815710fa023c0ef411d823a3492094d0b10fd610fc45941198b5a12bc8cc85331d5d03b6092810301da04642558bdd1e4a348208cc03707be04a420a811907b104a60ab858b0b1e3832076c125020619842d685bf0cb2466475780ed0b16055c46881292056220409d817302f6220c44f838f11320d7c1a141298cb2162c4688661011e224c124838f113204a41f188c70ab6233c1b5872e82530d5489b40ed9b8e37ca058c2930162106c20b8eaf13ce46a410940a7812e040c020829315f2043c060812905262be40608eaf177a043c08180a702722a6c630858b0956055a053c1030739026e23a82b51199025e08180410526025c06480a71cf2048c04d849f08b203b406a800c8137026c0c640a78082040c04b810f052603240538129827a0e72053c103031a083c09481391d76092c25c86bf04163c8427e9133030e080a04bc103008202040bf805502e2127c09e845906f6070c14a81cb05520f74216809702be05740f0848703fa1d943b480a71c461c5c3ac84611c5615142a3831305020cb20b8c19702e207220bfc293018e0e5c094849f02060dec86c826a825306ec1074125806e1c347a79150823b162c0ab40ed874e48ca03ec3b10c6a1e82028c28b023a4a6a020c04100a201f41088c3701da02c420d87d3082e3abc887829d23a226fc00e91a913cd03b603e805117663c9467c407d80a201f4081849f06f606e203ecaf900a201f40768bb7020e127c1bd8cfc8063161c01840ed8206043c094812502fe3abc73c8e6d2352473c076864f003a22820bfc103021e127c0bf85ad233212bc09e84590a6505fe24f821b064605fc2c3860b06e505fe5da8f2519f5049609480eb02fe3abc092821a82ff089c087849f02fe2ebc6da8d73020e08041c6417f824a086c0adc5ad1b8d03ae01b870d01d64542092c10f012a127c5da8107024a055a094c4150b5216fc10d8635024a0c3203ec051008230ec57c80c1177a30e404a8eaf04350146020805100fa2c5471f820e80fb014471f8051162a01f2053c7b50e86029a04bc6cb20b901f6020807c812b116409e8103025101f624f810306f609aa03dc6350c1601d63de89be80a301040288075041a2b4c62f407580a201d41148107093e05fc0eb407595a60144020849f16ba041c0bf8c0a80a30144569804100ea2d647928c0680eb16c424f807b117a02dc8b18037021e025404b8bbd0896048c13780f502b601f4081845900ea233c45c848d07c61da446487590a2501f603e802082b7041c03a87f480f7010403d815a843f19244ef415b8206127c1bd8b4a8253457c3ee902c824b116409e8103093e18d481687a10ed219e4092407b893e0104083810f025201ec1348107093e16c413c815b0812466410f415b820e127c0ad8459095e466445983e3117d09e613485b11b8e087e0ab803903be087c21f88bf112213b42ac86491189087e3f285570ab21fbc28e87f483bf0fa4447910f0ab222ba03dc041093e041c08785b103be087c20484452332055c03d84ff07a501ee204807b221e058c1b3421f820e127c0bf8c03004a041c45886ad0b62) (q (ReplayFast.packedGroup 6 0x1afa069c25303923f040a280d31c324aa2074c0e9002d0376305891081a7080c0a285870c6e3eda025c033002e09ec07d820f017209ac93a82570b0e12747e08013027e081c0064033802e057c019801f02260314125818d038a019c04586bd0d7e1b5472c8eeb031612cc0148459019e1e9c1a680dd02b2003407e924a8067005c0af9275009600cc0718063838a019c274818a806702e420683110065012e0c680b9081a018a019c79d0526074c0198fcd1c36012c03c86550802003432782ef077e034a031c79d0526074c0c680331f9a386c025831100f219542009275001a193c17783bf040618dc031415f84f6007c05c82ce82a740141064113803e05f2073cc39043630c43058113044e039c4a290451285044e1918f7f0a3a26fa07bc2450ba503ae4718e6722b1039e10289d680db04d401484591f96033c35c86bd0d7e1cf436a8e5900d9038e128819c818f200c03fce5b05e501ee4ac8e6f139d01a6433904510c90196314863d00d10126011816f22ad011e2c584cb1fa638dc91d40419e72097c126897d0882260a00bc017065e43a40208267217a190a020c041009200f400b832f022501060238049008235548028c14808f005c197817b032e011a024c017065e43a40bd804113e20b4c0bd8041002e0cbc0238b4d0ef62e2c0248b9100ca031c5c6406582f6010400b89f1065e43a412d864280930cbc0cb401782f6011c020801700ca2b4c024807b01c600f403f8d6b1ab2350c69a85a923ea3f4a03fc04700ca005c0bd803707be01fc2d484f9076a0f6203fc0e30082011c032801702f600dc1ef8ad3009201fc073807b085a0f7401e8081155e2ab40108dad048a3f4c35786b50d5a109c3888e230e7a47842a28e2b07ee1ed42c285ad05060a0423182b11ada13dc1d682fa81cf00dc6a08a991f760f6203fc049008e019400b8037008201fc6ab40e38092011c0bd8065006e01045cb807f882a038c1ec407b95a624d403f4049808e0194569801702f601042828049007a01fc113807b1ace35646a18d3501ee10b411d8fd30d6a1ab43888e230e7a478471583f70b0a16b413f84f1056235bc2c18491093a44b4131891e80f7011c0bd801700ca2b4c282807f009200f402080e7085a03ac03d82050b16054c26582451fa61aac6bc86af0d5a09fc0d58ea123c208dc57f923b0b5a26720a9c04900f6162c102804102f601940238ad3002e141403f80e701d6089c0a98d37093a18d40af81691d16110c49d4169835a10fc4ac415f9cda39e441485691059054e0ad804680f701040bd8065008e2b4c00b80490a0a01fc07380eb044e00f4694820102a6395c35691e10b5a3a2c03d8e7082a72b4c69484cb22020c8407a863d128a25941f18459129903ae216803d0a0a25a46988d3f004e132c122858b1da635e435586af0d6a06ac13f8ea10dee1c4411b84e704c6352a073c03d1aaa34ec69682050b16132c7e982450d5e1ad475087110d4a05c415580e70b5a153203fc03704be06bc7b4852b238e0d8c78681db0456136c27682da809301040bd80170a0a011c0328ad3172a2e645c88b8d085a01142c580491716089c265824503f601fc355827f01d616b474584431736127449d40eb8afe4784278923e80ff39e4880812300fe2e3a024c52b0246012403b409f83ee26fa032c01702f6011c020809f01d6054c0b48065133e359a032c041008e05ec075815302d200f40af817300ca03045de80211a820f942cd4065804616c48f086b900c905ce6b28d310b5205ca0b4cd550296355a0afc0eb0082011c0bd8153126a355c4cf8d6482a72e545cb814b882a054c78d40eb82f6011c0208c1518362d3487985a90225027e00b817b008e0104282809f183a2e646ac80eb1a8616c47e080f709dd03ae08a9000813f010400b8505008e03ac0af839502fe05a46988d291a5a16c472e805109e234ac0a5809e82d301040758fc1200a05a20bfc0231dce08140d141699a7e48246aa415f802e03ac0208081142230541ee842d02be303c0138201099640d488486af0d6a1ab421386a51c461cf48f085450a8e38ac45d83f70b0a0e44230846309ea0cb4292415f8082306400b80eb1f8230441028077175a057622c815c81d701040bd8047172a2d345c880eb1716094426590a10d821ae475b91e10b0a16b42b18635173503ae0bd804113e627c45a68b95008e3f040608b8d022a3abc4db910b03c62e6a044c60b0b0e233200bc0470812005c723870c802f005c0bd80470082060c0af8b97183600846b58d650b36094435f80891cb2030475781691ad9022620482930b6206542228b971836359454d84990046022422c86bf1cb24664854848c802f011c282801701d6011c20480170e1a1e7426d89c104be06bc14d4017808e10240bd81a507ce0fac716801708023ab40bf85b10182451a0bfc44902fe379c06041a58306141420481970b620304223848f08020ffc00b84bf02c645420cbc4090892111406084910d75060e204879d1f823dfc26d80c109da251c04985d482ff11244d980c1057625da0bdcaf9008d05ce18590a082e3356457f8d5a82d33bac03b407b8a5a350c03d821a82bf16a427e840f1d2e0ffa0aec1050381054e24c90d8818f0c2c80d407f8c7a48ec3c7879500ab1cf472c82f8808f010455281f1018e) (ReplayFast.packedGroup 6 0x7c000806d02d6063401a800d0c7a00b422c814905ce006c0e2406d806a3f92034c001002e1f44089405588b20b9c00d404f800200d62f980168067074400f400580020bc400b4001802e0004258885f000a00cc01a804f004601a46fc8d231c1610b40ad81351512384435c86bd00aa1afa034c069006a013c011803d0002005c258885f000a00cc1028ee90d5e1ad43568f8b0f0e388c036815b1c5601ec13f860b0b2a1524329807f093a400414b868280ff347c099811b22e61c54096808c80db344c5448df480d300d402780230002005c258885f000a00cc0018db719fa3714195842d02b604d435c86bd0d7e086c02ac73d0d62396424e87ad090d013e01a8001002e12c442f80050006318c61d8c0b040a032c62f40358002005c258885f1c9600140198bcd16ba056c01a40338002005c258885f000a000c7258409233203ac019804f1c2207a4705404f8002005c72580030962217c0028409233203ac0198069004600f4027806d040a3ba43578f8b00aa01ee7078a891a4d01b68cc80030962086c30589ad093a3712034c001002e392c00184b110be0014204919901d600cc01acbe303d22f6a019c04f16ba318c61d805518cd00160198035000901163588e5905e900160198005002e000400184b11c9601a4036804517c2012c5ec40458066005c0008e4b0962000c002806900da01ec0258b83179210b4022807f1cce39bc1918ba512d2420c265895680ff000400b8e4b000a12c4001803300d201b403d804b1792011421689ff17062804305858b04960204049836d044e01fa049cbc91706420c0fb4081a3c2260435c89a921422efc12e8ba48097092c025407b802e392c258800300d201b41258bdd17120b945e7406d84362ed45bd8baf1766161c3058eeb0c6a12743b687650f0e388c39e867f0f6a0954329845f09e2125c055858280d3005c00184b11c9619642d6815b17922ebc5bf8bcb028e092c2c5808b0d821af435f8eb70e221d6472c822d0f2e09fc3148e6503020444245856324222e84024c46902e900ce019804900da020400080171c9612c4001800500660124049858f21e608143058069189a01ec1918c29019f0414018407b800228bc5198205002e000c2588e4b00f6033c745894306da089a067ca2f146620ac11380391fae442c19281050fe501ee6e091e1139e125435689cb08e23e3a034c635093a01a41808e8b00f5024e61c8c370c1630c424e80931cde411419189d712b9024e61b8c3113a6193c0b2822713ae256a040c0490066005c0008003043631946308c0d040a032a037c823105611bc23d8821037e1f8a024c033002e00047258005000612c432c85ad02b6313c61982050b1607b41dc85cf0092187408b83370606222c4ac846708e2254a024c65901421a441e589948067005c0008e4b000a000c2588b5b16a22d645aa858b02b62d7c3058635093a012401989ce80932d7c24e88e3208a271a019cb5916be18d44e9864f02ca1ef45a784cb1399001601980350066005c00084b1081211140498585233203ac3ce80031c9605b4024800506da01bc5c28bd9004204d431a849d063d01be11380490496182c037807f92d2250a037c635093a019c4e989070ad225fa002c24b23322f845c4806701161b0435c8eb70e221bf470f836d1756132c0fd8385000a158c158800f063211b40904049843607a45d94033802e00042588409233203ac02780031c9600cc024806f0002005c72584b10066000c204919900921e74222809306da36b411380eb18ca30bc265893b128624f423a8f4f127101be0368055820a0152036c31d18b90156305820512861e24456404981ce30da019c409233203ac5ad8b5916be182c22c8635093a2714003d10f13a5000e2d887768003005c000828f041a000c00f822900460b640eb4003800208340018b31051e005c0e880a50452267c111400380020a3c00b8003003e054c114400380020a3c00b8081041a4014114927500060884111849d085a01140eb813507ba00a422c80cf00da121c11f82bd0ec9000e106822f16620a4405c807924ea10348e8800d000e193c0aa82210c720372000c0010066000c02a803d073201241084063826a18d41834055802e007c089818d049601540d381c500ce022c35c86bf1c4639647158eeb04fe244c0c54055849613f40c380628007005c019801f000209ec1078055033e2a4c00140558002005c019801f04f6083c27e8187000500ce0008055006a00cc02ac01703a209ec071818d24ea018a025c635093a051c22c92c31f950006000804b006a03ec07f820504d6083c162815c8097000401992750096082c0d490af0c6a1274084404b8002014c1ca8fc105d100ce10792750007095c31a849d04d6083c162835a8003005c0198001003e044c062827b03661074125858b10660a140c6803900de097400640018066012c00081b301c606340e292750316161c31a8eeb0eda3adc2b184cb0339000693a80e9001a000410581a9093a031c07c4001a4ea03a40068253000e0204069863d1f8201542c3860b093a3c5c03f8001000600ac1448287039a068477583490eda1d942a285471d6e1e1c70f873d0ac61a1433f90cd07ea095426483a50712058423084f503b901fe03f82e080ab063c0e38177085a011495486b900aa)))) (q (q (ReplayFast.packedGroup 6 0x1d603c82cb1f9e03ec0b98107093e050c03a831701f101d603c82cb1f9e16fc09d4005865e03f407c82ff000900460bd806b0022029403a8bbd00f101d603c80c10b5201e420482be802301e4204817b01f602ac07e820100ea05fc113817d002216e4060894682ff01e42048cb7017e452c0bd80fb02e6041c07e80ab040201e420480eb01f205f43058e7d115901d607e815d00f2102405580e5099605fc0c180eb01f22024305863500ea26d20c1c07908120c220bfc0e501fa02ac0bd80fb040201e420480f3044e162c0d685ad02fb03f403c840901d6113407c417b80f205ec11a82e282f701e4208903c82f303e486d807882ef004c03f400180020a820bac001099905ce0008be682e3000463d416f80022dca0b6c001199905ae0008c7482cf00040b34169800232fa0b2c0011951058e0008c8a82c30004652415f80022d9a0aec00117e5056e0008c6e82b300045f24155800231b20a9c00116c105260008c70828b0004635413f800231da096c001194d049e0008bec82430004658411f80022fba08dc001197504660008c8e822f00045b7411380022da2086c00116c9042e0008b628213000464640ff800231fa07ec00117e903ee0008b4881f300045fc40f380022faa078c001141903be0008c7881d3000466540e78002333a072c00117ed038e0008cac81c3000465940dd8002321a06dc00101e503660008ca081af000465e40d380023302068c00101e102e60008b70815f000464440ad800203ba055c00117d102a60008c7c814f000464e40a38002324a050c001192d02760008cd2812700045ba409180020382046c00114c502060008a6080f30004057406b8002282a02ec001015900b6000806a803f000402e40178496479c2b140138002004c00f80f3002e02bc0c280e0802f000407080010026007c079801701de07bc24f8103005a00f622c80d6802f000402d80ad0026007c079849f00ba3da419e803d002e003201ec0010466036c01e910a802f09240a180170e561db491340338c9e0f5c49b4013800200cc00080790002004c71f80af000200ac12881ef024e023435f92751cb201ac95a80e08027000400980799f8203ba009c00101e649d4009803380b602b2009c00100d602e411980db006601e40094033801a00040708081006603c2040c001049e18d426585870ac61e6479388030fa202ba03fc00101a101f600081ee80f700041d481f5055a07ec13f8e81192d01be37f856280db02dc4af40698b6a105415f82cc80c316e4028c26523b900e601c805080af2ef4588885e80ab0004668405189ca3872027c1f9004e1ac437c80e4809b0a2c2d8857f0b02124442f8445081201440f58315047900f60d7825d13c60bb2017d21d205900861d3863d005d0076252807c802f0e9c31e8358802316e425a84448003005c000801d0002005c008804f0662016c85180bb0042178c30e8303067e102419782ff0d0e119c24b818902b2226c1a0823f1b821dec08b853b0c8e029c288803d009a36b446a88d708ee21e2026cb7f0f4e2d5201ec001002e00440278331065e0cfc02d90a305fe1a1c6e08e510ef6191c20480bb21ce0c846198d73023e2eba010c05b067e102419790e906ae15b2008c001002e013401e802100b60cfc19880bb00aa004419780a7067e016c19880bb00aa0d0420490a31ca20cbc26e822704ca0b7c28883b90122125408c8949033206dc02b8dad17c1015e10d8335036d015602d8409065e0e2a010c00100b600f419f8409002e0cc405d90a3009a0cbc32380a106aa19640ad819303da0b043bd8511012200846278df31796374422c810505ce23a2027c4b100b50136000832f00b643a400b856d007a0cc419f80bb08120d5a01ec00100b612c400b401d80b602d4030401181b20552002c60b0b2a25b2000c0170002004400280b51e9239e45de80990236193c092801b003a12c4001803d1e720bdc113804d009e36b4037404f97c62ea431c849d05ce261a026cd7b176e33f46e490e7009900f600b8e0f1c162f6c6e283a9020a182c42787f2803b279c05a8e6d1cf23c8c20b8915039e064200dc8e31cce44da002c011041a000400b8005045200f400d81d7043a1b5c35987d10152085200dc0050002005c086809c8023000400b8011016a3d2400d8037177a39b473c809913ce03d4092823f02460bdc1ef804f0ece32bc25880030b0a446c02a863d003a114426b89e30baa238c0b1848b0bae1db43b287691d6e1cac39e86d50ac6157c210854700ae01a4265806d093a0ea40de895c80db2f8410e8d2480d3237c01040578436439c051849d07ea09544c3895d08c20b44600401d80aa18f489b84c7003a3d3491d405582160e6c31a849d12b9007600e821b0ac61274787404f8002005c00880b5003604945de89e71e92013c149822712d212c402a88e300dd015689b8e6700dd013e000801b002e004405a809905ee2ef407a89e71e921d9c657800322360074190896903b235da00dc0110002453c00b40118002006c034804f00da003401b803d002218f415b805700aa0d2c22c833a80af073408281f905fa015a008c145039207e4008406d8002005c027800d00d2006c036863d056e1f440bc81b900ab009c02a406d8fa20842034c06d000100d622c833b0439006e00b80690526) (ReplayFast.packedGroup 6 0x162c0fd80330b5a25ba000c00300320004725800b000a04743b38caf016a026473684150b0a08fc008815f02de02e408981d50c7a010408640118032002c00280b51cf2048c3b384150132047400180010046004402a813f002e0382011c16502aa0c8400bc63d0069004600c800b000a02d473c81230ece102404c811d000208140088f39002e05140ea815a802f081410e80350dae18f43598f8501c5004606580ee80170064725800b00d6008c001808500d212c4000832f067e1024008812d01b2055401f8a890d7a1afc3588e59206a016408c811109d61dfa008c019001612c419f84091c9601ac001808500d200040088fff01ad00461028fff0021002e0338019005e12c472580030002002c0af81550046005c2d690db00ca102454480d90d7a1afc01f8044802f01e410d400b805200bc1258001003212c442f8e4b001602e4025858b012616b400b80730301005e00c84b10016392c000802f0096024c2d6815310be02e42c5824b01161afc72c86bd0eb21b0438881fb021a3b4413f82ad07423f44314848b1d3604440248016801700bc125800101161af436a86b10d821a9437e80190962217c005821d027d002e017824b003200042c58e6304fe002c7688030801700640178409233210242c582051dd2002c01d84c3080613c428f8523098e182c7bf80a6805f0064258885f0002392c001816502de00bc02a8023010e1af43588f7d02d210248cc809d01d6462a017c1470001000e00180198026000403e807f009e00b40988035000219642598019002600bc062805b00ba18a431e800d0796098c0a68fd107021a542d391e2809f0064009802f018a000403e804f026e0d3a027c00100b6017431a801300fa00d403f402f800201f400c805b00ba004c03f80b324ea0014016802300c50066000805b00ba00bc00f9275005a18d424e807d002601fc027800d24de00648ba8005026a00d2027cfc1015a016c02e80c707c20012017c00100b60174009807f00fa00bc006863d026e00d2017c29300b60174009807f043a1b5c06a86bf1dce0012000c001009e0014030802f02c1018600091070121013e04885ad23d500be0488e4b022e008c00085bf01d200bc0b6914b00c21024090811b010605aa017c0912332024420a840901d2482408d40018122000c05280e700f605b404f808102c203a42c38001000a092c7738f790d7a0ea40909173014205d4027400181d2161c0cd837d014205d40178001024201bc1a9409f8962217a03dc4b1010239440b5809f10be01ec074409f822e02ec198407b82c23a0405081fb01ce1654282811d000a090c0158053044e01ec0908265065e248a03dc595023a00140998e5f00f5020613f809101ce028c0b6811d000a12c47288161066202ec08b808124ae027a040c11d000a0234040823f04860d0426c80a0814702440b580e7051605840518005033632bc1be80a10b520004090802f05ce04bc07483a906ba1c9c1a940a3812212c405180a59c96045a051c28b02c2092c073858f04fe398c04fc85f01d101e631a849d06b501d600980c280e304740b7406b822e01ac033811d1f9e01a40af84b1067e01d432c807101da044c3148247097501d619780b901260bfc24e826c80d7047407d40478b723cba018c24b1dce48247318f790d82034c13f83a91d6e038c07b9173014500be09082410141009e31a84a507623e4a008c0cb0291001e24f8382800b01e400884af000e05cc07c8079000a24d407e802f01ca02540ae4011805e01e400890db01ca057407c8635000e05cc2528300802301e4002893501fa001c0b9815d093e00442d680f906460892008c00700f2105c00280110895001e03c8005126a03f403c802f01ca057401380f30b16001c86e80fb040a032c0ac400781fa03e4305815d093a00bc0728635000a01e4191800709da087c324809e800f26e47bf8619087a001a017c77b000900862208443135900467e080c0800b01e403580f1004e00140f08056800b009c07980ab01fa07ec03c800501f6392c20b8ebd02e6466473380f907621654305894313760b0c4c94005804e03cc05580fd03f6008403c8053044e00bc258800501ca057407e858b0156132c0fd8079002200c407c849d0c6a25644ab87bd12b900c62d683550a0100160388004805f009c02982270022047c01f80f3015603f40fd807902e603040838eaf01f2001401880e4804f013403c402182ba116409380790022047c055802701e60904010804702e6050c13b80fb082e3af422384c700ea12bc072802f01f101d656a8078808f02ac093802701e6090403c8e4b0962468474e80fb082a446c0fc80fd008e0cc407240478a96132c13e892107c62472010c127004e03cc008811f015601e40108e4b096203ec01f807501ca011c42f80fc80eb02ac01380f30022047c01f8fd30d6a1c443578f1903f2090403c806901fa07d407c81790cb2056407681370fbd0086093802701e601e40b980c1074e105c75e84c700420394166914b01fa399c07c83d70c16264a010c1430156090403c8021005e03f42df80f8804f004408f80ab00f201d407280a5017a02fc07d8173004e38ec24f876b2561029603a80e500f205ec0b980a512be03e20bdc00300f102960558011023e01e458a8bbd01f603f401f81070061)) (q (ReplayFast.packedGroup 5 0x3fc0088108801f00040038017015e000c0078005028e004c07f81150971004e026800c801f000400b8007015e003400f8003020a043c22c811d02c6002407f806d016e22f41b7801b002600fc00a4009840a162c44588b5115647944f183e3081223344638e930a12232a003c00d000e2be40014007802e001c0808025003204fa003c1010042014c000800d021e001c00486d70da61acc3ae805f0a320c4a004c49f020204f422c87330dde38bc7ca8387004a342c10e8da30a42037c0078009019a1ad435980b10632059c3af86e70dd20c4c39b85f7054e143414f81e50e010086080813d08b20b1c3ae87630da60b2200fc01f001a00742d680010212000c2c2810f020a12740ab401f801a16c400f85ad04360cbc0b28017012a04b200fc13d003a000c080800d065e16b400f809d01de293410486ec803f0074001800d0b5a040409e8025004e00640b84017802e00140a5800c802f0a34006885f003e00342d4802113c6105400b8e71006e17c41bb402180060004087801f0042126422c810102520032010c00d095e126408e80010212058c22c8635060a01da00fc00d009a015a00ecaf90019005e092800c802b02a408480cf02c5004e0698169020a0222006c0910026003400b8001029d004e00b8005002a00b402d805d049649d400f400d802e00140bb800101b605040098075001a0d1400a802d05ae49d412e801f015a07e43fb82270cb2244c4088231012d006624f803c802f003400a802d002649d406a400d801a00040a8400d802a00b493a800d0002036c0a1801300b6017431e8015005a007c0648249074e203c3fc8e790ffe09f434681af10160e4c2c58327057200e40684015802a000406d401580fa05dc09e805b00f20172008c60b0b2a0042005c16d011a0c3c0744003800600140058001021605dc00a800302be030408b878d1d5e024a005c00b02dd00560268176802300841fc400b80b6002c0868fc10021002e005805b065e004400a800b00b6004400191070085002e02d800b0b72005c02881128017000c002805b001600640af802b002e044c08b809304e240fc31486a9094a007200cc01900b5005e02d8003002e0044883813a802f024c00b806b0216045c40184a50c721afc72c801da422054a00cc29300230cbc008815f0006000400c82ff018202e409c8092803300040608046802f000c002401180062ef403580c0801701ac0854003800605dc569815e8007000c08e816f02ee02d40858117093e054c095810f0206116400e808f0125000e79c810d022e01c488081130c7a00040858113074e01fc08e81b505262ef407a80b9044e) (q (ReplayFast.packedGroup 3 0x340078005023a05b408780110026039c2d68eaf00da3b440b082050b160024445809b02ad004e33084ab0c16161c00d88c3087a2332008c007001603a400e80030002043c0078005001a0374080919901ce006c130400f800e000406e801d0006003c818811a801f001c00580e9003a000c000810f001a037408084092332039c0758260801700740018001000e03740068505126a0284007800500ae0a4c0058195255e046a007c007001a16fc073801d177a217c24c8001021e105406e80030202047405b816d02c2163c4534007801a000400b801f000e02bc00784170fa63c8c8f684450be202f424c84af0c2e) (ReplayFast.packedGroup 0 0x1c00580e90002037400e80030202)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34403 : (runProg 6 (evenMask 217) (s34403,get4 s34403 0) p34403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h47 h71 h74 h85 h98 h102 h108 h111 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u111 (R u101 Z1998 101) 111) 119)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u109 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103) u117 117)
  have u45 := (R u109 Z2276 109)
  have u110 := (R u111 (R u109 (R u101 Z2304 101) 109) 111)
  have u105 := (R u111 (R u109 (R u101 Z2313 101) 109) 111)
  have u125 := (R u111 (R u109 (R u101 Z2316 101) 109) 111)
  have u77 := (R u111 (R u109 (R u101 Z2317 101) 109) 111)
  have good : Claims4 f s34403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4758 u8 8) u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,(R Z6008 u110 110),Z1005,Z1005⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6921 u77 77),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7805 u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4917,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1154,(R Z6264 u77 77),Z1154,Z1154⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7071 u71 71),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3288⟩,⟨⟨(R u10 Z576 10),(R Z5155 u36 36),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1380 91),Z6502,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u119 Z2639 119),(R Z7344 u77 77),(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3505⟩,⟨⟨(R Z801 u8 8),Z5503,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1552,(R Z6771 u77 77),Z1552,Z1552⟩,⟨(R u119 (R (R Z2856 u103 103) u117 117) 119),Z7514,(R u119 (R (R Z2856 u103 103) u117 117) 119),(R u119 (R (R Z2856 u103 103) u117 117) 119)⟩,Z3792⟩⟩,⟨⟨⟨Z35,(R Z4791 u8 8),Z35,Z35⟩,⟨Z1035,Z6055,Z1035,Z1035⟩,⟨(R u37 Z1880 37),Z6947,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z3110 57)⟩,⟨⟨Z320,Z5010,Z320,Z320⟩,⟨Z1212,Z6315,Z1212,Z1212⟩,⟨Z2449,(R Z7109 u71 71),Z2449,Z2449⟩,Z3321⟩,⟨⟨(R Z643 u45 45),Z5321,(R Z643 u45 45),(R Z643 u45 45)⟩,⟨(R u27 Z1401 27),Z6586,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2671 u36 36),(R (R Z7387 u77 77) u110 110),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3593⟩,⟨⟨Z825,Z5751,Z825,Z825⟩,⟨Z1606,Z6797,Z1606,Z1606⟩,⟨(R u119 Z2887 119),Z7561,(R u119 Z2887 119),(R u119 Z2887 119)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4831 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1106,Z6091,Z1106,Z1106⟩,⟨Z2056,Z6984,Z2056,Z2056⟩,Z3181⟩,⟨⟨(R Z400 u71 71),Z5038,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1244,Z6366,Z1244,Z1244⟩,⟨(R u121 Z2523 121),(R Z7144 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3378⟩,⟨⟨Z686,(R Z5378 u36 36),Z686,Z686⟩,⟨(R u85 Z1475 85),(R Z6670 u110 110),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2698,Z7430,Z2698,Z2698⟩,Z3645⟩,⟨⟨Z904,Z5789,Z904,Z904⟩,⟨Z1641,Z6835,Z1641,Z1641⟩,⟨Z2903,Z7666,Z2903,Z2903⟩,Z3886⟩⟩,⟨⟨⟨Z174,(R Z4883 u8 8),Z174,Z174⟩,⟨(R u85 Z1128 85),(R (R Z6146 u71 71) u110 110),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2172 44),(R Z7026 u110 110),(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3264⟩,⟨⟨(R u10 Z484 10),Z5089,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1307,Z6451,Z1307,Z1307⟩,⟨Z2580,(R Z7303 u77 77),Z2580,Z2580⟩,Z3446⟩,⟨⟨Z735,Z5404,Z735,Z735⟩,⟨Z1529,(R (R Z6732 u71 71) u77 77),Z1529,Z1529⟩,⟨(R Z2778 u38 38),Z7465,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3729⟩,⟨⟨(R u27 Z945 27),Z5870,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6880,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2954 57),(R Z7720 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4733 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4762 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1011,Z6026,Z1011,Z1011⟩,⟨(R u98 Z1845 98),(R Z6928 u77 77),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u44 Z3066 44),Z7816,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4945,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1176 85),(R Z6282 u77 77),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z2353 u38 38) u45 45),(R Z7078 u71 71),(R (R Z2353 u38 38) u45 45),(R (R Z2353 u38 38) u45 45)⟩,Z3296⟩,⟨⟨(R u44 Z585 44),Z5179,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1384 91),Z6518,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2649,(R Z7350 u77 77),Z2649,Z2649⟩,Z3543⟩,⟨⟨Z805,Z5647,Z805,Z805⟩,⟨(R u27 Z1560 27),(R Z6778 u77 77),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2871,Z7531,Z2871,Z2871⟩,Z3799⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4795 u8 8),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1039,Z6070,Z1039,Z1039⟩,⟨(R u37 Z1959 37),(R Z6953 u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3158⟩,⟨⟨(R Z324 u8 8),(R Z5015 u36 36),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1222 u8 8),(R Z6326 u110 110),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2453 44),(R Z7115 u71 71),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3339⟩,⟨⟨Z674,Z5346,Z674,Z674⟩,⟨(R u91 Z1422 91),Z6598,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2676,Z7399,Z2676,Z2676⟩,Z3602⟩,⟨⟨Z829,(R Z5765 u36 36),Z829,Z829⟩,⟨Z1621,Z6803,Z1621,Z1621⟩,⟨(R u119 Z2891 119),(R Z7637 u110 110),(R u119 Z2891 119),(R u119 Z2891 119)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4847 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1110,Z6100,Z1110,Z1110⟩,⟨(R (R Z2060 u102 102) u103 103),Z6991,(R (R Z2060 u102 102) u103 103),(R (R Z2060 u102 102) u103 103)⟩,(R (R Z3205 u110 110) u125 125)⟩,⟨⟨(R Z404 u71 71),Z5045,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1250,Z6371,Z1250,Z1250⟩,⟨Z2552,(R Z7151 u71 71),Z2552,Z2552⟩,Z3385⟩,⟨⟨(R u10 Z690 10),Z5383,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1504,(R Z6713 u71 71),Z1504,Z1504⟩,⟨(R (R Z2722 u21 21) u55 55),Z7436,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩,Z3663⟩,⟨⟨Z908,Z5820,Z908,Z908⟩,⟨Z1647,(R Z6850 u110 110),Z1647,Z1647⟩,⟨(R u57 Z2925 57),Z7682,(R u57 Z2925 57),(R u57 Z2925 57)⟩,(R Z3979 u8 8)⟩⟩,⟨⟨⟨Z180,(R Z4890 u8 8),Z180,Z180⟩,⟨Z1132,(R Z6166 u71 71),Z1132,Z1132⟩,⟨(R u44 Z2224 44),(R (R Z7053 u71 71) u77 77),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3269⟩,⟨⟨(R u27 Z531 27),Z5099,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u10 Z1327 10),Z6464,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2585,(R Z7311 u77 77),Z2585,Z2585⟩,Z3465⟩,⟨⟨(R u111 Z757 111),Z5408,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1535,(R Z6737 u71 71),Z1535,Z1535⟩,⟨Z2794,(R Z7478 u110 110),Z2794,Z2794⟩,Z3745⟩,⟨⟨(R u91 Z971 91),(R Z5958 u71 71),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z6887 u71 71),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u121 Z2976 121),Z7731,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4741 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4767 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1025,Z6041,Z1025,Z1025⟩,⟨Z1851,Z6934,Z1851,Z1851⟩,⟨(R u44 Z3072 44),Z7850,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z290,Z4959,Z290,Z290⟩,⟨(R u119 (R u85 Z1189 85) 119),Z6296,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u111 (R u109 Z2411 109) 111),(R Z7084 u71 71),(R u111 (R u109 Z2411 109) 111),(R u111 (R u109 Z2411 109) 111)⟩,Z3311⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5190,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1390 91),Z6524,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2656,(R Z7366 u77 77),Z2656,Z2656⟩,Z3550⟩,⟨⟨Z816,Z5687,Z816,Z816⟩,⟨(R u27 Z1570 27),Z6784,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2875,Z7538,Z2875,Z2875⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4802 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1070 85),(R Z6079 u110 110),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6971,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z3169⟩,⟨⟨Z392,Z5021,Z392,Z392⟩,⟨(R Z1227 u8 8),Z6337,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u111 Z2470 111),(R (R Z7122 u71 71) u110 110),(R u111 Z2470 111),(R u111 Z2470 111)⟩,Z3353⟩,⟨⟨(R u10 Z678 10),Z5357,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1426 91),Z6618,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2686,(R Z7405 u110 110),Z2686,Z2686⟩,Z3615⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5774 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1626,Z6821,Z1626,Z1626⟩,⟨(R u119 Z2895 119),Z7652,(R u119 Z2895 119),(R u119 Z2895 119)⟩,Z3861⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4857 u8 8),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1114,(R Z6114 u71 71),Z1114,Z1114⟩,⟨Z2117,Z7006,Z2117,Z2117⟩,(R (R Z3209 u110 110) u125 125)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z5053,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6380 u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2568,(R Z7167 u71 71),Z2568,Z2568⟩,Z3412⟩,⟨⟨(R (R (R Z720 u74 74) u77 77) u110 110),Z5391,(R (R (R Z720 u74 74) u77 77) u110 110),(R (R (R Z720 u74 74) u77 77) u110 110)⟩,⟨Z1513,Z6719,Z1513,Z1513⟩,⟨Z2758,Z7443,Z2758,Z2758⟩,Z3691⟩,⟨⟨Z924,Z5848,Z924,Z924⟩,⟨Z1653,(R Z6857 u110 110),Z1653,Z1653⟩,⟨(R u121 Z2934 121),Z7701,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4027 u8 8)⟩⟩,⟨⟨⟨Z187,(R Z4899 u8 8),Z187,Z187⟩,⟨Z1136,(R Z6236 u77 77),Z1136,Z1136⟩,⟨(R u44 Z2230 44),(R (R Z7059 u71 71) u77 77),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3277⟩,⟨⟨(R u91 Z548 91),Z5125,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1355,(R Z6472 u110 110),Z1355,Z1355⟩,⟨Z2594,(R Z7317 u77 77),Z2594,Z2594⟩,Z3472⟩,⟨⟨Z780,Z5432,Z780,Z780⟩,⟨Z1541,(R Z6744 u71 71),Z1541,Z1541⟩,⟨(R (R Z2802 u102 102) u117 117),Z7501,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3756⟩,⟨⟨Z990,Z5970,Z990,Z990⟩,⟨Z1765,(R Z6893 u71 71),Z1765,Z1765⟩,⟨(R u121 Z2980 121),Z7775,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4747 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4787 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,Z6046,Z1031,Z1031⟩,⟨(R u98 Z1860 98),(R Z6940 u110 110),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z3100⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z4998,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1205,Z6304,Z1205,Z1205⟩,⟨Z2435,(R Z7091 u71 71),Z2435,Z2435⟩,Z3315⟩,⟨⟨Z619,Z5316,Z619,Z619⟩,⟨(R u27 Z1395 27),Z6532,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2665,(R Z7374 u77 77),Z2665,Z2665⟩,Z3575⟩,⟨⟨Z820,Z5747,Z820,Z820⟩,⟨(R u91 Z1591 91),Z6790,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2879,Z7545,Z2879,Z2879⟩,Z3817⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4811 u8 8),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z6087,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R Z2036 u8 8) u36 36),Z6978,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z3174⟩,⟨⟨Z396,Z5027,Z396,Z396⟩,⟨Z1238,Z6353,Z1238,Z1238⟩,⟨(R u57 Z2490 57),(R Z7137 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3372⟩,⟨⟨(R u10 Z682 10),(R Z5373 u36 36),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1430 91),(R Z6658 u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2692,Z7423,Z2692,Z2692⟩,Z3619⟩,⟨⟨Z885,(R Z5780 u36 36),Z885,Z885⟩,⟨Z1631,Z6828,Z1631,Z1631⟩,⟨Z2899,Z7659,Z2899,Z2899⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4866 u8 8) u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1124 85),(R Z6134 u71 71),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7013,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u119 (R u111 Z3245 111) 119)⟩,⟨⟨(R u10 Z475 10),Z5082,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6388,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2574,(R Z7296 u77 77),Z2574,Z2574⟩,Z3420⟩,⟨⟨Z724,Z5399,Z724,Z724⟩,⟨Z1524,(R Z6725 u110 110),Z1524,Z1524⟩,⟨Z2768,Z7458,Z2768,Z2768⟩,Z3699⟩,⟨⟨Z933,Z5857,Z933,Z933⟩,⟨Z1657,(R Z6870 u110 110),Z1657,Z1657⟩,⟨(R u57 Z2948 57),Z7708,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4239⟩⟩,⟨⟨⟨Z191,Z4905,Z191,Z191⟩,⟨Z1140,(R Z6260 u77 77),Z1140,Z1140⟩,⟨(R u44 Z2239 44),(R (R Z7065 u71 71) u77 77),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3282⟩,⟨⟨(R u91 Z558 91),Z5144,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1368 27),Z6489,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u119 Z2621 119),(R (R Z7337 u77 77) u110 110),(R u119 Z2621 119),(R u119 Z2621 119)⟩,Z3491⟩,⟨⟨Z789,(R Z5469 u36 36),Z789,Z789⟩,⟨Z1546,(R Z6765 u77 77),Z1546,Z1546⟩,⟨(R u119 Z2850 119),Z7508,(R u119 Z2850 119),(R u119 Z2850 119)⟩,Z3783⟩,⟨⟨Z1001,Z5986,Z1001,Z1001⟩,⟨Z1791,(R Z6900 u71 71),Z1791,Z1791⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7791,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R Z4753 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4759 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1006,Z6014,Z1006,Z1006⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6923 u77 77),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7807 u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4933,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1156,(R (R Z6270 u77 77) u110 110),Z1156,Z1156⟩,⟨Z2341,(R Z7073 u71 71),Z2341,Z2341⟩,Z3289⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z5161,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1381 91),Z6503,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2644,(R Z7345 u77 77),Z2644,Z2644⟩,Z3508⟩,⟨⟨(R Z802 u8 8),Z5504,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1554 27),(R (R Z6773 u77 77) u110 110),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u119 (R (R Z2858 u103 103) u117 117) 119),Z7518,(R u119 (R (R Z2858 u103 103) u117 117) 119),(R u119 (R (R Z2858 u103 103) u117 117) 119)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4792 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1036,Z6056,Z1036,Z1036⟩,⟨(R u37 Z1881 37),Z6948,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z321 u8 8),(R Z5012 u36 36),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1214,Z6316,Z1214,Z1214⟩,⟨Z2450,(R Z7110 u71 71),Z2450,Z2450⟩,Z3323⟩,⟨⟨Z671,Z5323,Z671,Z671⟩,⟨(R u27 Z1402 27),Z6588,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2672 u36 36),(R Z7392 u77 77),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3596⟩,⟨⟨Z826,Z5752,Z826,Z826⟩,⟨Z1608,Z6798,Z1608,Z1608⟩,⟨(R u119 Z2888 119),Z7563,(R u119 Z2888 119),(R u119 Z2888 119)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4836 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1107,Z6092,Z1107,Z1107⟩,⟨Z2057,(R Z6986 u110 110),Z2057,Z2057⟩,Z3195⟩,⟨⟨(R Z401 u71 71),Z5039,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1245,Z6368,Z1245,Z1245⟩,⟨(R u121 Z2529 121),(R (R Z7146 u71 71) u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3380⟩,⟨⟨Z687,(R Z5379 u36 36),Z687,Z687⟩,⟨(R (R Z1496 u77 77) u125 125),(R Z6672 u110 110),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨Z2699,Z7431,Z2699,Z2699⟩,Z3647⟩,⟨⟨Z905,Z5793,Z905,Z905⟩,⟨Z1642,Z6836,Z1642,Z1642⟩,⟨Z2904,(R Z7674 u110 110),Z2904,Z2904⟩,Z3887⟩⟩,⟨⟨⟨Z175,(R Z4885 u8 8),Z175,Z175⟩,⟨(R u85 Z1129 85),(R (R Z6148 u71 71) u110 110),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u44 Z2179 44),Z7031,(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3265⟩,⟨⟨(R u10 Z485 10),Z5096,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u10 Z1319 10),Z6452,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u98 Z2581 98),(R Z7304 u77 77),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3447⟩,⟨⟨Z738,Z5405,Z738,Z738⟩,⟨Z1532,(R Z6733 u71 71),Z1532,Z1532⟩,⟨(R Z2779 u38 38),Z7467,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3732⟩,⟨⟨(R u27 Z954 27),Z5871,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u98 Z1752 98),Z6882,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u121 Z2973 121),(R Z7722 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4735 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4764 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1014,(R Z6030 u71 71),Z1014,Z1014⟩,⟨(R u98 Z1847 98),(R Z6929 u77 77),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u44 Z3069 44),(R Z7837 u110 110),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4948,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u119 (R u85 Z1178 85) 119),(R Z6284 u77 77),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R (R Z2354 u38 38) u45 45),(R Z7079 u71 71),(R (R Z2354 u38 38) u45 45),(R (R Z2354 u38 38) u45 45)⟩,Z3302⟩,⟨⟨Z596,Z5180,Z596,Z596⟩,⟨(R u91 Z1385 91),Z6521,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2651,(R Z7352 u77 77),Z2651,Z2651⟩,Z3545⟩,⟨⟨Z811,Z5648,Z811,Z811⟩,⟨(R u27 Z1564 27),Z6779,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2872,(R Z7533 u110 110),Z2872,Z2872⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4796 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1040,Z6072,Z1040,Z1040⟩,⟨(R u37 Z1962 37),Z6955,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3160⟩,⟨⟨Z326,(R Z5017 u36 36),Z326,Z326⟩,⟨(R Z1224 u8 8),(R Z6328 u110 110),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2454 44),(R Z7117 u71 71),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3341⟩,⟨⟨Z675,Z5350,Z675,Z675⟩,⟨(R u91 Z1423 91),(R Z6606 u110 110),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2681,Z7400,Z2681,Z2681⟩,Z3603⟩,⟨⟨Z830,(R Z5770 u36 36),Z830,Z830⟩,⟨Z1622,Z6805,Z1622,Z1622⟩,⟨(R u119 Z2892 119),Z7639,(R u119 Z2892 119),(R u119 Z2892 119)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4849 u8 8) u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1111,(R (R Z6108 u71 71) u77 77),Z1111,Z1111⟩,⟨(R (R Z2061 u102 102) u103 103),Z7001,(R (R Z2061 u102 102) u103 103),(R (R Z2061 u102 102) u103 103)⟩,(R Z3206 u125 125)⟩,⟨⟨Z405,Z5047,Z405,Z405⟩,⟨Z1251,Z6372,Z1251,Z1251⟩,⟨Z2554,(R (R Z7159 u71 71) u110 110),Z2554,Z2554⟩,Z3386⟩,⟨⟨Z691,Z5387,Z691,Z691⟩,⟨Z1506,(R Z6715 u77 77),Z1506,Z1506⟩,⟨Z2753,(R Z7438 u110 110),Z2753,Z2753⟩,Z3670⟩,⟨⟨Z909,Z5832,Z909,Z909⟩,⟨Z1648,Z6852,Z1648,Z1648⟩,⟨(R u57 Z2929 57),Z7686,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z3987 u8 8)⟩⟩,⟨⟨⟨Z181,(R Z4892 u8 8),Z181,Z181⟩,⟨Z1133,(R Z6233 u77 77),Z1133,Z1133⟩,⟨(R u44 Z2226 44),(R (R Z7054 u71 71) u77 77),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3271⟩,⟨⟨(R u91 Z541 91),Z5100,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1344,(R Z6469 u110 110),Z1344,Z1344⟩,⟨(R u98 Z2586 98),(R Z7312 u77 77),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3469⟩,⟨⟨(R u111 Z760 111),Z5409,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1536,(R Z6739 u71 71),Z1536,Z1536⟩,⟨Z2797,Z7483,Z2797,Z2797⟩,Z3746⟩,⟨⟨(R u91 Z977 91),(R Z5965 u77 77),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6889 u71 71),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u121 Z2977 121),(R Z7770 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4742 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4777 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1027,Z6042,Z1027,Z1027⟩,⟨Z1854,Z6935,Z1854,Z1854⟩,Z3074⟩,⟨⟨(R Z294 u69 69),Z4962,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1201,Z6301,Z1201,Z1201⟩,⟨(R u111 Z2414 111),(R Z7086 u71 71),(R u111 Z2414 111),(R u111 Z2414 111)⟩,Z3312⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5275 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1391 91),Z6529,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2658,(R Z7367 u77 77),Z2658,Z2658⟩,Z3551⟩,⟨⟨Z817,(R Z5714 u36 36),Z817,Z817⟩,⟨(R u91 Z1580 91),Z6785,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2876,(R Z7540 u110 110),Z2876,Z2876⟩,Z3813⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4803 u8 8) u36 36),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u85 Z1073 85),(R Z6080 u110 110),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6973,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3170⟩,⟨⟨Z393,Z5022,Z393,Z393⟩,⟨Z1230,Z6338,Z1230,Z1230⟩,⟨(R u111 Z2471 111),(R Z7124 u71 71),(R u111 Z2471 111),(R u111 Z2471 111)⟩,Z3355⟩,⟨⟨Z679,Z5367,Z679,Z679⟩,⟨(R u91 Z1427 91),Z6620,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2687,Z7407,Z2687,Z2687⟩,Z3616⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5775 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1628,(R Z6823 u110 110),Z1628,Z1628⟩,⟨Z2896,(R Z7654 u110 110),Z2896,Z2896⟩,Z3866⟩⟩,⟨⟨⟨Z141,(R (R Z4861 u8 8) u36 36),Z141,Z141⟩,⟨Z1115,(R Z6122 u71 71),Z1115,Z1115⟩,⟨(R u44 (R u10 Z2121 10) 44),Z7008,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,Z3211⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u105 105),Z5077,(R (R (R Z455 u74 74) u77 77) u105 105),(R (R (R Z455 u74 74) u77 77) u105 105)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6385,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u98 Z2570 98),(R Z7171 u71 71),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3413⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z5393,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1516,Z6720,Z1516,Z1516⟩,⟨Z2762,Z7453,Z2762,Z2762⟩,Z3692⟩,⟨⟨Z930,Z5850,Z930,Z930⟩,⟨Z1654,Z6859,Z1654,Z1654⟩,⟨(R u121 Z2943 121),Z7702,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4043 u8 8)⟩⟩,⟨⟨⟨Z188,(R Z4900 u8 8),Z188,Z188⟩,⟨Z1137,(R Z6240 u77 77),Z1137,Z1137⟩,⟨(R u44 Z2233 44),(R (R Z7060 u71 71) u77 77),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3279⟩,⟨⟨(R u91 Z550 91),Z5127,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1356 u74 74),Z6478,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2597,(R Z7332 u77 77),Z2597,Z2597⟩,Z3475⟩,⟨⟨Z781,Z5457,Z781,Z781⟩,⟨Z1542,(R Z6745 u71 71),Z1542,Z1542⟩,⟨(R (R Z2803 u102 102) u117 117),Z7503,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3763⟩,⟨⟨Z992,Z5972,Z992,Z992⟩,⟨(R Z1786 u36 36),(R (R Z6895 u71 71) u110 110),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u121 Z2981 121),(R Z7783 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4748 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4788 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z6047,Z1032,Z1032⟩,⟨Z1863,Z6942,Z1863,Z1863⟩,(R Z3101 u108 108)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z5002 u36 36),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1206,Z6306,Z1206,Z1206⟩,⟨(R u44 Z2446 44),(R Z7092 u71 71),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3316⟩,⟨⟨Z621,(R Z5317 u36 36),Z621,Z621⟩,⟨(R u27 Z1398 27),Z6570,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2668 u36 36),(R Z7376 u77 77),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3577⟩,⟨⟨Z821,Z5748,Z821,Z821⟩,⟨(R u91 Z1592 91),Z6792,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2883 u55 55),(R Z7553 u110 110),(R Z2883 u55 55),(R Z2883 u55 55)⟩,Z3823⟩⟩,⟨⟨⟨Z88,(R Z4824 u8 8),Z88,Z88⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z6088,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6979,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z3175⟩,⟨⟨Z397,Z5029,Z397,Z397⟩,⟨Z1239,Z6354,Z1239,Z1239⟩,⟨(R u57 Z2493 57),(R (R Z7139 u71 71) u110 110),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3373⟩,⟨⟨(R u10 Z683 10),(R Z5375 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1446,(R Z6660 u110 110),Z1446,Z1446⟩,⟨Z2693,Z7425,Z2693,Z2693⟩,Z3620⟩,⟨⟨Z892,(R Z5783 u36 36),Z892,Z892⟩,⟨Z1634,Z6830,Z1634,Z1634⟩,⟨Z2900,(R Z7661 u110 110),Z2900,Z2900⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4874 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1125 85),(R Z6137 u71 71),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u10 Z2136 10),Z7015,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u119 Z3246 119)⟩,⟨⟨(R u10 Z480 10),Z5084,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6390,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u98 Z2577 98),(R Z7298 u77 77),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3441⟩,⟨⟨Z726,Z5400,Z726,Z726⟩,⟨Z1525,Z6727,Z1525,Z1525⟩,⟨Z2771,Z7460,Z2771,Z2771⟩,Z3701⟩,⟨⟨Z934,Z5858,Z934,Z934⟩,⟨Z1658,(R Z6871 u110 110),Z1658,Z1658⟩,⟨(R u57 Z2950 57),Z7709,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4271⟩⟩,⟨⟨⟨Z192,Z4910,Z192,Z192⟩,⟨Z1141,(R Z6261 u77 77),Z1141,Z1141⟩,⟨(R u44 Z2242 44),(R (R Z7067 u71 71) u77 77),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3283⟩,⟨⟨Z560,Z5145,Z560,Z560⟩,⟨(R u27 Z1377 27),Z6491,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2623,(R Z7339 u77 77),Z2623,Z2623⟩,Z3493⟩,⟨⟨Z793,(R Z5470 u36 36),Z793,Z793⟩,⟨Z1547,(R Z6767 u77 77),Z1547,Z1547⟩,⟨(R u119 (R (R Z2853 u103 103) u117 117) 119),Z7509,(R u119 (R (R Z2853 u103 103) u117 117) 119),(R u119 (R (R Z2853 u103 103) u117 117) 119)⟩,Z3786⟩,⟨⟨Z1002,Z5994,Z1002,Z1002⟩,⟨Z1799,(R Z6917 u77 77),Z1799,Z1799⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7793,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R Z4755 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4760 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1008,Z6016,Z1008,Z1008⟩,⟨(R Z1815 u97 97),(R Z6924 u77 77),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7812,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z247,Z4937,Z247,Z247⟩,⟨(R (R Z1170 u21 21) u55 55),(R (R Z6272 u77 77) u110 110),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R (R Z2350 u38 38) u45 45),(R Z7074 u71 71),(R (R Z2350 u38 38) u45 45),(R (R Z2350 u38 38) u45 45)⟩,Z3290⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5174,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1382 91),Z6504,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2647,(R (R Z7347 u77 77) u110 110),Z2647,Z2647⟩,Z3539⟩,⟨⟨(R Z803 u8 8),(R Z5613 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1558 27),(R Z6775 u77 77),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2859,Z7519,Z2859,Z2859⟩,Z3794⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4793 u8 8),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1037,Z6058,Z1037,Z1037⟩,⟨(R u37 Z1883 37),Z6950,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z322 u8 8),(R Z5013 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1216,Z6318,Z1216,Z1216⟩,⟨Z2451,(R (R Z7112 u71 71) u110 110),Z2451,Z2451⟩,Z3326⟩,⟨⟨(R u10 Z672 10),Z5341,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1404 27),Z6590,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2673 u36 36),(R Z7394 u77 77),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3599⟩,⟨⟨Z827,(R Z5757 u36 36),Z827,Z827⟩,⟨Z1619,(R Z6800 u110 110),Z1619,Z1619⟩,⟨(R u119 Z2889 119),Z7634,(R u119 Z2889 119),(R u119 Z2889 119)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4838 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1108,Z6097,Z1108,Z1108⟩,⟨(R (R Z2058 u102 102) u103 103),Z6988,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,Z3197⟩,⟨⟨(R Z402 u71 71),Z5040,(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z1248,Z6369,Z1248,Z1248⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z7148 u71 71),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3382⟩,⟨⟨(R u10 Z688 10),(R Z5380 u36 36),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1500,Z6690,Z1500,Z1500⟩,⟨(R u37 Z2706 37),Z7433,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3651⟩,⟨⟨Z906,Z5799,Z906,Z906⟩,⟨Z1644,Z6838,Z1644,Z1644⟩,⟨Z2905,(R Z7675 u110 110),Z2905,Z2905⟩,Z3890⟩⟩,⟨⟨⟨Z176,(R Z4886 u8 8),Z176,Z176⟩,⟨(R u85 Z1130 85),(R Z6154 u71 71),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u111 Z2214 111),Z7033,(R u111 Z2214 111),(R u111 Z2214 111)⟩,Z3266⟩,⟨⟨(R u27 Z518 27),Z5097,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u10 Z1321 10),Z6458,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u98 Z2583 98),(R Z7306 u77 77),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3449⟩,⟨⟨(R Z747 u47 47),Z5406,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1533,(R Z6734 u71 71),Z1533,Z1533⟩,⟨Z2790,(R Z7475 u110 110),Z2790,Z2790⟩,Z3742⟩,⟨⟨Z959,Z5872,Z959,Z959⟩,⟨(R u98 Z1754 98),(R (R Z6885 u71 71) u77 77),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u121 Z2974 121),Z7727,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4736 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4765 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1021,(R Z6032 u71 71),Z1021,Z1021⟩,⟨(R u98 Z1848 98),(R Z6931 u77 77),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z3070,(R Z7839 u110 110),Z3070,Z3070⟩⟩,⟨⟨(R Z272 u38 38),Z4955,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u119 Z1183 119),Z6293,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R Z2355 u38 38),(R Z7081 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3305⟩,⟨⟨Z608,Z5187,Z608,Z608⟩,⟨(R u91 Z1387 91),Z6522,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2652,(R Z7362 u77 77),Z2652,Z2652⟩,Z3546⟩,⟨⟨Z814,(R Z5665 u36 36),Z814,Z814⟩,⟨(R u27 Z1565 27),Z6781,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2873,Z7535,Z2873,Z2873⟩,Z3809⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4797 u8 8),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1041,(R Z6077 u110 110),Z1041,Z1041⟩,⟨(R u37 Z1971 37),Z6956,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3161⟩,⟨⟨Z390,(R Z5018 u36 36),Z390,Z390⟩,⟨(R Z1225 u8 8),Z6333,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2455,(R Z7119 u71 71),Z2455,Z2455⟩,Z3351⟩,⟨⟨(R u10 Z676 10),Z5352,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1424 91),(R Z6608 u110 110),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2684,Z7402,Z2684,Z2684⟩,Z3613⟩,⟨⟨(R u1 Z833 1),(R Z5771 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1624,Z6818,Z1624,Z1624⟩,⟨(R u119 Z2893 119),Z7640,(R u119 Z2893 119),(R u119 Z2893 119)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4852 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1112,(R Z6110 u71 71),Z1112,Z1112⟩,⟨(R Z2063 u102 102),(R Z7003 u110 110),(R Z2063 u102 102),(R Z2063 u102 102)⟩,(R (R Z3207 u110 110) u125 125)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z5051,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1252,(R Z6377 u110 110),Z1252,Z1252⟩,⟨(R Z2565 u34 34),(R (R Z7160 u71 71) u110 110),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3388⟩,⟨⟨Z711,Z5388,Z711,Z711⟩,⟨Z1507,Z6716,Z1507,Z1507⟩,⟨Z2754,Z7440,Z2754,Z2754⟩,Z3689⟩,⟨⟨Z910,Z5840,Z910,Z910⟩,⟨Z1651,Z6853,Z1651,Z1651⟩,⟨(R u121 Z2930 121),Z7697,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z3991 u8 8)⟩⟩,⟨⟨⟨Z182,(R Z4894 u8 8),Z182,Z182⟩,⟨Z1134,(R Z6234 u77 77),Z1134,Z1134⟩,⟨(R u44 Z2227 44),(R (R Z7056 u71 71) u77 77),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3273⟩,⟨⟨(R u91 Z544 91),Z5115,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1351,(R Z6470 u110 110),Z1351,Z1351⟩,⟨(R u98 Z2587 98),(R (R Z7314 u77 77) u110 110),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3470⟩,⟨⟨Z777,Z5412,Z777,Z777⟩,⟨Z1537,(R Z6740 u71 71),Z1537,Z1537⟩,⟨(R (R Z2800 u102 102) u117 117),Z7485,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3747⟩,⟨⟨(R u91 Z980 91),(R Z5967 u77 77),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6890 u71 71),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u121 Z2978 121),Z7772,(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4744 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4784 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,Z6043,Z1028,Z1028⟩,⟨(R u98 Z1856 98),Z6937,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z3096⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z4972,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1202,Z6302,Z1202,Z1202⟩,⟨(R u111 (R u109 Z2420 109) 111),(R Z7087 u71 71),(R u111 (R u109 Z2420 109) 111),(R u111 (R u109 Z2420 109) 111)⟩,Z3313⟩,⟨⟨(R Z616 u108 108),Z5308,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1393 91),Z6530,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2660,(R (R Z7371 u77 77) u110 110),Z2660,Z2660⟩,Z3572⟩,⟨⟨Z818,(R Z5715 u36 36),Z818,Z818⟩,⟨(R u91 Z1584 91),(R Z6787 u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2877,Z7542,Z2877,Z2877⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4806 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6085,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6974,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z3172⟩,⟨⟨Z394,Z5025,Z394,Z394⟩,⟨Z1233,Z6339,Z1233,Z1233⟩,⟨Z2481,(R Z7125 u71 71),Z2481,Z2481⟩,Z3357⟩,⟨⟨Z680,Z5369,Z680,Z680⟩,⟨(R u91 Z1428 91),Z6626,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2688,Z7408,Z2688,Z2688⟩,Z3617⟩,⟨⟨Z883,(R Z5776 u36 36),Z883,Z883⟩,⟨Z1629,Z6825,Z1629,Z1629⟩,⟨Z2897,Z7656,Z2897,Z2897⟩,Z3868⟩⟩,⟨⟨⟨Z149,(R (R Z4864 u8 8) u36 36),Z149,Z149⟩,⟨(R u85 Z1122 85),(R Z6124 u71 71),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u10 Z2124 10),(R Z7010 u110 110),(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R Z3233 u55 55)⟩,⟨⟨(R u10 Z462 10),Z5079,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6386,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2571,(R Z7293 u77 77),Z2571,Z2571⟩,Z3415⟩,⟨⟨(R (R (R Z722 u74 74) u77 77) u110 110),Z5394,(R (R (R Z722 u74 74) u77 77) u110 110),(R (R (R Z722 u74 74) u77 77) u110 110)⟩,⟨Z1522,Z6722,Z1522,Z1522⟩,⟨Z2764,(R Z7455 u110 110),Z2764,Z2764⟩,Z3694⟩,⟨⟨Z931,Z5853,Z931,Z931⟩,⟨Z1655,Z6860,Z1655,Z1655⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7704,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩,Z4063⟩⟩,⟨⟨⟨Z189,(R Z4901 u8 8),Z189,Z189⟩,⟨Z1138,(R Z6248 u77 77),Z1138,Z1138⟩,⟨(R u44 Z2235 44),(R (R (R Z7062 u71 71) u77 77) u110 110),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3280⟩,⟨⟨(R u91 Z554 91),Z5136,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1357 u74 74),Z6482,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2604,(R Z7334 u77 77),Z2604,Z2604⟩,Z3488⟩,⟨⟨Z784,Z5462,Z784,Z784⟩,⟨Z1544,(R Z6747 u71 71),Z1544,Z1544⟩,⟨(R (R Z2804 u102 102) u117 117),Z7504,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3775⟩,⟨⟨Z995,Z5974,Z995,Z995⟩,⟨(R Z1787 u36 36),(R Z6897 u71 71),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2982 121),(R Z7784 u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4749 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4789 u8 8) u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1033,Z6053,Z1033,Z1033⟩,⟨(R Z1869 u108 108),Z6943,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨Z317,Z5005,Z317,Z317⟩,⟨Z1208,Z6308,Z1208,Z1208⟩,⟨(R u44 Z2447 44),(R Z7094 u71 71),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3317⟩,⟨⟨(R Z640 u45 45),Z5318,(R Z640 u45 45),(R Z640 u45 45)⟩,⟨(R u27 Z1399 27),(R Z6578 u110 110),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2669,(R (R Z7384 u77 77) u110 110),Z2669,Z2669⟩,Z3579⟩,⟨⟨Z823,Z5749,Z823,Z823⟩,⟨(R u91 Z1596 91),Z6794,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2884 u55 55),(R Z7554 u110 110),(R Z2884 u55 55),(R Z2884 u55 55)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4827 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6089,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z2054,Z6981,Z2054,Z2054⟩,Z3178⟩,⟨⟨Z398,Z5033,Z398,Z398⟩,⟨Z1241,Z6355,Z1241,Z1241⟩,⟨(R u57 Z2499 57),(R Z7141 u71 71),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3375⟩,⟨⟨(R u10 Z684 10),(R Z5376 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1447,(R Z6662 u110 110),Z1447,Z1447⟩,⟨Z2696,Z7426,Z2696,Z2696⟩,Z3642⟩,⟨⟨Z896,(R Z5784 u36 36),Z896,Z896⟩,⟨Z1635,Z6831,Z1635,Z1635⟩,⟨Z2901,Z7663,Z2901,Z2901⟩,Z3881⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4879 u8 8),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1126 85),(R Z6138 u71 71),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R (R Z2166 u74 74) u105 105) u108 108) u110 110),(R Z7023 u110 110),(R (R (R (R Z2166 u74 74) u105 105) u108 108) u110 110),(R (R (R (R Z2166 u74 74) u105 105) u108 108) u110 110)⟩,(R u111 Z3247 111)⟩,⟨⟨(R u10 Z481 10),Z5085,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6449,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2578,(R Z7299 u77 77),Z2578,Z2578⟩,Z3443⟩,⟨⟨Z729,Z5401,Z729,Z729⟩,⟨Z1526,Z6728,Z1526,Z1526⟩,⟨(R Z2776 u38 38),(R Z7462 u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3726⟩,⟨⟨Z935,Z5863,Z935,Z935⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6873 u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2951 57),Z7711,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4327⟩⟩,⟨⟨⟨Z193,(R Z4911 u36 36),Z193,Z193⟩,⟨Z1147,(R Z6262 u77 77),Z1147,Z1147⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7068 u71 71),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3284⟩,⟨⟨Z565,Z5146,Z565,Z565⟩,⟨(R u91 Z1378 91),Z6498,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u119 Z2626 119),(R Z7340 u77 77),(R u119 Z2626 119),(R u119 Z2626 119)⟩,Z3495⟩,⟨⟨(R Z798 u8 8),(R Z5471 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1549,(R Z6768 u77 77),Z1549,Z1549⟩,⟨(R u119 (R Z2854 u117 117) 119),Z7511,(R u119 (R Z2854 u117 117) 119),(R u119 (R Z2854 u117 117) 119)⟩,Z3787⟩,⟨⟨Z1003,Z5998,Z1003,Z1003⟩,⟨Z1800,(R Z6918 u77 77),Z1800,Z1800⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7795,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R Z4756 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4761 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1009,Z6018,Z1009,Z1009⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6926 u77 77) u110 110),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z3052,Z7814,Z3052,Z3052⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4942 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1174 u21 21) u55 55),(R Z6280 u77 77),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R (R Z2351 u38 38) u45 45),(R (R Z7076 u71 71) u110 110),(R (R Z2351 u38 38) u45 45),(R (R Z2351 u38 38) u45 45)⟩,Z3291⟩,⟨⟨(R u44 Z583 44),Z5175,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1383 91),(R Z6510 u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2648,(R Z7349 u77 77),Z2648,Z2648⟩,Z3540⟩,⟨⟨Z804,Z5636,Z804,Z804⟩,⟨(R u27 Z1559 27),(R Z6776 u77 77),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2870,Z7521,Z2870,Z2870⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4794 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,Z6066,Z1038,Z1038⟩,⟨(R (R (R u37 Z1888 37) u38 38) u45 45),Z6951,(R (R (R u37 Z1888 37) u38 38) u45 45),(R (R (R u37 Z1888 37) u38 38) u45 45)⟩,(R u57 Z3123 57)⟩,⟨⟨(R Z323 u8 8),(R Z5014 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1219,Z6320,Z1219,Z1219⟩,⟨(R u44 Z2452 44),(R Z7114 u71 71),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3327⟩,⟨⟨Z673,(R Z5342 u36 36),Z673,Z673⟩,⟨(R u91 Z1421 91),Z6592,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2674,(R Z7396 u77 77),Z2674,Z2674⟩,Z3601⟩,⟨⟨Z828,(R Z5761 u36 36),Z828,Z828⟩,⟨Z1620,Z6802,Z1620,Z1620⟩,⟨(R u119 Z2890 119),Z7635,(R u119 Z2890 119),(R u119 Z2890 119)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4842 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1109,Z6098,Z1109,Z1109⟩,⟨(R (R Z2059 u102 102) u103 103),Z6989,(R (R Z2059 u102 102) u103 103),(R (R Z2059 u102 102) u103 103)⟩,Z3199⟩,⟨⟨(R Z403 u71 71),Z5043,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1249,Z6370,Z1249,Z1249⟩,⟨Z2541,(R Z7149 u71 71),Z2541,Z2541⟩,Z3384⟩,⟨⟨(R u10 Z689 10),Z5382,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1501,Z6698,Z1501,Z1501⟩,⟨(R u37 Z2708 37),Z7435,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3661⟩,⟨⟨Z907,Z5800,Z907,Z907⟩,⟨Z1646,Z6848,Z1646,Z1646⟩,⟨Z2911,(R Z7677 u110 110),Z2911,Z2911⟩,Z3891⟩⟩,⟨⟨⟨Z177,(R Z4887 u8 8),Z177,Z177⟩,⟨(R u85 Z1131 85),(R Z6158 u71 71),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2220 u105 105) u108 108),Z7035,(R (R Z2220 u105 105) u108 108),(R (R Z2220 u105 105) u108 108)⟩,Z3268⟩,⟨⟨(R u27 Z522 27),Z5098,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u10 Z1324 10),Z6462,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u98 Z2584 98),(R Z7308 u77 77),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3463⟩,⟨⟨(R Z750 u47 47),Z5407,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1534,(R Z6736 u71 71),Z1534,Z1534⟩,⟨Z2792,(R Z7476 u110 110),Z2792,Z2792⟩,Z3743⟩,⟨⟨(R u91 Z967 91),Z5954,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6886 u71 71),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u121 Z2975 121),Z7729,(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z4740 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4766 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1022,(R Z6038 u77 77),Z1022,Z1022⟩,⟨Z1850,Z6932,Z1850,Z1850⟩,⟨(R u44 Z3071 44),(R Z7841 u110 110),(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨Z287,(R Z4956 u36 36),Z287,Z287⟩,⟨(R u119 (R u85 Z1187 85) 119),Z6295,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u111 (R u109 Z2409 109) 111),(R Z7083 u71 71),(R u111 (R u109 Z2409 109) 111),(R u111 (R u109 Z2409 109) 111)⟩,Z3306⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5188,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1388 91),Z6523,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2654,(R (R Z7364 u77 77) u110 110),Z2654,Z2654⟩,Z3547⟩,⟨⟨Z815,Z5673,Z815,Z815⟩,⟨(R u27 Z1566 27),Z6782,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2874,Z7536,Z2874,Z2874⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4800 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1069 85),(R Z6078 u110 110),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2011,Z6958,Z2011,Z2011⟩,Z3166⟩,⟨⟨Z391,(R Z5019 u36 36),Z391,Z391⟩,⟨(R Z1226 u8 8),Z6335,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u111 Z2469 111),(R Z7120 u71 71),(R u111 Z2469 111),(R u111 Z2469 111)⟩,Z3352⟩,⟨⟨(R u10 Z677 10),(R Z5353 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1425 91),Z6614,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2685,Z7403,Z2685,Z2685⟩,Z3614⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5772 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1625,Z6820,Z1625,Z1625⟩,⟨(R u119 Z2894 119),Z7642,(R u119 Z2894 119),(R u119 Z2894 119)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4856 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1113,(R Z6112 u71 71),Z1113,Z1113⟩,⟨(R Z2086 u45 45),Z7005,(R Z2086 u45 45),(R Z2086 u45 45)⟩,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5052,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1253,(R Z6379 u110 110),Z1253,Z1253⟩,⟨(R Z2566 u34 34),(R (R Z7162 u71 71) u110 110),(R Z2566 u34 34),(R Z2566 u34 34)⟩,Z3390⟩,⟨⟨(R (R (R Z719 u74 74) u77 77) u110 110),Z5390,(R (R (R Z719 u74 74) u77 77) u110 110),(R (R (R Z719 u74 74) u77 77) u110 110)⟩,⟨Z1511,Z6717,Z1511,Z1511⟩,⟨Z2755,Z7441,Z2755,Z2755⟩,Z3690⟩,⟨⟨Z922,Z5847,Z922,Z922⟩,⟨Z1652,Z6855,Z1652,Z1652⟩,⟨(R u121 Z2932 121),(R Z7699 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4007 u8 8)⟩⟩,⟨⟨⟨Z186,(R Z4898 u8 8),Z186,Z186⟩,⟨Z1135,(R Z6235 u77 77),Z1135,Z1135⟩,⟨(R u44 Z2229 44),(R (R Z7057 u71 71) u77 77),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3275⟩,⟨⟨(R u91 Z546 91),Z5116,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1354 u74 74),(R Z6471 u110 110),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2589,(R Z7316 u77 77),Z2589,Z2589⟩,Z3471⟩,⟨⟨Z778,Z5413,Z778,Z778⟩,⟨Z1540,(R (R Z6742 u71 71) u110 110),Z1540,Z1540⟩,⟨(R Z2801 u117 117),Z7487,(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3749⟩,⟨⟨Z989,(R Z5968 u77 77),Z989,Z989⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6892 u71 71),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u121 Z2979 121),Z7773,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4745 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4786 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z6045,Z1029,Z1029⟩,⟨(R u98 Z1857 98),Z6938,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z3099 u108 108)⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4981 u36 36),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1203,Z6303,Z1203,Z1203⟩,⟨(R u111 (R Z2433 u103 103) 111),(R (R Z7089 u71 71) u110 110),(R u111 (R Z2433 u103 103) 111),(R u111 (R Z2433 u103 103) 111)⟩,Z3314⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5314,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1394,Z6531,Z1394,Z1394⟩,⟨Z2662,(R Z7373 u77 77),Z2662,Z2662⟩,Z3574⟩,⟨⟨Z819,Z5736,Z819,Z819⟩,⟨(R u91 Z1590 91),Z6789,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2878,Z7543,Z2878,Z2878⟩,Z3816⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4809 u8 8),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z6086,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6976 u110 110),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3173⟩,⟨⟨Z395,Z5026,Z395,Z395⟩,⟨Z1237,Z6340,Z1237,Z1237⟩,⟨(R (R Z2487 u108 108) u110 110),(R Z7127 u71 71),(R (R Z2487 u108 108) u110 110),(R (R Z2487 u108 108) u110 110)⟩,Z3359⟩,⟨⟨Z681,Z5371,Z681,Z681⟩,⟨(R u91 Z1429 91),Z6628,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2690,Z7410,Z2690,Z2690⟩,Z3618⟩,⟨⟨Z884,(R Z5779 u36 36),Z884,Z884⟩,⟨Z1630,Z6826,Z1630,Z1630⟩,⟨Z2898,Z7657,Z2898,Z2898⟩,Z3873⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4865 u8 8) u36 36),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1123 85),(R Z6126 u71 71),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u44 Z2129 44),Z7012,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R (R Z3237 u47 47) u55 55)⟩,⟨⟨(R u10 Z471 10),Z5081,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6387,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u98 Z2573 98),(R Z7295 u77 77),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3417⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5397,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1523,Z6723,Z1523,Z1523⟩,⟨Z2766,Z7457,Z2766,Z2766⟩,Z3696⟩,⟨⟨Z932,Z5854,Z932,Z932⟩,⟨Z1656,Z6862,Z1656,Z1656⟩,⟨Z2946,(R Z7706 u110 110),Z2946,Z2946⟩,Z4127⟩⟩,⟨⟨⟨Z190,(R Z4903 u8 8),Z190,Z190⟩,⟨Z1139,(R Z6252 u77 77),Z1139,Z1139⟩,⟨(R u44 Z2236 44),(R (R Z7064 u71 71) u77 77),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3281⟩,⟨⟨(R u91 Z555 91),Z5141,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1358 u74 74),Z6484,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2616 u55 55),(R Z7335 u77 77),(R Z2616 u55 55),(R Z2616 u55 55)⟩,Z3489⟩,⟨⟨Z787,(R Z5467 u36 36),Z787,Z787⟩,⟨Z1545,(R Z6764 u77 77),Z1545,Z1545⟩,⟨(R u119 Z2839 119),(R Z7506 u110 110),(R u119 Z2839 119),(R u119 Z2839 119)⟩,Z3776⟩,⟨⟨Z1000,Z5982,Z1000,Z1000⟩,⟨(R Z1788 u36 36),(R Z6898 u71 71),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7786 u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R Z4752 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4790 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1034,Z6054,Z1034,Z1034⟩,⟨(R u37 Z1878 37),Z6945,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R Z3103 u108 108)⟩,⟨⟨Z318,Z5008,Z318,Z318⟩,⟨Z1210,Z6313,Z1210,Z1210⟩,⟨(R u44 Z2448 44),(R Z7107 u71 71),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3319⟩,⟨⟨(R Z642 u45 45),Z5320,(R Z642 u45 45),(R Z642 u45 45)⟩,⟨(R u27 Z1400 27),(R Z6580 u110 110),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2670 u36 36),(R (R Z7385 u77 77) u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3591⟩,⟨⟨Z824,Z5750,Z824,Z824⟩,⟨(R u91 Z1597 91),Z6795,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u119 Z2886 119),(R Z7556 u110 110),(R u119 Z2886 119),(R u119 Z2886 119)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4828 u8 8) u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,Z6090,Z1095,Z1095⟩,⟨Z2055,Z6983,Z2055,Z2055⟩,Z3180⟩,⟨⟨Z399,Z5036,Z399,Z399⟩,⟨Z1243,Z6358,Z1243,Z1243⟩,⟨(R u121 Z2516 121),(R Z7142 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3376⟩,⟨⟨Z685,(R Z5377 u36 36),Z685,Z685⟩,⟨(R Z1469 u21 21),(R Z6664 u110 110),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2697,(R Z7428 u110 110),Z2697,Z2697⟩,Z3644⟩,⟨⟨Z898,(R Z5786 u36 36),Z898,Z898⟩,⟨Z1640,(R Z6833 u110 110),Z1640,Z1640⟩,⟨Z2902,Z7664,Z2902,Z2902⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4881 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1127 85),(R Z6140 u71 71),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2170,(R Z7024 u110 110),Z2170,Z2170⟩,(R u119 (R u111 Z3257 111) 119)⟩,⟨⟨(R u10 Z482 10),Z5086,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6450,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u98 Z2579 98),(R (R Z7301 u77 77) u110 110),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3445⟩,⟨⟨Z732,Z5403,Z732,Z732⟩,⟨Z1528,Z6730,Z1528,Z1528⟩,⟨(R Z2777 u38 38),Z7464,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3727⟩,⟨⟨(R u27 Z941 27),Z5869,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6878,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2953 57),(R Z7719 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4539⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4914,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1148,(R Z6263 u77 77),Z1148,Z1148⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z7070 u71 71),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,Z3285⟩,⟨⟨(R u44 Z574 44),(R Z5153 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1379 91),Z6501,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u119 Z2632 119),(R Z7342 u77 77),(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3496⟩,⟨⟨(R Z799 u8 8),Z5491,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1550,(R Z6770 u77 77),Z1550,Z1550⟩,⟨(R u119 (R (R Z2855 u103 103) u117 117) 119),Z7513,(R u119 (R (R Z2855 u103 103) u117 117) 119),(R u119 (R (R Z2855 u103 103) u117 117) 119)⟩,Z3789⟩,⟨⟨Z1004,(R Z6006 u110 110),Z1004,Z1004⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6920 u77 77),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7804 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R Z4757 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34403 ok34403)
