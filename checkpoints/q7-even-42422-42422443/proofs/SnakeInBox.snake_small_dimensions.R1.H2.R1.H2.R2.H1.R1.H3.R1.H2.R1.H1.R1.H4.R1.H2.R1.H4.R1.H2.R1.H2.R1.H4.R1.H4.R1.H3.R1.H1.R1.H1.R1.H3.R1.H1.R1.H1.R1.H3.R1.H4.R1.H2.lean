import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s42175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171569856) (lf 8781713116566119088160) (lf 57349)) (node (lf 1302559) (lf 139654084034686) (lf 1302559) (lf 1302559)) (node (lf 4362559541) (lf 9298276011418640646208) (lf 4362559541) (lf 4362559541)) (node (lf 12987084341976450695200) (lf 1071931485487497224) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 92918464454789) (lf 3506487) (lf 8707863122861712195676) (lf 92918464454789)) (node (lf 8264866511433774596240) (lf 1080959578549895196) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11953868501719538221060) (lf 806229005090111500) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040960235) (lf 107761535320076) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3309935) (lf 1204243) (lf 1204243)) (node (lf 3288702989) (lf 9298185920734395400222) (lf 3288702989) (lf 3288702989)) (node (lf 53331750412361) (lf 10737836064) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056437) (lf 9530114062) (lf 2056437) (lf 2056437))) (node (node (lf 101715631349897) (lf 131951999713310) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827497320592) (lf 7822284272944942678060) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 68725987057749) (lf 8190984947447971807240) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615725) (lf 9445804903823055896596) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1335443) (lf 3244301) (lf 130853695766576) (lf 1335443)) (node (lf 105014166282395) (lf 1080956279746527256) (lf 105014166282395) (lf 105014166282395)) (node (lf 3557138461) (lf 1080989269927690336) (lf 3557138461) (lf 3557138461)) (node (lf 15772475619) (lf 9445804897225986129928) (lf 15772475619) (lf 15772475619))) (node (node (lf 122891) (lf 3342661) (lf 122891) (lf 122891)) (node (lf 10773348927599370633250) (lf 8265006121918684200988) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 15503908999) (lf 1062926485860220940) (lf 15503908999) (lf 15503908999)) (node (lf 139104127639781) (lf 140746884644876) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (node (lf 61027123601455) (lf 8412526037910170271784) (lf 61027123601455) (lf 61027123601455)) (node (lf 51132995625029) (lf 1112511165563125808) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 8781650056275731136526) (lf 8389599349) (lf 8389599349))) (node (node (lf 120407194837147) (lf 954857688666898476) (lf 120407194837147) (lf 120407194837147)) (node (lf 134702591025301) (lf 9371954890327439704108) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890928797) (lf 5682263782215928414216) (lf 123709890928797) (lf 123709890928797)) (node (lf 1139548161054703836) (lf 8191237158922709663770) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 129755526299716) (lf 10000375941)) (node (lf 8191210140627843104910) (lf 6346391615862070296604) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 1144052859924365436) (lf 12953575611) (lf 12953575611)) (node (lf 129757741859012) (lf 666609716033650700) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 918828892453732493) (lf 3490135) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1384489) (lf 9371954881531346681884) (lf 1384489) (lf 1384489)) (node (lf 745539) (lf 806229005626982420) (lf 745539) (lf 745539)) (node (lf 69826438324271) (lf 8781316789903305113614) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230220957683957892) (lf 131952669949963) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452239) (lf 8412616109902717845544) (lf 16040452239) (lf 16040452239)) (node (lf 1098999269653364932) (lf 974928) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1040503) (lf 87970862596116) (lf 1040503) (lf 1040503))) (node (node (lf 15944730714125) (lf 864793392700719162) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564839) (lf 7084387492795500675124) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 8117261021547782684680) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099734106302) (lf 7231916398394055458848) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1171591) (lf 3227941) (lf 1062970465587003472) (lf 1171591)) (node (lf 88521357631633) (lf 8486258964412544385052) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862469153) (lf 98415418146824) (lf 70922862469153) (lf 70922862469153)) (node (lf 6912811049) (lf 6493974566855176880140) (lf 6912811049) (lf 6912811049))) (node (node (lf 927837191354310790) (lf 3514795) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 101166882300040) (lf 8264916051025648255006) (lf 101166882300040) (lf 101166882300040)) (node (lf 14832738445) (lf 792718204798894106) (lf 14832738445) (lf 14832738445)) (node (lf 8855513644349823500462) (lf 8781370833098833657870) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143619768341) (lf 864776900026302492) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783057) (lf 9298194933431208296488) (lf 106114751783057) (lf 106114751783057)) (node (lf 6376087579) (lf 15973376110) (lf 6376087579) (lf 6376087579)) (node (lf 8389615707) (lf 9445615752638705991700) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521223397525) (lf 1135017066924834888) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416622745) (lf 9298023806540972556346) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 96766150443016) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304359002361) (lf 999887084515360800) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 90119) (lf 3162371) (lf 8117450194722365145136) (lf 90119)) (node (lf 34636831121423) (lf 6641530511643681980440) (lf 34636831121423) (lf 34636831121423)) (node (lf 3959857197) (lf 1080980472223924296) (lf 3959857197) (lf 3959857197)) (node (lf 123710025212065) (lf 129751499767816) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 110512261111941) (lf 3195197) (lf 9445804943405474496604) (lf 110512261111941)) (node (lf 8265006124671490523280) (lf 8264952078723155656732) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 117111747322053) (lf 882803942651101196) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040943843) (lf 8781532961585907662860) (lf 16040943843) (lf 16040943843))) (node (node (lf 82814444134824463330082835) (lf 3391859) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 59926672416781) (lf 7379472340983537303592) (lf 59926672416781) (lf 59926672416781)) (node (lf 184724396580942) (lf 882803945067020336) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056439) (lf 1071934784022380558) (lf 2056439) (lf 2056439))) (node (node (lf 828746454143238280) (lf 774711504548495400) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 434227) (lf 9298023798844391161900) (lf 434227) (lf 434227)) (node (lf 12839492374438441861204) (lf 5460875831733246869512) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067549) (lf 8117288053041151606810) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 1409359877) (lf 3162383) (lf 8781641067768174051376) (lf 1409359877)) (node (lf 105014166282383) (lf 7084324427007554584600) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658630516849915559964) (lf 1135039062526099552) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 827491) (lf 7231763265011608305676) (lf 827491) (lf 827491))) (node (node (lf 1206988890263601156) (lf 3260747) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 10773348927599370633220) (lf 8412616103305648078876) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 126458200129670) (lf 1112473779885522958) (lf 126458200129670) (lf 126458200129670)) (node (lf 139104396091565) (lf 9445723834631716569100) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980840616371656237060) (lf 3211649) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879702695) (lf 8264979106917989695528) (lf 11879702695) (lf 11879702695)) (node (lf 64327135043605) (lf 1112518862144634928) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980582645) (lf 5903651739295679725588) (lf 16980582645) (lf 16980582645))) (node (node (lf 120409073901723) (lf 1116987275252531244) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098979476296319124) (lf 9298185928430976794668) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053717661) (lf 666607517010395144) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023726655) (lf 990876586591518746) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1105927) (lf 3162395) (lf 8707854102468317904964) (lf 1105927)) (node (lf 18144022470681) (lf 8412426952121298173980) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325103) (lf 630578722608611336) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 8707529812508821061644) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879698046982) (lf 3277149) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3288670217) (lf 9298185919634883772444) (lf 3288670217) (lf 3288670217)) (node (lf 12175328519692063621130) (lf 792714906264010772) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13503516619794991923246) (lf 84671925010446) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5838675991) (lf 131956428505155) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 8265096200508301541416) (lf 1450033) (lf 1450033)) (node (lf 1098999269653250196) (lf 122052099571763) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089207) (lf 8781370836397368541204) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069837) (lf 131953878761530) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023575) (lf 8265006135112823734324) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664186910) (lf 9445426594857286320136) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 2105473) (lf 8191147090228696973344) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666164743) (lf 3440943) (lf 1071978764487606352) (lf 22541666164743)) (node (lf 123705863954585) (lf 9371702679952213475356) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744801) (lf 9127780360) (lf 141300197744801) (lf 141300197744801)) (node (lf 8120770601) (lf 8117288045344570212364) (lf 8120770601) (lf 8120770601))) (node (node (lf 88520417992841) (lf 3228009) (lf 88520417992841) (lf 88520417992841)) (node (lf 12550774947) (lf 9297933719155262193694) (lf 12550774947) (lf 12550774947)) (node (lf 6376005711) (lf 135800021450778) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363565) (lf 96766553096206) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 31337759285257) (lf 131951865495580) (lf 31337759285257) (lf 31337759285257)) (node (lf 97318390276241) (lf 9372080988917983051816) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832853203) (lf 1062971569863491678) (lf 14832853203) (lf 14832853203)) (node (lf 8523833403) (lf 1062930883168305172) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572230805) (lf 1008923973939626070) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711688377) (lf 1080989267377553466) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 8781442887394336833544) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358969537) (lf 120957017227296) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 11811815472) (lf 286739)) (node (lf 34636696870927) (lf 1080950782188306456) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389091373) (lf 1080990367828721736) (lf 8389091373) (lf 8389091373)) (node (lf 123709958095008) (lf 8707854069482969071624) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 1859747) (lf 9371756723147742019612) (lf 1859747) (lf 1859747)) (node (lf 125908377182341) (lf 16577036300) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056427) (lf 999876089399083020) (lf 2056427) (lf 2056427))) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (node (lf 7315234829) (lf 1080958479843557416) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 135801497845808) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 129751902421006) (lf 2056419) (lf 2056419))) (node (node (lf 32437673631771) (lf 900812294115098664) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482931) (lf 1080973873275011116) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441811996) (lf 7231763262812585050120) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180253) (lf 96767358402586) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 106501) (lf 3293455) (lf 13153992772) (lf 106501)) (node (lf 105014032031887) (lf 1080962876816392216) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592303) (lf 9372081019704308629600) (lf 4362592303) (lf 4362592303)) (node (lf 958565) (lf 8190993956846249820172) (lf 958565) (lf 958565))) (node (node (lf 95118293082253) (lf 3211601) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745435815) (lf 9371846795140289593372) (lf 11745435815) (lf 11745435815)) (node (lf 44535120437257) (lf 78070694699022) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127393965) (lf 5903624714399380570126) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339658901) (lf 94567664214060) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524477583) (lf 7379562412976084877352) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509764628) (lf 107760126132292) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980549861) (lf 84672327663636) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983952629915) (lf 131953073455150) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515699) (lf 1135039059036438572) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344028) (lf 8707529810309797806088) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711701987074490430) (lf 120956614574106) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 8781650085962545086532) (lf 1543626759)) (node (lf 53330676293663) (lf 6346436651858344083484) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325167) (lf 666607515064238088) (lf 17114325167) (lf 17114325167)) (node (lf 15504007335) (lf 7231817308207136849932) (lf 15504007335) (lf 15504007335))) (node (node (lf 81605370723245044522893318) (lf 3211615) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288670217) (lf 9298275991627431346204) (lf 3288670217) (lf 3288670217)) (node (lf 1794255) (lf 12013699092) (lf 1794255) (lf 1794255)) (node (lf 132507192058031) (lf 9445426598155821203470) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429659287) (lf 774702708455473176) (lf 14429659287) (lf 14429659287)) (node (lf 35737416605737) (lf 1080987067146305576) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038163) (lf 135805524607056) (lf 14967038163) (lf 14967038163)) (node (lf 13872528070710259515448) (lf 8191147083631627206676) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129505521685) (lf 900825488254632000) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825639449) (lf 1080973873811882036) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195679) (lf 87970057289736) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023808609) (lf 107762877497376) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 79791760605869319544422404) (lf 3211569) (lf 130856648556636) (lf 79791760605869319544422404)) (node (lf 106113677893785) (lf 7822194192156302082076) (lf 106113677893785) (lf 106113677893785)) (node (lf 869299194036617376) (lf 999897532694511624) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1621361843396739112) (lf 9445453618654073847820) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 97316510998665) (lf 3195245) (lf 97316510998665) (lf 97316510998665)) (node (lf 15772115119) (lf 1080962877219045406) (lf 15772115119) (lf 15772115119)) (node (lf 6375989263) (lf 16577151002) (lf 6375989263) (lf 6375989263)) (node (lf 140753663541484) (lf 8781442890692871716878) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10330428896601853558792) (lf 774706006990356510) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833297) (lf 8264952087519248678956) (lf 132503030833297) (lf 132503030833297)) (node (lf 16846151899) (lf 5460866824533992112136) (lf 16846151899) (lf 16846151899)) (node (lf 16980598971) (lf 122055723565076) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682637) (lf 131956428898400) (lf 121506840682637) (lf 121506840682637)) (node (lf 9150449853405299277976) (lf 9371846814931498893376) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051105) (lf 8191237149027105013768) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224686305) (lf 140748226822176) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1071953475720052784) (lf 1204357)) (node (lf 86441664369572614550798358) (lf 7084306412609045069848) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389140533) (lf 1080989269122383956) (lf 8389140533) (lf 8389140533)) (node (lf 1859683) (lf 8781650052977196253192) (lf 1859683) (lf 1859683))) (node (node (lf 7379454317793297612932) (lf 3195205) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6778363945) (lf 1080966175619760156) (lf 6778363945) (lf 6778363945)) (node (lf 1026937276696404100) (lf 999897532962947084) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1639370194860933164) (lf 120955675049996) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 130304007577741) (lf 6862999535715749363752) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 990890336124108848) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8707854072781503954958) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897477251082) (lf 1134999474738790440) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482805) (lf 9371909854331165917228) (lf 1482805) (lf 1482805)) (node (lf 139103053766869) (lf 8190993954647226564616) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 8781442897289941483546) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 565253) (lf 3195157) (lf 1071964470836330564) (lf 565253)) (node (lf 122608365592719) (lf 1080987066072563736) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 1135039062794535012) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681093) (lf 5682263784414951669772) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 112711552966797) (lf 3342673) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503515811) (lf 8486511165991677591580) (lf 15503515811) (lf 15503515811)) (node (lf 13490487432) (lf 16577052686) (lf 13490487432) (lf 13490487432)) (node (lf 9298240007368015970476) (lf 81373390077966) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6641530511650192507012) (lf 1008889885857701912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745419407) (lf 9298023796645367906344) (lf 11745419407) (lf 11745419407)) (node (lf 134705007206597) (lf 999906881429028932) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 8781343814799604269076) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236565) (lf 1008905282241953844) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023609) (lf 1080969475362652206) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 6493947543058389352456) (lf 1826911) (lf 1826911)) (node (lf 141304358887615) (lf 8191345245313766752282) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208302727) (lf 3277089) (lf 15838576720) (lf 11208302727)) (node (lf 10625756950164884652056) (lf 7379454319987958022172) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362543137) (lf 1112473779482869768) (lf 4362543137) (lf 4362543137)) (node (lf 6913040457) (lf 8191048000041778364428) (lf 6913040457) (lf 6913040457))) (node (node (lf 783713206245908614) (lf 3342687) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101166882300070) (lf 6641602572536254922782) (lf 101166882300070) (lf 101166882300070)) (node (lf 14832738501) (lf 1112518860265586708) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452463) (lf 87970459942926) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429708439) (lf 756690508969213980) (lf 14429708439) (lf 14429708439)) (node (lf 1369129474381414440) (lf 1080989266169593896) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1794139) (lf 14899634270) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 107762072190996) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1946329101) (lf 1135012668878323776) (lf 1946329101) (lf 1946329101)) (node (lf 8120639529) (lf 1135039059573309492) (lf 8120639529) (lf 8120639529)) (node (lf 122610245099679) (lf 8781370829800298774536) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889590849) (lf 8781532972581023940640) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110510650499207) (lf 3326257) (lf 140752387571806) (lf 110510650499207)) (node (lf 123705863905425) (lf 9150359765465805717532) (lf 123705863905425) (lf 123705863905425)) (node (lf 1153027619828400288) (lf 806222408020246540) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7315742819) (lf 8191147079233580695564) (lf 7315742819) (lf 7315742819))) (node (node (lf 792713258540826760) (lf 3342701) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 128655344107682) (lf 1080987066475216926) (lf 128655344107682) (lf 128655344107682)) (node (lf 1695887) (lf 882793492458659872) (lf 1695887) (lf 1695887)) (node (lf 140753663525040) (lf 8191237152325639897102) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 88520954929289) (lf 954849992085504030) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607889) (lf 7084387488397454164012) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224371956933029675162) (lf 7231754255613330292744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 8707854076080038838292) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489084564) (lf 1117018061578109028) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11585104751532957909018) (lf 9371954901322555981888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010313297) (lf 9127460872) (lf 70925010313297) (lf 70925010313297)) (node (lf 141303956119745) (lf 9445723845626832846880) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 155653) (lf 9482770506746634698944) (lf 9445804910420125663264) (lf 155653)) (node (lf 18144022454287) (lf 1144052853481914492) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362559533) (lf 9372062987713613070400) (lf 4362559533) (lf 4362559533)) (node (lf 12987084341976450596896) (lf 1152996279988125704) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 110510650499205) (lf 3522871) (lf 8781650099156684619868) (lf 110510650499205)) (node (lf 8265006124671624773784) (lf 6862999529118679597084) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11953940559313576148996) (lf 1112473779751305228) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726115) (lf 8117450174931155845132) (lf 15906726115) (lf 15906726115))) (node (node (lf 1812111379) (lf 3342703) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 1144046257351671838) (lf 7315267629) (lf 7315267629)) (node (lf 1513262256791076936) (lf 12013797408) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007267) (lf 990869989521752078) (lf 2007267) (lf 2007267))) (node (node (lf 6789122479188201341064) (lf 1116979578671136798) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497287824) (lf 8265006130714777223212) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 53332555767837) (lf 8707493781512778776584) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615709) (lf 7231844337501482516506) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 89070240841860) (lf 3260685) (lf 140749300564016) (lf 89070240841860)) (node (lf 122606352326811) (lf 9150341748868272947224) (lf 122606352326811) (lf 122606352326811)) (node (lf 8389042221) (lf 9298185957018279116896) (lf 8389042221) (lf 8389042221)) (node (lf 15504007331) (lf 5460875833932270125068) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 3162443) (lf 221195) (lf 221195)) (node (lf 10773348923201055637508) (lf 1080969474154692636) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 126458200178888) (lf 1071955127001006092) (lf 126458200178888) (lf 126458200178888)) (node (lf 139104396091621) (lf 8191345237617185357836) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83417800140907063963435012) (lf 3473791) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026184060943) (lf 1080962877890134056) (lf 61026184060943) (lf 61026184060943)) (node (lf 46734814781461) (lf 1062946276330856496) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131109) (lf 9445732842930482954254) (lf 8121131109) (lf 8121131109))) (node (node (lf 120409073885339) (lf 1026915282704957484) (lf 120409073885339) (lf 120409073885339)) (node (lf 101167217918100) (lf 8486529189186280128556) (lf 101167217918100) (lf 101167217918100)) (node (lf 139103322218701) (lf 5903624711100845686792) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609204256988) (lf 8781532969282489057306) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 13221601413) (lf 3408153) (lf 130855037943876) (lf 13221601413)) (node (lf 8191210140627843072142) (lf 6641539521041959993372) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575599) (lf 9372081032898448162936) (lf 12953575599) (lf 12953575599)) (node (lf 134155788370116) (lf 81373255860236) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 918828892453707908) (lf 3178845) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288670247) (lf 8486529180390187106332) (lf 3288670247) (lf 3288670247)) (node (lf 876611) (lf 1112473780288176148) (lf 876611) (lf 876611)) (node (lf 69826438291503) (lf 6493947546356924235790) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230220957885309060) (lf 131952670171176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403384938639) (lf 8486403086197690269736) (lf 131403384938639) (lf 131403384938639)) (node (lf 990909030104334484) (lf 2023504) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974951) (lf 8117288049742616723476) (lf 974951) (lf 974951))) (node (node (lf 1946378261) (lf 900822189719748666) (lf 1946378261) (lf 1946378261)) (node (lf 1564823) (lf 8264979113515059462196) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 8191047997842755108872) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099733975230) (lf 792721500716531744) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1237127) (lf 3260709) (lf 1071977664975962192) (lf 1237127)) (node (lf 106113677910173) (lf 1080956280014962716) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268019740704) (lf 135798813491208) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121000009) (lf 7231844329804901122060) (lf 8121000009) (lf 8121000009))) (node (node (lf 79724190736521) (lf 3539297) (lf 79724190736521) (lf 79724190736521)) (node (lf 11745468579) (lf 8412490003615593103390) (lf 11745468579) (lf 11745468579)) (node (lf 15906480269) (lf 1112485875318915098) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762365821102) (lf 9445453619753585475598) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 13745439023113) (lf 954848892573876252) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 1117024660258488360) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107586587) (lf 17180917879) (lf 6107586587) (lf 6107586587)) (node (lf 8389615675) (lf 9932767252) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223397517) (lf 1026937272937513044) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 1080987068354265146) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 8117360100739585015816) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304359002353) (lf 1062937480238071840) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 8191237171017337569328) (lf 155655)) (node (lf 52229017165839) (lf 8264843990133075312664) (lf 52229017165839) (lf 52229017165839)) (node (lf 3959857181) (lf 8486529204579442917448) (lf 3959857181) (lf 3959857181)) (node (lf 141302345490593) (lf 130851011411976) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 92919001391241) (lf 3277117) (lf 8781713150650979549278) (lf 92919001391241)) (node (lf 1335331) (lf 8412526031313100505116) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 98415686582284) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846282987) (lf 9445615748240659480588) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 3506547) (lf 10134659219) (lf 10134659219)) (node (lf 368653) (lf 8264916056523206393896) (lf 368653) (lf 368653)) (node (lf 184724396580936) (lf 96762392371248) (lf 184724396580936) (lf 184724396580936)) (node (lf 2023651) (lf 1152999578523009038) (lf 2023651) (lf 2023651))) (node (node (lf 828750302635278472) (lf 810740301567524904) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 483379) (lf 9371810775139363586092) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 5682236760618164142088) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389501021) (lf 8707583863400931000346) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 73733) (lf 3211535) (lf 8707863098672456384560) (lf 73733)) (node (lf 122606352326799) (lf 8412490000317058220056) (lf 122606352326799) (lf 122606352326799)) (node (lf 11658900736126495326236) (lf 1144046261780856928) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 59930162520133) (lf 639588118269378572) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1206988891270258698) (lf 3293515) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3154452519) (lf 1080973872201269276) (lf 3154452519) (lf 3154452519)) (node (lf 126458200178822) (lf 806241099852414990) (lf 126458200178822) (lf 126458200178822)) (node (lf 132507057627309) (lf 8707863078881247084556) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516071190675) (lf 3277185) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 8412553059507934543912) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509879364) (lf 1071955129416925232) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114405) (lf 6493947549655459119124) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073868947) (lf 1135001673762045996) (lf 120409073868947) (lf 120409073868947)) (node (lf 134152566751380) (lf 9371972904725949218860) (lf 134152566751380) (lf 134152566751380)) (node (lf 139103053652125) (lf 81372987424776) (lf 139103053652125) (lf 139103053652125)) (node (lf 115457138711704186634747966) (lf 999883785980477466) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1006706695) (lf 3195163) (lf 8781641078763290329156) (lf 1006706695)) (node (lf 35736342749213) (lf 1080950782456741916) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325087) (lf 1112466082901360648) (lf 12819325087) (lf 12819325087)) (node (lf 7449927779) (lf 8781316788803793485836) (lf 7449927779) (lf 7449927779))) (node (node (lf 9961593097067773902854) (lf 3293533) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 401449) (lf 1117024659453181980) (lf 401449) (lf 401449)) (node (lf 1695949) (lf 1112485874916261908) (lf 1695949) (lf 1695949)) (node (lf 13503584176538449985582) (lf 8117261024846317568014) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10268893331) (lf 702645114417414168) (lf 10268893331) (lf 10268893331)) (node (lf 26941189365801) (lf 1080980470076440616) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 122057803939920) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 7231916391796985692180) (lf 2023655) (lf 2023655))) (node (node (lf 6241361947) (lf 1116994971833925690) (lf 6241361947) (lf 6241361947)) (node (lf 9076653869361316282518) (lf 1080969475765305396) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 6493974564656153624584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841401) (lf 8707655924293503942688) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9740061028098481635332) (lf 3457327) (lf 1153043558988234832) (lf 9740061028098481635332)) (node (lf 106113677910161) (lf 6641602571436743295004) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115288670369) (lf 16577003528) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361843396968520) (lf 8191075021639542636556) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 97316511015049) (lf 3309929) (lf 97316511015049) (lf 97316511015049)) (node (lf 15772000419) (lf 9371720695450234617886) (lf 15772000419) (lf 15772000419)) (node (lf 7449747535) (lf 10335182874) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107185) (lf 8117360104038119899150) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84626873552489231146975240) (lf 1116978479159509020) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030833321) (lf 6862999537914772619308) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846135515) (lf 1071978769118249054) (lf 16846135515) (lf 16846135515)) (node (lf 17114833147) (lf 1071938082557263892) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572230797) (lf 131955757809750) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416524441) (lf 9298194943326812946490) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 882780299124572168) (lf 1843297) (lf 1843297)) (node (lf 141304358904033) (lf 122056528871456) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 990888681219424304) (lf 548883)) (node (lf 52228882915343) (lf 6346436649659320827928) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389091357) (lf 9150620998433449492552) (lf 8389091357) (lf 8389091357)) (node (lf 1153045214564941984) (lf 8781641045777941495816) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 6198790635083801870468) (lf 3375425) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3557105699) (lf 7084387479601361141788) (lf 3557105699) (lf 3557105699)) (node (lf 1026937276964864197) (lf 990890333708189708) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1941613) (lf 1062926485121794060) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 11879686285) (lf 9297933724652820332584) (lf 11879686285) (lf 11879686285)) (node (lf 14698586323) (lf 12013928496) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 130851414065166) (lf 2056403) (lf 2056403))) (node (node (lf 50031738740763) (lf 1008898685172187176) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532083) (lf 8412670155297269645356) (lf 1532083) (lf 1532083)) (node (lf 123709890978005) (lf 639585919246123016) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224719085) (lf 8117360110635189665818) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3326223) (lf 990899676335702084) (lf 4630618117)) (node (lf 122606218076303) (lf 1080966175351324696) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592287) (lf 1080990369707769956) (lf 4362592287) (lf 4362592287)) (node (lf 827461) (lf 8707502790911056789516) (lf 827461) (lf 827461))) (node (node (lf 112710479126669) (lf 3244369) (lf 112710479126669) (lf 112710479126669)) (node (lf 11342766215) (lf 8412670146501176623132) (lf 11342766215) (lf 11342766215)) (node (lf 4899512329) (lf 98415820800014) (lf 4899512329) (lf 4899512329)) (node (lf 9298240007368016167116) (lf 6493920524759159963662) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525703317) (lf 16107307019) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403519221927) (lf 8265006128515753967656) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510330785989) (lf 13154803780) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549845) (lf 8117261028144852451348) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983818403986) (lf 837768496401563700) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564857) (lf 1144046258291195948) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811278492) (lf 8781316786604770230280) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304358985967) (lf 122056126218266) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 9445804930211334963268) (lf 2617368583)) (node (lf 53330676293661) (lf 6641584557038233780252) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325151) (lf 806225706286743560) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 693631313797922828) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 3277151) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318121824393) (lf 9372062967922403770396) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925327) (lf 16577101844) (lf 1925327) (lf 1925327)) (node (lf 140203907735727) (lf 6493974567954688507918) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546515) (lf 1026904287588679704) (lf 10671546515) (lf 10671546515)) (node (lf 11215908654132681343016) (lf 9298167911833444024360) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122609976631447) (lf 14765416540) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956283577) (lf 8707655917696434176020) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2214830093) (lf 1008911879311720512) (lf 2214830093) (lf 2214830093)) (node (lf 4362543145) (lf 1080987067951611956) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 8117288043145546956808) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023808577) (lf 8117450185926272122912) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740205152083657170950) (lf 3244337) (lf 140752253354076) (lf 9740205152083657170950)) (node (lf 106113677893777) (lf 7895981168451274506268) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027620231119024) (lf 1062947927477813256) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1621361843262521384) (lf 7231916387398939181068) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 97317584773261) (lf 3244397) (lf 97317584773261) (lf 97317584773261)) (node (lf 102266259734690) (lf 8265006123018195828766) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449731087) (lf 990890334647713818) (lf 7449731087) (lf 7449731087)) (node (lf 132507124990128) (lf 882783597659455502) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10330428900450345582600) (lf 810734804009386014) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751733905) (lf 8412526040109193527340) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967070875) (lf 5682227753418909384712) (lf 14967070875) (lf 14967070875)) (node (lf 17114816747) (lf 129752305074196) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506572181645) (lf 1135030261064368224) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 1080987068756918336) (lf 1531963) (lf 1531963)) (node (lf 70925010329681) (lf 8707745983091911983112) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224686273) (lf 8191345248612301635616) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 120958090969136) (lf 1335429)) (node (lf 86441664369572614550765582) (lf 7379454317788934766616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362444829) (lf 9298185950421209350228) (lf 4362444829) (lf 4362444829)) (node (lf 15504023779) (lf 9445732839631948070920) (lf 15504023779) (lf 15504023779))) (node (node (lf 7379454317793767399558) (lf 3227973) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 6778429481) (lf 9150422815860589019164) (lf 6778429481) (lf 6778429481)) (node (lf 1026937276964839556) (lf 1112511163147206668) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1639378441399517228) (lf 122055186694156) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (node (lf 129754184654988) (lf 7084360464600666636328) (lf 129754184654988) (lf 129754184654988)) (node (lf 14698569875) (lf 999895880608145456) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 8781641049076476379150) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957988797898440714) (lf 1144006673993547816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 466997) (lf 8412724198492798189612) (lf 466997) (lf 466997)) (node (lf 121510733455517) (lf 8707502788712033533960) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153060609606975724) (lf 882790194729222170) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 9463472261) (lf 3227925) (lf 1153029265336959044) (lf 9463472261)) (node (lf 7010483411371519295630) (lf 9371954879332323426328) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 1117024664419237990) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079493) (lf 5903624713299868942348) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 774704907479523460) (lf 3391829) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503581351) (lf 1080987066340999196) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 1112510063769780238) (lf 745551) (lf 745551)) (node (lf 9298226494919463764140) (lf 8117234003248553295886) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7822122132367603810436) (lf 1008892084880637963) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 9371810772940340330536) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 1062957276212330564) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 6493974571253223391252) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143888236557) (lf 131953476108340) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564851) (lf 1080987067548958766) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 7231817306008113594376) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358756543) (lf 8707854079378573721626) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1122439) (lf 3326241) (lf 15972810832) (lf 1122439)) (node (lf 10625756967207516225564) (lf 7822176177757792567324) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362477601) (lf 806232303356608520) (lf 4362477601) (lf 4362477601)) (node (lf 6913040425) (lf 8707556834106585333772) (lf 6913040425) (lf 6913040425))) (node (node (lf 927828394321764486) (lf 3375457) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 96768366002312) (lf 7084324430306089467934) (lf 96768366002312) (lf 96768366002312)) (node (lf 15906480325) (lf 1071955127537877012) (lf 15906480325) (lf 15906480325)) (node (lf 140203773255855) (lf 8117288046444081840142) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429642887) (lf 774704907478728732) (lf 14429642887) (lf 14429642887)) (node (lf 97318524526737) (lf 9150611973642008690728) (lf 97318524526737) (lf 97318524526737)) (node (lf 6376104027) (lf 16577708126) (lf 6376104027) (lf 6376104027)) (node (lf 136905708437688) (lf 8117450179329202356244) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51129237020685) (lf 1026930675867746376) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639513) (lf 1144046258828066868) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612319) (lf 9445453616455050592264) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889394241) (lf 9445615759235775758368) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 92919001325703) (lf 3359031) (lf 130857722298476) (lf 92919001325703)) (node (lf 123708011454617) (lf 9297933718055750565916) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 1112467182681440268) (lf 565315) (lf 565315)) (node (lf 8255283307) (lf 8707655913298387664908) (lf 8255283307) (lf 8255283307))) (node (node (lf 792721505079378060) (lf 3162479) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 128655344124066) (lf 9371954882630858309662) (lf 128655344124066) (lf 128655344124066)) (node (lf 16040845519) (lf 882803943993278496) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 8707745986390446866446) (lf 958547) (lf 958547))) (node (node (lf 88520954912905) (lf 963857191340261406) (lf 88520954912905) (lf 88520954912905)) (node (lf 7084346957107568115856) (lf 8412553061706957799468) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1810525) (lf 630578719991365640) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 8781641052375011262484) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489084556) (lf 1135032460087623780) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325083) (lf 1117024661869101120) (lf 12819325083) (lf 12819325083)) (node (lf 53332555735073) (lf 990866690986868744) (lf 53332555735073) (lf 53332555735073)) (node (lf 141303419248833) (lf 8707863089876363362336) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 286725) (lf 9482770504547611443392) (lf 882802289357127728) (lf 286725)) (node (lf 52229017165851) (lf 6198808653873847435288) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362559517) (lf 9372081002112122585152) (lf 4362559517) (lf 4362559517)) (node (lf 12987084341976316379168) (lf 120955406614536) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 92919001325701) (lf 3440955) (lf 9445732885811436437596) (lf 92919001325701)) (node (lf 8265006124671624773776) (lf 7084360458003596869660) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926681115941660810297348) (lf 806241099718197260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846266603) (lf 8191237151226128269324) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 3288702989) (lf 6641602578033813061672) (lf 3288702989) (lf 3288702989)) (node (lf 1513262256791076936) (lf 1112518861070893088) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007251) (lf 999877188910710798) (lf 2007251) (lf 2007251))) (node (node (lf 720660063086346376) (lf 1134993977180651550) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8855301943827363070096) (lf 8412580083304722071596) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 68725987057693) (lf 8781280757807751200776) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492573) (lf 720660608143589402) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1089541) (lf 3293453) (lf 8191345257408394657840) (lf 1089541)) (node (lf 88521357582479) (lf 9297915701458217795608) (lf 88521357582479) (lf 88521357582479)) (node (lf 8389042205) (lf 1080990369439334496) (lf 8389042205) (lf 8389042205)) (node (lf 1053968771944571042) (lf 5903597691702104670220) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (node (lf 10773348927599102148612) (lf 9298023790048298139676) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 117661570236550) (lf 806225706689396750) (lf 117661570236550) (lf 117661570236550)) (node (lf 132507057823917) (lf 8707854071681992327180) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91277957943850287122137102) (lf 9297969753449839362088) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045637) (lf 1062947930162167856) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131093) (lf 8781713106670514438158) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008776339) (lf 1035922481959714860) (lf 102815008776339) (lf 102815008776339)) (node (lf 134152768102578) (lf 1080989266438029356) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103322218653) (lf 6493920521460625080328) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089087) (lf 9445615755937240875034) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 140750642741316) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 6862900449926877265948) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 630578718045208584) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260036) (lf 8117234002149041668108) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1171471) (lf 3195229) (lf 1171471) (lf 1171471)) (node (lf 2751782921) (lf 1080989265364287516) (lf 2751782921) (lf 2751782921)) (node (lf 876635) (lf 792714901700608020) (lf 876635) (lf 876635)) (node (lf 69826438094895) (lf 7231817309306648477710) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1677910035) (lf 131954280783936) (lf 1677910035) (lf 1677910035)) (node (lf 131404458745999) (lf 1080973873006575656) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269653364884) (lf 120958292295760) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974935) (lf 8191075026037589147668) (lf 974935) (lf 974935))) (node (node (lf 51129237069845) (lf 954865385248292922) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023615) (lf 1080966177230372916) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664186958) (lf 8707556831907562078216) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881518900173848766) (lf 96767761055776) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1368199) (lf 3309861) (lf 1153042459476590672) (lf 1368199)) (node (lf 123705863954589) (lf 9150341751067296202780) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 9127223304) (lf 106115691323553) (lf 106115691323553)) (node (lf 8120999977) (lf 720652911562194956) (lf 8120999977) (lf 8120999977))) (node (node (lf 88520417992845) (lf 3424615) (lf 88520417992845) (lf 88520417992845)) (node (lf 12550791341) (lf 1080958479172468766) (lf 12550791341) (lf 12550791341)) (node (lf 1062970472097415308) (lf 882803943590625306) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762097385646) (lf 7231916388498450808846) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143619751945) (lf 1008892088102420508) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849681) (lf 1135039058768003112) (lf 132503030849681) (lf 132503030849681)) (node (lf 8255135771) (lf 999920075568562268) (lf 8255135771) (lf 8255135771)) (node (lf 8523833451) (lf 990873288056635412) (lf 8523833451) (lf 8523833451))) (node (node (lf 121506840682651) (lf 131955623592020) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526441) (lf 9298167921729048674362) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161129118) (lf 8191147077034557440008) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304359002337) (lf 1071944679627030560) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 286727) (lf 3252619) (lf 8707746005082144538672) (lf 286727)) (node (lf 17044242358287) (lf 1080949682676662296) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389091381) (lf 1080989268317077576) (lf 8389091381) (lf 8389091381)) (node (lf 141302345474209) (lf 140746616209416) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 110511187435657) (lf 3309885) (lf 9445804944504986124382) (lf 110511187435657)) (node (lf 319523) (lf 1080962877084827676) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 9395658764) (lf 117111478853765) (lf 117111478853765)) (node (lf 1958123) (lf 9395896332) (lf 1958123) (lf 1958123))) (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (node (lf 892973) (lf 8412490009113151242280) (lf 892973) (lf 892973)) (node (lf 5839167571) (lf 98418102501424) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 120955809267726) (lf 2023635) (lf 2023635))) (node (node (lf 828750302635262088) (lf 837761899331797032) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 417827) (lf 8265042159511796252716) (lf 417827) (lf 417827)) (node (lf 12839492374438441861148) (lf 5903597689503081414664) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768237) (lf 7231916395095520575514) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630585349) (lf 3244303) (lf 8781650074967428808752) (lf 4630585349)) (node (lf 122608365609119) (lf 1080958478769815576) (lf 122608365609119) (lf 122608365609119)) (node (lf 11658900732827557789724) (lf 9298276029010826690656) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 7315693637) (lf 78074720927756) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887652997285959254020) (lf 3342667) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6912598055) (lf 9150485866255372320796) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 1112485874513608718) (lf 1646665) (lf 1646665)) (node (lf 139104127590605) (lf 8781650055176219508748) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108525670547) (lf 3309953) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702671) (lf 1080966176425066536) (lf 11879702671) (lf 11879702671)) (node (lf 12544200348022960848916) (lf 1071953476324278320) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712114389) (lf 7231817312605183361044) (lf 16712114389) (lf 16712114389))) (node (node (lf 837756402579759250) (lf 1144008873016803372) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 466967) (lf 9150620983040286703660) (lf 466967) (lf 466967)) (node (lf 9298167940976811344076) (lf 8117233999950018412552) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 115457138711704186634616894) (lf 1071941381092147226) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1543577607) (lf 3277083) (lf 9445723865418042146884) (lf 1543577607)) (node (lf 35736342749209) (lf 9297870667660967264284) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 806222407751811080) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219110) (lf 5903651734897633214476) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9961593105863866925062) (lf 3342685) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825541129) (lf 1135039057962696732) (lf 3825541129) (lf 3825541129)) (node (lf 1794253) (lf 882803943187972116) (lf 1794253) (lf 1794253)) (node (lf 13503584176538181550126) (lf 8707556835206096961550) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10671562903) (lf 711652313672171544) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622125) (lf 9298113868637915480104) (lf 35737416622125) (lf 35737416622125)) (node (lf 1540295949585891350) (lf 122053777408080) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2023639) (lf 792714903646765076) (lf 2023639) (lf 2023639))) (node (node (lf 18143888187405) (lf 1135009370343440442) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515577) (lf 9298023803242437673012) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424395685918) (lf 7231844327605877866504) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023841377) (lf 8781442900588476366880) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9740205143286557491204) (lf 3522863) (lf 122060555403356) (lf 9740205143286557491204)) (node (lf 123705863954577) (lf 6862963500321660567580) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197695649) (lf 990890333439754248) (lf 141300197695649) (lf 141300197695649)) (node (lf 1621351947657871400) (lf 8707583855704349605900) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 97317584773263) (lf 3342697) (lf 97317584773263) (lf 97317584773263)) (node (lf 15772115117) (lf 8264952079822667284510) (lf 15772115117) (lf 15772115117)) (node (lf 5436465167) (lf 12013748250) (lf 5436465167) (lf 5436465167)) (node (lf 141303419363505) (lf 8191147080333092323342) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10330320810210796666888) (lf 1134992877669023772) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106114751766673) (lf 7084360466799689891884) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853147) (lf 1153052358504087662) (lf 14832853147) (lf 14832853147)) (node (lf 16980599019) (lf 1153002877057892372) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 1144031962760986710) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622825) (lf 1135039059975962682) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051153) (lf 107761266884616) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358904001) (lf 129753110380576) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 999895880608383024) (lf 77978150488493595035746308)) (node (lf 52228882882575) (lf 6641584554839210524696) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362510381) (lf 1117024662405972040) (lf 4362510381) (lf 4362510381)) (node (lf 140752589668512) (lf 9445723832432693313544) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 7379382255801213173892) (lf 3547567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6778331171) (lf 8264979100320919928860) (lf 6778331171) (lf 6778331171)) (node (lf 954875284611965060) (lf 1112510063635562508) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 68726792478821) (lf 1071933684510752780) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (node (lf 15906250925) (lf 8264925063722461151272) (lf 15906250925) (lf 15906250925)) (node (lf 14295916691) (lf 11812134960) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 140747018862606) (lf 2056371) (lf 2056371))) (node (node (lf 85231410240267290920763402) (lf 1026913083681701928) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466531) (lf 1080980470344876076) (lf 1466531) (lf 1466531)) (node (lf 139103322218715) (lf 78074452492296) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 8191147086930162090010) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 172037) (lf 3391763) (lf 999906875724660804) (lf 172037)) (node (lf 122608365592731) (lf 1080969473886257176) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523358271) (lf 9150621013826612281444) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918533) (lf 8781289767206029213708) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 112711552868493) (lf 3260753) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503532199) (lf 1080980469271134236) (lf 15503532199) (lf 15503532199)) (node (lf 5436416009) (lf 78073312182286) (lf 5436416009) (lf 5436416009)) (node (lf 9298240007368016167084) (lf 7231790287708884205582) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516071190661) (lf 16107307075) (lf 99516071190661) (lf 99516071190661)) (node (lf 131404458762415) (lf 8412580081105698816040) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330785941) (lf 990899682174271556) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 8191048004439824875540) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983952621714) (lf 864790094165835828) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515687) (lf 9298276000423524368428) (lf 1515687) (lf 1515687)) (node (lf 9298154428528259072156) (lf 9445399573259522048008) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304358985951) (lf 129752707727386) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9597689991) (lf 3178785) (lf 14764703824) (lf 9597689991)) (node (lf 53330676293657) (lf 6862945485923151052828) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 666607519627640840) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 84671790792716) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 96217938927759) (lf 3293535) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716705222793) (lf 6346436652957855711262) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925339) (lf 990890334245060628) (lf 1925339) (lf 1925339)) (node (lf 131407411994799) (lf 7231844330904412749838) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429642899) (lf 131951597060120) (lf 14429642899) (lf 14429642899)) (node (lf 1369121227842879528) (lf 9371954888128416448552) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967038103) (lf 16577691740) (lf 14967038103) (lf 14967038103)) (node (lf 140754200477940) (lf 8781442893991406600212) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 51129505521677) (lf 1026926277821235264) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543129) (lf 9298167918430513791028) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 8191075019440519381000) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023611969) (lf 8191237162221244547104) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9740205152083657170948) (lf 3260721) (lf 129757271130206) (lf 9740205152083657170948)) (node (lf 123705863938193) (lf 8264916049926136627228) (lf 123705863938193) (lf 123705863938193)) (node (lf 1153027620231119008) (lf 1112518859460280328) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 792710505600253964) (lf 1925227) (lf 1925227))) (node (node (lf 97317584773257) (lf 3260781) (lf 97317584773257) (lf 97317584773257)) (node (lf 128654538801314) (lf 1080969474288910366) (lf 128654538801314) (lf 128654538801314)) (node (lf 1827023) (lf 1062947928685772826) (lf 1827023) (lf 1827023)) (node (lf 1153054011731837104) (lf 107761669537806) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88520954929301) (lf 837756401773658142) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 9297969755648862617644) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569883) (lf 5903588682303826657288) (lf 14698569883) (lf 14698569883)) (node (lf 17114816731) (lf 130851816718356) (lf 17114816731) (lf 17114816731))) (node (node (lf 720662262378037388) (lf 1144037460319125600) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341787) (lf 9150593972437638709312) (lf 4228341787) (lf 4228341787)) (node (lf 53332689952801) (lf 8781532959386884407304) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224555201) (lf 8707854082677108604960) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 122057602613296) (lf 1204359)) (node (lf 88521357615255) (lf 8264898033328603856920) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389140525) (lf 1144046260975550548) (lf 8389140525) (lf 8389140525)) (node (lf 15772459235) (lf 8781713103371979554824) (lf 15772459235) (lf 15772459235))) (node (node (lf 7379454317793767399556) (lf 3260741) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6778429485) (lf 9297996768450533867548) (lf 6778429485) (lf 6778429485)) (node (lf 15503909065) (lf 1062926485121556492) (lf 15503909065) (lf 15503909065)) (node (lf 13429788191944845590572) (lf 129751768203276) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 7379508369780556333096) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 999897535378866224) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9224480056518695862450) (lf 9445723835731228196878) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957989897410068490) (lf 810742500590780460) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434197) (lf 1080987067414741036) (lf 434197) (lf 434197)) (node (lf 139103053766813) (lf 8781289765007005958152) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975708) (lf 107762474844186) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 120959433146436) (lf 10000343173)) (node (lf 8191075032088930599054) (lf 1135039057694261272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 1135043461646352504) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260036) (lf 6493920523659648335884) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 918820095555379332) (lf 3490133) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503515783) (lf 9150593952646429409308) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 1062947927880466446) (lf 876623) (lf 876623)) (node (lf 9298240007367613317292) (lf 8191020979543525720078) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7822230220957885309074) (lf 1008892084880957468) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226767) (lf 7822320299542938452008) (lf 12819226767) (lf 12819226767)) (node (lf 134705007206549) (lf 655411) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040562678857908) (lf 7231844334202947633172) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2214830107) (lf 1135006071808557108) (lf 2214830107) (lf 2214830107)) (node (lf 1466535) (lf 1080989266572247086) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 693629114774667272) (lf 53332690001951) (lf 53332690001951)) (node (lf 140203773386943) (lf 8707863086577828479002) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 17180917840) (lf 10134610055)) (node (lf 10625756967207516225560) (lf 8264898035527627112476) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8657575985) (lf 806241099449761800) (lf 8657575985) (lf 8657575985)) (node (lf 8121016393) (lf 8781343810401557757964) (lf 8121016393) (lf 8121016393))) (node (node (lf 927837190414786694) (lf 3440993) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 101166412513416) (lf 7822194193255813709854) (lf 101166412513416) (lf 101166412513416)) (node (lf 13758931085) (lf 792718200235491354) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762366017742) (lf 8191075022739054264334) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7895918115861830975622) (lf 810733704497758236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 1080990365681238056) (lf 106114751783081) (lf 106114751783081)) (node (lf 6241869851) (lf 15839158380) (lf 6241869851) (lf 6241869851)) (node (lf 140754200477880) (lf 8191237155624174780436) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6241361941) (lf 1035937875122503752) (lf 6241361941) (lf 6241361941)) (node (lf 12953526453) (lf 8265006138411358617658) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 7231916385199915925512) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926620958785) (lf 10738073632) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110511187370119) (lf 3408183) (lf 140753327095916) (lf 110511187370119)) (node (lf 123708011454609) (lf 6641611578635998052380) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 806225706555179020) (lf 1613893) (lf 1613893)) (node (lf 7449960547) (lf 8781442889593360089100) (lf 7449960547) (lf 7449960547))) (node (node (lf 792721505079378056) (lf 3211631) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1417261) (lf 1080989265498505246) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 1112496870838009888) (lf 14966972559) (lf 14966972559)) (node (lf 111830139851395718072385586) (lf 8781532962685419290638) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715631349909) (lf 1008893187614048286) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320616) (lf 9150422824656682041388) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725718605909) (lf 76974940848136) (lf 68725718605909) (lf 68725718605909)) (node (lf 9372081034554964132026) (lf 8707863083279293595668) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990878240020267148) (lf 136355549151352) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16845856923) (lf 1135039060378615872) (lf 16845856923) (lf 16845856923)) (node (lf 70925010313249) (lf 999873890375827464) (lf 70925010313249) (lf 70925010313249)) (node (lf 9482770506747171700960) (lf 8781650066171335786528) (lf 9482770506747171700960) (lf 9482770506747171700960)))))) (node (node (node (node (node (lf 548869) (lf 9482761497348356702400) (lf 107763951239216) (lf 548869)) (node (lf 18144022421519) (lf 6346382606463792283672) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389140539) (lf 8412670170690432434248) (lf 8389140539) (lf 8389140539)) (node (lf 141302345490653) (lf 122054918258696) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 110511187370117) (lf 3178813) (lf 8781713149551467921500) (lf 110511187370117)) (node (lf 8265006124671624741008) (lf 7379508363183486566428) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11953940565910645915652) (lf 1112485874379390988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941739) (lf 8707745985290935238668) (lf 1941739) (lf 1941739))) (node (node (lf 5570256915) (lf 3359091) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 7084324435803647606824) (lf 7315267629) (lf 7315267629)) (node (lf 184723389923400) (lf 1071944680231256096) (lf 184723389923400) (lf 184723389923400)) (node (lf 2007219) (lf 1062927584633421838) (lf 2007219) (lf 2007219))) (node (node (lf 828750302635278484) (lf 1144001176435408926) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466419) (lf 1080969475228434476) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 9445363544462503018504) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067565) (lf 87971265249306) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 872488965) (lf 3326221) (lf 8707854091473201627184) (lf 872488965)) (node (lf 122606352326807) (lf 6641602569237720039448) (lf 122606352326807) (lf 122606352326807)) (node (lf 8388976669) (lf 1117024664016584800) (lf 8388976669) (lf 8388976669)) (node (lf 1876069) (lf 6493893502061884063756) (lf 1876069) (lf 1876069))) (node (node (lf 1206980094170578948) (lf 3244363) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 10773348927599370584068) (lf 9371810766343270563868) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 126457663258758) (lf 806229005224329230) (lf 126457663258758) (lf 126457663258758)) (node (lf 139104396091597) (lf 8781641047976964751372) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 83418980840616371454885892) (lf 3178881) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11142328850567594819598) (lf 7084387486198430908456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 1062946277069520944) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564565) (lf 9445795893325266255886) (lf 7852564565) (lf 7852564565))) (node (node (lf 120407194820755) (lf 131952939237420) (lf 120407194820755) (lf 120407194820755)) (node (lf 1098979476296319124) (lf 9150611975841031946284) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510330736797) (lf 7231790284410349322248) (lf 121510330736797) (lf 121510330736797)) (node (lf 70927023726687) (lf 10335420442) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 882786900221427845) (lf 3522841) (lf 8191345268403510935620) (lf 882786900221427845)) (node (lf 1318945) (lf 8264852999531353325596) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 806221308240166920) (lf 17114341567) (lf 17114341567)) (node (lf 134156258156740) (lf 8191020978444014092300) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 25840603750407) (lf 3244381) (lf 25840603750407) (lf 25840603750407)) (node (lf 3825606697) (lf 9150611967044938924060) (lf 3825606697) (lf 3825606697)) (node (lf 745483) (lf 806241100255068180) (lf 745483) (lf 745483)) (node (lf 13503584176538450182222) (lf 693632413309550606) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080579607) (lf 131956428505099) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715618958) (lf 9150485872852442087464) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098995421161226388) (lf 135804450734160) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2040055) (lf 8707583860102396117012) (lf 2040055) (lf 2040055))) (node (node (lf 1946378253) (lf 1008908580776837178) (lf 1946378253) (lf 1946378253)) (node (lf 1368215) (lf 9297996781644673400884) (lf 1368215) (lf 1368215)) (node (lf 105784551419033653416149022) (lf 8781343808202534502408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9408965512754617893054) (lf 8117360113933724549152) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1122313) (lf 3326245) (lf 1062971565098647632) (lf 1122313)) (node (lf 106113677910169) (lf 9297915703657241051164) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744817) (lf 12013600776) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778593321) (lf 87970325725196) (lf 6778593321) (lf 6778593321))) (node (node (lf 97316511015053) (lf 3211625) (lf 97316511015053) (lf 97316511015053)) (node (lf 15772016813) (lf 9150359766565317345310) (lf 15772016813) (lf 15772016813)) (node (lf 1695823) (lf 98416626106394) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 792711605111881742) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 31338296188949) (lf 1026906486611935260) (lf 31338296188949) (lf 31338296188949)) (node (lf 106114751766697) (lf 1144046258022760488) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967087323) (lf 1112518865097424988) (lf 14967087323) (lf 14967087323)) (node (lf 8523833435) (lf 999880487445594132) (lf 8523833435) (lf 8523833435))) (node (node (lf 86322065875085) (lf 1135023663994601556) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526425) (lf 8486529196882861523002) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918370892693662) (lf 8707655911099364409352) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304359002305) (lf 1153009474127659040) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 8781532981377116962864) (lf 548871)) (node (lf 52228882915351) (lf 6346391613663047041048) (lf 52228882915351) (lf 52228882915351)) (node (lf 3959791645) (lf 9150611991234194735176) (lf 3959791645) (lf 3959791645)) (node (lf 140752589668572) (lf 8191345235418162102280) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110512261177481) (lf 3326269) (lf 110512261177481) (lf 110512261177481)) (node (lf 1368227) (lf 9297969746852769595420) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 12013633548) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925347) (lf 990868890010124300) (lf 1925347) (lf 1925347))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 7315234829) (lf 8486276985408123666472) (lf 7315234829) (lf 7315234829)) (node (lf 6107603027) (lf 96765009854512) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 122055320911886) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 864783497096069160) (lf 1269787) (lf 1269787)) (node (lf 417811) (lf 8412616112101741101100) (lf 417811) (lf 417811)) (node (lf 12839492372788973043740) (lf 6493893499862860808200) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768221) (lf 792718202181648410) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1409392645) (lf 3260687) (lf 8781713125362212110384) (lf 1409392645)) (node (lf 87421577519247) (lf 8264925054926368129048) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658900736126092673052) (lf 9372063005305799114848) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 893029) (lf 8117206980551277395980) (lf 893029) (lf 893029))) (node (node (lf 95117487743109) (lf 3178833) (lf 95117487743109) (lf 95117487743109)) (node (lf 11342766243) (lf 9298059818845317169180) (lf 11342766243) (lf 11342766243)) (node (lf 5436416069) (lf 882803942785318926) (lf 5436416069) (lf 5436416069)) (node (lf 139104127590573) (lf 9445732841830971326476) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136283283) (lf 3342721) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 9297996775047603634216) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509879316) (lf 107764152664132) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114357) (lf 693635711844433940) (lf 16712114357) (lf 16712114357))) (node (node (lf 981871590655615122) (lf 864786795630952494) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93696104730989123072213014) (lf 1117024660526923820) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8265136760400524181660) (lf 8191020976244990836744) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 115457138711704186097745982) (lf 1153006175592775706) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617319431) (lf 3326235) (lf 8707863109667572662340) (lf 2617319431)) (node (lf 53328528793625) (lf 9371657643955939688476) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 1112467182413004808) (lf 12819226783) (lf 12819226783)) (node (lf 16040911075) (lf 6493947545257412608012) (lf 16040911075) (lf 16040911075))) (node (node (lf 9961593105864873598986) (lf 3162463) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 335881) (lf 1144046257217454108) (lf 335881) (lf 335881)) (node (lf 1925325) (lf 98416223453204) (lf 1925325) (lf 1925325)) (node (lf 140203907735783) (lf 8781343811501069385742) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893319) (lf 756688309945958424) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622121) (lf 8412724196293774934056) (lf 35737416622121) (lf 35737416622121)) (node (lf 1540295950055694358) (lf 129754385449040) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 2039929) (lf 96766955749396) (lf 2039929) (lf 2039929))) (node (node (lf 2214830101) (lf 1144016569598197818) (lf 2214830101) (lf 2214830101)) (node (lf 3825639465) (lf 9371810779537410097204) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195735) (lf 720650712538939400) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023841345) (lf 882793493264105504) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9740205152082650513412) (lf 3178801) (lf 129757136912476) (lf 9740205152082650513412)) (node (lf 88521223381137) (lf 7084324429206577840156) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197630113) (lf 999873890375589896) (lf 141300197630113) (lf 141300197630113)) (node (lf 13282196221107966115880) (lf 8781370831999322030092) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 88520417976457) (lf 3178861) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550791331) (lf 8412526032412612132894) (lf 12550791331) (lf 12550791331)) (node (lf 7449862223) (lf 10335739930) (lf 7449862223) (lf 7449862223)) (node (lf 141303419347121) (lf 8707655914397899292686) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330428900450345598996) (lf 1144000076923781148) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607917) (lf 7822230229749414133804) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070931) (lf 5239505895649074839560) (lf 14967070931) (lf 14967070931)) (node (lf 16980599003) (lf 120956211920916) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 1026943870007279712) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622809) (lf 1080973874617188416) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 8117450172732132589576) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224751809) (lf 130852622024736) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1062946276331094064) (lf 1106053)) (node (lf 52231030431759) (lf 6862945483724127797272) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362510365) (lf 8412724220483030745172) (lf 4362510365) (lf 4362510365)) (node (lf 140752589652128) (lf 8707863076682223829000) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 7379454313395251101828) (lf 3178821) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3557138473) (lf 8412553052910864777244) (lf 3557138473) (lf 3557138473)) (node (lf 1026932878649892996) (lf 999876089398845452) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1639378441399517284) (lf 1152998479011381260) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218125) (lf 1080959579355201576) (lf 15906218125) (lf 15906218125)) (node (lf 14698602707) (lf 16577331248) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 8191345238716696985614) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 131952670801960) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466515) (lf 8265105209906579554348) (lf 1466515) (lf 1466515)) (node (lf 123709890977949) (lf 8117206978352254140424) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224653533) (lf 8707655920994969059354) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630683653) (lf 3178773) (lf 1062957271447371844) (lf 4630683653)) (node (lf 122606218043535) (lf 7822320290746845429784) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 1117024664285020260) (lf 4228341791) (lf 4228341791)) (node (lf 7315693637) (lf 9445372553860781031436) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3293521) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419427) (lf 8412724189696705167388) (lf 11745419427) (lf 11745419427)) (node (lf 13490495625) (lf 12013649934) (lf 13490495625) (lf 13490495625)) (node (lf 8855504637150434525356) (lf 666610815545278478) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136316053) (lf 1008889885857349643) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403519221903) (lf 1080969474959999016) (lf 131403519221903) (lf 131403519221903)) (node (lf 117112149942421) (lf 1112510067393658948) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 8707556838504631844884) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 900818891184865332) (lf 1286173) (lf 1286173)) (node (lf 1515671) (lf 8265006131814288850990) (lf 1515671) (lf 1515671)) (node (lf 9298167940976408625308) (lf 5903651732698609958920) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358887647) (lf 130852219371546) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10134560903) (lf 3211553) (lf 14898937936) (lf 10134560903)) (node (lf 10625612834976808796184) (lf 7084306414808068325404) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592305) (lf 806229004821676040) (lf 4362592305) (lf 4362592305)) (node (lf 8121016421) (lf 8117261023746805940236) (lf 8121016421) (lf 8121016421))) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (node (lf 828759099802173576) (lf 8412471989217083588638) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 128657491869900) (lf 1062947928283119636) (lf 128657491869900) (lf 128657491869900)) (node (lf 140203773485231) (lf 720654011073822734) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546503) (lf 711654512695427100) (lf 10671546503) (lf 10671546503)) (node (lf 1369129474381430828) (lf 8486529186987256873000) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553951382) (lf 14898937907) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 882786896194338836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241394717) (lf 131954281414720) (lf 6241394717) (lf 6241394717)) (node (lf 3825541145) (lf 1080989266974900276) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612375) (lf 8707583853505326350344) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889590881) (lf 8707745996286051516448) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 84122371432583) (lf 3309873) (lf 130856782774366) (lf 84122371432583)) (node (lf 106113677861009) (lf 8412490002516081475612) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027620231053472) (lf 1071955126732570632) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7449976939) (lf 96766418878476) (lf 7449976939) (lf 7449976939))) (node (node (lf 720655664502898824) (lf 3309933) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 128655344124076) (lf 8412724190796216795166) (lf 128655344124076) (lf 128655344124076)) (node (lf 1958095) (lf 1112518860668239898) (lf 1958095) (lf 1958095)) (node (lf 140753663541424) (lf 8117450176030667472910) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 84122774184073) (lf 864777999537930270) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030800529) (lf 9371756731943835041836) (lf 132503030800529) (lf 132503030800529)) (node (lf 16846119067) (lf 6493884492663606050824) (lf 16846119067) (lf 16846119067)) (node (lf 17114816699) (lf 8191345242015231868948) (lf 17114816699) (lf 17114816699))) (node (node (lf 8117288054694580748428) (lf 131956697333860) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8254873627) (lf 9298167925027583557696) (lf 8254873627) (lf 8254873627)) (node (lf 70925010329633) (lf 9445615746041636225032) (lf 70925010329633) (lf 70925010329633)) (node (lf 141303956250817) (lf 8781641058972081029152) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 129754184122416) (lf 1335431)) (node (lf 88521357615247) (lf 8412471985918548705304) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389140509) (lf 1080987070233313366) (lf 8389140509) (lf 8389140509)) (node (lf 15369789603) (lf 9445795890026731372552) (lf 15369789603) (lf 15369789603))) (node (node (lf 106507) (lf 3293509) (lf 106507) (lf 106507)) (node (lf 10773132750418941853700) (lf 7379562406379015110684) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 15503794311) (lf 1062947927746248716) (lf 15503794311) (lf 15503794311)) (node (lf 1639378441399468076) (lf 130851279847436) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 61026184060967) (lf 8264952085320225423400) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 999895882286219312) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8707863079980758712334) (lf 2007157) (lf 2007157))) (node (node (lf 102815008792731) (lf 864785696119324716) (lf 102815008792731) (lf 102815008792731)) (node (lf 958517) (lf 9298167914032467279916) (lf 958517) (lf 958517)) (node (lf 139103322218709) (lf 9445372551661757775880) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606910172) (lf 8117450182627737239578) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 122058944790596) (lf 13221568645)) (node (lf 8191210140627843104918) (lf 1144046256949018648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 1144050660901109880) (lf 8523341855) (lf 8523341855)) (node (lf 134156258156770) (lf 7231790286609372577804) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 918828891648401540) (lf 3408215) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8486285992611741450374) (lf 9298167905236374257692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647179) (lf 1112518859862933518) (lf 647179) (lf 647179)) (node (lf 1957999) (lf 8707529813608332689422) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 774706001822973982) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 8265042157312772997160) (lf 16040583343) (lf 16040583343)) (node (lf 134704470204565) (lf 1466448) (lf 134704470204565) (lf 134704470204565)) (node (lf 991351) (lf 720657309608706068) (lf 991351) (lf 991351))) (node (node (lf 51129505521691) (lf 1144013271063314484) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466519) (lf 1144046258425413678) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 84671522357256) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099734106334) (lf 8781650062872800903194) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 999920069864292432) (lf 11208351879)) (node (lf 10625756967207516209176) (lf 8412471988117571960860) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8657575969) (lf 882803942382665736) (lf 8657575969) (lf 8657575969)) (node (lf 8121016361) (lf 9445426597056309575692) (lf 8121016361) (lf 8121016361))) (node (node (lf 927837191354318991) (lf 3490145) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 828759099802173576) (lf 7895981169550786134046) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15906611405) (lf 806241100657721370) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762366017710) (lf 8707583856803861233678) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1253401) (lf 837755302262030364) (lf 1253401) (lf 1253401)) (node (lf 97318524493969) (lf 9150620980841263448104) (lf 97318524493969) (lf 97318524493969)) (node (lf 8255168603) (lf 15972810803) (lf 8255168603) (lf 8255168603)) (node (lf 8523849851) (lf 8781532965983954173972) (lf 8523849851) (lf 8523849851))) (node (node (lf 6241361933) (lf 131954818285640) (lf 6241361933) (lf 6241361933)) (node (lf 12416622761) (lf 1080969476167958586) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 792708306576998408) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14167680482238421270592) (lf 990879885126402080) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 84122371432581) (lf 3424567) (lf 140753461313646) (lf 84122371432581)) (node (lf 7084274890716363292816) (lf 8264925057125391384604) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11953940565910847266882) (lf 666609718650896396) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8255299691) (lf 882782498147827724) (lf 8255299691) (lf 8255299691))) (node (node (lf 792721505079361672) (lf 3285391) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 401453) (lf 9150611968144450551838) (lf 401453) (lf 401453)) (node (lf 16040714383) (lf 98417028759584) (lf 16040714383) (lf 16040714383)) (node (lf 2023669) (lf 9445615749340171108366) (lf 2023669) (lf 2023669))) (node (node (lf 101715094446217) (lf 1026907586123563038) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855234388183685070992) (lf 9297996777246626889772) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 68725718605853) (lf 8117197971152999383048) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 8781650059574266019860) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489035404) (lf 138554572406908) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1126004372998078618) (lf 1144046259633373248) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010214945) (lf 1062924286098538504) (lf 70925010214945) (lf 70925010214945)) (node (lf 9482770506747171700928) (lf 9445732852826087604256) (lf 9482770506747171700928) (lf 9482770506747171700928)))))))
set_option maxRecDepth 524288 in
private def p42175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133c26586e70dba0c743768eeb061243dc6cb91c380b612dc25351c19e1a136477a51bf859643e28decefd09b23c6a8ddc2c906a946de26684cb23761edc2f28201236e3b6478882231d9207248af830f0d35457e47788f7122e235c424882522bd46de11582331fda3e1c0e4830f236d46ee2658fef1e2641ec030822b01b603a40768e0b2042009c18491a3a35e02a28b0c9df22c2468a8dcc78b0622077c8dbc69b215602aa8dad17f119546ce234846d079546c61cb8395004546be855869aa3570c2487b516189b213a48b091a9a0da17ec7f5516189d2137474d84cb235246bc030916101ba036c18e8337068640746ad8d5920ea461418490f71c0e00fc25b81810129458627484d9235e03b480e80e91c0e0b4428084bf097646ac100821f004e41b483a8fb3061245840e480a91232207440b891700de21240058196a35f13a48d6c4ed1e1d46ae03091a90996469a8d4c4e909d641da87bc02705a243da8d3c34101c146960af825501320b041ac51a389d240fa8ccc8070da62002555c34101b9277e274850109d613b426d84e309be468c8cc91a51df241448238e8500c21ba42fd89df1faa0d0484f821f04c23e840e48aaaa34b468c8cc84db0a0213b42f584cf099a132c8ce86e90f6e277c2f286e301aa3bd28d1c4df09b640f48d0c5f92089466626d84e9233240fa8cfc8d710ed466626d84cf099646648ce86e90f6e127436e519d89d6410a8cdc7b70ff9466626f84db09d613b42f584cd099617842ef87b720963bf42fd822b1fb1465e11585e0a32b22e446685050976162a8acc03322b1464e839905d0bda41e28c8c019231f138c06150a3a1460f2c25384a9055e13d401185190aad46360bf8098a317011426c853b0929437626f90dca313027c01781cd014d461e04b809507d6061a8c2c22504520f2a8c1c5fb0a15460601780ad21561a628bfc8d711ed179e26e80c28bc7179c26885e2a2fb05542ab51398e92113489c47c38e921f0a414c829122e20528bdce6103923f1a8bcc3b7076609128bbc6090b6522b645684c8a2eb22644585173815245c6282916f904e224445c516d80de45ae48788188ebb1d1c3ae4f939056247e48c88f0923b07547c94757923e24721f6c74707da1d5a8b4c5610426065a8b3c27308ed45960818196a2c7455c05451618aba072440f884b22bf029c00181969133246444c515d832e456e857881ca2b3029c2409157904e22444505155919e245c457515387660b626dbc1c91b6d45461e18182a29f1d1c3ab47598e8e1d62491c7130f39214e22886e0843308641d7892310a545360ee8e56a2971d243b587bea29307147c14171902205c21d3c39107ba1cd41d34911922624428a3c7310f392046408891487570e441d5514587220f741d3424188a608ea11ec23d078609028a1c1c51c99450640f913f9232215a89ec7350f3944ee3a3872f07c61d5a421c91b1085241e420816e9027204c48386fca2731ddc3e1487b902621ec1d7513782de42e61d790b910813ca60ea8f28a26b1c541e551338e720ea2422c1c903763d0a408c811108944c61c987490eee1c721d2c39107490ea61c883a8a25f07bc144483d91fe20f2896c5110a8d1e8e2b681ae87470e441d1479f8f461c043cf4b2794ae2c6c2058b26a2571d340a885110aad44a63a3872b2209449e39887a122471c4431f51018e8e448a449c7330f41118e2188463075e42e444946478e8e4402320c74b0572188c32a44798e021c4c2a2418d8c821c0c3234185831a0edc0c2447788f20ecc23b51258f2e201c2d6912387da1cb43ad512197f630f43e78c3ea23f07bc29d85aea23b088c88dc10d035d44660f89117808602f288ac18b0312444e0f69111808202f2475c89f0cda203e40788eaa21f23cc44dc90f113544361f282df22170f04239454f8e8a153a884c4e1008207cc05e510787d21d7284ec043213921a619283af10d2248e489887e8a931d1c2a449058086137405f454987da1d722a1c5430e0a1522435c7010e2615023d8c741087a1ec41928923120a21aa170c15103150b6e16d83b505c144161f6875aa2070fbc3ae510187de1d6a87fc2bb0c36195287ec72b0ea943ee0ac85dd08a6155c38987c2a1f300c418090f7815243d61aa90f3903e246443850f181b6037404b809502b2113c1f590a2a1df0cbc37050ed88f618b40168482901b02a4410880d1136120a875c62d0d3143a641190e791fe2322872c47b0c6e00e424150e38c5e0b3c15150e18e621c7286fc02b059e01ba86ec68709ad436e34084d6a1b30a4438e50d7862e1ada86ac03908f6120c15390d3913e219646b8864a1a30c8c06650cf8d0e433618b86b8a19715cc26b50c9855e0b62854c031215202a604f80a88eb31ca43ac40cd81420332863c039059618cc15150c5865a0372861c097012a43061f582d8a17f246c48450bd90be42ee48c8816a173247c43d50b782ca096285ac81d2167245c41450b182f20f2a857c917109142b64258919105542ae47b88d7104942a615190a7904221864878860a14b18bc34c48df91c2237a851c74b056a0f2a850c44d0eee0ffa84fc4ff01c1427626e8496a1370fac0a89091031213d402d8091094d42661f382770315425e61d865b16c5425632c8c14a1270ad432a509182a2155a847c0630955) (q (ReplayFast.packedGroup 6 0x1641e5529da53a04ea8e2c0f309c24712951c77f2543189c34f511989b203cc88c529f89f6159c30485e0a53b0074049529b89064a668878698a52f13840f89295807602f240dc89110354a4e26c9118813b07943d1409b8136005c04e479b8e621e6a948c68d065e0bd2947c4bb251b1e2c2c650bf875e1bf485f887c8687017c1a180dca5171cc43d0528987be04e2943c22f079549362b4871ca14342849124f859f0a074c9264f859cca071c7c25285873a049a441c3af112a220a904c80324122012425c9191095484690881cb03ae3e12908cfdf037a3ea289fc68f2421231689f88c4a5070b440395281902e207e48c881ea4ff0e4c850527d86362ec2464c8c911fe227293dd27b1d46072c72c527b838e077c7dc5279843e476293bc7750f8549d63c5869aa4e70c6c4d35271804e0b44054926fa1e60d6247bc02711ed49b617384d6a4d743cc1ab5269867a0f2a933c05524cb00f40495259888a4964121487791ae0c7443b835687ff0e4c22583fea4c349840e981bd03ae395a931c341213d498693081df03963932930ce69038e3e2247ac4bd09761e2c47a525f8bfa163292ec39307fd496e1a0868d05e949661db8470a4af116c1ab52558d221c72472c91311c9494e34682f690f3224443c52518a221c7247ac8f50d35242648486fca49f01040f3810d028148661a0868d243149360de8e52910f42bc443524ba45e1c72924c1bd039e3cba923c033248b18b44065243829a461a920c58b247f47ac458523d83f202f28e8c23323a123c64788919116147ee40191fb0dc548ee26c91e4a46313649184839902e206648c883880eb243c40c807380ea00040395239878611c2918d2310b5948de29c85330d1548d622987c2a4670f9416c52318a7214cc90e483b921e20ea424c849122e225a917c68f09ad48b6348868f0e3948ae424891710a948a600f82f2a44f015407180dca44b0d048f351778ace45da911c0e32211488612f921f9172216e448885aa43b135c345c68b0d121c7290dc45b04b5486617d801f01c122ee1ab825b063a08040704843908622ea90bc103024548562b8868b09ad42ee85d88f0a427057c09d521185220bea8e4c60b2391483e3de85e4a41b1c0c38887a0a4171edc37152098e521e8288fc4d9223d481e2b391e4a2cb078c8b280bc91132464444520587ce11c2901c5ef0b1948061f28472a3ff05fc1e55165899a06ba25fc4bf097645928fec17b012947ee18e91f988aa0d5a8fbc01f23a547d626a82faa3e7147c2c751f18ae606d2445c8ff1115209e448882690b323fc42c51ef8d1a47b618d82f6a3d7246446251e9859201ba8f3c68d0dc523d647a90e70b19479634684d6a3c7015407f51e18ace1edc30385e4a3bf1ccc3cd51dd80aa038c06d51db83ae16328ecc10d0f45475e02a80e901b547561f991d38d1a0bea8e8c10d239f15cc0d751cb89c203948e2c1f10179470601380a8a37b12c416491b78a16469e1ac919da33e22da8b0c4bd234517a63a687490bd13fc626684cb17df1d343a485de93bf0ef438c865491d700b431982cf11d6120a47bc0a7103a207c48b89191092205c0cb800b00dd0c9e1938bef11ee13644ef85ff20e5277e47b84d917de13b4786916111ee136426e8bef13be132c0308fe90456036c07080ed01d20c747028e9920de46ac80d48f797de277c27484ed097a3fc42ff88f7207d464e076915f866e037247bd15f11ee018477a515fa39640f247bc4cb1fa24704820822b01b6038407680e9063a401c47b8dec9fe30c9c8224bf18456469a5f7c32713be13b42fc85fb234215ec26e8f151fe23a848c98061099608ac06d80e101da03a418e8e0d20fa46ac81148f78612009c054882511ae23dc43b869b0fb60d5a558c02700dd21360dd9189020645723d7c8ff1099140637186ed06350c9e8b084eb0bd6133426583270bbe1edc8219161099a132c2f583270bbe1edc2f0919d09b214048b084cd099617ac19385df0f6e13ac3c0c5fb20e10c9e8ce89df097e12f48e784d9064e17ec837831103a602ac41288d711ee4292193d1cf09b245848ce89df09d613b425f84bd097617ac19385010f0246dc3c5907a8f03136426591bd210e3fdc03080db01c20c4407680e9063a40a487b8e128a03277c27584ed156246f41158ff6864f136427685eb099a132c3db85e5156214040e383268a03140476d82331f11140611582231d950c9e25d84bf099613342f587b70bca08048af818f09b213a428084eb09da12f455887af06221a6c0558781104a207446b891710ee21240cc83f5064d2ac627684bf097a46e47f6822b1e210c9e3db84d9014a1f2426784cb0f5e0c4434d8407064e2ac476d8fc706821bb43714ab18f6e13641158eeb238a11bc376849d17dd1ebe7fa822b1e310c9e26784cb06ae0d6418e82ab0dce0c9c24e886d112a24943d78bf11562098c0fd51cf89da3bd48b084eb0bd6133426591cf0bca1edc82151cfa33a277c8b084bf097a12ec100822b046647447eb8f83038e473a8e8d19d13be12fc25e84bb1f3a41040dd91cf8622457c852519da33a13648e5c4e11d0146768b084ed0bd6133426591cb09ba467477a87b70bca08ac81e91cd8bf63f428e5c4eb09da38b474c85eb099a132c2fd8e671d3e08ac8e4c7b70bc9471e01f8098a38b) (ReplayFast.packedGroup 6 0x4f1634286830e394ebe26f93aea78704e409d93c18e760e929dfc73907554ef608181c110894eee37787970d714ee641388ac8287050c14f53b7a49a1c7434284d6a76b198c53253b386820bea9d8c4db09ad4ebe35b86bb0f2e1bda9d6c6550e2e155a9d5c57707fa06ca9d4c4f1248d4e9e18a86b6a74b4bf4414806aa70f13c49c353a3821e14729d0c68125654d669ac806c82870e6409ec143003204f29cfc56b0ada49729cec30105924e6e8e0928115614e66343831505e94ad601382cf269a4ad45585397843e03829cac4db0c7218ec245924d0b6a1a8426b53938aea1c729c8c4df0d664e3e3cc924d09ad4e3610f92f8a7170704998538983b6149c48c53878426032a9c2c4e3007603bc9c1c317017d4e062938124a6ff207c056533f807e4cfa9bed15901254dee3c9871ca6f3137c9bbc7970d654dd63198482a1471bac27b868101ea016c26d803f096e4cfc24a8097094a06040bc912b21461ef419a86e2922703d402d84db007e12dc99f917d092a025c0bd863905a6195448953738a4e12029b8c49b26df0f7c39d83a8a6db03cc18c8904a6d7201c402876b0f8d4da606e826101c14d9e22687770f8d4d9630d86548fc31f843ce5363863a0d529b0c0db00ba0f2a9afc861104202b29aec5110aad4d6e34086eb0d6d4bf627992fc89931ebc2645359a56a12029abc55d03354d562ad858aa163060485853538aaa05729a8c6430d754d3e41380a6818f027c18e82f705ea0fcc14580c7103a029a063d0af1012031c0ca534d8c6612cc2414913922612a29a5c44924b94d260d185750aee436417c534789b618ec35d873309350cae237860b07020e14195915902f2089c97d53458e661e729a1c4ad094d4d060208140a60b00dc982533f896e016c04a533d8f6e177a99dc103038a065a99cc77b07fd4cde0a9815700454cd685980caa6671ebc41780caa663040c0cb532f8a8e16d2996c85f05454cae0798313264a006c05d53298d2a163a993c01d01294c961899290a6470a2c8e953218c5e19b2865c4fb21954c7e92e913ea63b125498dc7370c7d4c6601a82a9024e189c28f849aa62f016c0115315a2561292989c62705454c4609d930f8e724c361f083a4a617057c092530981e64bfa983d2a501254c1634c910f25c14c0e41f88f8a6030c4c05d511789ba445a97fc31312094bf602590d0a5f711bc07a8286a5f3078488d52f786560f2a97ac4f900c20c7407052f38aba0662978c5370e394bbe23786ed07054bb60ed802f01594bae022849aa5d31a6c973c4c50b194b960f091e0a5c7006c17a49098ae62422970c527090d4b7e395861b0c7d4b7600882a2a5b71edc40152d982f2456296bc9010d914b5601f805b096e025a967d0af0aba4b3c0cb52d3906a2482968c51f0b154b3e009887ca59b1574965c10303350afe14782bea593009c053526582f64992963c4d9008a14ec24d52c58ac2243a961c04b01954b060ba817d07954afe27b84a4a4f303b419b84ff01bd491e02580cca48b134c17a522589f20184555520f89f2018407051e1821a04ea8e4c0a9000203328c0c213108a45a600580caa2bb19dc19186caa2b30b4c16a83caa24b13e403080daa1e3012c40e90b30199426e26c917ca12b0fcc496c4ff243124ae26f9124923701548784919813e4562426c0a3109923ae25988ea922f027c8c049138a22426a406c0331019243e017915c921b11ec923490b88f64912484c4fb239123fe27d920e908b028c8b4475183822112326c7430c99120623d8480890b11ec242448788f6121a23fc47b08fd120e23d848287f30e2c1fc473f8e7e1d422a6c7450a991eb63a087ac8f571d043d5419d814606720cac0a30329066e051819a8333028c0cc48fb8cae42520cbc0a3032d033e05080ce8193028406440d181420342065c0a10195029e04f80a68157027c05540ad813e02b2470c1e124f1225627f9224912313ec8f0486d912a21b2423c895108d20d64898834911f224444748679122219a427c891109d20fe448883e9067224441948819232220200ac9190029217e48c885e9183238446048bd91c222f2474c91b1211042648d810891af235c496488d91ae2232467c8ff125522ae48788e890fb245c43e4809922e2022454c91711f5229e48b88ce8dfb243437e48a592161bf2264c8a90991228e45384c891032294264487f9156132243ec8a309910ebe44083ae906b21fc1d7480b90fa0eba084c8350211005640580149013202400a529b88f612cc316802d253545f601f8496a20f14648be50fb8e9243ea881c747220543f63a390fca20b1d1c88350ff8e8e4412876c74b21fd424e25990ec8f7f1d243df47c78e921f1a3e0c7490f811d6e3a3875a8eab1d1c3aa47c58e921f1208bc397022d42463a590928cab1d2c32a49df8e9a42422abc74d0aad0d0e27f83428e1f1c3c4ef52bd8a3e16ba95dc0ed2573018427c90c491a723fc469515d813e0704081915d01594ade01082e903654ad644c8816a56713dc26b524d8ad64932958c2d505a6088410e83caa55f0cc41e5490191ae2402956c7a70d95465e27e85670c12465a8afc4ff22bd4a760bd929ca48b00cc1879244a5571dc417c52a98142205c415806d0196057c1008280a54b015c95252a781e613840f8831301814a5e0779296a54b))) (q (ReplayFast.packedGroup 6 0x550e01d80ef01295506874858aaa7f22c444c9372aa7b156c2748880aa7745bc9945539893a1b9a2dbc821103e226c45884810a0a147c2f585b18b6213342db543d837250f2a88c81f21665444053553782ae053404a553580665332a26c03b289954ce3d385caa35f46bc05655318ae6088c2f0552f807e12dc48d552da1624df2a95d2cd024e10342c755298f16163a99dc55d2675549e18b95258d0e0be2a91c4ff23ad5486464858eaa3f223c466551d909e2332a8dc4812a3323242c5551789c64442a8ad16f0a114df607a937caa27209441880a92a230004065469580420be233cc02f03b6029a108c6950b190836016847b0aba028c45888af1166226444090b322d6120433c867b019601b403785250a4223a4106821107ae0aac405550fa2ea1202a86c1c9265300cc05344bfa652121a092c1650372040c0928837216642bc25f544d89c65132471c4ff244d1af63e287bf07661c048a746b58d6a133c35e4847857619523b7c84711c50ade01191b1056e0f2a3b6c76d0ede135a3d5c43d0f55542e1a2822901bd03aea8580eb01da3742a85cfc501d23782a84c4d909ad44a627081f10b5d440689491010931541e40288030e5243faa4ec0310c5e5272a82c47b09622032609c44124b9303e03084f901b92046392816f10221cfa386c6ff0e1a151a605c12102dd2d1e0cf83fe9687302c5a38b430cae2d02605cc0f0cca197c6054c0f9826196c6075503a1264a6c44d9501897a22cc28354ff89da141ca5880cca9fb1a0435c52038ab6480aa7dc0f3018153e62b384fb09ad53de01894f5861e02a2a79c4eb0a0d53c631790a8a9df17b42815279865a1a3427f919324f2135c00f821f29db4ce48e954eb8f4e30aaa74c1d5294a52aaa73c4530f8d53962fc8502a9c719d43bf86b8a98b078ca6254e18b5e16dc2ac877f10fa23bc34d5213a2d6484aa28d4512235537e26a86b6a9bb0794a6dc56d0b5d4cf6303933ca9b301040f980c2a7df00a49f754d78a7e4bc2a6ac57329a7079c88d54d1a99e45bca5554cf804e53360ea80a6a99752a428254c983e24f8aa63c56d036553161118280a67b13ec99e54c3a66a205288ec1e12239530627e822b01b552fe3cb860d0b66135435954bd91621412a5dc5ad29731a1434185390a661c72a5bc46f070952d68bf8698a9674cd445754b1906622e2a57c0f3222552b610180caa95717ec282486790ce23e2a54c81b1171042600a81091015529e3cb85aca94b45bc05354a38d3252868bf88b70a0d527e013949d8d3242ae85580a8a93745bc05454998aba2202a4bc22b24f1525601780a8a9270d540679491a16621baa47c61f0c36008c25484a709ea441aa46c6070b65522e278820b019d522627a912aa90f13d425354858ae6090aa41c8990901520634086e2a623010c98853b38e720e9296bc68d276521fe96b887ea8ff120c44f88a110ca206ca3ec2a328f7003403754798c4e1dfc35d54778ee24972a3ac15f027d51c61819470a17b42f4151547389c64e0aa38c67728ca50c2a37d0d3054551ae073831328d551b640d806ea8d70cb405f80dd099e007c17a54698c361c72a20c5712881519e2b8856f288551968bf887ea8c700e431b8486a42700b4240921300d9518632986e6a427147c909519b8dda466a988c10d2622493aa2fc5c70a96129290ec4f72439517619180ce923713e402d84a712361292a19c03b2865434627990d0a8b713840f580bca8b3149c9b988c926a9515e32a84aaa8a7514c09254558b6616bc399876d0e39514e005806c8f83040c94347778eee11343e05451889606ca9b9c03726e5513e27e823323b95136078944b863202faa24c0650caa128aa23c20b0be2501aa22c5770aea510e31c863b0e390fc63a783f0a8831a4426b543f862603f225fc04b097d50f6014804b27de205c40a884b216612fa921d243012950ee10192c2a87307aca1bc313018550d602184dd286703c418980bea86318dca13542f896e462aa16c627215150ae1cc829ea853209c05654278cee1a62862c0552189509630e94238e6218faa10c56721b94abe06d92af01b9507e1f083a8a78f4f1c056541d907e2332a0dc535278949a619c9268a83308dc11c83caa55f113c95753558be24d52862c0eb2189505e0f4810d0365505640b881f2591154e2a9851ca827043ca08c5510a39503e0808196a50f081445ec561032d017e32084aa80bb017402f83ca8acb08c4943456389f24372297c5630aca14bc452c8bd114950369e284d6a45748ac12c540b8aba080c9998196a8131a2c8655407a7fe0964a02c859105d47860f491e0a80701941e553ff89e24ffa25fc203097e032aa00c10302494ffe10580caa7fb032c85a80a6a7f7137c3cc853d0b694fe634090caa7474e8c38e53f7896e011429d813b028205349fac3e103154fce025806ca7e34f1c05353ef82ca01b29f6c68d21954fae17a82f905624fa62248346a7cb138c9f253e7807603bc05e53e5862e030a9f1c4e301e60c6406053e1a2ae4b829efc30101514f761488624a7b7084c487432986520bd29ecc4f10426033a9ebc1390e7604ea851c77107fd244e8518912a7ab08ac27e91d6a7a703a49e8c055155713fc55553cf8c1a16ca9e6c3df0749464e27f9192a79700cc18093c98c6602a49e3d1570905) (q (ReplayFast.packedGroup 6 0x3dc652195629a4315b42b580830b3a49fc92e8c1310020ecc3ad4b0186824da493c801f05ea474c1c990a10dd20c6a041c56b0ada134404183411486554c90c879702b64ce46a8956295df193c25548eb88f623aa522c7af104602b2521c4d509a212163a587490dcd055e18582ff189d020e041856d0ace2914521815708960ba499b824482af290c522808302ae1e5424285b082af15b42b38aef048a0f240ab81532ac60b8c0114485810629145218599160215b42b384d10e5a1212580c56d0ace1334135846908de02f412283c902ae054c01182e30636558c6a8815a9487020c2b6856709aa134499c82f905ee0e54148833f048a0f240ac924d0f2a16c43968a42948b15b404184d50036291499c82f8948b006c041856d148a0cbca764a459a42291404185670ada006c671824502b2133458094bf0635348669080830ace15b400d8ce3048a056426880af05124ce43f387e91486474a522c0830ace15b400d8ce3048a05641e483bf09a229146a8c7950e6e16c2690c0830ace15b400d8ce3048a05641e483bf09a22c046908795148934862b3856d22f216c43fe872d0eb5338e227844b23a52c0600d80830ada159c268933923a60cfc368908f04892916522924c91b71d5c46d4aef878a113cab14463869e0aac2314ac989da033a54bc62f16812916327908e9487558484744859002201c3dc86cf048a056484740838ace557c2d8851f010614f429c87370e76056c2428a431ee63dc475c8f590c5a084c5248b01084a2bba521c2830b62147c242856d0ad6304c2b38a43207e291477a4a438386290c671862d15922a2c2068a9699c741d41098f10995b40d41098ef2995313b428344858ada159c2428fb2994b45d428344858ada3cc42b68fb51d923e747d3862d09e200dc257850722ea121264dc507006e543a63ad5592aa931c67a58f8d020655ba0adc4d5099a1ba43594083aabe0a0c2b6856b182611bc234846d050213340ad86e929fa0c5c34a95630676020a627ce4f1c4e38f4081957681071ba434a80f9074a135426686b30b62134416c805b0106122c8e3408380b6190c38c861b0796129c255808302aa04e489647f78066458c240469589aa13440aec74b0e921b720add55f0b620a0c2b6856b182611bc234846d0502135426684d12ad61fdc0ad87ed0dce0c7419d815d0a76313c9f3803d06361a549e14c4f88de11b426880f9097201049e1801d094d05762d8851f050615b42b58c1308aa0a042b384d102ba32a464d80f919c60bf463a8ca506ae21c44378873233e247c40c90b322d622dc6568d211a52141c25684b5189e31c2694c4bd214934866c98eb7038600ac0819284995b4f646568103198655c46fe4cad9b5e34a47b34ca5994a36947a68a4d1d6532962b38103194a3484ab38cac994b13542688ca498eb15b42b3957509aa13441ab887322d6329463a8cbf1aa234a616884b519ef00ac674c04b00dd338e26a84cd0186006c17c4c9b8752159c26a84cd27ce326c6718c5905fa0be4148924d060234a262ccce918b24f6441588311096467c9de83571ea531667778c591d7d33a68158f7d18b331641ab4ce39d5638cc5228e489937159c2ac84d5061a321c92682912ab9321e643835710e221bc40f90b3199631ec9ec8c9a9997071c0554c879a42332c65693db190d330e27680cd0a0e01249a14c7198e20f2a654c56d09aa13342688aff194b49341e593dd031a122c638c063094d2bfe6718cc319ee2bfc18393e706ae320c62cc871103e525257fcc59195233a4526c4b5009653fa0aec2830ada15ac60982810ace135426683950e32293417c831b252e02bc31f82d9236201240ae8ce7194e315c25a94fe82bb05742568ca502062bfca7f95671a952bfe65582cb0c5e070c52f415d892e2d0c317815d15fe084c6268cb3096232ba57fcd4b096a31c20aecad70cd22bfa0adc2832ad61fdcaaf856d0ad6304c234846d0502135426887fd0dc21d2419d815b02ba55cc17c55799f2e55d67a981032ae9203623d880caadf3d2c0e0956eaaef39e4ab38e3caaeb3e5c7a9902b2ace3bbaab9c7fd0e9216c4141856d0ad6304c237846d0502159c268831b074a02bc84784a3095646cc00e8719278629345f4848b0c8929365268cf4994b333ca7f8ca4aae3070c0149284aadf402cab28ee482b71fdc3fe87490ada15ac609846f02b5540e258950282b715a42b384d5220e155c1df815b249a0a4417c80232adb02bc18d47f789aa13443f487f70db955aeaaf82830ada15ac609846d0e96558c3ad9560aad3040cab24a4d872232f46b48cd7148b084c0e18a43949a290c2068a44aacf070cab24be98c5e2f5e61c8be9081a2f5aab2d3d9215b42b44225563a3a644fc1ca924caac31b6436887fcaabf0a0c2b6856709aa13442cc87950fce1fcc36e874b0c9e49341c8813d1ab233b465b8cd10426070c525555d86360be20aec021003e006c0ae82b6aab73c4483a8f7327b63ed2aacd55916c6199c61b55598cd2198c5ac555786364a5c16b5555968a30343328c14aaa715ac2b684cd09a20d0493c9219267247bc8e9801b239548661418c132431554633b84eb10f9553e0259335a66a2072aa6c50b0d3212b43138498aa971f2430b45cd8402152c2e6554986121a6aaa3d169032d55160e4855d032d) (ReplayFast.packedGroup 6 0x15b426a84d10036031c3a58c872ac60bd493f8500990f0cbc19f831b24ba0be23f1c63f0522186c063c7e30dba1b8493f80c68fc71bb43f1831b0dce0be419f925c82af020c2b4856d099a4a5c0bd8179007e045c0ab849b092a01f4011829118fe1e5c3ca863e98ff021c041856b0ada16c4648814504e22bfe40391990dd247ba0abc56d0ad2020c0bd8179022e00fc0c089a5010e15ac268859b0b3214e463f88010ffa11541338c130dd2475c04189a51ee2268418e8087192215b40bd84cd252e159c2ac815715fd31fe3a487b9211e4a940114aff990e2bfa4d2c397072a269463f803f262d31fe1cb8391134a31641d883bf0312020a62cc1ef0a7601140a04be9a2ea1412580c4b1005a01b24d2c7070e32190c4d24ad7806602a24d2c70707263dc4197839509aa0be41de83b1020e555c4d249a989da03324d2c1070ace0efc2b683bb0e0e0e4c7b88341048a0cbc1ca84d505f22b5c4d289a915bb12bc25a8c5e93531334041839509aa0e4c17c87071ee20cbc08383bf15ae0ec44d4804923620c6cab6911495af4a5c18d49a981060e5426a839305f21c1c7b8832f020e0d0418e85670ada0efc1dd8245134a0ec41df815f13522b5c56e851f063607c40c48ae787220e5c9a04add80564d6256bd4ff189926a6a7f8cae934b353c6308d2f1966352c6738d0d0592084c31b8ad687ef0cec19f83ca87df0b2c5ac4087810e191c04141078f2e056a043c08307de15b42b384d5099a13443ca872d0e5616c40ad81b703de07c458080870ab20fdc185810693430cec19f90b0820f556c64c81071eb23e7477a93db207d041e0558821113600cc5e840878ad615b426a84cd0926126c00d808703120f0c92e91d3018f0be4197831a8107134426684d50ada15ac04181f1160215a42b38c7f018e0d244d289a10612041c8f7925d15ce0f0c07c855700b6129425b8cd2820f2b74041856d0ad60cfc92e831d036e269406389a1061202ac412919f069231fc08381f10b3a166c26a84cd06360be400d849b0e5647e48cc49a1934a031c1a48c7f020e134426684d50ada15ac04181ef03e22c042ce859b13520c7419f925d15ba0c6c18582f90036126c39c872b233211541398c59134225444ce81211e6d2b7604184d1099a13542b681f1160231fc4d2830b19bd26a64d280c7069231fc26884cd09aa15b42b5808303e22c042b4856723de497457383c301f2155c02d84a5061612dc66f49a598fe020c0f88e9d018e0d2463f810709a2133426a856d0ad6020c0f88b010b3a166c0db856707ee0c6c18189a523de0bd40a2801b0e56126a4d2c33b067e497417c801b09361cac8cc956104e611b44d289a905b2197c4c443f79d023a347168e9b1caa12bc2768c71115e141a063cc7f020e134426684d50ada020c0f781f1160216742cd85670ab2031c1fb872f15ba11bc19786ed100649fc17b91d305fa006c24d8cdf17d23a7266fc1ef0ada159c2ac955b19a707bc0db856d0ace02ac412881d103e45fc85788b11932334c2768507095e3e7481f93bd1eb1334e6948507198712bc77a4c999e0202ac40e8fa720ae31c685790b309e2460256ecee915ba39da627c7af11692b76185901d1e9e4f6c7c849bf903e24fe458850687ef031c63f81070ada15ac04181ef03e216742cd873d192205148f7919908da0e8a063cc7f020e134426684d50ada15ac04181ef03e22c042ce81b70ace1cac648814523de0c7462780c71dce40547c790170622334a063c5670ada134426684d50ad6020c0f781f116021674083872b192231fc0a291ef063a313c8cc82732ac20fdc39c86270b3606dc2ac82470f92031c49f86d318e124fe01780a7103e22c440e90af216620948bf8cc31d863bb4777831102064e2c0cd84e90d3e103428485bf137d051693f8c131001031e2b6856709aa3acc7a88f2b1c7a1cac39c82131ea60c6c1878cd30062283c49f8add028a031a648c46f0dda201a63fc107010616742cd82470f921ba40ad87390e56201c139826318e326ec4aa89e5130227f41e88121028e20425e8c62d095e120a5a3c6e929f92b9e5a38c13050d2b7656c8ae715ba283c1ed812110210fde1318b47233247ba083c4d1099a13542b6808303de07c458085671a423dc41978c91211e486417c82fd020d0f3e241839fa1a60aa2083c59d03de07c40db815b0dd2159c2b68c911efa0c742b4856b18e2313c0838c791c56388ca21839d073e38a2083c5670ada313c2b4856b19be041c6408e3928860e741cf8e50820f159c2b68c4f0c4e15a42b581071932391ca21839d1d0a0e7e16584af164626ec5e8808f05b5041e2ac93d904265594415801100060e3c0818107020a212c42f8c7d18fe066492682a705460fd41fb8619079e0e7c16190be99bf3a4472995691c8131c60ad831d0ada159c9a1937f18e23d3480a95691f1d31c69bf85690ad615b42b3855919e231c4a218cc71a3a4f6c66f4cf18c4e33c29bfc6270ad215ac2b6856719563b9ca218cf118e14d0e0558825233e0c746ad5279873a0b2c1544d5b85960d52678c4af2289334e9ec95651056000c9bf4c918ab233c465c8d171922334c6ad8213060a243a90cc0831a423dc419784d503e2423caae514580664fc2850c557095531662b38c58a11f0e54148924c9efb45141d483e32331)))) (q (q (ReplayFast.packedGroup 6 0x573c7c381c91fd1573e0dd81d51f6154dea9b8ed9040a3c3aa9bc21304063faa8b2c5f91d41228e44d88a2817b087c0f19165017a007426580daa487113c04a80972a6e490c0bf82b1079557361ac90f30155572e15d8346ab931eec11685e4ab8f20cc46c55c5856a0b62a48c0cf29220d5aae1c45d0f121f7aae0c1d50155238e1a088e2ab7f17ac2f255bd86aa0f4c1ab4e87860a3a1aaddc2ff24ad56e60f580c2ab6f0c140ef80aaa7bf00c49ef486989da012c16884b510d156d6164830106b156ce0828147032d56c60308022ab5f079c88855ad85fe555aad5d2fd064656a24d0c4f1134156a6a488354ab4f17ec28450b783a242daabfc45d2afd5696a54850aab471fcc14455a187c20e8aacfc16525055676288813eab371a34373559986821bcaacbc4bd0a0d55b603088b72ada240426286c6ab2b0cdc0738c0eab27133c17c5591a47e1632ac7c337181d49161899244ab1b014410380caa987530c036558b821a4be42ba87a327ae150409d5589803e1904253483980b6129a038c0711072048aac3c39d13795616276804b0a0e52a403748698a0e52a45584431886221a2ac1c3232b0343d4055557f8f1210aa487c55d121d55f627081eb252955ee0058196843b044410e81aeaaf30f7c1d1557783ae486aabac10b02ee04faab9c1c9032d55c687480aaaadf545433c556d89f222dc4578901114e172c2e282010a960384255831d0c921b32132c27504ca4492ab5c0e104da0372ab4c5ed2acf13a428443278a0e0c9c285556389d613a482854df899a537aab0c03f093146be3c58677235d5396275937322ea539221bc38b086e220aaafc20b02f9557627f80610c9e129aaadc4eb0a11556634084df29f249dc26b546b92421eb2971c4af194a2f42922c0e7065a4b8c05f80170036491406e52e3865a132c26792e328d5555e22d8358aaab15740df8196aaa7075c2f895418ab64a32a87c1d3015953b601684b10901536e0198480a8bf156c45390b30be24ffc105804928bd4ad6259804b2569532e18480a8a94f18e431d924d0b59521e25e9403861e1a6295ec1b725794fc644f917f0d2d4dfe0ac8556a30f05448c3534f8b1a4d3c466451d8ae6154408a851ca6b31ccc2a25343a4ba0bea9a0c0e5181708ac89246fba2b6029a298c5670c0e529a296d54101550f462758f74875b14c437d852c82e70f44605416d82e60eb40b6521999c6090a397c06328050f8e39783e30749480626e8494a3f307aca6d519998e220728c0c39d179545c62b384f50bbd45461b99200a22b12c402584ed103a2084859916b019a032c0378b01028e10ec15583d7226d42fe0e38c709efb010c24d4f71809613b4a65806c9e6f080c7da4d5b8042006c09f4d29903e348618580aa95130a6c5444d1d888a08fc1db847499e345c40534c91a0b232448204a09873a282266fc04b09da4b0c4148b0099a706ec9944c9980c213e42524c9189623822643c3e708e931fe1e183b303152dfe25284f50c292de6258850496d70f9c8a8847495ff136424d4a6d8402427a522c4d9148700fc24d49a589da14124d0c21325851f8e26c84928e4b13840f880c08e1b1c9439f45d58baa114c3e245018c6618bc77d4491a90e155a1fbc41b0842103c5e0415782ae0cec535840114dd0cee0ab840508162db20bec04b298601ba0bac103005e29140cd415794da2dac20b8b78828b0e746634087861639ea041c08317122dd42008b7e8107020c5bc840d16d9020e203841916d5011e0238795028a020c3cb856b0ada1354268831b010e007c84781078e9a041a0a2c56d09aa134419786ed1ee2031e93f86e2810f321c17a4083808e1e54041930d008e16743ca8599134a020c2b4856709a2021c0ba817d0082277c0a0801d018e0fdc083c74b0955031e52180c70fc5021e0238795134a021c3a580c78c9e4932043c083008e1e543cb9297018e269426a8087249a06349ee408787920ee40c44047899a011c280859b0106041c13b80bd002e159c89584d1010e15b42b581450036474cab084aa820f020c04385010ada15ac0a2856722561344403880123321b3c8e9801f0955011e0ab8501010e324406389a5010615ac2b6814515fe11a424886e9020e1a5439b9563211e0cec4d083f702964b040234491810e15b42b58145192247bcab0808315fe11a428080c7134a47bc19d849102f61c34858449189a2159c89584b90945055e2b38083010e0f9c4038181018e12e4268856913be200436784a2818f2694043808309aa031c2cc8539193212440ab83b907ce493440388010d9e4f720abc0c71932124404385990a7614e40ab89a5010615ac2b684d503120f2492693dd2ac231fa64cc0c70a7614e42cc8157010e020c64c919908da06241e4908f029532660638539010e16642b5856d148631fe0a29562818f031c280c5b103e231fa063c157134a020c2b4856d0ace13343bf87970b3a1e54063932b0086472c061849b092a0bf4313863f095a1c2c148861b029614043f1c56d09aa1344ab1927f0dcd052e0a7814b0045140619f833b25820c740af81170046012428087e305960d5443980751c111f8e34f88f910f2356a280d5790d3e1404479916b005601b2280cddf29fe363a063c7950f2e15ac2b684d5099a134406387e30935031e3ca87970ad6) (q (ReplayFast.packedGroup 6 0x37c00e81af01664792adfc7a52b7d5bd60f5856d0b695bce0e7825eade323e443c9556addf08142b085c6addb028c2b084c90f815baeb758358a5bb23bc47990af10c24b74aaa56eb923e21c2b74c10d03ce04eab73c1eb2dcb15b40d8569f81465a7ab3ec5732cf95b6e31b83030d315b5ea2a84d6adab1e5438e4b3589f211f425796e52db6063416d84b32dae5b546ef862d0606518c1658b590a3e2c3437986f90682303c22d80b1166a297c3f987fb03ae16c46fd56e5895e12b49218e8cadc711142384ce399c608fab70d20f05e6069622581a5047d490e02a80e3007647749219226adbf11841ac56dd83ae17c4aa988c5243559b6270966cadb712cc6bd56d9915221bab6bc4af1b9d5b562578dfeada7074c12d54178ada505ab68c5fd2d9f117c12d4f8983a6076479f4f299f521f047b247518ea23ca40e681db1f113ca63a88f291e655b362ec84aaad97074c0ef8fdead9307fcb3e81faad8f00cc0e496c32d8b43a405656c38aba07242c656c1899a135435c52af81da01848928225255d5afe3a5874d00c212aab5ec21f03613d0e0ef81d91e855466293951926e55aee2888540ad73071c0ec8da0ad6f02b48ab8480ad6b15742ad8dc2ad674dcc424933aad6313ac27490829c3717b42fc8e1aad5f354c2938cd0ad5b05ec93356ab8066526ea4d8506ad53376c2fc8dd2a74f1a1c9d35003a00617cc7fe4fff8bda17e47ff53b789be4eda9aac1d526a95a9e26f86b309aa16b2b3ac4cb2ce95a962758502ad471bbc27e83370d02482ab50d66b2be55a7e2b0887cad3b12cc6fc569b8aba156c7d556998ac208140cc56978d0e0cb417b5695872e0e4c0d950858bea17fc8425693895e141ab48c6870d655a3e10087a50b95574e05695d308514d7e019830126be431a9c9c57727255a3602a80e923f94d2e17c934b05e9559e2fa9566ad0b207cb42568ba2ea142ab44c6870d755a1e26684d50d755a164589568ad075454053568189fa08ac06f567f89fa0382b3ec10d036959ee26584d30d7559e638087110c854d868c29360acc31d340ac83caaca70dfc1c083e505b94ab627792acac6b1e9c50050c589f24312ae4c4832b1745d4a7755738c665982a47c4bd2ca5016607a8058a8df00e4a37527983c2562a8d7c311235d118e01a927887a70f4c231470b8e16523aa05c1bf28154d2626a9348a7ef4fdc8c552cf81464b3a8e4c4ed2391557e0e4957287ef13c4aaf433b87ee0cea9edc56127b505d60e08174a97f137ca5f481187b62042a4ec30f29394c469888f7ca373027c8dc5575862258d2a87c60b2b914d4e013950e824b00a40924ccb8622332a023c60d008d4d36015934c80c7018c9a9538988f64e22970c03725c11b9622286e48ed300f4aba40bd81ca02f221cc4390ed12bbe27b8aeeaa1713fca85490984462422966c1c525994a6694c8482a9b31384a6c5201808648027bec4dd1ef94f7634793dca20f1d3488356778e560fb2b3ac4d30d7159ce2419671a2ea32a2b37d66b0a0d59b62b692b2acd745d4241563b8c6658eab34c30b015158ee019830b2c7602a2b33c4f5284159962b681e50b65598e2218346ac772094432963aacc312bc241965fa2ea53cab2ec6870d71596e25794f2acb3156c2e356578cee1b22b2ac6c10b95594e2ad85ed0d8255a48aad1550b955946a9a964f903e593645895a6ac974f5c2a05649895e32966528480ac8f00f408691fd02f6078407a809902720f7c16c5645807a05ec972485390a61b72b21c61b212159062b3963f8c1216ba9f0c03327c219e2b1ec5f90a1158ee1c6838900620a9a95ed4db257a4ca248cc47b1231179e02185e6ac73059409151d983d24762b1bc4b722f958d61c5838903be1e2c2165633871a0e24018829eac6315aca215459aa7e52aa96cc303286102560e8945880b3016404a92d9012d016602c80572162456404d51fd807a47f2b17c32321f1313eaf98c4f0f8158b627a84d6ac5700ec18980f1017558a60d7962789a2036ab12c0e5062e1c9243fc4ef10fd588e9408072a553012c95456218256008ab0fc59509ad53be27494eeac3b147c3fb55f389d257cab0dc04b27fd58662ad858c921b0c24486561789660b44a369092ac2b13840f98041021a15b4927813b0b6a4c3639a930c8f8306e43e0561381ce457ab08c5fb096200b4293816503a2465440d883f28a5583e0f391d0a80306e4a00560d8e5a1d52b05c06b2c13003415156078c4e124a88ec573223958160768c0aac071a1c17a545f89e2517ab00c165140957fe01f84b7092957f616795fb896a57e60159584a3f313848fc533983524ce2a37d46f090557de1649584abeb4dcc0b755f38bea1412af8c4ed295557be27880caa8db51b44505407860202b2643c20b280d1b961338c868dbf1b9426986deaa8317b4aa888c32a8157b608681ac8db705440c346d78dae1b6c26b541f8e7604dca0f55eb87ba57a639a83a48fdf1fbc1f48758abcf04c40fa55e58e521d52228c4510f894df6113822d26f9578e276954faa9e4b229ecd4b127b1578601994f522ae518aaefd0a7054d57760e381d91e6155ce2ae957322b602aa3b4c7690f59576e1058fb2a82b009c025941500dd57663139144aba357440cb55d780a2014c41a55d5888a11d2ae9c88b1045574625d80caab9f) (ReplayFast.packedGroup 6 0x4494a8e891b2a16472c05182b704564754451940f0aba4a6682b929920b5475648d822904025474a8582b701ca0d0c8e58d431a7e4154872855d2d66225c44e8f63215e439c0f692c1068247540e5878b23e604eaa8ec2b720b1542e15b8e8ca8e318242b388fea81f418cb9c9012914711ec80a901909de228a94cc4ef28e146ee27e822b01c10ade25782b6a36b0714a8e933a9a2f46d434f42b792365d0c07297a1005a0adc8dd8d17281e005cb1494c1253213a423d8f912042228e05185610cee228aa07c2b72376345c05e91cb26825e9a68bc0e52f165a0480e91cb017a03941a1950b08fa406c6898d171f2217b4bd28f4f03da4b041a08aab003a007c09d91d310d649728ddd501056f407c15b801700825e4483d94f3116222dc44c919f2e4a039439282fd05924d8c60742b781ca02f4bd685b9237617b42ad94ef11620184b5f91251aba3ed48f5884b113208041148225056e0714a7683b51ee6147c0f692c10276072ca0757ada68241d2bd5c51f29d94a6623d902d1f2a439431b8677112e4a64b9d82fd0e4a4092bd4c1ed01755e969b988c9038920460a38810af47152c1009658ac53005c00c80e5043e078cb1451bb89d2141c45b919f1162212c8e580bd01ca3eec2b09125181e080418e97a301760bf48dd57a3836e07b40cb81031ef15e4e8728637061a5e4a0e2c55d0a4e07142c557a192365d0cbd097a32f4a3784bd097a32f4a5ce470557a5a7aa00ec94b80bd2f4a5e9e80d901d08f653bc4578f912e764082bd2d795252e5ce483857a39c124f54bd1907509d217b4a5ed4bd11325c7abd1d29720dd5e860309790af3f23c4281579d831a27dabcdc4eb1c315e663a687490bc55e5e183878b0d3d5e56872863706065e4e3c59736af230394555578f8a3e16c2bc6c8b129dd5e2e00b8aaaad0303941a09680af1303949e85743895e5d0c73b578785fa4d2a451c8a321c95e162fc850aaf0708acbc0c341241d5dfe3c581cb0b195df60f285b0aee708048ea4bf189fa2fc2acfc21f01392fa65f49372a8f7507c1d487350b610ade27c8c0f224a08a48c282b70576441c2554b3591e21a7a48dcb351236567ca3d50d5805a05941ce81cf2ee6435290bc1bd02ca0e7490b547ba8f64042bbdc45d1fcd5de63bf85b0aeef08048ec57758bd647e2bb9c011024551ee6fc947b20b15d9e0b28f62a8f700b4872863706060b24450946f103651ea84ac20121295cae3fd8476ae2f111c3e2559f92362cd4b8b959f2ece5cacbb4c4eb20415caeb959768aecf567cbb38fc4aedb00b49715767ab3e5da4bb69767005a407431b96a0aee357cc8125767aed2567cbb38fc491d719244755767aece5dbcb4590e4aecf13fcbb3576f8bf6406abb6d59f1bc15dae9ee871caed3567c80f576789c2481abb2c6530955567ea80959eaec713a497157618f163fa2bafc4b9094d5d4e086823eab3f3fb4ba9959f2a025d7c8c1906eaebf22dc8cf82c92b595a3e27f8341112a5a3c070559faa02567a170d107028204ec1f082e0ab3f5d4cacf84e12be653cc27c9075240e41eaacfc02d116222cc42f889922d653b428f959f059201cc037815f001a3dcca6c81f305fa050aacfc8b322d6567abaec3072aad5d6e2a596eeaeb35c34abb4a6d809229b2babc2fd06ad5cee051973aaeab17b46ea548d8ace5232ba9d5011c115d462758e0aae9f0c1cba6c78b2e9719dc34d5749860e1e2c974c1d725d15d1e27081f30b695d1636c84aa8237046c4045743aa023a72ba0c5d30c295cfe2fa8eaaa8eb09640809474ae7b13fc3a4874b0682566a48dc91b2022246c59a973d2e7e238cb9c905aa3ab008408091d4ae7f246c746573d92364162b9dc55d2aa15ce633b972cae6f227cb9ad17f0d3d5cce5f490e4aa83156caa05731807218dcb8941118222008ab97c63713ed5cb601c863706064a62b95d7150a0d5ca62fd9024ae4f00dc97157259ee64dcc83757238a0e5c868ce8354ae3f00e49ba571d80aa498ab8dd5f31cf10d361a8834d1629495e1839256ae3300e497141a582a60692accc2052e11254e0e7921a92372cd427c9717244e566480f84f9244e015401d91b101c6246cacc8fed08fa06340718039059618cc4ca848301220ac416c83e51136254c4ea88b304aa142aaccc0e308fa063431b959913ed5c5e74e8e77166a5402b8ad17521c9540687280390c6e0c0c44d950125315c4e33b9298ae2317d48d4570fa9e63a7ab86c3572e17080497a5709837a486ab83c239068a483a59acb352d7f13e4b5f5381837e00b40b2810327015c161839274ae074b6482d5243a20e008a59ad703248612bc59a889f10ca45fc23e97052e0e063416d970909664b64700570989f218b4b6d83030596431c33a8341161a0a2c607920f05f602d499c91e4ae0f12cc6ff57058966377a921c4af20b25c0c01d8055236212b4b8184af166a227c8bf924309fe416c96c9010a66306e499851d5a3aa0672b81c4af1d195bee2ae96fa966b2cd469f84b118ce01548d8803b191d5c0612f88c50b215bfe44788f8a6470fcc991560ba2d6582ab75d6eb0d3d5bf60088126adf706fc2c555b989c256e2b7cc3450472427aa38c47b28e15bde051855d2b4e56feaa888aea59f569c96788ae8d9719dc45888fd2ab656fc36540b38ae608cc27e834101c2))) (q (ReplayFast.packedGroup 6 0x6d2b4bc3152d2d61960e38d20b0c700c4bc54d299a5222c2bc5d78b2acd618637793a6b0bf17fc28453bb89a6132c9dd585d8c5e509a48bc62f039a245ac2dc035039e0e740915859aace40fac2bc6151855615601880351c7d577e0ec839d2bbe02b2c29c8f1284d15f62be847e915722ac4594cd999b2335c1e55573807255cab2fd65f21c961462fa9732b09f0cb49cc5175a2ea5c7ac26c84b11a2172ac25c5fb0bda39aac24c4eb09d23ab2c23d5a10135393672681cf1c7161165d18b0d0cbe2e9a1cfd71f0c660e7ac21c14d27853de60ec8f7892471c1449150a18e361c3c8504f33838e077c7995841829a08fac1fc6430e721cdc6ad4917861e19dc48b50858bf64212c1ec5fd20bd44d63849134b077106453d4a73aa2a02a2520ca75148216f4539583983a607646d14db78a6a043c09d4c159b6e07540dd8dc098233054608865f168960de39b85410e2e190ac1ac1c703a63e2ac19c04b27dd4f2618593c8b063149c837582f83b23dca8b4c20322d25552c16c1d303be3fd2034c29f001601a4091429989060a6467455d989be1ad4b6095d90b653de60ef8f78b057072463852ab8f6e541a89bd2ab26952a1e20c8a8687af0f5c025924701960aac89b5829821a07840d958279c36383c2f98e14b04b008400d8d5b04de05029d1c4df27f616d43c893a2b0470c5435c563f8ace07bcb1f56c58066077cb6298218f12480ac0fd4ef1b3160761028ec6b03711bc18a8384b03313542da581789d63c82c0ac37505114a7601e80f5253944de0a3843b226d604e14782fa9087210c0b758118f121642aecc1b72bb1603e08681e10271603631393a6b017080caaa580982f600f402d8092ad175a2c24157ffa1665ffac03c4df274d601625c89da9b6f36dc6e95803839236faa99c4f30ac2084ca9957fda7561f0c8f3433386665ff2b40c3972d01600627e823301b543be34690eeafff0c7406757fd866a0f2abfdd5f122de54d2bfcd4a519515fde0ea81cd1b594a661c89298afeb0cbc8e957f38f6e479abf8c24f1349479e19791e6afdf0cb490757ed89da22c445788b3103e42cc8b592c9258609249f957e38f0e117c21744bf897e03b4bf18c0eafd70e4c1ca82faafd3077c0e38fa8afcf4daca8390ff0e021f1abf2c22527595f8e19684beafc31e1cba557df92025f7645b94f2afb7416c2588e0aafb3415c2588e06afaf17cc28152eda5da455c97057d58cee4ee2be9cdab223a36fa855d0ab0d3d4c1631b9304afa313c443e44bfaf4e12fc31b905d121612b4b4e805b01ea47f418780332fa65f4405657d383b23d8abe8c7872e6b5cd441254b5904a19dca5a57cf80b612a2be6d73b11dd5f2e33b8696a987012ca6157c98ab616220cac201032956feadf94f2af7f008400d8140af6b17ac4d2578f898a1622b9bc78713fd4a760f7929caa0b18dcb9b90e4a85318dc3c3869e8aff470494093f2897f0c3c48595052f9212bc316857f0dda12b407a803320b6016c33b91fd21d63d8c47997b5122e12fc44d9055036e121ca14978e897f3d8c019847b0c16183482b90552f7e13c497681db0a4e12fa2bfc6370d2611f40c680f513ed12fe25f857eaf93242c2578f00af8f1d1c3a48804af8b13b4a4d5505aa0a5a7448550ab806642aaa14c77f0d3a23e40ec9428a53719dc94d5505aa0a5f0e01997c189da4b8ab89c41913395416b89830f2a095c4e349847d0a02063425786ed09723032a82c0330c5a12bca8297131b395efea3197bda0aa149c7b1457f813e227c44b88a122fe21f4413869d0afe02b2bddc30f006602a4412917f2862382abdcd393036944be0bd912ea35f077c8d754838a3e520abdbc6370d394af640f8899257948d695986e329f215ac91a57b58066076c2939305097e4bb2bd9c061094912fe262882321ce208444d84bea4bf1e1492f5475ac520814a3a57b1806616b42d9851f036e5ada363c7410e861b1ab81cdb30a4e384a92ac2fb227e495215bd703056e407abd7c1c1014d5eb63199144856f5c0c15b90112f4f12bc48557a5a2de4b22bc5c1bb29495c96275949a828700340a1559da20e56742ab56238592588c9ef5703856e00ccbc59059299620948bf97032f160adc82c8033299620941a0886506120294863828b2e4958662f89618af430b2418e90f8af2312bc9e5578b856e0c0425782b7279300cc9e4578983d24742297c55d0a5d5b960f296e4aa53149c2ad9528aea703fc912574382165d4ab5ec1ef0b61046e0f2856d2d7901b608d806cae73159490746fb83761becb1457258d1a5ace18d82f4ad030e4409f455f8cfe157c43e4ac58cca2b12b2bc56d036958a60dd9286a80718dca0148db8f5a236c30050f5a1ea532aa8ec4eb2cad542e01992e2a8df4e247a9540f8c921b22348c69105e94a661ee83caa11718cca37491b89d2422a451c5ff0a1521fe1c9839523a50ade23e847b12360adc45184ad2a16039405e940f2532324482d806109f24d042538c0f0cee192418e905710fe3e9a94cc2b720220adc48d950b017a3e9c82c93d52532503e45182b72d3a246cbc4950a90ff028c2b0887ea3ab13e48eb48a391460adc48d950b1f4e02f6b1480bc91470adc48d950b01ca475400b94c12a3a503c451929981464a642b09056a81f246ca8580e52f16475648d950b01ca) (q (ReplayFast.packedGroup 6 0x16cc3480b71a7200cc094497387260e5c67a91f11ad120de6ae8001009261a405b84ed025234d4bd9987d199904a631b97b3025252140db80a71042226cb578486825333cc9f08cc0816f323cc3b8973191e62bc41b812909da0e541cb8c5703ce31b4024804b18a631cc0118043016e561c62f4c6da1660e541c9839701960334100831d23ea06d262bc97319d920dea428cf318ae20dc67296110962329a41bccf319ea1c5438383930722445c2f3836d0f421e2c0eb8a9d151e10045524129b15e323c4b98815106e215445788c3316204a4a428cec825306dc66c8cf318da079c0258cd527de059401484ad096234d4900851f073a04a266ccced2be212b4383871b03ce33642a2920099b317ec2768cd9216e33345bc8c52a16f17ecc598d39216e317ac59c5fb0a4e61ba66cc3bd07760ec41df8cd91a76584463958b1b0ee323ac57cc8f12e6617467658a189c250cac3bc03b262d5fd645795a692e70eec1df818f047625cc64757ab87620efc1c88397008207cc884813901e2062a4b9c20312e60e541c9839106260bcc1b0836515ca2bd420a8af092e70e4c1c8897512e610241898970ad2b0e541c997f4ad03286c689548587760efc1c98397035a5214b4a4ca78bf600b46538cc12be23dc402088b102be2264bd596809a730e4c1cb82010406082c67291f11a7135961c9839719e647c46b255878d261c643838391073a0c3431b864516e5327e3c589e6943f1e2cac34a1b872a0e4c18a9524891f0c748e9429d9a06344c8628c9f18ce43141df83b1072a0e5c0308023008a060c25a8a1f077a0ec41c882dd059e0a742478a1a853b0b3c14e894e943f0594668429d942a287c14e8a2106e2284a64fd8a11a2634cc64f9877314562ae26f93a0b147629c6ae5877a18a628a64fc3950726629c64f824930ed629e1ca984eb1472b7448558a1a48a344ac46c0e7224961ee8f59552b0f30cdc27f86810dd61b82c3bcca3066e474a678c02f19e148869108b78a62f0e541cb9316b0bb07acaa857b3872a0e5c01e931695cf07cc573574180aa61a2b85caa5081a2a4ab7bc05b30d1257e4e389b90802274a4aec3930722257c4ae840112c15b860c58138aaa315b4b4a52cf89c600ec9c1462182760f840a0452fa672483a124d89d30ee627412498a10a5e629caad88af116645ac25a86211d32157400490de8c43593c72a452f80c21884c508249313a14bc02291b109f25afc27586770d261afc8c5853b258e13642b384ad2826189ca8485070c3a22c4c3d891f0de21a5ca13877f05fa16b496784ab2e825fba967d0ed2c864d941be862b876a0f0423a452f80c213e4862852f2c9e629c25c955b094e19244588899259e18ac8498e82a59f424c728462b8bf618aa125c4af1bd9092631098a10492092a921c06109f2490a31ac3c1227e1952125d8a32ab622c448f830d30b909268628249311a62aa124c6bf259e011403084f9004e18d4b8886112ab622c445b881f12024b2405482fd049212ac32486412a3a008c18e810b2dc109260db8045218a0b8429b912b0aae0564a01824b04922be231ad18b095a18d2967d0c5312e62349675243af66562492152cfaace53cc4a2c4af1be118d618898788c5706fc27586770c565bdcb858201049a4494907940306c22512315c1bf259d14be740978909d6046433b847b096200b428388b1116e22bc44c890129da120c363862b0c6a323472a80a30a5e5542004c009001e5542c56c1d3315962a6258890ab14b189c28f8498b0df075cc37587b8ace181c2d6879530f5593e11997eea80762a48924621b142500c86298a5315e35f427590c50c4262c4187964eb16313acc3e8e048c4313e486284d90ace54246d5856700c213e4b5f90c52312209440f89011162556ca7985eb095a319cbd984a70aa2192431094552a3a0c74907823303e962bec5298a1218a35f486298ab1162207cc1c98aca9d71854a7558ad862202aac55d5671c0d6296c5098a5312e390ac54c365241d625e01384eb312d53d601394f4b14b6294c5058a78bf63a62c52c4eb02ca12d428388b322d628d6167807284974494907836506c228441258a34b14717d474d570baab622dc45c885b12020964b85951cb127624c82b58a1b13a3a32c4fc6210ca9627633b949cb13734fc38e5895a0ca17c483558938be24152a01d0c52806624c6f690c5312a5e9c6b8589589d65c9ac49d40309d6624cc4a8e3f3133009cc4bc4b50622526ac4ad893280613ac7409189103e22c425a8506b127623ca01589185360a5ca13588f8962597aa01ce8d20623d8c33b9189104a45fca01573bae7622bac46c8b1103e53dac45c031015162260dd8f9eb10f13442da553daa7a5e32c42c62f061a620ea13917f2fb9620628f9200a8f70f84a3d587f84660382c3ec5fb2add5fde3bf8590ac9f5fdc6d6964f015561ee3b6871cac6315a4b18587980565c92c26c2050f821584c2656ff839e0e7418687872dfd229634393b08a5722942955877a18a35f2c3ac4fd284161ce1f981b4a897138ca255871846659f292fc55d037e497abf1ca010baa2602b7fd7e32dfe1a7a264c4c9267561be3c58590a1ab439444e883d0c6e0c3486a52d38e6a0eaa22cc45925a561b60f3911691b3209c46c586ba48a3a7ac34c03f2361619e10f80db09a2) (ReplayFast.packedGroup 6 0x13748894085815e35740428b2715ce316c5298c88872f1c1c38d8391072e15040a04b2794363422042cd5d143602146ae80af00722b9c56e80d318b60bf418e8b27188e321463c82c9160e0d546518cc1a33e5f72593d49b2f8a13ac66090f905922c9c5838c4c998334ac5838caa997b138c0729112990312c4a7994b125f931e664295f718f106b616490f8810b357498b8017004a00f40428cb7035a12bc6404ca783ca5542640c4ed1422526a4aec68112b906b65738c8e810b2b9c6478cd100fe03a40d68ced142201fc9ea8c81095a0212640c0a9103e22c403f93d529e632048eb8201258a2c1c6b54c818152207c45894f309fe358258dc4af2e3d2c6686282b6815f357458c80af1636012c2768c5b063a0334416916b18fb012c6364b1b94362b9c62d8c5d14a6311a4e1c9c3136e10044e840af815e4c5a58ccb1b18fa32f46558ae7163231e263ec0af18e70e541cb95b09637286c6ae40af8086323c0578b1b196d01a6006806898db12d486f4b1b86162c6c6ae802509da02a440e90b3248e0c7462dc6872fd521fe18e887e963702bc022803f008631cc629839d14362c6a592c6672f892c6e1de83b107220b5c62e80f90596262a057c03f008602bc6238c73314e317458cc6872fd6294e18e91be815f011402180af18fa335c1ca984f0d0e331cbd097ea815f00fc021807f077a0ec41ca839307223574057984f01a60b5c64282c9073a262c5918b190d522c942038413163609cc5294253873a2c120d6c393072e619a057ca11015e629c01280a9103e22c400b807f1a2643dc283831d09d246ec6ac40afb14e00940548825233e005c03f84ad1a26021416493632375021638d83bf0aae326203fc08504a602bc03f8349035a03fc60741ad80fe0d240d68253056e316a042c07f069206b412982b7010a316eba08d32810b01fc042831d21f2315e1648c66960f0e541c992d684a732dc129831d00fe0e541c9832323a63582507c8b1115e207c85991c893b353fc00097c484a7340c042807f06922c1c17e8cb709da094c8e480cf104a207c8cf88b106ae2706128850884a720ac41890b3103e467c45780ab06ae094c2844085815e323a03dc08500f6008a4b9c4ff12e6427a4dad21f04b525ce8f180de8b6f00cc8a280a9036e16da4aec4df29f11ac693580aa8777467c1ab41ad80fe340c22d80d3072a1a1c1c982fb06920eec1d88471015e283c4ae80ff01aa5ecc35881ad136a07d44b981fe936b0e4c1c8970b150906b61c98397036e074c0de81ad19011ac6057807f06920eec1d884710d0e034c681845b141e257407f97b3072a0e4c17d80d509f20e5c35486b109ae26d40d68aa303a606f472649b58b3a07fa4aec4f907260e444ec89b513824494358840b09ae25742ce8bc5834207ea507c0d3072a1a1c1c982fb07760ec423883bd072203ec1a389d9136a270427b86af0d62102c8f289d512ba16740ff97b305ae283a508c2fd01a5060e2fd803728b2149c25d951a81a70e541c99524815f61dc057807f06922f1458340af80fe034c057818306920eec1d88471077a0b5c17e82c907260e444c5898d080228420c1c34907760ec423883bd05ae1c64383839118b60bfc22d899f141e27644ea86af0c8902be62b831700fe034c1a480fd18ae02c405783b1077e0e441cb82b72dc2060a62bc07f069203f45e2cae718ad060e1df83b103060ef41a482d719f6317c66682c9178a059469a8a0530ba06e46724c5787620ef403f834905ae034c1ca83bf072e0adc67d8d3b18be0c0c1648061004601040c18ccd02ca284a5e2c1d12c012c1e1de83bb072a0e4c17982f90d1a0d1a4ecc393072226be4da89c1081a2762069c07f1a060d241dd83b108e22c1cc3b807f08b61a341a483bd0762034c17e82e705ae28444d78b27859231da4d7c07f08b60bf41d883bd06920b5c5088b2701fa26bc19182c918992c9e030812081a704841ca8393120a0bcc06980fc960f2b9c03f8d0306920eec1d88471072a0e4c17c82fd02420d241de83b108b661dc16b8a1108b60e541c982fb063a01241648c7324ae21c4437891f21662c1c4d48c4c960f0e4c1ca82f905fa0bec1c8834101a631dc507942695cf0e541c9952694230e4c1c88b07164e02c44c74a0f931e0a6c4da48378832101c5e2429d8a762b9a094c4c50b1d01fe689829d1a065a0403f4121808646c203fc07f196d02de01384b5293501fe27680b70252080c0dd807f05fa0e541c98031014e2074bff82f2810322c4a8888ae80ff02dc41b807f27925bdc699407f816e04a40dd80ab106e13b4101881d2166032c0008049001a208444d951310ca0eec1df818f047646c401f91b1007a01fc04080850242253203fd1b1007a12b41d883bf00fe061c04d407fa36200f403f8a110242283a508d1b100fe00f41b88a11024333446998d5d0c6e518c09082a6906f04a410180b70376578c633412999da04a405b9485036e20dc40e881f216622c463384ed0096578c9ff820112e6569c6b24837836e4b24055831118e504a605b8129103a20dca4281b71a4120dea7b8cf4825313b48598129106e032c1008c56906f02dc41b8c5799da25ce1c983972cad20de02d83bb077e0e4c11d941730d234cc6ae83110002003466886372bbd04a685984ed106e032c9ff820112e6))))) (q (q (q (ReplayFast.packedGroup 6 0x11ecc2687a702cd64ce3aa90fd0e521acac98c01b264964be01d80e3017d64b6105945cb2570cbc9295929855e008a3b9c7730f7d649e0db93e4b24b00cc0ef93c6b24712cc48550db89fe436ac90c60d0f2e16c2a5ad4b501551a3e267868f28a9647ea9b8f872bb63b220a9d13908a608f4121927702a606ca154c68705ed0a86015806a800b0aa400282a0b23b1dec9a5591b85960b3c6f159198a7e3df2891c7012245645e5ea840117ed1c5e38b87110af11a768f5891f0d39645638087110c89644e38b87030a816446a838382b21f643c5ac865716b9643e332865f1865643631786331fad128688384a10045642e1e083b305ad642618b94d8b20f084c0be5617805a585aa06d4672819537ea3394deb20b13b497395f0b207247c34f538380824e0a106c507041a53fac80c4f5240d63fe34084fb276163f63468cf4a427226490958fb89b657fa8ebc21f23ad63e60229443092d619e0dd9866b1ef0004971584198fe6102bc5c0332f15619e638881d19a5614e2689394addb0394c595565b0a6556a0b3c20309da040c0dc85f50f8231c4b76984d2aca1ebc42a8765087a1b0441782590f564ffc0b395d712415ffe17d802103690d161a2909e971333540e4919896eb33a440b889926992db65ba8b6d084e10845e64b6d96ea2e242128b6c96eb106c20f841716e92f0636c90ec97330e441ef83ca972f108c2088bc095d70ff492a4adf95be2e5c57085c317412b7e5cc8adf0b762baa5ccc5bd0b7e2e625e3c403083a10545e35121b0ce4484bff8bfeb1eb016c25b803f267e025c89596432f9d63ceaf994b127fd4e2e01f938ab18f138cc6358f180860c5c9f2890503e203f2c77c31329b163b69ff94b12acd63ae26e98e981c64a52c73c061181e46ec07f4cfb89b633ea957c4d9255d639601f84b700b60262915c2052455619e3d29866afe71f4cbf955ef89c657ba9e7c4df279d092e25a824aadc7098cb715711848e5c427ffc5fb1ffd335eb5f8cd6a623079c988515d89e64572894c609225151460869450a82715bca09552fae8254baa38c22d28e15ab607496aca6bb05649ae4cff80fe33fa6a7c0851a9d23de05188f692575f1c495556d89de55b2038c02900e1514e0149452a8ab1354a2a58e38ee6135a8a0d1412651638610f80ed2249589e39b8544a5cb0154074821f2c4e4e32134c56d008a14ec8ec911f04d24b92894c5672251637e10198dd89da012ca598b78b1b703cc0f680412601636627880a1216621f400793feacfb4c9c9e1522b8f8217d40dc8165245508d611a83fb2cf955362968825103e147c8bf88b12a995a4e1a082331a754c56b1b956109964c52973c8b125ce22ba8bac4af22ea5a4ac6bc039095e18ccb4558d58406291a8f4c02b23d1634e18b86bab1a31e5cb6093ceb19f039c15b4cf7859233dac48d89100d5633628394a927e5632e0f6804101750a66016916b11360a62c64c1a305f142f601590bd19d162ce27f98b2b18f0c5c34380bf09ae006c99c82f8b18b44dc35d58c38cee5194a1358c18e2e18fac5fc303054562f636e885324ed552633b9548b1770c8c8df44d389a61acac5cc2fd2cb962de38b87030a8962d687e960d25d562ce555868d0682007c26b80df2672474aa2ec4f328b94f3602d84b7279a471a9aec5d326b915f6316867708f6247c44c88810afa5f2a993c019264d62c61c883df230962be0ef8d20b14f0b2cac1587d803e006c04b5867a242619cbffc7d32ffd619e3e58bfcafff1f6462057f38f961f445fb57dda00e406c2938f4e97472e1c5d887cf17652e3e5d18b8f0cba2e9aad4d5a901995ebe27193e6ae9300f493c574583a2511ab0ac53b2c295b8603796af87ae4fca36ac6d50576627a9c5d637096e016c3858d6aa2b700bc9c5915b2f5d59fe0729292acaf04349fb560181c655f2af7c1eb0632010c06153cf8f2e4f3aaf1c5ed0ab6162c87388b52ad14f9e0f193e6ab63189c7be552983ba54a2aa8cf7d0bce1abc2da5527862e53f2036c02900d95496256918aa46f00fc8be84950e6e48daa8dc4fb0dce1b843db86f8aa270adc07c55118d0a134c02d95ff19f6144425254858ae658b2a34c04127c95166b3c86b2a6c701040f693e4a5cf212c8599168a5b713d402d84a72c86025a94ec03308f6027c2ae929ca55f14ecb1f529d90fa207466a52378d1e18fa8fac6ed23cd47c611985e4a3c713ecbf951c9817e006c9a550f98c164b6a85bc56f0ae2135427d87b70dd22d1c35b86dd0f2651a283cd23719e939362fd95a7116247ac48f97489ad758dc98d95fe8baf175cba24d6983924b226b2ca67016226626acc027015914c626f85309a770154b3f4d3981562094411917f21ce1a76973869c952714ec94e433b83da03bc88b415782ae0cec5498a8308062a12549c41508122a4a0a7c2ff010505360a6814f01b534d669a90730bda417269ac5ef0be64152695d07920ae17e48364d039162207c9ef4cfba88658da67ac4d929f133ce06e844f01b533b626f8797168d33960f693e699b307b407e4cd789f24aba66ac1c9014d14660e3940682ab14640aa811699a3012caf74ccd80fe34ba663c0312f893226b4a8d6098f3021418780312f8a32da62dc031061e527425e949a964f018427c84a68e37212c0cb4397808244240f68396815f) (q (ReplayFast.packedGroup 6 0xf04239847104ee2d844e787ed1391064603e841307c204ac03b83c108e2099c13b898500fa2d8409583e100ee0f04238827704ce09c413d941f0b625684af6819081170f840958077078211c413b941f13ce01f41f0812b00ee0f042388b61283e022a098c9110e7d022e13b8413138901f61f1930f07c204ac03b83c108e209c413b896680ef0f8c095807707c20b6203bc08b00ee04c403e812b261e19a41758967011a09dc07f470d80aa036237fc4db25d504c613895e680ef2d6c098807704f609dc884947a80ef04c4095941f08ee01dc3f987f90b6101de1f08131175a01f4095847713f2442437f941f14f22aec3fa818b14b22ab42de80770dc656245c746ff8262507c1f085eb15850f661ec870c82630f84af4807d14f204ac098847704e209dca0f896308ee09c413b827b12da44ec4b2858120e61f5c3e68ad282630f841c886ff078a46cc0c583e101160e4437f83c5236604c403e812b07c64ecc16c866905d602344b3c96712d619944ac46698cd2199c9da4669958e19a452f4131826207e2501c02105f5022e5ad808a93d317c42f68fc28ff309ecb9546639fa617d481942eb8cc62aa209acabd156e199452e408b96c21bfc2228ad080fb1bfc2228b61036e2b4409a812b04f611dc3fa87fb036e2eb45b0941f07c227a404584cf16ae507c09a812b04f611dc3fa81b70116133c1f08b61175a1fec4f486ff27665684888807d05d6588203ec27b08ee1fe43fd807d00ee642c63a408b87c2507c5b0812b175a04d413d84770ff61fd44f487f9036e1bfc50193b316862d242708c7f252a29640458c749687138c3594a0396c22eb417b869307c2507c5b0812b14f22eb409a827b08ee1fec3fa89e916861fe437f84452766280c4f695a117ce1b8c5de4be7836e132c88898cf01fa022c0468c74977b0f84a0f8b4313da4ecc17e839905f60a2c00f80e117ce06f40e58fc71fee2ef476d4be7807218dc153886111e6509c7db4bbd864618dc5de4a03a83e06dc27086070b7a16d463f8569252a277c0468077094927a60db9261155a47b49d993788b7b132cc434135836e1bfc2228b61283e0f842de89e92bda04d45619260826b2d8437f8445036e27a4af681350b7a2eb4a0f83e1261a16c45a189ed27ea016c9d9962114064f945a4cb4903ae072c7c54a038c6e280a5dad7111fd1280e5018bb50b06161460d4bb5982e161c6114a03836e16c4501828b07320bf401c82a710ca227c5e8905496933fd40de8fba96874ecc7be4a039686030a4f6c9ed1fa606f47cf49ed83ae072c7c149e993f216f62de95a0930f07740e58f2e930737040e38d7e92f3077c0e58e4e8bcb2d242c38b528b7b2d8453c86ff088a09dc23489ed227606dcaf6941f0b7a25ec2f289791306064489e84f50ed906460db89cd327606447d849838b0a104c4e587d720e517964e384f50bca15c489e898292f7132c26685e48b7b06dcaf685bd24f6545c3cf8b7d130d16f62de89df0e0a1c4c3ce897b130f271c4c1c41313e525ee4bc85bf139e104c501497992f2260c4c385830fa241ca2dec9e90b7a261c2dd897a93db06dca0f83e1158516f62de85bf13d91bfe1f086fe975b0f8422186ff8dfe4a625c7d6212b412df669a8d2a96bf019427b976496b704c4ad04b57ab4204d40614b43899e0bda597c1d3038e3e0a37fc6ff07492c3e0ef8d3693bb60d44ee4ad1abda5682561d5e90b612ab6267981893eb092cb4e49e993ea27a42e1897c95375f3c25284f70c8129863a387490ff919863c48787209119763308c110cba19a45ae407d80fa298253cc749088e4a62330cc11187619845b14a6184f6062a52cc08d213127e61f0818693bb396c0de8e6c91f723ec4ee8e39039639124eec1c3229923ee0ec8f328cc729643328aac8cb319645a1437583b23d6a1b1c17b097104ae1f083a50e061bfcad081312bd60f8c9d98b6102564a64223836305fa0dd4331992b0ca9198e84b83791536198c5f3840f1585198ec8789f88cb323ec32c86670cc62d7a47dc8fb0cba19845ad48fb96ae19a461a437587c20e9438183e327660dd41b982dd14c2024447d8c0d1866197461b48fb91f627743318c3a86c7111c1f083a50e060f8c9d9836306ea0d9c16e8091172229845c788fb0cc62eb2530d09109ee479a1b1d5a10262111c1f083a50e0657ac1f193b306c6195427b91e706de64aa1b1d09706de2984c22412b87c25684095813507c64ecc5b09881161e425c1b7836324525684147962094c329e432b866514c129e65da8a7908262df254dcad10822109c52a866515352b46597840f14ce19945684b2f97d6196c597590f8cbe2652587c2b9161d2d861f084412b420e9437f9299051e2d8284bd90f212e30da5b0c3e107221cbcb104b0f857a58822bfc0270afd29865308b0f084e2d82c9ec3110f1629eac9dc96d13ce160c4f95929805e46ba743c67723710ace1838e86855f0acc1579621826a5882c40c2b332515d262569880ad5f0394057567d81c654baa0ac02d09e250549c480a7104245ac40e90b3004e5aba993c17b2e914a2604d9327251259f2c7ad58b26e54b6e96d98f4afdb009cbf6538389c64e0ac9cc68d2a355936276964cb26f00ac1679906b26b159c27081f3258e14ecaa885af2e8e181c3b6879ab09b48bca2a416789da) (ReplayFast.packedGroup 6 0x147cb034d338612509c47788f92166209c8688001299534aea9a881f2c9934962e5831d0f4a1b8a68cc4ed22e9343626c938a9a130c549dd90dc99cf569c458881f00625332667c03f25b5145628885151536008a666c8b322d631b2657c34131cd32ae180949a994712e4aae4c89805a12c4afb4c85821a079c020921298f344dc35c4c7583ce51a262fc0e92a5d317634384e309ad315e85689a0988f0b4425a95848e372684109856102061c6c41542998962012c14c882d135130ee16895aa986f33cc11f4c358096585a619c2db1689308e0328653094d306e9208502982f0c5cb014c11895e24325f5c73317cf144c2a24bd78c4e4de25dec4e3062e64ba5d6c04b19d220a48684b8f864623bc47c917f001222a443c88b722ba0d5c3ea955a96c303c45b045a18f1654120c3c14b030d166e2d0859b0b5248c25b0c1f9222d2d6e26d8cfb0a6e57fa5abc4db008a022ca098974969b12e464c4b2b8d02184430b8b0d89f61ba49054add81425f42175c581049e1f341754ad18b46587a3d6c3e9229d1d5e3bd81a3182510d62239276836311d4aea8441036105be12a84350faa05bc3d6875710812aa605881fe937b144424848ad8ee6452c35c4719896a53ca38ac4eb2c791c1e28f95b08c8b13b42758e348723051469983912d0235721c9c67709e622b21c8cd3f1a2601fc25f8391137a01fc0a28d1301e60e5cb4a83132b0e336a1c8cd1300fe12fc52c8391311e311a1c8c07f0d26051468987190e2a1c1c07983130c8a1c943d080d307260e4431b8bd694b3344c1ca839314b20c4c5544a5995a2344c50d8d4f0cee2b745868a5919152c36a4e8d4e95bb051469780850d26344c66680f501a61c64383864515a718bc4fb4ad19912344a0a2d6f702892b1e859943a95871924a8e4a798ab617b49a74a1f8f164d3a387d0b519a10efe3db9208877b1dfc8f941459a260efc0a283b10e0e1d6cb4a83bd07620b74069870f143e19742568c78943f0ef41d882dd01a61c643838c61059e286c6a7863f142318bc5ac43bf9a260efc0768a10877f01841df94c1142301fc69f43bf877e018427c915f214105165088c8f00861c54383839507260e44c3b8c73143e286c18992ff1a9e0bcc6308cb319fe0d8453c8ce7024a333cbd5814494f3353c38a870707260e44c2e81458f420512092d43d2e92049250fc4dd0e2a1c1c1c880f326da4464a578d4f0f42351450f8cce9423323c984807e937b5a546514145861a020a069c0d314f228444de8d2481a7051417e80d3028a0c0c6a74a119422051253cca1b14f12aa6ac9943294f3353c4dec30d02890b7e03084f92ebd051616f89bd314605124dec2df137a051495c80e701da092467f4a5b81ce24120a2ca5b05be29e4645831305be051452d8a79191603c401d83950726564c05f4a7985be286c6a7989d1379051652d89bd05be05146458a1b313a353a378d0f1238105160a282df06260b7c1ca8393120a0d94179414594b634bc0a2870f05be1c6438383bd076229e48a7864305ba1bc418c863330891bc653c81450de129e64de82df0dde318494d8d4e94b726f40428a5b14f22b74b988c5f2bfa32ba53cc9bd010a19dca4e807f05be4c246474a5b937a61dc52d8c8f18f212b465b8031007e02141ca83930152209440e917f2166509c313917d099e46c402489a9063a0bea52dd87705be34cc52cc08500fe12fc64749e98be259624dec1451ac121fe19184f32b511d9e2589584801313ac33b88ef11521b1c47c887921660c8c8ae90d1019e0d5cade843500121704aeb876728d51d7e27586770d8e42cc191915d21a2033c1ab95bd0ebe10d400485c1091f575ca3542df828a34fc04286930de5051643f8ae71a9e5a541d883bd13d20b7c43f87190e0e123c0a2862f18ae18fc4ca41458e2a1c1c1c88c5d1a1a01fca818d09252602bc68c87a10f1605144de448f872a0e4c52c8c5d1a1a01fc072848f195529661d883bd05be1c6438383930722315c31f862f161a2c8459580b10816297a4f4d87710ff27a4647887f237d123e2478a4c93d32c1c4f496951a1a32ac6428c5d13f313b405b49e993d2353c58396951a1a32ac64284ed2a165bdc68449e98d261bac0428d0c93cf2c64ba08d2e939f009ca4d49cd937a10044e649cb904a121c8bf851f2ef21a7a4e2c43b028e21ea4bac63b281925ae25885be92cf3f244f48fc6890f00cc8b1848692c72d2c2c38b6484cf099c74148db956a2aec2c08acc8ea31d4446d8e571c8a06e47344915837e6352488c91122923cf2488c1bf03a23cb246fcea50c6e3a0a46dc8db228638ea46dc1d1037e38e23fcc03b01751fd607f8b1901f519a622284430e19179627697268b7f13b4c664585856e40322c1c5830b7e16142c08a5a8b072d345a9858314cd16fe2f28a5c887f080c04043d98076463a157c2132369099ec448fd2832313a48ba412b859e35da045c4db093501f625896aa80ef01dc03e82af2b4101f61f095e907c60f840958077078211c413b8b61011606444e683e1025601dc1e0847104ee2d844e5807d07c204ac03b83c108e209dc5b0826713190bae3af85bf087e236a133c3e1025601dc1e0847104ee09ec5b089c716c204ac1f08077078211cc238824704ee099c2c389750f920f6448a88df0c0216fc1f0812b00ee))) (q (ReplayFast.packedGroup 6 0x345acb4c9a532cf31c44575965895a54b2cb1c0392cdd6586ba78307171d657e38a87890bf25642c8ed91d05f14cce99992f2b29718bc165994ab2bb156c2f6858cb2b70b2c9905959895a345a936c4e1325e13f42b3926d244d655e3438c78b2ab60b4964406fb09639a2036c02b116222bc459889922d6120c240806f052a01b2ca9c04132a307cca1b471b83861c6a02ed41900b94cf62b3933c9acb11741ac4b139aca2c4ac29c31719d955468c5853b03e64b1cc299550b29f53bc7e457f7862e3df428f84e30bce1aec0db97f6b29b52a4a77528d83be4a32bcfc78b0d3623d4bcf594b8d3e001420c8358b2931c142bc5947af0a469e22e91a684a70bfc1295945821a0114011594383c257b2b7ec68705f50e3e074870c871b0e341c78808abb337b48628ef4a63b20ecb7e45b78f2e137caec82fd2f6216dc5ebc4d517ad47d698e917c8dbf1bb436f84f723e9650610984f103924ff2341c6832762644ac9fc30115ad494639b9250909b1574426593b83e653642b69842b21f147cab05903895e5e12c71d00b056e3bb2c21c10d008206bca288243256e4cdaa58d4b132595296356984304854a2ea529818a4ef1ddc4ae9138857b442cb3142b985720af401147c3a4ee638c3e1490787aa4a2c48358d5896a142ac68c4d909fa1802b13c5672c4d24768bd81bb123945ee8bd8f86a76b4ed440358cf80c2303c27c831d158612aac66c4b71931628e25a9182b12719dc5c78698b11317ec81e424f83aa093a4b5c02d12d5395e2838e57194960c6c188f72a4730edc91c58879fda05947b957bd9b8a38446eb99051b351c8e0e781bd1e69151e3ca854687730ee4bde41718e4605c2b6dc3072b55443ea31910f2db51f863b587290fc15f463f997d0b10318cc803585da7661aca9e3c033278d61161ef93b2810f0bfc043583f8562598aaefc0352bbd48560dd921482ef042c0bb49f588fa27d254dc05b15352e5e20e8b96add300cc241439780825ba2057c0af072d42d628b90b4984713dc611583b803651caa3ac1bb28e948d627b9234a22b00b488a4069800201a2a88c4cf2a2142de26690b6abbf0c2caef439f80720e7aa2ac4cf28a960d626f98d0aaa31364aa8418383a2060ab1cc0292c716066275985e8493091c124461f8c3e60fa2afc4ef0abd485e0159216ada3075cb68446385fe118ac08c2b701f95f5e1098f86aabb1104aae4e3f9c7e07640e18e509c7f3cb40e38e3ead9300c4539447583ce07a423a95d508825b22be8c36f08ed5ef61e28472af57117422f8fc0aef3037413580e0a2170ed4885540186160bfc739424f84164ff20e2c1c52802093c99d57658e760eaabafc20124c55cae2fd92e6ae1700b439f56d780220a7ab55c6272cdd5a762769695806618ccb3756318582057c0494c9b8a4e326a888c1c3006e444231ec7310c794cd60198305266a02a290ac011001a42bc859963096eb13f490a497589b625d239fc2cf09662dd20bbc17700c505c60a483db02e21cfab40d7113125589e01f84cd0ade45f4b138494953b5c2c2008419153929ae535983b14dd48de2679236acef0764690476f8ada62aa300c5670a7214cc925416d8c021dbc0b6566983ae6082b26c881116158c610195d0ac4313a4beb4e3b9c76074c0eb81cf1c89587ea9092e0ac2f5ef48185607849657de4fa9030aa5b484c26d84969407280c0d94d17a402427428f86271a2e163a87ac4ff068201727a1c30910fe0c8c00090f480130024ba54e3b9e8638ec0ee8e688f431dc43d0411187660ed41d883b9076e54b202bc057022147c62b984fd23e157a680f8f11218a3822af3c5130a814a2e0a3843310f50fae357928a831316a4449407b87d6052c03d8188a51300f4944436787ca0d9c239427184e24812ae6c3e506ce11c2ad8d6770d69564e2b385b2918326fc05547458e5e12aa2a7c72d0f590ebe3a283af1182153a02ec05d01c127163a182ad1389561e01c8ca4aabb0f7423942bb8dba0aec37151f5a3ea1902a97c0312cd1492ea20924aaa57136cc7c551789b61252973c4ed25ce1422a81c5fd3021538e22d81d32b9952ce31b89a2a8ff4f64ab4547b8ad61db42da546b8ad616d2115c22b050529ce2768a72a81b1dfcc8153f5984e30a43ec8bf2a62f1364aff85330a7258dc02d84b7007e13442b584a3262e1c2c38e53b58d9e20029bfd0fd2c1a2bfa997cd030a114c3e859867710fa003c8685303a49a5b5a251c74d0e96128a96dd6312d0d30c625a8c5a985f30bc61887d917f14a6e37594fca5331c4c380877b265d490692685330d165422356c3b70766090a350c6a10d5a135a914c2cb132d484ea3398fea4170c341ce8035284e4c0c09351df913a439c44f917f03ba1e2c2c791b5898a1a5a8b1c4b1229f00b4a3f514d851e0ce4b015149862e1a1c27f83412c060bdc00f80e1267231728a1c735075144f6164802b17594446081855d0a4e4dcc44b889d215e20f4873952a946b12d451a50f189c601040f395af1e6603f2864c76d23bd030e27080c2a16b17649bf50ada1920bd2222c4450485428622e8f8b85fe0d5a7c1c7a7255a1b3426286490b8a152cbe74f3d89da032ca5895f0910347ac44094e30b193cce18c918e9caf0004a594e39a1ce22d4a774d7789ba4e2a6aec4ed2e3134de2b3962c9a6b) (q (ReplayFast.packedGroup 6 0x128c9288511184600fc23c817b31ca0b641db952d0aad1ee625b933f25aa308c8604467adee1bac34084f702ba244a0a6c05519e60edc0a682d9260d0cd619a87b908ce6442d2cc33508ca0e02be4c8b123d65f22d2bc1c7349d69560ef9a4eb4a71a0427d90b709ad2a4e0bd92c70a7607bc549984502794f0616a98452782022ad28c4db07561cec31d8a42a63b0e74b3b95df263a2082d27c633278d20f6045853f10790e7e1ce839eb49b44446c451f786822254555927f23ed692e26f856d21b56926293839d2daf5b5c0935a479d863bac8888eb298f3138c18b8c7903c6030263cc4e318f1480e0ee845d0f12480ca8fd51f33055b3e2fb96ceb48b20740555a438396394ad20c88110ad68fe26f83ab0e761e642da55598c9249de27f868106821b9c37086e924ee5564229892c92ef1a0426f94f9252e2ef418b8ed71d8e08f47828ced040a0bfc4bb50d3a1a6118ad1ec03b347a4f92ce1c1f12ef7137c18b99c327c925debbd847712ee2b6c18b80fab47b0c5c01d947319da459cbbd8adaafaf082cbeb5a3b83b2071c7975a399ec6417401882cb03b268e221ac4d1086a1b8aae9c39d2ba568e60569a37a1e63592c4dcd4331351d8e3b192eab287087cca1557fab822b5c7e748ff83be55fa116c22d11fd68d645399f68ec71db4a6b4529858e0d3c41a8429085e22143b183f88a47148c29488e8b4673c149aa8ed6b463305c00d93e4b45f17bc74b59f789fe080406a99f70b95650682b99411f4d68b666a94cd1f0d68ae0f19350b45312b42495a1789b61a049a386b70d761ba4d0b5a278dd2265ad12c6270dfd22ee23088ba8b0f17f47ee45818b0e160452882751615688e9e58deab29359e430fc7170af21c143214079807a01e4046861f00451f9638b84d68ed71dac3f2879cb1ff0434011576b8c66118a41ec4db31fe484ccbf856f2ed507163b699490f3902569b9889d21ce20f444b90af0a4e00dc04a81c51e0a4fe47635a218c660b3c8a75a1fa88a135ac18d83120815deeb18977b1f856876b3c9146b4370b3c1658ddeb4331cccd0bc76d0f39146e011851b022d68562938e42b42747acb0c412b859204aaa36c02d28da120ad08c1df1b59683eaf98e16b41b36fc0e48982b4170c244604cf183b233c2cd4c2472aee116c10099a906a5506e29e941ab41303fcc595a078f9218529bbc4df0dd24ddabe4c5ed2f915dfe2bb938c8d0b1574bbf45718d0a15c2d02c3411619680e4ae8e9ab4035a8471859ffa18a38b2c38cd85218a38d269dd87105de34eaa91c21f2a4552ee26d87970c1a5b0453094bb0d7167f60188caab3f71904c275165a2ca3a62afad5b32be9036618a80ed2d2e613c196801f01ba0364b3a821f214567e603395e8936f10644db59f78f4a5202cfad0710bda41da295c0331955143e287852ab3e317eccf841298f1604a48dc59f3867a08a41c759f183aa5a0a84ac56102ea425496259ef8f261aca426c205109967b68b794eeb3d717cc53959e983be6082586c6811619679e180803133cb17e453959e380620c04539590f8c4e643acf0cd031951677e184949ab26364c4a1b5049a0923c62ceec55b0bda5644ab459db83ba3ad2cecc1e301e6445acebd9b7201564e63499938b3ab4a5c0f88db927c63712ce9d5731de13bbe31996a08b0b161477743bfb2fe0eface8c3ab1609673e27d91e50d1a64729a8d44b00360c6434393512391673648f90a4933b0c343c5839d133a4b4c4d559cb87e60aa2ce4c7391ef95bb626e96ecb38f659ca7759c58076038c271923cb387006ccab59c18be64ba2cdfd19f0bea22dc285598991326622c62c3170d0e60ecc624c79862e1a1cc1d8c78b37b0c344d159bba33e56b2cdcc02b04060b3c0be59b7859656b2cdad1eb123e17a2cd9c18d152d66c60209981a7ca07b4cc059af8bda3c3acd6d3d51de966ae15b8ee8b0ff0adc6ca578f8f165e3cb8245718ae2135a5dbc4fd30fd0d2e1a58bb6b3530c744b95049856e41222f4c5e90e0e61ba8edc02d2d4146d62b988a48bd31e2c8da91da8793138c26e904884770f241e2823b0bd1669e2b399a589fe4792cd1c4ff33431364903599f9cba4764725599d8ada4372757c5ff0bea3abaccdc1651d714dde3409376b33358c4c93825ab32f3be49158ec4b2031384c80599589c250e46d059939bda50cc80359919032485ac8ac5f520ed58c622d845f20455736270856709fa135aad2c6692b994ba6ad291e8a11b17fc2fa908c8d3b0c343c581d70d390f761ee83a2a44f0c3491343ebb22a0faa913c78b0bf6569c45891eb123e4ba28eec03b01c6015491391dd063a08041aa963104b123c6478998f861a5d328edc78b23b5663628f96fa8d2b13ec34a8beea5e33df4c8c92f0b317513474059898906661e31390d6b30b0804b8e550383ae540abfbc6872fed435e271868721ad5d7e2fd84612b4e22e442d975f04b5660e17f839d0f1210ba867c77f219d660607e9472a61b0e5c986924ea933028ca4c5375895e4dd2cbfc4fb288165f601984af293565ee18a8cecb2f30804aaf59778bf25a0acbac4fb23c9611e45795689ff33ffc7fc5521aaf2611a23fd52108fd4d4689b87010e224d42cb9c55b183565c637691e2ae775ceca79596f864653facb6c5f321424674284458b8a4e162acb5c3070f16) (ReplayFast.packedGroup 6 0x4acca268063011e1dbc4ae93170ad608f456a868109c64acc98b895d00761dbc2ac944d00b6235425692bf0a96401c2e3820308b60bfc18b947327ca33b48b38ada8b8f3e84cdb85c7114e21ba46ac68109c64acc98b895d00761dbc276855911aa2e441018cfd116222bc42590b3295a002cc93819699fb142c2fa903e97233e84cdf99b691ab1a0427192b3262e25743b7944d20163e340de88d51146614c8114ad589da3f047ea82cb05fe5f5ca49831d062e4d2c1548ad5051e454c92e48d38bf64b9c7ce408f80c63ac40478693010a27b44698f9d2e5640f25a3da8f032d235645c885b115e082c2fa8c7104b6116c7c648d380c63ac40478693010a27b4276868109c64acc2ac944d00b64fe45a384ad257e152c469904720160b2cad6919d2b4d234e2e388d511a6467c45a99b72ad240225a3ceb1289a018c349808513da023c2718681256600ec27b8b468b8f13b410585f50b8d2d1e27193f92e22142c45b88af1172467c85988a710b6675c276855904162b242e5831d0f4a5204374999893db00ec4f68b46811f00ec3498085011e3f444f6c4f72a59023e0478f87168e3f4c4f68fd518e2611a5a3c68109c64acca26805b2bfe12dc2899a5b257d023e34084e325665134349808509ee4fe42bb85752a6e3f4c67e8fc11faa0bfc165808f2ad212b445b8839233e193c6b2871d1fb61e4c18b8b46811f51347e082cb05fe00ecca38fdb0dd20c5ca398b91011e2c42a9bd637096e128ca224eb180c668dc75895370ede6a34d0056ef89d217d4af996ef095a152c95f5a0180663e1c9ba88a1104e6192a9bceb12a6e68dc27b8063284212bc319803934023892758c4f7346e5084d4a9537346e1dbc26f80631d626a1c76298631df13ac676a8f872bfe58dca178031038e147c313931d1d616a56a9b9a3708ce38a2d49c4ad3523308c8615a8f801652b2a9bcd19346e2574a9b5a7b80164ff2a9bda372a6e69ecd43952f103a6a3c0dd8c71207d6a3e3b78f9cb50f119cd1b5a7bb46e2574d3d52418a724902d3dda372a6e1dbcd3d8467037a3942d3dc76f08ce394474282030bea31c442a97092d9e39cccbd8e8aaa6f68dc27b942134f668dc3b780631f0e3f447f59537285e15848ad8f40b4f768dc03184671cc568ded3d9a87346e6a3631984af03a64512d45c033299a6a26410889b26e968ded1b8e2cb50f68dc0318ed89ddf00e47775a8580726962d3dda7b346e1a4c0429a711de969eed1b8ef500c669ead1bcd19346d69fe7519a79807218cc25796a0b4ef00f4c7f5a37b4f268dcd3b903cb46f68dc27685fb34fe6a0e0ea9a8180625a0ad3fc693010a69e4d3eda711d0169e6d3c8063207a69ee349808534e969e6d1b806334f213b401894e9095a13dc0ea80a7103a517c349808534ea40fad3cc693010a018cd3a8e80b46f3464d1b80631fa269de349808534e313dc01f952d896e128ca965a3780c669dc01c9a3734e169de0318693010a3f44d3ac4f700b61a0426d803f2bfe58dc25b93b10c764afc2518513288a151488389df0aae07ec1db93c2b4e339a49ba9157a2ae54bad2fc0391cd66966257958bab164dd2d1bcb1b1ccd649635695d4ac3f0e740e78a84a65b082cd1e52ab80024cb21d8c3b508e1018e9c2806287033ad49018ef886ff4b84464858a848b149cb0f406380c61dbc1c084f7048a3a34c2a830b202241747d38031038e1174165926f01590916122806387023c041c083b12556018c74690310616404482e82cb346e2b5a031c349072213dc34086eb02ba03d419783153256479c8779a6127320dfcd2c927f0ca6088c01091592162018a955c3810dd2697c7469a750066016c319830b34e200f40bd9925095a308c8fe809920aa591c16082d9090e42a423683df0a3e003409e994104ea4aaac92c30b0c664f2cc929012b4eb0ec41c09030b4e34154d32d2ed1ec5695e7148e311c6e59ae01c8e3f8c6612bcb359620870338fc1c0876f07626994d3a8ef5095e4f2c1859a571d8538fe1c09a750ede0ec468c8e3eb0ab011c86e4e3f9d022574a00903f1c7e07bcc2a803114e617cc8225855808e4f3a71fd8551c7e02a4d38881cb4eb0e04122c95d0ede13dc1229a60b4e331c47ce4647844e018a122c6eb26ee18343cb846f048a201c1db872b0eb5091607a86eb26ee18343cb846f066a201c122872b0c8e4bead34c31d3395622e18e820115910e06d3283b131160e04d389a68b4e718cc0e39144b4d30ec4d32988b1dea0e06d358381280240f401880a9103a3e7480381df18e246fccf3903f063a2c365869044870303d41c09a68b1176994c459a6b34e32c6c7865a5586166952d37c1df2d0569b60ec97ac963700cc0ef80a71042226c58d5a6b861649e6276997c9caf00f40bd92792c8a080428f8e56b11769941d89a6b28023bd481e988b1212401ccf39044b117622c40f88b12ad240fad35da5f1dea69a6018903d208a0c2ccf25a67a16a12aad32c3b134c73a0468c8e2cb4c31bac18a992b2272479ad2fc0f5070169763248670870311bc375832f062a0e02b6bc6332ce5244e1ce81d92dad0ec61d88467a62e62aa1d8c4db08ce12dc02d95ff2c6e4afc611863b0a221514489817b07620b64c725a5b9846644689590c1b1ca0b641db85569227136cb1b95ff096e016c95f863909ee)))) (q (q (ReplayFast.packedGroup 6 0x43144f6417f88ce08d4031891d02fe0154d3b828b06024f7c4128865218d05fe23380c9123a08d4047806327be2094432817f2ed63d920bfd0c513da4314b49817e93db4f7c4118859104a467c18085f1059666a248ec08f00c6171e862901088cf023c7464235846a032448e85c7048e023c03184ff060227b423390332afe2e441658825206a467cb6f9a052075119ebd98466972316e401e83010062091c0ea9a2d2d3617c4412881d104614b443290af10b2147cc7d8f9b250e51d41658011285527b611a891d060200c406485c7048e023c0318751015a207441190af21ce27b45c890312e8269c24f6c9ed1e512e46064824700c6023c27f8d4b08ce40d24f6d3550a3e63ec7cd87c11ead24760648247011e018c86284ff1a26119c80245c7811e3ac211ac0c9048e018c04784ff1916119c73f40c9811e018c02a90c50192692c4ae85c7046a3f0c73283011fc20b2c48e8f3f007a27b414580230216338cb8e491d9f0e43147e18301330a4b12064c08f00c6015406485c7123a0c049e98fdf059618cc9768f3f13da00441459a771f0e2c36cbc971c93db18cc854491da7a639922e3c063011e13fc9e98cff08ce3f3a064d0c527a63f0a047c063177a018c06485c7011e27b401890c5172200c42578633048e4514b50891d037625747ca49ed8b8e023c03182470d26021427f846713da4f7c40f88b1104a467c18091bf05960c74ab396df161a40fa233da7108cd27b63498085218a13fc4f69a71200d27b61238693010a119c803408f811e171c01889ed17236a249ef4af7986e036a56ac4ad29dd27b603190c527a63f12047c693010a018c04793d534e23f42047c5c700c6023c27f91bf063a303c0748693010a3f44233c68127624c5cd3a408f811e018c86293d31f8e119c7e0408f8b8e032403189ed0af61a4c04290c5237e0c7460780e934ea023a4f6c57b006243149e880e91f0e68b4047917b12ce157441184db2bfe439c96845c793da171c56a895d15c23a6256ac5c713da018c0648ae10c6612bcb8f889f101e2b541659a7f2ab219b256ac89b1166225c4538055218a2b52570c5fb31ad2b5672796ef1cf1171e349808534fa27b403180c90b8e2b54c5593171d012b561238693010a69d474145c78b8e15ec1238693010a69d42fd80551ca23a142ae81bf09d2559cbaf88af2e3a2aac74588a70dd267da2e3d0c509fe1a042e38e7293db018c4f693d51ccd27b603189ed00724f4c67e8e6a93db431427f868127a6398c2e3c4db2bfe12dc9d898cd1846144cc884235a7a6018a064c0632d2608d406480633496171a4bbd3df10462164b8e82012aed171e01c8633095e4dd4450889b104e22cc2e393cb2d42460c75145c7895e4314bb894cd095e4314b8d423580c65a4c0648063218a13fc3408b91349608d416585c7122b0c04a7145c7b49608d41658e831d0a55a4cdd88b6846b402c8048e7309d217d4d4140c980c6692c27f868117225a4ca9190c5011e032401c84af26ea228444d8827116664fcca78fc68193697c734408f9fa63f047318fd500f35a149ef4063811e01e43b780c9289a018c4bb8ee680c7018c04780790ede171c064895d046a08f4101944d347a1ef617f9010846b257411e944d1d8e3e3c7d582ff265903262e38079011e03244ae876f046a3a322e7c4f705ab65ecd3040c980f20b544ae80c885ab01e43b7808f00c63e12064c08f05aa032477942d580f21dbc04780c91f3639fc81a830b18e26912064c0790ede137c02d80632bfe12dca178533257e07d44ef90d280f3023c82a808f00c601e490889ed05aa01e434080c909c64accc3b803b289a171c047805b1e02350c7d3901104060b2c17f87bd095a4afc61185d90b9e430c48a85fd20ba0c5c85b4915840624540588ae08f7b5c7c8458897001a004485990af2ba10b5603c86810192138c95989ed08fa171c03199490c2208f43199681323e2bda03cc5c7011e032427193f90d024acc2ac944d13da13dc031863300f105fe3198f6715aa405203cc1d708fa184482b96811e024044105837f24363d8c42a95af03ce0434a2f8079156d0326047905502fe27b42e3808f1dde075401984f700b61a0431982351e024f848a294cd095a207495f8c23094634fc7d38f63216642bc2aa8203242a00f4aa2935f0016404406486eb063a1b8c3de83cb22b2463211ad0571e02619c7d3417f811e41542e381d713da18cc8b3808f09ee016c77793e1228a12b495f8c23094634fc7b18555007a69dc145823526be0f2c808817f05aa02628b3c08f1e02171c047916703aa3a328b3c9ed0c6600e42e3808f09ee3bbca669145103a12b4a2f90569ddf023c74649ed811e3bbcc3b89ed20613bbe0478eef2062136caff805b096e4afc28884f7094658dc03181fb21a644acb7b8974a1a713dc25b84a300b64afc26d96370c7257fc01f8063267e639407d93c106d20dccb7b929b02ae1dc49284eef811e3ac634084f720622e4602d84db30d254dc9d84ad5a1a64b822e3c0631fba023e0318eb1289a023c2e38b9112ba3bbc56a915380724dd416599bb113d3bbe0c88edc99fb18cc25784e92cdd2e46031808f0b8e3b64c6b85fb1e192b562578eef1dd9235642b8855109642ccaa345c789da45d4047ceb1011e1a4c04289ed1de9023e3408eb109c6) (q (ReplayFast.packedGroup 6 0x510c9bb8e771d4258842f988b7115e467c40788a706aa0c7414a8c0e846b018c02483f10ce23ac434980850d4e137c86d812b05b6156403084e91ce63ca474596210be622dc457919f101e229cb6f83552d1e398c18e82349e531ba425c8b449d63064433845cf8b72173a6a5d1a72c4119c61f89a0300910fc61f884b50ce10fc625a804907e2257418591ad139d322e64c90db00c22d3685a92628ce313a418589ce87e30c2c25a804914f20b3c01591c127362094410800d10ca203c8b5829f146a057c1cc804900c61a4c04282db2d7e018426f92773166498c324865301fe09ac8c283f10ce129e64ae85ce8d4f13dc34086eb02ba1dbc26f806130f20cdc1a190db2326193c90794810ad24edc9c884530c7608fc0ac8b4c84cf45bc6b4404980c601241338e0486871bac27b8a7884cf57f4353826709d2171c024901b0d4e099c64584b500923c3437585b909ee1a0403083372326483ca4082010f4a0d0c9d88559176a198e27491550a090d0e27480310cc60d0a645c4b5114713a4b4a4267abfa1a9c024826720da3c342edc063195d099e58a906d1e1a12d437584f70d02018419b91932d46483ca4082330bb64ec47e9904d04ce5e944514b15859e12d4319830b229d29e619b90db241e176ca4040498d4e018c0248b1514f203e416d8d951bc20b2ccf389970dd238325c6d9fd1bc129e658a86a7006213dc349808500c61a04375815d171a322c2f68d4b0496136cb6482fd0d6e53f4d0f877f300629e26a5c5ed1a95322e3758c8b1c0e3ac427686810062092c26d90cb1ddf36fc0e4968299171bac6458d4b1d6317e48f18e0c9a9700c42768342991769ac27b8693010a2c346f84b8d962a01240318d94962b01243538063162a03e4afe82cf00c60b6c5c685f9344e3c525c6c4671dd12c56afe86a700922c545c685f90dd666bc8f18f14971b3bd426d84f70d021bac0ae80310d2602145c68cd501520bf49ad9a1f1d912e3626d84f70d021bac0ae82cf096a1a4c04288211046207c8b590e7116231b4282800d09762e3417e929b26b61dfcd0f96c31d912e3637580310d0242a431386b30efe2cae0ef934e962b12d4d2a86a68863207ca9740498d4e018c5958049086201e46f044318ab617b4274806100620d248af8c8b11a2207ca6680ea80932cac2f684e90d4e00c403186bf0b8e12d4167808f00921414026804f05b622c4459881f22d6335451a8341018a303c90780ff04da09ac10f8b151666337467083d508612cae353806316562e3416d8d4b063a46fc6f04d4b971a352c607920f31ce03fc130821f1bca609c6e182cb0dd207245314d4b995e379416591bf063a303c90780ff04da098410f8a5d0392370a5c6d6bf00c213dc34086eb066e464c90782011a9637542fd8b8c9a97018419b920f09ee1baca40919300621a04b5185db046617749d89a2d1932208440f84ad113622c4b8f97851bed2e360188693010a3754a6681d5103a208441190af113621649ba825b1be2136c9d88559269e1dfc20386b325e6687c6e14b2b8d4e018c59585fb0bf22e341a082cf096a303c90798e701fe080410f8fb31a4b072447bc55d11ed338e31993cb1a9645125c6c06109ee1a043758337232652049078d251fd65a8c2ed93b11fb52cae16786a709ee018c3408b2b05b62e349d88ce308ce0d0403098e726d24e5cab58a5d1a9707247ca4b8d86820b3c607920f31ce03fc1368261043e29740e498d71f412cae16784b5006213dc34086eb1656136c9d8855903be0c2c9a7939b0efe0034a1686b296570cdc030915f23260b3c25a806309722cac59f836906162e32692c4b534a933f60ef91448d4f1a9c74c4c8b80c21bac19b915f33ee483a61bc5fb1ccd1a9e3738c3709ee018c34082cf19160b6c67e85ed0d4e4ec4671834100c213dc9b493972ad629740e58e548b8b152c2e246a78dce12d467e94ef115e229c45b880f005669642ad85ed09d216e40318c3719160b6c16780612d1e1ba47458d25068208d6374806109ee1a04607920f2ad608d4100826b0d4e172c59987cf16a5349607f8613132533f661b80630dce322c6578e9a99c703fc89289930ba21842645c4f70d021bac19b8049241e1b8c64584b91932177474d4c8ba762176c74d4c378dce2e46afe8e2c961b136c34086eb02ba479c18a992b274e687c93f49ed89da42cc4538d25159124760e58c708dcf018c6be45c7896a67f2233d3df22de63521a1c30b22e50b1622a8352852b03fc11ac5b909fe037484f956b040208a413585cb0f862ccc37387d334b901262ad85ed09d20cdc375808f096a0124a77915f213e68d4457417fa22a35a2084c2130bda6372064c4b108f600ac02580a10bda53bcc6e88b1116601b410a8217113245aca76848319d2148416682c5052a0422047cc6d096a6532031c063177a05fc4ae808f20ae119c064891d046a018c0bf808f27be2074857882510ca0c04d2590c7002258a47d3423588ce05fc03198ab262e2574d2580c9011e43147cd9035200a06ec102803106020b2c0568825103a467c43290af2dbe22f481d801126264dda0a6c055218a13fc1a1814d15ed05fe0479055046a119c0648063011e05fc2e393df104a467c4f681d506020b2c9af96df00222c34d02905c961b2c347d549ed88ce0324031808f0b8e) (ReplayFast.packedGroup 6 0x686c1f880f900620c2c0ad8c6118c637ec6ef8d931b7a683466a8959104a20740fe919f123a01146b28dfd1c06484c41e86e90c9e0d0a0adc03102b635146a38f0320263ea428c81c7103a20844ac8c7122d607f482f8ce9008a65920adc30b0d0213dc9d8855909b600c40ef80a912b22094410882303fa467c8b590e7008a40446b283bd25d6147c2c784970efe12b40ad8ce91e150ef601880a9103a42bc41288651312189c35790a9000a2664008840d03363e9a1a1c4db0ec61aca14ac50d00c6052416d804934360fc407c84db00624fe414a8dfb1bbe37f4180899701521ba44118e0321ce67a214ac50d0d0213dc031814905b60124d0d83f101f24ec42ba857709b600c418582951a8a351c7819013132e1ba48328d6510e221cc40f916b015a33a40ec84ad31f23d9214ac14900c60fc416d80f90092686c18589890a1a1a0427b93b103be25640d1898d052a1ba435489990f12101c9389022852b018c07c868109ee4ec40d1898d061600c4054882122d620948cf804909b64fe40ae85cf052a07841de8353131e0c741a18434877b1004203898b25a626621a1d7eb227e0ef214ac4db27f20a542568d3f0685173e6898ee7068612b467443f18a1a018c0a482db0092686c18583f11bf618c4024803100c636f40e480ad1046216440e90af104a21948cf8ddf00c2136c2ed8dfd0b9e19c4c5992631b9e0044100826b04c20a7c979840114ad18c6031804902920c2c1f88ddf09ee294c2e443f180920fc482a462989ee483ca4082290f850fc6286806302920b6c0249a1b006202a4412919f09b6436c03084f70092077c3148d6507e21ba4a7191bf24e23f9c18e920f26d24ce452a8a51080e1aa453343f183be136c03084f700c662cc1f880fe8c53012480845c980c2303c9cb80fe8a1b0674024903087e343dc531831d26d1052602481491d190ef626d850c829301240318df9061601240ce803109ee1a04375815d06920e440a4903109b6432c1f884ad20aa3e9c0e4855d19aa208c8739213077905260ce804902920b3c01880a9103a42cc81883f1095a1724314905f13423c0a314c6eb06920e441a180310152208c87386812d3607241de862721520034ca08f00877b136c1de45c98dd60d241c8834300923e9a1dec6b3077a124a1f8c4db006202a4410916b059e1bac86f800d301a42a21a1c4db09ee1a040ae9a1f27621acc24b8493002e1ccc253864f27250a5601880a91046439c410916b059e33a486f80731e063b5cd19800d02ca147c8549a251d6d052627b86810dd6012403083372326483ca4082010f4a05242568c990a9617741a190332afe236414a4343a16a4ec214ad0331f9e0a5481a414980920fc437584f7066e52049078453040261e432780612326457c1678d25029240cc26d834287e31bac27b83372902483c229820130f2193c030919322be0fc40a4450db43e67bc9c94149859e00c40548825103a20844118865114e45ac42c90e72c66437c00690a90c4e18c4314814887e30cdc90783430466136c7cd41498f4a1a04375815d06920e44b65814909b64ec43e1935b0d661e4c1b4939303f6298a0a4d0331a623f3c81a85f126aa05242ad850d0b910b560309192833b0124031819d07e213dc16a8e7505fe35ec2599a208c4b18cc8a743f180c60fc4024819d0c4a377c1809a1b0c661dbc6de847d09ee688c9ef90a9095a2074006895d216637f486e93871b2601845a68c988c4b1dbc6de8c610d4e364c0e39865103a25746388dfc833b00e402480630c4a35ec7478633269a0b3c2598897114242bc40d86e719d238ac03083411556427cc7380ff0402087c8a7946d2d36394c17e800b33960672373c04900c618946bd934d113a439c44b90af113e219425982cf0c663a3c01c86e70e7e38aa373c03900c20cdc8c9909f1cca08048a7946d001a002c15295551ca608cc74881d708465862338c06106822aac84f80ff0402087caa28dbc8c4b018c02483f11bf6018c31989f519f9173e2f899a88a9b1e24b68845f040261cc21543f1a2ae4d3214ac55b0be217220a4c55b0be258642e482590292153445f878311d108d616489968257082c0e996ce8093012409586e6809301240958063046a0fc42e789f5095a00c43b7830b0152207414a918b2d7236546388dbe8b9f08d4256804909be322a1f8c063009204ac4ae8e06846b01240958063046a0fc4312895d0b9d18962748b8c8b9f3794cf08d9887e329e402442d592ba0b5214acd91217e36ea11ac0490ede04ac26f8693010a018cb5f90db0d4e25742ac856b0ad208d414a84e90d260214cfe8ddd28864ddc96390231b4a17cc67842958092018c34980850d4e04ac3b7895d09be436c2ac856b0ad2228c11ad6bf0d2602146f28dc3237e4f2c18e8df1241e510c10092c722b636ba095c4b50ce213a4024876f07e200ac0318eb1046a173c09582950c4a31ecc838c828c4b13a43b7802b0d2602143128aff0be639dc9748e5f809638b22e7c6710b9e012257fce37320e397a312d3770c7618e492698aa852b38a4c838e50846b3ac411a804909be436c2b4856b00c61a4c04286a72d7e13dc34082fd2802510c96d938f0b32193c57f801b0c4908d6031804907e219c4b5f8693010a1a9c26f90db0ad615a409582db0ab201842748681046a))) (q (ReplayFast.packedGroup 6 0x12b425184a70c9e1b4438e90d70e621ae21c0c02b0c3e0e04779461f809613c4674882901990e0677383438c660bfc8a7415d80c60124271868101fa0c5cc1d98c90181025602483490722138c27b831925361db49ad93a107020254586861e812b01241a4839106860e0409a959509c60c649ad929b0e6213dc34086eb02ba4e849c9944503c60a6432786e10dba1f8404a804b063a1cfc27880cd105a45ac42984ad094e005ca25835f0cb9214e02590de812b04d402484e31de63c0c75b8ed70966025239fc02b1e0a1cfc81a41358d0201243498085026a1f04126806309c64e84b36883d8ad6138c18b991d2392006c07e81f127c91f0627193a109ee257434086eb06324a6c0ae8ced271e193cc5e47938bf65aa23b7c4ad189d1dae6d28dcb0f8236e23b3c16500965d12374cf7702ca3fca338cbe7240118a60ee837e8703138c34084fb09ae65fc375831902ba0e0221ac02b0ecd053ebe494ee819304240644135849a012427193a1029e15bc21a84f70d260214031813500860c5ca3993e5342e03f413a82612f3225d209ac063086a012416d813509720c5c1258de105fe19c2152c5fb2d15053e0248435049a1ba41528043026a138c9d084f700c61a0418b947327ca6474286934701fa09d41398261003e0eac6f082ff0c52145c2bc876d0ef6053a314c4f7095618a456f8e068ec7265c5888b2d0162298c205840508262c8c59b95eb16c91ba612684350092018c15286e7862e11fa353cde303ba3692152c135086a018c25c824b05b6012415282ff062e19c61658b08854b0a946f141c589c64e84ca484e3274213dc18b90d72d0e1ba40e245db83ae07746d142a59bba6a146f24135886a012427193a10d2602140318681026a0934152997f0ade176c18b99cf239218c416d801b05224f9413a82612f321c749a382cf0a86092c25c8b3d16120bfcbee466fa04617e480d463181fa07e406045db809210d42e7c24d00c666c2286c04109c6463c66c80be8703694c0ce42a58092138c9d08135049a10d427b80630702010c16d82a50dd2071428685db059e0c5ca3993e504e609d45be8b53161610745994295852a2cca286c0490702010c126843500c66602152c063086a01241c0804309c64e8409a824d09ee1a0428685cf0bb60c5ca3993e52d82647413982750eda451c00f85790a2e12ac31488050e9e0b3c27193a10d020c5cc8e84f7003e5b043b685790a2e12ac95f84ad0c92173c1458627005619bc47388ed10be206c15182a519d20bfc1ce8eb28c531b6493f82a88bb703f491e45cf9efa2fac5a1450d80c610d40248043049a66021c0c1350092138c9d084f707021ba40e29949062e5a1a1c0c1350092138c9d0994921ad0a6e8d485ed1769067635b91472d8104d60318435033a0b6c374804909c64e842ba8573070204d463a847f0d521a9414d8f7d059e2df4307854516a61cec2128b1e88ff24142f381e301f90a6e3528f7d16fa183c2a2873b053602c452e8a89156d04d602483810086018c21a819d05b61ba427193a10aee15cc27b8693010a1a04b5f80bd343e184c7be9a17268a58342868b7d026a0b3c5a98477083e2cca1c0c19d0dd2012427193a10ae610d4031824d08fe31d41c084b51dee4024823904d009667021c0d5fd1dfe0e04772447f805612c423f991b2b0a3c74b358f1688ff12c401586332d1659bc2f685f909da3c8a14cc04103ce463a126d14900910676024868109c60a640ce87312199067623f804909c64e8427b868102ba1a4c0428575053210d4126819d036e15cc03193930c36214c36e87c30b9e1abc3f3876b231e030400b804101fa2bbc1d589df050606a40ab45cf89c6549a23fc063086a012427186810d26021414c82db0c4e09340ce80bd0bb61cc439c87370d72493c17e847f059e258c2e745db8092018c27193a109ee1a040ae8693010a093465193928b9f3f4c0e78f5a8533435c024424d89ee1a040ae84e3343e435a0cec4f70d02057402484e3274215cc21a85590d26021403185cf0d6e5b0431387310efe4e4c30d86e1063a328c126819d08fe0a6417f8eea8b9f0c5c024429b9372264c14d89ee8a1b02c40d0912488ff0b3c8b1443580921a4c042834309ee1a04375815d09c60c649d096c10eda1adc398879d34a610d430f8693010a13dc586443589c65b0435b87310d2602149a443f18bf65d521a1c4e332610936340815d0d260214d0f93930c361b8418e8a4d1dee3be425a8e3932b9067601584b109062274873877f08fe657428f8527261a1cfc75e415b849a241a0a4c7c90c1d01260ad803102921dbc0ce84f70092018c185834307e2686c16d80f912ba62ac2b58569086a14340e380ad12b2209440e859d0b2e467c43290111aca173c374937714c261543139443054632cc90a8cfe8b9f3c2c638906a8a1b1dbc7d344359f363bcc8029035038e466428c43f194f205221dec64f0db90d0e18581490686137cc598063077a137c86d85690ad65afc02484f701fe615480883f101a6510c9639a3887e313dcc2a895d09be0d0431443bd86920e44353434380920c2c01881490ede137c0ce84f700c637ac6978f9b059e1a9c8028519104a467c6b2903b30aa68220a4c14902b50a565a987cf16a9056e0248e8c82930a54286868109ee018c0a482db0092) (q (ReplayFast.packedGroup 6 0x2f769358ad697931f543e6842e978f0fb402485f309d22f1c5ee8bdf17912f86615971717e52f7e19184e932d92f761f68adb1ced2f56615914b2cc92b6e27485f315b52f1e27485f3178e17cc81099e31d3d2f362fc932e97934cbc7164bc79de24cbc71a4b8d9a5a40a40648de887db0fb40798c7887db0fb474683ed17192ed62588d7c971b3a04b358e9a8e1f1c3c8e04b3d862a22b2595c1e50ada2ed21f6cb2b20ae1f241f68b2b00922ebc18584df171a2cf25e1c1e50ada0e740ec8bb5b47e2a425d7c04920b52e5e1ce9677214e00125aac39d17b52cae5aa804916562e5c1858ba309d601f44a28cc71b312e8e70c95fd1e412e5e0198e3e96572d545954b8d8ee61efc8a5945896e30c2c5394b2b965637c4afe8ef8965713a42f98031061629cc6c884b522e526e63c48b2a87db26e40248b7107d92e068a58c2a87db0fb474d80f52c6a3a7a5b8c9b916ab03d41858315134d2d362fc9a6e87db03d43e497170f7e452c228870112c60fb41c14b43aa5e43a4cf44b3d8f4e0c545d9473f8e7e418a58fc9a12b8e54ca58ec30b2d892c1e3e485f30f4e183c6154adb8a1210c621888b093732c1c56d89b9163e54bc1858821062a226c4d3934d04fa37ec6fe85ef17392b6e3e4804915b6635c59e4b078f92012458e89b90c660c5458f830b174a2c1cb3c87be963f35ecb858e2a960f1f245d19a1d174926e68198e7f137240d43c4855b160e2caa58ec7c900922c7c5a18b1d12c52d0e58f87c915b601245a187c526ce1efc8a583b30e024fd41d2827508252d0e58f87c915bd2cf63e48adb2ac61424458881f2a5e695cafe8d78963f01243e486bd15b657943e48b1e95b7609c56d85f30bf25c2c78b4b33973a2cc65e9829716a12cb616d9a1b132d1c4e26d804912c6448407c87c50ee61efc1e083b30d661c4c9b282d9096e63944ef97ce963f183c3e745c398562be42e18c1e88132f8c2048bd2963b452c4c747d3975e1f4c5c34b0d8b9e2c343ee87d5187d2c362e78bff0fa22fea583c027006637aa575c5f915d62bfe9a784bb32ed2bae01380332d6a657c6fa4ae7a0c617bc8344adf96fa183c2e74adb8bf217cc823473fad8a41a21a7c99713ae0d3c4d844138e7e104a20cc41913fd134e26584d28833275c20c89ba95b35afcb9c47938af61e4a47fc30511fd2b2e0529a0c958b0764d084aaf8962476a23ac1e108e91c2638987089543423480145878bf2161a54fc5b92d012a763a6925095331354c8e4a81960e2a0254ac56f28210f2627083c886bb0d74c1f41138ade044a546c4ef1f05059e2fa81668d9713ac3654a8981424c3a0b7c3d502dd180626c8600879f00e41e747098e122baa543c0492a352a0e02493ae95035cf487a4a798916333a1c9c0a10725299e0ef993c8aa712dca8841138226154a52bc227050d1e7688a9328869b1c0c388879c86970d341a58b3294a31694309441397fa2a8c2098bde949b117448349cd850e0a240d081fc938f09cc13e85b2812b02544e389cd307a3f82514d7d7303a3b5a513ca271df23f541018fa0944f5f5c76a82051d8927ce27b805b020e308c8588098933f309c4cf8c2886a32fcc5ce835116a1274e2579044812b0254c4a8fe6939b17dc2f78fde938f17fc7ff85f31fe526e681985ef206926ce4d985ef0bf240524d9d0250be6404a4b3c9670bea5ca24d7c9fd14021f2c4ff47cf985630a43e78bf2933f1f2c615498f93ae27f43e98a00931b267cb8989aa92c325844b6841d12b5258e4ff89fd0fb2275a4aec9c713a6101c4f94959a20e4afa48ec73f120f2f7c5e5840d17f9071661181c491db00cc9a748e795462a642008a8c91b30e0446c8a2915b62e041758b8a91b310645bb8ad9144e0bac5b748bf82aa008a451c5eb050522765518a63069e2a02429caaf150e2a7a41eca9d15062a3c2038a84906f016c27b86cf21f612aa3e1c4530f8520a601996b6868b08c41a247e1985e5fcc61687cf17e91f06086939303651ef622e8bf28ed31da4c8b8be48ed31da420c840d17b91da65e1840717911cfe41b8bd908022fb2397c9af139a101c20c89b28dd7277c95f46e788a6113c37146dd8d023a3c0ee8e408d03077c0ec8f648c635fa4d218e8e86c70d8c31846719d1e68bc748463198464b0230fc7332d75173e6158c270fa62fca201ca63158a2b2a14eca9514ea100c5504083853a020c5cb8bcd08122f821c0c3810aee2f5420a8bf68aef108c20e8bc887032dc45cf841917050dfe6ad876923fd0a7622a8bc7010509362fa8dd2838b598439792be812b42147fc4063853a5542024c063009202540e286812cda138c9d0824d107907161a483910f8104d69a399d0812b018c09a80951bf10576319837e812b01240e28043049a057409a8063012a686c16d84e3274213dc3408381062e64749a39a1705160eac31385770b9e12b433845cf8f7a42f22bbcee704a63ada0e2c049026a0254573824d02ba018cd0d82db09c64e8427b868107020c5cc8e8631003e006cc1d93e504c209d413981c532fe5e64d29819d0972129c36882a924ba0ecc1d195f716122cc420a8b1c8703012404a85ce82bb0254126815d0092018c373415d80922b9c09a824d0092138c9d085730e7e02540ae81e30aea15dc0319a1b09ee1a0418b93e5002e006c60b831d0702) (ReplayFast.packedGroup 6 0x1f24052927b0752117418280ab104a207c8cf88b106ae0c741ee803320ee5c94aad84b1304e03a460743ddaac658f482343a987520d9c1ee80d920490f9e06c8f9487bb13ac0198b4c8753029493d900b208e43143c48aea86cf0364816412787ba0ea426f81270a460d2420d87a7020a1f2402481e5017a087c470811b0eee2b3c22e8bff2aba11042398bdb07ce0d9c51f811d1c810d9e22080490eee0c140ec83ed05ca0d9c1c78b67059236a21eec5230f9201242e2880b0752049c3d3841b0a4611745ff83dd2ef63a321eec1f103de39041ce83dd17b51716093852308361f24024880b08ba1e9c5ff85c5038e3e9a338d14b0766617452645c58d4e2b3a1d4c523083611741d481270f4e04143e480490b8a02f4338860f17c117163d385c5041e3a3a2e2c5ef2b8624a48f598210c6232f44c343a9824e148c20d87a7020a1f24024845d0e7e17143e293672e2e1efc8a583b332861c041d48a4c8b8b0c145d9821f0b8a483c0db868105ca57b239fc45d0f4e1f24024873f10171f149b397170f7e452c1d98701074a293239fc0a50c622b3c5ff86a784e62802114c2290b8b2b3c5ff826304e644922c4c31d0b91148e20d810501b24042213c4f900c217cc27787a7116e22bcab68901114e192495684ab098a171220dc1050f920124114841b024e04142f987a71856280413e8275159e109c2ca8562884f1e9c3e48c41224244ec2128bda883704143e4804904522c1c09342298f8a1144114920e87db22b45d94321884e106c3ef431f97c230ac22a914b04431af49fa4127975e049c0828049041e088215ec1df33b9088627485f3265e3a7a107c0e518f1049e082804901b24082082c04907da1a9c082903520d23c1480a832308ba0bfc4938e91024e4a5c61d8dfc824f40543e482ff08ba012418b8bed057a2e1a082c3ed0f92012408281270f4e083c11081f108ba68c40f88451062e31e4bbd8bff232209ac3d142218f4e1f245fa87c9009211741108451057a2ffa110cbbf2e2e2ee2107c1270f4e041427186a707da1f240249005041e07c418b8c7928d25dec45691911e9a15b404e839d347e09ac5958b7708362f3a107c9b32026156c18b8c7921ae03bc313850d0c523d32093c1050d4e0fb40249019024e07c494b8e0105920bfc18b868728d24f94bbd8f6b003615b41ce93eb347e2c12093c04920c6480c9b18f6a820b1a9c3e4873f0f4e08844b7858916aa38ac22e8bc3063a0c8418f868706020124a978825103a20848cf883b2b6a0d6416381051d8e07942b68b1d14061ddc500826b17fd041604f847b0abe42bc27781c72d3e19f4093820f020a22f2093cd93196232d4123887b101621040938eb702d607bc0bd8a0c824f00e41ce81030a46049a5e1cbe71c552c762b681e500924764b728eb7347e2c725aac6a70e7e08842c484ef0f4e1f2419198bb08ba0bfca4880490402084c72981e50ada4764b729a3f1c822c763bb8b54924f0c145ee458992de088439f86a70b123c0c58e8e2a8b131e9c3e498bb1d1e19c42ad92030f12570c7208929124e47ac85998210b124bf4318851f2c8a35ea4b7c73f04421a9c73f8beb1de5088639f87a70d4e0fb43e49005178e39d41858d111dce0e44277804915ae207434390b3217e3e3c0f2856d12de016c5ef82010442033c3e2831d14060ff45e1964527f614d486c9a7697872f0c7a64bdf8ada079402491d92dca68fc7a6877703b20e74548496f9dce39d456b881d217e3e3c2b690b301f2377c923870f063a080450191d90eee3d340ec896e978f0fb43538e75200a2c74809473f8d4e0fb4024903920323c2474a803309e20c049ef8825103a219439f845d217e3eb45e38201266a2f5600690c6978f4764b728f6b07e60764ae9473f809240e4180873e963f60ac7d646a787da01245e386a7163e4a5c5ea8bdf08ba2f9477c8d9905fe12c41648cc106b12f961918be52142467c45b97d929e52f966f882ff18752f7e275900b189e37925ead051205a3c846448e18963f1a9c7878b1f00920fb45e386a720ee2f5422e938509d62f9419188b717be467cbab850c97cb58f4a7984b11c1d2f7e45888af113242cc97e8e0f1b5e661c9704bd5864613ac823963d171b2f9445b4b1f87da4074353cbc70be613a45c686a7252e2c7c5ef845d0a1222dc8cf82ff06b20b246ca4b1f978e1a9c94b83ed163e3b946c7803909625884cc488b0963f2f1c3538b8d00922c7c0f887a709d217cc27187c90d26142445788a72a6631845ea99d4963f0fb43e48bc70d4e4a5c0f88b8d0f4e17cc27180491bba2c7c7c68bd5862e31e45ea9191185f09b404e46a7971a2f1c35387a709d217cc2718509116e235c22e90cf0fbd1a9e5c68bc707da1a9c775855b32be06dc0ee94691d651a9e1f68bc7171a30bc630831718f203bc6f1850d0ab61a9ccaf4c6189d2313a617c4e90be6138c3e490092ad222bc85988a72a663e349f38ddd00962fd40664b8d978e2e34024929709d2410c01c97db185d313e01684b1185f661cb374b8d978e0fb40248b8c985b01247894b8d8be62e3427487c932da2fd618e8bed89c60c5c34390d70d720aa43b89146971b357c271900f20523bc45c697af19ca3e641578f54978f2f1c74d83ed178e012483b901d1e1e2fae1918be7a7be20945f2d19f2141)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1854036819d0f9217dc02490390f4e117c5f0441b833a17dc06c87c90c26109c0ce806d08be03643e486130bee012422884e3063222b420d90630f4e2fe49228f030a47082cc928afa88371f24024845f0bee106c0eb944d00923804239c4d5248a3c22228c451033a01b482a847309de1e9c2fb855b03ae608446188cd114e209c2e5820104165fbc0eb93291c5511ce2fb804920c63a542ad81d70f1223b2228c19d00da03643e48613009240cc22881d708e651346f584d5248a3bca26ac20b2c365014b674473a066075c73f9821119a209c69044518bee1f24802903908c2106e3d38be086fb1f245f08c2b08aa452c22893f52b620df20cec0d900da3f72082c8ad174101b60368105069217cc06c819c87cf185421343a98f920e16309842684531dcc3df877509ad041608287a701b201b42f987c9009218541144331916e22bc48088a7151908a63e4845d17c1041606c810500da0d2427487c900923f64114847708ba275c0718c4f1bb108a627183490be61f24114847708ba2fcc4eb80fd00761a1c18b93e50b4a1ae2114c3490f92184c23b87bc820b01b406c8049020a0d242f9819d8f9218543e48426820b13a42f9819d04520cc40828e6e86635454c9f42298be604147ec419d869213a42f987c901f6067428488b1103e64fc7378e250f4e0c8c5008451136106767318ed51fb20c041918a0f2ab504161b3955a80db03643e4804915b604141d4806d033a1754198822909be13a42f987c900921712198c22909be1f2402485230f4e11dcb188bff0f8a4d9c3b9914b07661acc9d985cc8453106c0248fcd1da60c5c3d384df0f9222b42398bb2833b1f240248e7d0f4e0f9c1c78e611c4e03ec0ce406d80da491411442dda18a13e4607912515ee0cc468e83b705ba0e12114c0d915b604141d4806d045213543e480490bab1e9c30a83e6845301241c78e6e80db0ea408284df0be603643e4804904520c6445694eb00d911ce2f984e90a121e9c45b88af11ae229c1909533159e07ac7c3406d86325364a2684e90be601b428488af117242cc42d845f0baa36742398ec08bab082cb0d96cf039e36ca036cee11e9201b46ec4229820a2b6c06c82288b9b117c48343e78be60c7e3e4831e84530c543e485f300920f9c3d384df04510f9e27485f31cde38d428498ed041622e4025885b1b0a117cb67825d036e073c0de815f1c96667c72e803d0d5a04349e143a9820a2b6c2f980d90f9201241f387a70d02173430a83a88b9b3f040248ee5041611dcb18842715ea17542e64681809203642f98adb020a0f9c1c7804901b217cc56d810507ce1e9c26f87c90d020c6411446818f4e17cc3e48e291cc6082c22f8be10b9a5c5c2ea8af48b9b2c0cc928bfe8b8b58c418b94d9325e3d546f48165039e4882291cfcd09d217cc778820b31ba37a418b803b04160f64adc81b71f325b3c2b088d489ab031426f804930e26034557447382ca5bca036c4b108f60284025806d13490f9e26f8e891fb2403ca2683191bea53647af816524563e8c0f580c101ce3bf402581cf190d041656d85f301b21f240248613020a0f9c20d842788ee58c45f9441b80920e3c7e643e78be61f2420d83e6875317cc3e483a91f82403c3d3963117c10ea62f987c908360f7474441058be61f241d4810508371e9c18f410589d217cc08290291de23f3410585091172216cb684105883617cc4a481048837357c7378ff71a0e3b84a2680c91bb10ea62f9807f0f920ea43d38c2b0e921f149b387bf08a2114c380871115f2289cbdc80210e110f9e2f98e9f07bb039c4f8410587ce0f74a268ea71c6a082c0eb81052da10f9e27485f316f222c445791eb2166586cb348f1a87bb13a42f98d851c26367422f81d709c60c642ad80a10416690412d43a989d23bf4744904b1fb2403c105944d1bea4b0c41788592da10d9e27c80610f4e13a42f98366871f1e9c27485f300c213e42848367915e109cab688a7063a192490785cd095508a64569856833b082cbf1412b8256074c8a0412781f627c2082c8c5304103660939057020a067406c820f8ada158a06cc19d024e0364ce18e9a81b3049c08287c90092036422e8305041e00cc56b8825233e0d641ab82c1063a08a4b9284ad2fb203a41c789d70dca026a114cfbf038e018427c977926d22a8a107c30508ba1f24ab18fa1038e018427c8229015620949978be7111a1f345e4831d08560e64bbc936907e6239a06cc41b06ce083c06c90c52039036606c8de4841f12c4a7988b107ce207c0e392c8833b049c082820f017a067481a905f1d2200cc0ef80d9202a117418280ad104a223447f83f33286660c7b3419d820a083c05e81270f9201241d483dd1d463ab42fc80d91cf2117423994e51c8e4e34bbf84d1099a13540ce91d705fa46f46c04473843e02f425891d51b010f760248105024e083c1d4821f07ba5ac406c9025060a01f48ea8e0e87bb00cc2fc878903be2bfa1d4c0bd1d0a411cc70900b2b6e45bc1ee420f824e04141d490351f5611cc1078e9088e7417c3c487c901b240541828b7d2d8d0ea6093810500920ea42398523041e3a8a291c3a90b8a083c93d85231cb1171622e8ead21063efc65e85f90f12072c2ae8f7f2a3e1632291c55d32bd11ce0248105024e0ea410780d91cf1106e06c900a8753) (q (ReplayFast.packedGroup 6 0x1d520c9c5f313e21a4c04287c903260416586836d06e62e745a895eb0209064e1a689230e8e44ec39487ef0e3a2f4c5f9877108022f8a0b0c04900da028c2f987c90c2a1f2418f80e70f4a267c1f4819302c106c62a787ad0c765a9a051c0a30f4e17cc0d8422180da136c3e4804921fa64cc3ae875526fe134c1db83b50e0a005c2ab989f095506c6123806d08fa1f2402481b10442452c500827504f209b413e8acf147e2c0c5ff83d5028e052408fc57b0b3e307408f88430759088602481b100da136c3e4827b052e2cf411042978d7a5834c998a0104ea2ab213dc049029206c2110ca0104fa44820d8c7c906fa2e040c940e78f92039a051c3150145064e3e489f106da039e11087ce814701b49b685f309b61f2402488ad0326028c3cc81b10b4a167c3aa825d01ce3a7a12ec969131e09ecaf58955027a26ec08e8f7481cf09f418580e68363136c3e488ad03261e645ce89f103621194af59151166106c63e487550b9d028e024806d0be6136c3e488ad0326183c3e489f1274e451c3b882a906c20d7c05185ce8327136cb2e41618f5a1d6431d86b4820b0a5c5e940e78f921f4c1f640a3a2762cca036c7c901b201b405180e7020a3f8480a846108ee0c5c17f8b86820b106c05187c901b217fc1f340e7814601b406c87c90092039c6a6903520d235247f08e91202a11ec04f803308c206c426f830508ee02a40e9891513ae209440e8823154603ec082919f111a21643d4835705861b04362887d0ab2437406b8af50326063c0f48f67073a14a45e4816104bd064e7f0901508c23a443e481d31f56064c21586150f9a109a0d8c06d01ce03647f080a30f9202541c240e7814603643e4841b0362039c2b684772c62275c2b180fa81cf01b4051841b036217fc06c87c90092097427584772c62109c4eb80fb01ce0b7472c81bd09f22a8c2cb90dc85bb074c204425d8bfe41448168ead1f7e00cc0dd8cd32d06209441184e709da467c42c8f2100c20c0445d41b181b21f24309841b0bfe028c21340e79d0a4cbc80540a380da03643e480a309be097418c94d905ba3f847b3845f039e0f642b681eb018246443d19a3f01ce1ab41ce81b115090f667f081cf289a37f40b28fab07b2095c7f082010406623478243d9b322215a16ec25d01460c64a6c84df00da03643e4804908360f7416e856d03d603048c887a301ce1ab4c0391330362117c5518b8708422f2a16ec5ff06325364a2687c908be1c8c16e85ff303222e442d825f04b608041ec8dc3040662346cc43d982ca3cd4c6f988d1d790b7618c944d07b2039ca25801705b90f76036903e84bb01b412e9056875f13cca1d425d814601b406c8049075e106c1ee907708ea06dc0e981cf1c8e0434c0391d90402189c275845f0bfe606445c885b04ba057c1d38d81218a00f435693c2874f00b41d3447580da106c02480a3075e0f7423a907687bb117c2ff8e8520a2074cc0c928b117200bc42d8f5d2eee5b4a1d7c06d01b201247f585ff08be0ebc1ee847503a606f472c447588123a6a239c5ff040626d4c0c440980664a2a1eecead1f7e334c41188592da6080410197ef1e410ebe22f85ff1d0a4144597928b3032009c45c8df110b6431451396d2874f12c4b3740a380da03643e48049012a184c1d7944d0632106c051903520be37f41d382991ece0744293816508be1e24b8043a7a89a37f402490692d363eac0df83a71ece0104a25878901ce163478288c309e62b1a1d3c1bf0b1650749c040a38632513427187c901460a6422f8bf316d628e41d38c290f121ba470743a7973a0e9c2048771228e4e9a051c7c901460104a25845f17e60d845f643d99f7e3864c6f8f2081470c64a2684e3014611cc4a383dd07b206fc0e88f3487bb3ee470798df07ba3c5a1ecc4eb08f60f64b5a855d2c223cd2239d0831c3258447bf40a3aac641448238fa11222028c2ae894907b322044589818875f03643e4809500da0f6420d83af206a417c748803303aa54d44128823111a216487387892a064d3c29385591ece0434185854c875f106c1ec80d90f92184c04a806d009241dc275845f17c211cc7518c9703ae1e2455d8c2903fe248c0eb8abb0f52117c5f987c9303227c4caf88b906e60d842ac885b16a22eec23a96d104be0aac1db83cd028e155c1d78c1e88e7074cd40441b81b201b47f543d981b21f24309809500da49ec0fd8aba841f587c7b5419d83d615b426f83d90182464407e87a301ae3172082c7c917fe1f149b387730ce101b603680d9033a04145d787c92c621e9c2fb80490c2a2f82082c41b09be06742fb806d01b21f24024845f020a513418c820f0f4e11cc073944b0182005c0f582dc88e7137c0248319115a5364228856d03d64644d1f87a30d5a57545538b8b08422f3a228c049249228a411e85d50a45083ea6c8e011ed6073c239410588360364036819d08a204141078315009217343d3845f09be17dc3e49a07009222b45fc8d1d2fdd0416036819d0836114406c9a070209175626f88ad149e1694b2e4105862a0412291ca29047a1754b8b8af2820b01242e687a708be137c2fb87c9115a04145fc830b0a4638aa2eaca29047a2bea2e6c45f0bee3a540e9812b1e124314700932910462164b69825f040208140b28fad23b23daa2e2ca29047a2c0a228c7c901b2) (ReplayFast.packedGroup 6 0x4804c5b91f48a9f0f647be453daae24a32269c2cb16210f6638298c083633f740d883d90a7a134c2b1853b05b6686c2a744d3a2120614269456383623df429e83d9008603f403084f905b6686c2a781f305c2298c255861b0c7e508c39c8b65084a2c8a2a7c1850942288229ec12707b2184454f83ef85b6686c5a843d99aee06c21eac4dd2bfe58dc3dc8a7884e319a413843ad8c5e0fba0d8c1b101fe2cb20d8ce8d036212dc26c909b2bfe0eb407d83d514f10eb626c95ff0a6612dc84d8737262e279cb5f921d07b106c609383ad0c2206c425b89f101f663341ec851134b50eb625b805b007e57fc26591c3075a1292297c7ff1782483a296d3b3028114a62ad81d50be214b2291c3fd0f8113be0e78a08884f20944808426827344ac09c414382be050a269c95509435d9c6fc449f812a27c223ac20b2db911860ec931c88a30044854442b82b25c72213cf0102d6416a209c2c108250b0e04f8f0905864f7a209cf012c5e416a18fd41f26de0262161c4ef2fa906c654f8fdc824f407482b82c3024e06c4827831f1c2d06c609382c303570b2c0d84127a0ea104c82b82c3024e0b6c1f682cb01ca0ecc5a2804309ba0c1c3b18b1105da0b941748e0703562e8c33b87190843673445841ab89ee4acc37186e124fe127c0d580228837011c95944138586415c74d8c5b076712d470342c3824e0b0c1d99075081303bc0c68ad287670b0c82b83b31d565e4482743b3a0ae0b0c093818d07650c9ea4e8675064d0ece31789f701d23c3c1d98d191d090b0e6bb9057024e41d462f82c2864f46fc1c2831d05165aca161c03f0586016c25b938b0996470c25286490942188c19342c3895a3a6c02d83850c5e0a2c16189590045049e0939074863f0adc0168c471e3d06c60c682db1421049e0939057036240fc68c8f0e824f415c18f812687db0b6c914431f863e3faa1f3c2ed05ca14bc26b431f9aee010c1f380fd063e09da1f3cd7707b612b416d82cb132e0f9c2f5829b060618bc5888b590162122c53191f9037a3eca1f3c50b116e467cbae43db80c2010c84e92010e164c6a093d075024e0f6c82b43dd8c6e5e721edce9b0767304481f4127a0ae049c07f8e9b07b60c24607831d07650f6e78788691c0d0ece87b8e06824f415c1d984b707b203ec09384d904ba426a1ecc4b7007e633427c8161164d0ece1d980c501f6049c1eac03f00b612dc99f942f230e4afa1d9c03f1d363c3c27f98cd096e20e41d6c4a105160e1618482cb29e10c9e01f847d059618bc8fa866d11560c9a1bec53d0a6a4c0a1b9d79710ce00121a6c3552db25472110c8b7044222ba18fd45b047a647c4c042c386063c3c6ab989320ed0a5e1818637312509ee191951c84f303f413bc611053627c212eca792bfd0886004919f12021d7a0d8c2b7207d064e1819272824f184414d812682d719dc19184f31a663d0c32d86c882c35624250411f89ee047602391e4820b00cc18497352995039e0a4806300da136c3e4804901ce058408e87a7020a452c0c9816b023e179c0f59297325e17120c9c1050f3201243e4914b00da1abc96383ab17b60e747b1416b976640441828e8c823f0b6cd0d8b66820b01243e4831f00da136c0b587c50ee61efc35e877507820ecc35985ad26ca122c16c865c81cf018c03687c9009204148a580e7289a0c649b680431e66296c0db811f2bde5364af28b0d20b63f7422a87a70bee114208fc0630f92012404a811f0f4e0c7a08fc0491c023f9426a8f0881cf018c08280e700da01243e4914b175e1e9c3cc84db14023a3418583ed06da1d5458640e780921f2407387a7023d039e02480631d2a418c573855b01cd04160368349028a136c3e48049023a1e9c0b0831f02d61d243e287732e2e22b435e810507821acc4b1836909164d9432e416b8f9231043ed87d717fe06c461f4161823a1e9c3e48049023f2df418f411d8092018c82d410589b6529cb5340e7806226e2051c4db2c6e29e4c7d406380c601b43e480e70146041435789050bce09d452841058086022c2cf860e8147039c3e4861501ce01243e48063229601b423e80a30f4e280413e827504f209b45ff8acf147e2c0c1ea81470c1e091c08f40a38146039c02487c900c6452c0a487990b4a167c3aa825c8147039c031806d014604142cf98fa820b1f2430780e68147039c13687c900c6028c07c860f0f3216543aa82db241e13e456886a10daa425a073c0490be60c7c3d387c90146039c21384770f7a3f32073c0490be60c7c3d389f10f92018c8a580a300da04143cc80e701d21d545868f1304e609ac13b95eb1576170c57c8a3917a6441c109811d013a316479c40e78f9257940738c27161a18e48868c210cca2d42082c0490be6028c03187c9229627c418f87a7048e0d34073806701d2357caf28c27161a09cc13582772216598caf58abb15f228e432a8bbb17a604740a383db184a2714420816a81cf1f24af28c27161a442c886865516a2197c61240638be61f2402480e70c2a012403685f301ce1f240b0804302924a4c0f8937f04fa04143a493670f7e018c38083ab08250586024806d0be6028c07384db0f92052411081052e2e08a427c8712820b448413e89ae81cf1f24614831f01ce1f2c8828c268147028c3e4804902c2452c30a85f313e2064c08287990f92))) (q (ReplayFast.packedGroup 6 0x414a02bc03b2b7215b40f592b700ae4a5c03f854724b2090c1e284530896113ca6382fb022a48b43ca8aad0e5a1ffa2a3d29703d664ec27487a3022a151c2f586e58dca14222a3c1eb0ada13848fc85470b651d66346966c8e9306c43a44755847a289c4c04749861a1932394c1b1032240c2374d2971cfe0c24326c62f04ed1116182997c87d717d41f5420f9b1a08146c541918322083a204d5d70199083e1079058846b3a4c15b8f0709e20c049ef8825103a2194859823504022f54065423583ca3a4c30691d9013a3da4180831b03b2441c520420f8812083c11a434f89c2516c0f580190182531c3d186ad069e0f1c16b92590c990d3e121844532160d3a107c127036206ac204820f0dd1170e2788561037a1ca2107c20f056e28a411e85c28e532354b8445c38c6e063457e420f8b861ca47ee803b2b720adcc9d856d03d60c1c27886ad040249641d1845b256e524402b92190646083a3a3c677221d1ca62e181eb056e64ec7ee820b1496073c7b1434f889e0d3a326c2e5069d170e18187f524e5102620481b1097227d416d818d343618dc5a04409a0ba06ac94b81271d1a0adc7808033060602a440e860d217e18dc08284870efe3e9c28f977c84ef063418d8ba4835706c40d59041035609dc83743eba962556a161c00121a109de0939a8504ed05760e8815c84ef41640d5c1b10e5240f409383eb0e5206c416184090356170c07182768b8713a42e18e4d1da9170eab488b110be22bc0c6855b0bda13a454485c30d1a13dc4f6820b0c22643461045c39fb263b4181864c881306c416184090b851cfec7b98ec8e530fac0c8c191024d1c8e07783dc8e1718dcbcb47098f3e27fa383c0e5017a47da1f5c1b107d640c211ac1b13022686c16d818d04691c16a9488c926e51ba615b8f0087d706c41f59a1b05b6063431b8b5887d706c41f5903088eb0c1c3c58ba508ea2ec21f5c3eb20a911d6906863c87d7049c15b83eb1e0211d47ee43eb858606c407783070f16269c4ff83eb2e5d1b8631b89da85871b8416181b10dd212b4a8046e9831a18dc2578c0c8dc30b0c09381b10dc23a0cab486e5916222dc371c91f10be467c15646e1824e06c416186c589d24cbc2f6903c8cbf1e2c4ff42c39d1a049c0d885c30cbe0adc16187f507b90b0e82a863706062b5c412917f284e121c28f880d095a207423d805b0ab61b1401e817b2c8a02643708b1f05851b8661192bf05b20edc1ef813f021e155a362c3030c6e699232fce7f0b8f4f7c412917f233e219415645c18b822a222e1c1b1035508d631b89948363171c6bb85c70b8608d40d881270cbe1abc35e8d4f0dc203f42859109116645ac3628e088dc3382403084f92d7e010c35e850b116645ac165807302be1b140f992c70a7636dc09e912305c21ce438e861b09551b16c4392828cbf07c42f382fd2cfe1374704907d1e2230ec08f907a8b8708d409381b10d8a18442e182db0cbd1b160d882350b8e146c70486c1abfa3c4235ec4b51c11118601884608b8f0ae42e346af8bea3fb22e3c2351d3a06c411a812709d2171c70446a78bda17d47fa46a1ac86470a340c80526d6114c14146658a3e578a2e1c5ed20dd08d62e18d7704690ab6183994a84f342747be851f095a306a11ac2ad04f2170c0d88127060608d427486648ce33df495185b0846b0b6c27485eb0b9a0b2425a8235075a0c0c3178b111866141c24580b1116250342d842ad8b8609e40f885e705fa06c409384e9055a199628488b1116e247c42f919f329517068ae85c128b90ab60f885e705fa59fc26e84e90bd60ab46ca8e0d18ca047c31798931c150ab616d82c90cca0ab425695f8855b07c42f382fd213a48048c586270a720eac156466585b60b244a0894303e2179c17e967f09ba3c5425a83ad023e30cc789848b0cee538213cc1b10cca09e433285c3024e06c427482db0ce21a04c8d850916a2265c45888b704ea247c42f919f0bce0bf4ca54681aad2197645891eb123e1972338c5ed0b9e19a6afe8f0c8ccb170c0d8851b05b60a6c308865f85962d4228dc06109f2010c26e80e5017a5abc4828c0f224a0b9c11282e30a36135a32ed7970e0e5e3a32dc2cb0c5e62fa326c2cb0c5e003400082a28b870ae42e180ff07d9188e2fa8e6680df17d40374619acae4762302c4ad231636aa2e6c5f51ba109362f6824c8b87170c2e68ea08bef18bca3e45cd8362170c0938e0d09d2009c25a99de8b8706c409385c30b99175664c97a3241d17366be82cb09d212d428388b11166217c8b58303005618bcb048c6c8b8717342ea84d9313a170a2eac4e90b9e4cba2e6c2db06120b242e645cf8bda38122e1c11f1c15145602d85148837132caff41b1836241621f7c4172dd50ab65918a63082e1094b754139a20e04e40a041b185720b6c82e83ad03620ae4d0d82db0b9e13742e1967f060e2c443b182ed05ca2c5c20d81f10af6091c30683ef1aa218fc30c861b16ba0ab4780860518762374472864c8837380c6c98323083638022e1c2b905b6686c2e7830720aa1e2c5b291271efa1ccc2e145cf8572686c16d83030b9b0c6c58845c5873a3d922e1c7a10ec514f60ef853c87ab03bc1ea42b9896e016c01f938b099612948e191070572170c28883d92ac1170e4ef90c08b2b41547b1979710ce118a2b1c4dd007e) (q (ReplayFast.packedGroup 6 0x6392234c4db007e12dcaff96370c7614542a2439f8062501a13bc4db096e57fcb1b98e500b614dc31c909109521244132c3c7322105c674c8e430bda2fa20a5c14b1cee052c74082770296049c024817104ca12bc26f8ea10f2e11a472186870d720bf4165839e84cb3a6c2578ea11d320994a77953f1c8505c60a58277024e01243b581710b6e346471845b78f2e137c3069665095e38b474f8e5506464f64a79417182963a6c093814b04ee012425798491d4238b474c8e9f064665bca3f80011caa32940b89a1484ef3a340a5c5b70296049c36287452046401c02484690eba183426f87972cca577413b4745824e1b142db814b00921d14ab187bd0f5240fa3dec9d333f91ea626f80e908d218343cb96651f3a3d6489285610402456a3a2c1270d8a137c2db80490e8a4f2a362c5b70296049c02486c520460994803901d00665f743ae8481113622cc80d90210bda5a92362c0e914a6303a2dbc12702961b143d490230c1a401c3ae80490f8a1d7427485b68f53052c09380490f7a1ea23e2c5b70f8313b4c0b47bd824e0124ab986808d8b1b140a58127200e1dde024957320411b160a5812700921b1481f957320ed1b160a587770d891ea677a98bb20851dde0a5807904db3464786417182f600f408c8067264e0784b22810d301e60dc9eb83e32d7609b44f5895513fa05c44fb46819a323c4a136c26b04da1a020a5d0110eee1ea481881270092052a3a2c0e9095a2c9c64c84f9181e449442390b5245d11a6306879714c20154074803d02f6499c0f7912f23624f3ca5f828108d211b427c90b52c861d120a5c4df01d2417430687972cca3e9c18281c7029612b43438b27181e43b49bc47a9a0621ddc3d487bc84cb0154074803d02f6499c8d896bf09f2303c8928cf3056208945cc91b32fce099409e81393226424425547bda0aa3e9c0e487ad860218ccd2792ed095a5a347b147a981d2087c8924777824e1ddc80847998596084ca4947779e020124c5d905a8ed73a5c68c8e368ebf54ecb2d437583be0dd2356c1df038e3e7a2e5cf091f5a42fc834452fb14e3ada227d0f306a509dec5c814b8f2e137cbd88bd7278d05066f390171a46349c2c280c92019049e0938057203d049e356812700ae09dc3af85cb089e408c808967d1f8a05040a595671162212c3b58f4f24563e420a5c75f0d5a09dc2e58057089e408cb3e8141030a3f140f58749141a073c7a7414189f20184b3e8043221207cc29d92c705c212ac96f861b0c7e508c39c813d2f7e050463f814b2e864264297444f8d5a09dc2e5875f00ae049c2278fc52cfa406c2748de1096a52ac3b9d87b11611cfe0c2874914711ab613b85cb0ebe015c09386ad1dd2010c7e2820b057203f4a2d9109047a06143a4894c8d5b015c774875f0c22049c02b82770b961cfc7e2896704161dcc07e911712fa08f435696e330da067c4af914312b91dce15c85ca8e7f1d7c02b81271a1e342c7e1901308b23b9a2e5c0570e7e049c02b875f20223f1480387071dd1116627885f10ab6554c22c88c30cee636222cc20b0ab6554c0eb88c3119a42cc45398d910b64ffcac680cf0b9619ec12d80530f5610f422c475f80ae09dc3af87770ee5053ea7788b1123e47ac2f6855b0b1a053c0db851f0bce3df417e92a08eef404428d874a8ee70f546f0475f824e015c81182770ebe401c80887731bc21ddc80840c383e2030a3bbc4b120361384b2f811f20411dce8038de1096200b4c4095c88ebf049c02b827720224a5c80d875d061a1e2c3178b3529dd1d7625790068eab03bc0f6817b25111d2eafe8ee88e7f0adc8034451861e1144aaf427780ae049c13b873e8e933f146f081651e9d1cfe39f90111cee0c3c27480b71bc11cfe15c90068e531d2c254470789d21cfa2ddc0370386040c5e888491089151e25892a8889f015c808434f93962b5a13bc30d04ed0af63c582bc84ef11f40d8c62d04ed0646086803d02f6592cb2240578362064402b9040835705947ac4057889e015c0d881910e52049c0d58fd10bea559c45c885b069e22dc8cf830d0b750d3eacc8dba83571ca4227874900ae06440d581b1024e0d3c2a3830d1fa2559c45b919f0b770b24aab45478ada13846e685f52ace13e445b88b909ae467c42d9257063a483c100921b039e369ca6c82ed282d0d3e07e834f0ea9113e0d58749032206c409381f1089e039405e91090a8e3e947b081c312d1151e30680e50e4a138438389f109f2449460782e709ae15aca738a010b7642d44f5444f8e5206c402b8191089e06c402b819103561d24270830d1bda047c8218c3b1de9113e6fb95fd1dfd112e1648b4482d724040b54243861252520c9cef51eb2410c6998f43005e2c9202bc729032206ac0d8812700ae064c07184e1252e580494a992f036e0bf4c5980e3126624d412185f52ace22dc45c919f10b613e48ee424389d23e1c7ec8561321a630a0c9c0570e5206440d88127032613a41e286e4832703a40c940578e5206ac3a4929709c206440d88127061a015c11e8a270eaa2b940588a4b0486112c76a81bd1d89112e94b84e90896142445788b92166216ca2e8fd92e123e8a225d297078b17d47e842438d1a13dc959818d0ab22bf4280990d0bea559c4f688ae80af1ca43a481ab252e06440d881270eb2015c7ed8eff07d6) (ReplayFast.packedGroup 6 0x41c0c9822d313a40820c9d3d51dd23d3c2f29006818f052c06381931a9e3a7483e84f500b6041c9ea822d1e2262ec83d4193843a031c0a582431d42064c6868e9883274f54716819309ea470c3248e9f04f623f4162c91f2e9d090e0a5821d0012031c12193d5086e13d402d8107196e0b147864243807e0cfc02d84f5096e470c08396270c9210dc1dd834d04862094480827b211235b420f434d869a3e021ddd23b20e50cfe01f805b09ea12dc8e18649086e0cfc12188251202064c13d84f5020e358420f9070867f016c27a8107096e00fc0c9834d19b60cfa1a6c3091a660c8c7a1866713b10cfe20f8f7a8327016c27a8107007e46c411640c7843a052c0638e9d20824f5478884ed0889031e004821d02964f540638ea106120cfc7b08eff005e064a19fcf1500660c240c9c9d32f89031e0a5821d0012031c74093d502db38b427697271c85031e10e814b02da0024608903d335a13d418493d51eb2090c40e819321662424448988b018d05b6004816d0af660c42a18e9d060a0c6c5ca416d843a05b47508c11208905b60a5857b0012150c10e84e527aa05b474084af067e2424a4286450cea141c458891f2e090cfe2bd81fd11f6685455a416d8c1615ec9ea830902da3044184819282db13ec48488fb01560efc41280c708aa21da004c14b001205b4957901b0012407c004814b02da408c88e897902f639dc3c58d13061e02ac412917f2e96016c27a8107077640820b6c009203e052c004821d1cee4f5477497c3200d000e0e4955f000669ea043c4af2a010026004907d010e0024183814b02f604642dc824720e618240b64087801241f42bd879f060e1e2c93e40098296021c957911d02f64f54004833f1a9e3eec7528d671e3263940e38305045a0b04ac19086867f002410e814b010e4abc0bd93d5067e32546498e2f060e13d48e198e5045a19241608ea706460d3219fc0090296021c957817b31ca0b0402d84f5020e4f547868d531e8608b48384009810e052c0048d4f255e182c88e817b00b613d425b91c331ca129408382b50aaa08b48d99091241a0cfa004c21d010e052c22b83070f16016c27a810727aa323c7168c8d045a002474f4457843a021c21bc78b2b6e077c8dc8825104612f4262917f21ce682c2c79797095a643a043c0870296115c74e8305086d115e0a58307010e10de305817b023216e4123816d80ce0c6c5ce816d14590aee74e92791e21021e18d818d0576021c5d2863320810aee2bd862f08e9087680882bb01de31e410e433b894a562445f421da0ba0aec94b821d20aa416419d9297086e3df43138594886f4a5c19d85630f1611e424588930c5e30e210ec14b05764a5c82a9297015e150c02d8077130e10dc94b854301de087481b8c9f241a18f43178c18843b3d8c01b90590f163e9c2ae91110206163c25688c72a8620ec985407780b613d408398770c1603bc0f193e70ae6088c28e94c5043a0a144bd807723661ed43f387e9031a1cf438e865127b90a062ae82458c6e0912057c60b01de00ec889817b223a07b405784cb099a133c7f882890502543c236822707964c1c95282b1056a12ac2ee98132146304c3fe870121fd109e29391df25c10aee80882bb1d190cfe401880724fe0f8c48e42bb8576052c21381b708ae159c9e7833e88af109c204814a884f0aec0a5842708ae4172301c3c126c9115e304856709be14c43cb93cf2cca07bc7d38f63005e1464081802f0a3e208441d9284884f0aec213846902960aec21393d51e02012482d83050156207441090b310764344000800b20aa10dc9428f62886f3d8c2939030884f052c15d804902f6109c26d84f523866394b219636884f40c482a8305084e00cc05688250092416c41190e7103a42bc859919f00b605ec01e93d50aba10dc414858f095a02641608f01064643441a9800b080e4d5a21bd63b060a14942908d411e020c8c27990d128ba4a74005805300a219f433f93570dfa56f421b4427a23a3e9a15dc2bb202108b630584b70776308c0bd90b12c4e08b215dc2bb1d19107e26c860109291026318911d0db90eee3db805b0c1612dcc7292bf1846541c2aa91b285770aec82e433f838e07647d7911d1ed90aee15d9058858b136430095fe8577052c9ea8f0102960aec18482c5038e076419f8677064613cc36280cd0002532c8d18825083e0eea19fcfad223a3daa162c30927aa109c05542bba0b2052c1848909067e0aec41280ab199668ec318942f1f350aee162814b067e0c2448487b70c161a5427d919f0812016cc3482ba88131ba4819433f82961edc27d860b06122b5c412919f22fe11f419f90eb0efe19d48fd433fa06204163168104858b102482c42bb8d1a031c15d831d067e42c4c7282c1058a541a204c14b27aa3c04182857b0296242431880ab104a2234aba882321ce2074859919f09f616e412380c7063a0c146a08fa70d0a180c8dc83572b7a237425e845708111b161918305105620c448f919f2a92107c1ab45b7912253e413185ab21f1031e34680c723dd052e093814b0a8b03bc63c414b824e01240a58545014609dc23484911d4115160a58127009215142db90230922028a2dbc04918be028c248907f31763c522a2c127029611a4093814b009209de0bd827689234c5c26d860d0f2e4f3c4e3826f1256)))) (q (q (ReplayFast.packedGroup 6 0x12b428388b7233e05b4a8098312b0d05b601d80ef077212b427b84ed00b605ec0f692651cae02ec16082fd06aa0d6418e845504fe0a2430587eb22f20b0a09fd0490a020c0c165839d079d01e603c813f01d2303c18e91bf1d0101e609f93d501d2018c15b804900f25ac4073852b1d3101e609f82b700924f540748063001201e4c2480e702da05c60749125044a015427c91d7181e5afc9ea803d02f65ab415898b102e2567425541718d0e190432a87110e2e135c355934a82db05c474d4079827e4f54074806309f2475c073807919c504fe09f8e81027e3bd4031816d09da62ec0c999fc82db04fc0248327208104fe031826d0576018c0b68049027e10dc68c8e22886f191421b416d857604fc031816d1d3910de01b85272c9110ce184809901510aee58d8062827f04fc02480630576109e32291748577018c09f8049061600cc34084af2e4904fe17f8063057604fc0c8c31b031a52ca0b5c78b0c6e2ea209fc2ff031a0c6c00486f30d1a052c3e484e502f600f408c8063048e05ac9598a99004204ec130827504e6064409f83e3057618dc5d38b9314562044571419190d6144c0c485790a821edc396880082774f5caf3813a82d70024379868d09ca078495985750321018e03180ef007651cc0b59030883f1fc4ad14413860e0e74165862f06e50eee31b83ce8773016cd4842c3a8c20b620b5d05500c6002437980ef0076016cd4982ff0b4241620a5c6f900921bda031c063206102660b5882480c7018c746830101d24f5407380992c2e1fda073c2b7009212b46078c99164e449419c97e481334b9431887ad20a9018e746806306020264b0b8633090d02660bd803d00b64f2c03bc4ad08260262031c30120aa2b5c412917f00921c2c82c400980121f2403b804900b6039c68982c3007e136c1ea8c5f014663ecb1b863b07724c5c9bf85330296107c031414b8c7218ec6898d110e3a1e440a584f512e90ee621382c381ce401c07380770eee4044073c0770866599c00487c9058601dc21983bb31f614cc98b869301ce021402480a318be0f540a587910b3e452c67d83b9161910ce161842780ee136cb1b804908d205ec13b98e509ea1a82073c2c300ee136cb1b804900121f24c7d80a318be0f5407393170776599c29986390c76052c3c8989a8297136c3e489c70e25039e26d96370c72317c02480e709ea11a48e1817b21226392073c14b01ce3c12161c0770012036427a942100ee151400482c300ee0364024842727aa10cc7168e9906462e3438a443389d64f542198bcd1e1910ce68c99e72079109e9ea8f131d3e679c83842c380ee002406c84f5284201dc2a282c288130c1435842c3801201dc06c93d51e023a34204800900ee0b0c06c4409975e01da1dfc6b50c3e2e52031c06320390b0e1918409060a4284438886f103e42cc16180ac829701240738e91317641a203bc14b203e01dc68683be883f13d4083924a877f00240a58077083e0efa1ddc4b70775107e1ea8e9d18be3c44cf185f920dd0efe0a590588777440c06398e4867f5e7c47a84c52b22140a0a5c07707aa01dc686814b1cee0cfc0a580090f9219bc03b8c5f061e00c45398eeb0f0a00c418794f722c2545219fc14b20210cc63248838856713b42748e308297002418187c9063611745c3910b2466134a063c03f220101de00480c705662c64198814b00ed0cc606380090e460ace94b80ef0f921984384421d8c6e109a063c0c7043a407a121c62d2d1508760639007018e39dc58c8077018e1d7431b96e9113622cc6548ee8818f031c03b904103632c640a5cd191e2104161918330818f031c159864c818f0c1c0d840afa7e24b8203bd01120b201dc0778009252e1f243cf973680ef4164746903100121e1c082400980120f54004807701de31e494b80ef20e61e7c32f907c80ef00240778c79043a002494b814b015e150c9ea80c7095a01dc77a8f0d1d92444475c421d843a002494b814b015e5f742a180ef13c908760a58009018e12b494b80af043a03bc27685430a0e279445888b70dc660c2063c05b09ea03bc01d88392a86025c0c095c4801308740a58009018e090c26d8693010a016c27a9637020e519c2a993b084873a8402493d51e2a13d481185b90486408c83f8ca906460c045074243895a20e4324907f208a0c8c276963b1ac60c049ef962f104a2074163919f120242cc1ab86cd0d92517486884330cfe123a063c14b0012012412180c7043a0024024814b27aa13d473b94210eba4084a7988b1103e2264774833f2fba536c7a5867920110cfe88e875d195222c440f9007203654347c840c78296002402480c70487136cb1b84f50146470c248964308d205ecc7240c78296087406393d534c5031e121814b0012087402480c7067d090e10e8243095e3a02121c00900920874121814a867f4f5419f8ef5195222c440f9043064665bc507800105fa029c0db983506e90cfe9ea8033067e3c4c1a6c3052e490cfe01983052f89090e9ea8cc3045b62ec0c9c4af2085031e0a5821d0012012406393d533c23c4c68194f2818f052c02d84f5095a12942aa8107043a00243498085107200f40bd8099056a46cc2a88049223a182c9ea95892122541c38187bb21fe572c403947724a90026063901f018e002410e814b1cee408c27a8d1300b6) (q (ReplayFast.packedGroup 6 0x663222bd5fd081a3b62047c39108ae023c7db849980923ed2231cecf00923b32047c08f08ea118c248c48f1fdd118e01485fb02ca12d47b8408f88c6012c248808f200243c47a4408f89ba01246828f47262214fc29b9409011e3fea248c463009612d466695f088c7118c79290f11d81123e0248fec890f3b7c0248ee088eb3c4c231c0491e21115e22b840d1f0d115e26e840d2bfa115a222c4dd0889068e189992b3262068c8f244579dc21116189868d325664c40d192b2881b17ecc5183bbb36a22c2076cded077603b4206924508ae03cc222904109c64d4222bc44501e60c4cc6580f308ae26747964457861a663c49897cc888b078c9f190410cee078c07984eb062653ec05d84cb099a133c00c8017003601040d782f504020c7422299db0096032ca7f8831095a2404a0784a6888b0c344ad440d81da491420644378632138ca2580c1008207e2206cfd101da0eec20688d31de9109ea548a34881b49147e8840d084e43c482044279dea10348208f59009607440b2944707be40fa20dc57318b910362758fd111e2569a1ddc0ed248a0eec6fa80491be6103420d8dbb0aba1e2c0e5831332564cac1f981ed061a369c1ce92cb110e10b220dc0ed248a0eec6fa834f081b01246f98d9109da489c6e643d58ab663621ddc3bb20850f3e2719a2b27c50eee1dd80ed079e0124079857b07aa1e2c1868313264a64ac19789ab24fe1b7c3cf43d581da0d3c1e7c3d5079d0f7e271868729090f5607692452bfa3b542fd86930a02628c34e88b0879f410c1ddc04920810d3e0f1932a81db03b47404327b3f60b7a076cded056203b2175c81f05b322c438c42c3862a0aa2158c4eb016f0c2c05b40ed81da0ae461882b1250254ba076c0ed1fa209fea67881f1162628a076c24701da563c13f42bba9ee207c458882522fe18bca4395a68573012482142b198fa3bea13fd2bb1fb109de01391ae84e34b647c9945c84df18dc0c6826f149202c44bf426f831a18dc571426d8296184c24f409380aa5694138809283375d3c19188f910f2495a0b8c055046634ecd3b413f859618bcb7541298d3e1a6c31384c523e61262069c1dd29de22c440f8d211ced020e2f699728013020c03184b700b60024094813e818f12dc02d91c32f9e26f420d400980c60024069804909ee052c8e186cf02e213dc8e1864f00b6041c25b92bf18460f5401f82b9063635ac30589092c4e15544bd81fd2a1e46cc4f98b99018e055c85193b482e312dc02d817b238e031c611964723fa13dc8e1864f07aa0ae418d8d6b24660b64305897b276a0f7c13090a302ad05b627a944081cf077c18280ab104a208c8bf90e701cd020e03184b700b6002426c9317285e426caff85390a6605b453c814b0de618343cb93cf0d4a18e4d2889c704de020c8e39131018e20020b6c06309b257fc2998539262e016c00480d309ee041c90e412989b611a4b1b817b04ee18e48e384f52122470a077c62f08c5039e0ef9797314a04a2031c063200e05b407780e9259e018c73b800901de05b4024814b02e203a49ea80e709f2475c0319a6d033505c60748c0f2d5a05c4158860d246644ba0cdda731e5505b60778b1904d903be031900701de4e14031819b1ced03be0b6819b00c603bc94b827e81df05b403180090de6066c13f803b01de0aecb8f889b1166141c27685852f263baa15dc4ad077109fe68c8e268337066c136c063200d08d63ae8c5a845b5f14a4d822589d63bc20cdc06302da00cc0cd84af2dae674a0cdc06302da01243ae819b121616120cdd7c3203d05b6031901080ef13a43e0406382da01dccf980e900aa2aac9ea80630012034cb5f8c0f09f20ce40a590dd26c218343cb856b273e11b43e3880107c61cba0b6c07701d20154555813f8de60022043c39d03b2048a03bc00900c64a5c0438077027e052c379860d0f2e137cb3396652ac650040b68e291d12394474283230f3105b61858ef5045a331a09fc063010e01dc09f9297084d04febc8807780c6002494b80771cfe3bcc0439039027e0c0426f8ef3064613cc0a5860d0f2e0b2cb3294931f36599c656413fa08202649ef4077810e018c94b800902961bcc03b8e2b1d2a0c8c279929705961e5c30684df2cca394cb338e9104260bfca4940778f2e183426f966500b6599c182813f007a05ecb5e80772c3904fe1829a3b15ae209440e88650b965dac297408780c64a5c0438e81010e01242e39040810f01240319297010e05b482c408780c60124043929705fe0642043c063252e021c09f416d83360c040b6408780920bfc043816d03373464719416d9a321404257880c827f018c024818d0012052c30684f7023a012494b816d20b20c6c03c8637027e2e6c137826104e6169c2d58a2b15c62e145c98ba905d6101c5d5927f16f505b6004814b0c1a012494b81e5121204fc11a9066827f01e431b834f1d1901e618183011d25018e03c80ef007651cc004806300aa01e40778aab0de5018e03c80ef007651cc031816d1de9018e031816d095e016c1129049027e0c0c165971f21165cb41dd95051d76225c008828b098a109420690af34ee066c76542259e2212bcbca416d82da40f400486f302da410403184ed00f203bc01d83b9095a141c458891f0c5e5e5a0b6c06300f200240a586f30d1a00ec07784ed0772) (ReplayFast.packedGroup 6 0x24ec256823f0a0a500c90788b106b62202222c0ed00ba06cc2228e0a8c6309246ba99291b45187e27c832d2fde0bcc70b8db11b0614ac33c4445ac9e4aec22282491aea375404f81df235e17960039540888b13e419697ef05e6360c70b852b2a5d06ce0d9861f1b2a13b4984852d1c1601242f284451c15187e0d983df1afa382c6ca8e090c3e65c4018830f33ca383230fce09057a381a2f4cd851c3a0af470c459faa5e36121efc0491c1506ce0d984eb07220f7c2cf93090a5a17962f28509116247ac48f85dc8bcb17946cd45dd8bd217722f2cdd72e5637122cfc1b307220f7ccec852d09d61424458891f23d6167a2eec6851f0d16861f88509116247ac2a581dd2bc616443c58e168b3f37442f48e088a9736bc6d195531b610f7e021857b26da3ccc2a583df03f231ac2e543df87be152e0218f33036e0c649b6857b07e2152cb5a823d32be1844244859f1b1a36646c5820515f1167e1f884dd09d6028428489492c99152e9b690f126da0fc42758509116247ac9b683f100863ccc0db831928961374bfb83f10af618442cf877f33ba381a1d0c20b07420f520d9c391036514b62fd8dd0893f13ac24f420fafae083a291c5ed1c0d127e0188eee836706cc6be849f1d0e382224fc4eb093e13d46d5956f18d617e4244831529be229224fc57b158a13ac23ace070bda6a020d9c57b036603dc29181fb24c235f474384751c12127c2ac995f091225a2291cd7d1d0e06cc6be84750ae6382424fc4f5114911d627583f103be6a020d9c1b31d0e35f21ddc687304506ce0d98e09008a136c1dd9517092e147c29b8d7d08ea13d4251897489131bbc70644758af62b2caf18e06877715ec2568d7d159634a4a7941b3836638221d0d48f159106ce0f0810d223a011426d808f0a3e06cc24b83a11c0e077caf143a18c72043404785370a7e312c291944283670784086808f09b644742bd848b1afa4e9c37783a106e206ccd0c968883671344b3d81b30ee24d121d0c57b0dde386c30781df12c9023e02286ff0c4214b202ec0ed011e0eec922805c84ff449427c806104fd0176076808f07760e4402e427f87422bda02ec05d04924aec13f445389f201848e89945021e017a17dc54b093d09fe7438e668317136c31d827e80bb4aec27c805d03165fbc38c82010af638ec458881f10964b2417984751cb508fe27c80610d7e0a6c308896501aa29fc1d0823f0782114c56086c305f62ae21d0c3c702b212ac17dc655313e1f92179d697267222920c5d2bb030a15ec0ff8e3b09f215ecbf782330536184450598872d2e06a4452413989b615c45ab868329ad043e02282e10a6e155a02ed7ef25720cb42bd92bb0b4249840fd804509f20184b5f86bf027208e411b805d309e008c35e810f05f60bcc0c583a10a7e04bca6b92550f421a44a20836d0912214a1d0c13d27660e949758701099e4d0a179c32d2fde08e417d8061008a1afc02e8023021e613c95c84f92d7e0ed432a8b27095642d42f282f285f71c4498f42f3808a15ec2e985dd0c3e495417d82f30e020e84267837106da482441e91470935187e1ff87710d220dc446d405d8472011427c80612d7e008414786412b12017425590b50aa218842f2c53f0912492a09cc04509f2018409c8023220e5d0c0d286350955168695d84eb0d7e168209cc57b0c220a6c02284f900c2490c32084ab15720b8409c848b07c62adc32b8abc8b430184ca296bf2fde0a3c14882330aca144c0cf81b72d2e15ec14d97ef040213e403086410d7a12ac282854b116222bc40f88a7259259647554513821a01149d594d70c410eee1c885132bfa168498484eb07763b622e5c31909ba13d42b88b570a7e14dc9e294430b8f1aec35b86ef2689168698485a10626171c2b18f108b8f010c26e9437036e171c28f95e31e1d171e2bd8611335e010c26e943703f206dc97f831309d648042568505116247ac4258ed91e1e65743bf8f110d0e1ae4377837906ca62d415483f324fe5a643f08ed08b434c242d045a7abc63b722d0c04309ba50dc0f38f110d0e521402184dd286e06dc76c857b335e1844787866500861374a1b81b725fe0c4c27592011efa12b42cf94ab0efe684c458459f8c761a1c35c83ab06f20e022cad55b247e61ba1ddc5fb0776569a2b1c0430d0e4d1c26e84f5276251042b78a99003e0a44083871c8a8b0a4417a45418a6e504a289c2eb1721134e9c992f885d7077c17592c884ff4f14d0f426784ce1c62047c08f09a661ac95d827f1fdd134e04792bb066e144c030920f2c26080426985410a8a158cc5188b11166212c8b58e552aaa002c636456384663a6a2a2c541066e483c100806109fe13a425a94ab116e22bc40788a713d2152c255864908ad150603096131ccd134e13f8027066e483c2a08545345a3e1c410916b066e134a2a2c2331fd5150619b852b29ed14be3c299dc8a27012403096131d3a0cdc95d80490a2614ac9078201009214bc35e8499059e349229ec04909a63ef2297d20f009208cc83a452b8bda13a440e881f114e22c456a85d48a2715eccaa44d3896a0b3c6368a6d1a49127e27485ed2cb1062626e876d0312449c7be4475a6763922047d5fd01da023c23a8c311c591246188853c88af0b3c990408fa612023c22b84910bf611d42769905287612b4415920123d6))) (q (ReplayFast.packedGroup 6 0x159c26c85510ba651542d69423258e07d2136d2c70c065d0a117d2bb1d3e0924733418b845e09b474c92bb05e65ac4013818b305a5a0a136d06f09f20184bf7984f114a1904b66422fa0e2092495d8fe8800f001c02e8391172208bcafe8f0d09b213d4b338f25197e1c6430088b1103e4b240db964103a63b7a117cb91045e2e4418789f880df13d4a108e9c800f01741c8800700dd08bec4b8f12800f001c03b9898800f08bc716826d000e3a6c74f80771d4217cc28488b1123e0c34bf0426d9d36012cc768e66800f01dc74d846f0c1a12d40258507115e42cc065820101422684136828302be16fc0038029333e56fc2ac911f1c8509b60f28e54845f01dcc4c8e9881a71d3439440b78d0e136c29d80d280df01bc05b822e847f1bbca5d40b780ee02da117c077045e3a6a038c10303860e74038422f896a3954c9b8e2c81a7023c010934b226e51aa037c07701a602dc03741f78d5e41d20c5c6a7210101be0fb806f0ada04b4684973f1cd904b67578e6b0be639c2037c06f1d45034e069906f04d21af474e907b03165e94a7940d381a61a1c117812d0ada542427380b6825b5ac425a85071162207c09692c8845f191474c8e2d009631b440a90b31352032c18e82012732008404e41f7896a142c0f0c8b322d6397c63640d389b604340f082692756023c29b80d3288657f465d418bb05e3a72096c12d03b23a62096d52f1c89034e34383150b8d017602e80d31bc1043e1b3981881a7034c02e900681a701742cf84b5025a179406987490217109c28540d383161374069810b16ea5c1c03096bf07221504b07810f15de4bc4a6b871d0e725e0455580d5155649740acc68d05ee4b5c05897be821f034c0c584dd045e07da085c12d0bca034c25a86bf09f20184062857b0c22043c0c28749126e24e40ac84ab1472052c36886cf02161f245178a3b116610f48b5807305561ec4192953d10da1d9449287aa82b3034c0c5804903ee05642ab85110a9d07debc080d2821f07dc096857b0316034c27c80610722043c13684ab047e483c2bd861109ba1794cd282db267204e492980b1059e297211fc4dd00921b4436c81270f9262d411f426d89ba5e04117d0b53349043e03096bf03ce043c5af8aef24c6144c2b2410f83ce0d1408783b702b22a020fbd22501a5062e096975301a504b628d80d300c22fc4069834101a6012427c85c9025a22c4085412d92f2207c8f592c91cf2393c73d85ed0d09042eab4901c81a7062c096810b01a6179425a850b116247ac48f85dd203d062e09680d303160e44297413983ae072c7c3412d8216034c0c585e50af603fc09c812d0de615ec4bc81fb12d104e60fb8751030a1d244a5412da24a13e403096bf0af60e440228b570272174485a84ab0c82008c096897912c9062e2bd810b12ce13e4308818b09ba08bc37981270f9208a4133c23f220a57943e7423f824e1f2423b8ade845f15ec069810b031618444b381a10086137427c8061062e1a1c62e93470e2e2a6442382ef0956145c2ab8579076e48e43b683a50ed1068627c806100bd062e085857b0c22259c06980ff12f207ec4b240d3821613e403096bf01a608cc2b99801096a483c07f84dd2c1e52140c287490daa12ac2a8818b0de6179426e857b072206841178a0d0a3e2aa47be8a2d24960bc43988a33082228f20c5c5e50722062c7be81a10a3e08be8ca881b107e514c7a740d3821613e42bd896701a6137411786f3024e1f2411481270f92184c39f87c909ba62d43cf899e845f0e44b5f84f901a608ae02193e5062e1a1c62e9347269106860eb81dd1e75034e085857b01fe034c37981270f9209b2069c10b01fe449425a80d3025f08bc27c845303422292085c51b021639dc13b9020821708fc0858e7b205e099c7cb410b82160b6471e83d1016d042e4bc80610c6213e426d85712d7e15ec1c8854116ae25d4a6b80452376136c19c833d05224b0492e8023021604b4097926908da4d1430591b3045511b641e969108da1bda31ac8a50e2e15e4423877b2df918c62bd84b501a613e4030861f00bf483c4529339216a017cb7e461f85d6011492184db09f2018434388a506721c5c32a84ab220e145c01185790aae0b8c380876d076e0e9435d848b30490bae8928c0f09f2018445283390e2e42d4a2b423f847e39ec175902e847f13e48da823e85b3077430f881f05b2408230fd2c91ced08fe25a84f900c24e5c2f480d3a03a13a42f680d3047e38f22f4d94305de65122f2c5fb1f89167e02e874a8a5f0c5c2b143a1824e05244f8422589da089211fc02734dd06ce0eb852f08b103b685983a080bb017407681b3248a03b402e81b3047e01247048d7d05aa0aec6e844458092382211fc0ed00ba06cc1c88445047d127e7c382491b8909fe70b827f1b890d6e6c182491ae908fe95d823f1c1618c470482f389f20bccbf7423fa57608fc296857b24c213e4b5f854106b636146e3855d0922387426d857116ae54ac28f84ad232a209c2cf435b8a5a127c6be423fa57608fc1ad8d851b8e376470c884d1b650d6e318861e847f0fc42bd926103f613e411f8dc71bb2386410285e90c220bcc523423fad6a0fc42bd926103f608fc1ad82491aea37548d7809f0bc90d6e6e28e171b0609fec318dd6847f13ac022857b09b6184413f9243127a) (q (ReplayFast.packedGroup 6 0xb3c1ce8a1482b3010cb5f8061239613fc26e910903e614ec963961528f60b841ec8aef0682498c38e83ff0e720562179c04900865afc8e584ff0722159cae690790d123df4a1192312e8e181c0c287492046052c3c38a3c847f0204092800700ba0e4427c96bf047e407c13fc0430d0e0c5c11590dd268e423c54c423f808613e48e584dd0d2608fc134c6f3024e1f249bf82290c2a11dc586423fa042010c25a86930de6472c0388749030a01c41c885670d265afc27c84dd31a248bc0918f7d284628c43138a3d0846620a087c10f024d0206003812500ba02040d1c4d9008f018434683411556669493180ff008e052c91a4081800e020208bc4f92b12045c178418b89ea08ac2974125800e1d2a040ce77004e408425a830b2e490176003805d2035001e04080071bd9023e89684a48103001c02e83910102381404784f7066e04941e4408f810201740038e05011e08fc0d18043062656e492281232232062c7048dbf2cce0e7411e8e070bea09a41018d9484d32bc4377861515d9062e26e8043286e06dc92291191b6218146c499952cce062c6d7423f8086137418994372b7206dc7058dab1b7e18bc186810331065d2490541a3a23237420c5c5cd32d1023e040804300ba001c1d28e048103001c02e8e050102023c6be80c5009257a4ac782d5009213640d1818b01d60734a4e84bd0cea53e421e408f9b2a38146be823f011d062e0c58db0811f13dc02484d90d1a479467a856d04d200bc0ec80a7103e22c465486bd011e0eca134cdb1011e36ba11fc1190c0a109a040c007010208fc1798d94847f38241348d6f047e0bcc6c1423f9b0a1a4c95d835a81030e44003805d1c0a09fc11f8d7d010213b470496671b5660e421ec02f03d25a0a11fcd7d010236ac21e8e07005e13b47048315047e38342f981d92d0510f601796670d7a0764bfc427f800e35f4134d89d1c1507a62e68e06811f53dc40e90af1b564ef46df4081810209a4047843d087e07a413f82f31b163664c318d8c887f599c704443d9b060bcc6b743d189d23862134c081011e0464302869318b602de6b7835b1b09023e04092bb1b2902066be808103d20f4408c8605011e09a405b81b71a5210c6a798e0a816f0c540f480b684d338746eb8dc51c2e53cc0dd9966811f07a427681190c0a599c70e8dd71b8a277421f94f281030f4404781190c0a4abc13484ed086238746e28e17042653cc0e38080886307bc1348315016d109e2188ca8811f4abc0f792c70a76312c6c1863b0c72023c9269107274507a60f4861887a335f40d1c1190317181462d40298b9e383a003c05d000e00a40c5959509ee0f4415892a72bfa3b5475a84e10d1a068ca7c99968563138415843d1ab2a57f477b418b831606ac27b83370793012488c84dd06261a34c9891e5325633d409185970b3a1d5c0fb8380866f1374158c1f3326106ae024906e83170e44aca8669024b446426e959509ee0c4c197868d034664c48f2992b29b233d4242859b0b2e16743ab933924fe048c0c2991f061a23645744029800e49140144123875614e4ce44071a3164b1ca6c84ad0c4e0bf4c414029800e01740388123079240f477a9953254e41047e88f59035600a418c84ed024a07ac8c887a30402092ca61412589da3e74a1d99911055048e81e98ef1dea4a9c0c292a71fa206ac01590431eb20c4c0918f9d03d60c340e78a068247012c27681b92876040c415882d123e20648b598910245042e02080f32f5101c61c88337024a01c425a83d10086471478883191db2666c08585ff0bea32e478a8f0f0dde14c49dd82b080e301c425a83d1008613740c584ed2bde109c02191c509da00aca619667323d109e0b299b91e61062e8e29887005650e42768f37298501c602184dd286e010c8e281f303d606dc25a8f87009613b403896670316040c62b8fea831700ac7a282cf2fae05f2038cf47310e0b3c03841259e1a062c213804b096a10f427a8f6f1aaa41bc092822b1f61109e02584b5084e10f6c79906c884f35542e5906e866f0cdc1a243d180860e9626e9950868b57f47894337896a6212117c30d2149007690084dd03d65b9cac9948d298e4d7400e8b7e83174c247f440078316001c024822f20810c962ff99712089078639c863e83170174003818b03c24aec024822f064a0cdc2749074866f012435e832503ee1414458881f259227740e9804905b23fd2192c049334641ba117cc31031507860c58007009230c4360418b800e0174740818b1d32012474e99a3066e0b5416c84ff241e12d411781e10a150b6626c856d334908be3118e9a83c322dc40782011caa3a6c2b084570cc619243d2959a8317062cc7e82b3096a0784283418babfa38ba003c391000e062c740822f20850a0e27c97ef2d2e4ce486e422f89f212e4ac4984f049608bc27585071162207c96481d318b63f5a117d605097208ba136c7970dde0eea117ccd7164e32641db83b52759062e00395fd1de9001e003805d031608bc14182d905e609b2178cb2721da1f8a136d2bb0d7a0bbc0fb85051162207c96481b709f20184bf7982f008a14ec17093f704da12aa177c4eb12350b661798e9c856314e429994b9276e18e49bc411780c214cc08b85570046123464c4283acce3a74158907a845f30c41174277993212b4bef98ce83eb) (ReplayFast.packedGroup 6 0x3cea064c4b1005a2264241847d02fe0adc23d80c91da605a4761420d8082079cad780bb099a610a0b1c4b102c60adc7e2820d066e3ba2106c2b7064e00b4258847d08f652ac458889909063e440b4d1eb0bf61574c8281bf293208442c241639f8a060c7a7414180ba1ddc0034109857a086c02e800708fa058c0bf976d000e11f40a0902a819304247ca8cdd19c20322084c04b08fa05fc25881091a36347c106902a82c7086c123804d00ba001c01684b108f60124144834f26c60ef4050804b07920f749b988971142226c859838d103622cc96189a927e633a4a7782ab087605a40b18d1f04310f767a88cc9198a03221e4c2890962042464d8f50877b3bb4c7a8eb2869f039427c98c72249086e02e800704360bcc15b832789da3ba2179d76d203d0b36810988f203d086e026804900ba001c01684b108fa4d0411283170a1a5f74652404d80ba01340038e77203612c410d82b71f8a5fec774421b809212c47e2976929a105fe27684e931c5013602e8e7700ba406c02e8007096205fc02e8e7700ba013433780072036086c2769769009266aa10dc4b127122de44588f4f103e44746b48f90809b0174003804d043639da144c4eb09d240b210dc4b1203605fe0ef932933da4072026c05d0b720a24062817f0092091c00384b1057a39dcb1d938903be4ca448c91451a2a40847a7881d0e4e1484275911d215e3e4494e867d0cfe204c474884110a20b34005804d2a8a4d5c1fa821a859b15749948821113645ac40e90af09622ac458082cd2be90af602e901a8513017400382471dd212c473b963b20364e240ef8d150f3905fe02e800702fe091c15b84b108fa0a248138e7b0b0a349c691902b03be5052144c2431dd6389c15e8eec824b0a14092828882ff001c02e9513056e12c40bf82f3204e51bc73d42f3b11e12c423e90212fba2424a769a4703fa0c9a0bfc05d000e091c23e8119223a0bcc8138e7b0b0a349c691817f1f2d0bce003805d2a2612c4170c47d031a12e4370406fa6ca1b54359405d80ba001c23e88eb05bd017602e800700de0b84afe82f3069e0c64a6c84b11e1e57cc45888b3103245ac1de93ef00160594c2d43bd809255cc760434fa9923b62179c06f0626001c02e806f05c257f4a6c82f3069e0bcc0b284b1077a57cc45888b3103245ac9f7800b30b50ef625890d51e3d0d3e75f834f1d790bce1898ed909c207c4a7d42e180ba599c003805d00de0bcc170856709c213d48f28f12874f597c78842f380ba599c0378313000e017403782f3254e0174a6c856709c2001ccba802d09620e9c240851f1fde3dd40b2943d1ee25dd47db43a789da225c450889b2166206c45992c327e65fc47f742f3b11e0c4ca6c92a7310e25aa040c6090ace13ec5f7808080df001c58a8e2d00de017400382f300960acc258847d09720ecc21a83a70a0e0b0431388af216626a418e84df00920c5434393990d761904af286588767137c13642f3800e00b41798e9c80df001c25893c900dd0e9695e893e86b7012474f406f86b601bc02e435b800e00b4c5482f2854b154438e868b0779017602e924505490d3e31b8aae85ab12e42a18c06854b0a9402486bf00ba001c258835b05aa0d3c1d28ebf2c224dcc243889b116653bcc818f1f1e4e44444848462874b0124c6d8edf0bf600b4258847d0a025a2a1a7c2d506b60a9402e8007005a0e941a783c92ec60eca1e4c0f3009200b4258847d0a02120cae4889b11665e141ee86ed1e450d3e003805d054a0d6c16a834f01e60124258847d0a020634c0243b39d7a584476e43a585aa0d6c152804900ba001c23e98db074a140401684b10906572444d8edd1166628a1d2d8db069f001c258802d08fa01242808483113622ccbc298a332e23b8a16ac35b054a012402e800707660e9416a834f009212c424c91111ee50e96c6d83a5066e01242588499320a3fb21d9c243000d0e9602584b105362694c6e88b111663214c8f435b854a001c7868049048641ba19bc4ed005a12c4a6a820119be4b0c0af882b29060e5a193c4ed005a12c444d889911665ed42a342a5800e0a94ab98f1285c3623c78842d589623fb40c18f72854b5c2c0034243896259c4872423f8ab2317202ec007162a001c02e823f009200b425882a505c20b54c2582432b163aaa121c02d0962090a170c049005a12c423e92bb1cd23a8c46f96a0854b012474e82e1292e00b42588e670c5a0a92170d497009200b4258847d1d4a39a416f976d212618b432484bd113e5a2c8bf880f0bd617fc34b866b1d521dfc3a7919a847f0174024800705c20c9c19b823f1c650cde159976c864f0acc02e8049000e00b49718ea485c3017400382e100923a7401684b132e218cc241889b11665e14be08e3685e75f0471642e180ba0124003802d1c5e5f04752405d85c20174003847d066e0c9c179907b096213aca688fed09625814c70835b1162207c6b48fb486b753bc83a42f385e641ba19bc2e100ba001c74e82f388fa0c9a170c00705c20bcc95a8f1285e73a7c170d573000d08fe64e8ca101923aaa092c20102be337a02ec0073152623c74f4007800e01746f0408189c253e434484f703e244a4304917728aa43242a8933c80bb001c8038007024a020411f805d0092407c02482f305b6010c8e5839102b21d240c281231e9e))))) (q (q (q (ReplayFast.packedGroup 6 0xfc40e382231c3213a42ea422387e212b419684eb042217546e14211afb25e2c5da41c79aea3754295932882d702ec45881691ba657cc707416987e253bcbcd85048177207c42593291ae63604b4c8d74810300b402e804d000e020405d847d04964914bde831308fa08443cf81c7031a05a4186816a838f08640e38793035e1e14bc288b123d64a3c342858d1b8e131c2be4211b2e2084210cc1391ba606f46e04211a48a3814108847b2e7636fa05dc04d01020c4c922805d005a001c024868709c610dc10d801b05223ccc0db80bb0432071c0f18007005a5f6ccaf8e0c8433138c23e86ef30c20eec398864281770c4c27184370436006c79981b70d0e012492280bb0431086e9cc836532ad08660e381af03c6657c108cd9d1b8e64146ec41e38ab258b20e3cdd31b82384c6cb8e1508be11ca0d7cddb1b3e64146e440bb89c60c4c23e86ef30c20eeccab87310522190a040c05d009a00b400384af010202ec085c10b1b0502ee019890b1c2237146eb855d0bf653a44dc84eb1c3e65c470e4081a4c207ec02480811b7e02ec6bf8d6f320a35d205dc75f1c263674bfd8dd881030c5423e84fd065a5a5cc27914d0042007c00d80e1047208dc1ff9135017635cc040886b0c4102ee02489192652147c40f8621116253ccb81405d80ba013495380ba8283071c6df40bb809a00b400381410175042618690ea8177001c016804d00ba02ec08493c91b06137c0d7826d1b0d06be6c084e90be652f205dc05d009a4a9c05d408f89ea023a05dc007009a02ec0168141897e35f2085c30d2e6243946c2889f32e245fca148d86817700b4704966700bb050402e804d005a001c108821903c6042c708830d0c6e03cc189932b0176030470980170036132c2679731284e0bd425688ef063a129c4548ac2821702f40f181af06264cac085821b0bda156c1118db30c6e18a2111c55b0f1611ec11181dd0489088e33b855b1b12663c56e88ee843738646d78677061a4c120d7ce170626156c2f681e301e6042c05d80c11b62006400b84cb099a0774a8c858b035e12b44618201094a229c17d42198432383c6e08e11248a0c4c6cb810b0b7636b210cc219095e0c4c085822d248a086c1118da10e0a370a111c78b0502671c6d742199c2e37142f692450626366c08582af1b610846026814101e608440f18223239e00649804169b2e238543c38168842300b402e8007009a05047029245042212bc10c83130216086c27682410bf2140c45891eb11321a149b98da0848309048888dc732e23722120cdb332e236d210cc31302160862116c1cb03ba368210dda4d1b150866275847b2e76326c6d0421188fa32446e2911131b636c20e2d7331b050506003802d009a01740a04169861a54120a0c47d0282324425f8bb482834f246be405d809a01740798007019311f41e7405d805a001c02e80c9176a0504003802d00ba032470281df000e4ca440f88b12ad25f620a0c007005a013402e80c9176a38140248e0b223a2b14994881f11621c5423e8dab1c1a122427a93e10a4e182c313953106160c541df40c9809203246be8049028255cc0ef8e1282834ca43af881f1c265e3470c40c9a23a35f456280c8824b36746388e188227383c6388d9680bb00b402e8006821327d4003405d80ba36fa064c9190ebe5c0a02ec04900ba382c3af8d7c810335fc8888d7080bb072c4c1404d9bc200b6003847d00ba0504064805d000e0504040804d056e03f401691090e9225ac774402d810201740169023000e050408482b704863ba2084c4b108fa39ec2c28fcb09da5fb42ff8b78810301340a0839102120204003814100ba407cc548e76821301740038141059900b602e800702820adc01680fd09620b8480f407d89ea159c2a8851d022645c412085e0805b01740038141009a11f4016807d019305fc179407d83e2138430682b7096211f41c88567225245dc28f80810f2a53b4112889709ea42cc03e912d0bc2080496185852cbe3bc203ec56709c213d45f78535249500b6026860d0f9201740038141056e00b4258847d2a2603240bf8127194a141c28f88b1103e07143f9821102120494713816900f9042615b8108842301740038141056e01340f781251dd1071615b96bd0b6204260db81e5265239e473d8e271c7a16ec72740c9800e050402e9513005a12c423e80c90a3e329427682e10b0903260268567000e050402e95130c1a12c423e83910192042427d947111224cf44848bef04221e543f990a30432055454a868b097207144e194f907c216ac20f421988fa0e440f78363083d0846026800700ba050408488910f6e544c30684b108fa16c4131880109720f8c4f089b713a1042615b802d0962042410840c980ba013400381410c1a0e4406487950f1e086427d933d0f6e1a541524219800e017402681410192544c30682b7005a12c410882190ace084415b802d0962086c4b4822d03b20c3c7a9421b84220adc11284b10b560e9210cc78f0ace58fc0f7911d0996543c92e8969045a103c4e440c98ace183415b84b10b6216b40db84cf0b6e089406482119cfa623c73d41699c4e0c3c2c24163985e5372084c30b045903264df9328809b0424026805d000e0504c08901b056e12c423e816312ce05fc5bc88b1115e22648599373019208347a883bd2c36) (q (ReplayFast.packedGroup 6 0x6ce702812d0a5a176caad88b123d636ac11f858a828304b470289f5025a0654296955b116247ac0b3960f043213ac0b384e30d0e078c2c6877f028200e4b554065862e01920cac16713ea04b49b18e0509d6141c458889926e636aa0b5c52d1c09059e0b38169825a0f7a032c687003e019417c93e92c05059e257812d002e53cc458881f27be35f20a9c4e33189050e26f8687062e60ec0a0819d226d050634398d2825b00b425882c906850496b86825682171a1c18b8a8280e70b248f4814300e503b622d9758816f13e4607920f016e03fa05dc4f931ce483c05bc31718ba4ce4154409fa9e622cc8b588b7233e22c442f884b09d6018416495ad23d20d64b91800d00160c7414f8bb7241e105c20081951f0d023e72185271d3102063a087430d9901761199124809b13b402640298a4600a2026c4e91b31005e04080b709c2013404f81eb3262001c016804d00ba020404f80b709c207ac18994370182009400d8dd10176005c704830d0c6e023cbed97d90bea5592047d65f0c6e5a8470c401789c207aca1b83131ba2005ca6c847d1c1203b4303948d23f21e5425c808e81db38346d586372dfd02ee2b6847d2cce34249cc836500da383205bc0b7013e0174026802d000e03b405d8d191add03b61978061176e042c076804908fa074c994881f11620494ab38944824b242cd07410b809235d46ea8dd709d2542a05bc007005a0504026805d0102027c6e8810b0ada0a0c18a8d0901ee059c0b48d851b02361c096820b0f4e606409288b7036e02dc46b911b02a60c844d6416982ce05a470c812b1c4105a60e9875e82cf35bc6ce82dd1b3d0506040802d000e599c085ce092f7635f205bc1d3039e35c204fc08100ba01340168007013e02dc0858dbf248a138423e8141037a059c276820309ee0cbc346831323ca0bdc2ac83f303321ebc45a9567128a141a0b3da791b3105060248d8d1bae13b415897271b45042e05b80813202027a05bc007005a013402e8081013e02dc0858dbe824b606490f96ce8217491418994d91ba236547058dab1c0e31946348166816f0e44003802d009a0174040809f1b7e13d405b8dd11c16491418994d9037a13d42708567047636ac0818e0909ea159c18686372aca5bfc90585eb1c1a147c03e80eb8b5a1e5492540b78ace317204fc05d005a001c04f80b701d6012405d8d751b02360c3838d6e81d702dc026802d000e02ec5da8049021502ee25793c8816f001c016804d00ba020404f80b7017636146c18bb52cbd02ee23e93c92f76324205bd667062a01dc11e80f7016e35cc6ba8d811ade06f42b082050bea05ac46a897d12e2096c2d2841d130902de0a09329103a02dc05d8dc701d6370a05dd329103a1d7c09240b79b1a3e1c6388dd4813f0174026802d000e027c05d80b71aea03b6d3c8d80816f12bc05b40bb88fa092c024810b016f0504bd6409f800e00b4026805d010202ec062847b050602dc04f81c51b8e387470c8cd3121613a42fa881d095a229cbad8c98813f027c6ec8f871bae375427586770ac24ee466540eb8bea13ac01981412d0502ee040804d065a61d4026802d018a017405b8007181e382448597db049203aa040c02d1c0a02ec040805d009a00b400380ed02d249140d7820f0092365427681b2841f6a146ea4169800e00b4026805d02d203b20e3c4ed244d05a6cb8879331ad03b605d808100ba01340168007248a3744076816900ee06bc0d9d5a70b4222c429391eb0a9506be020810d03ce50dc26694d303075144a52416981da001c016804d00ba020405d8dd1248a06bc0b48db32fb6060a0b4cd9d09da075ca6a82012fb605a20d7c0ed000e00b4026805d010202ec6e881af036611f46d58527192217ec2ca41b38306597c6d841af9ba249140eb94d5040213ac23e824b02d317eca5588b1117247ac44c885b04b2057c1cb851f30de12046cd80011e7903b6003802d009a017404080bb1ba2491418c82990bb60c6414c84e30d0e521407697032bc63862076c4af030605a46c48daf01da22ba0d4c2010d95044e63a84e30d0e176c6d194850a4e578c6ea40bb805a3814040805d009a00b40038391017611f408980490d1a139486581a9351631246228d811b0606cc6b741a9963635d20d3c0ed2fe9044e6e880bb022636146958d9c822735f42759650817711f405d811300921a3427f84e521964794c5981d709fe5cf4346832d2fde08c40d48bc5034e0634c95913f30260da41b8939315b25ff43a98402822702ec089832d018a02dca9a97ef0a5608cc70c82491c2d044e196984f003e2edc08984eb07a1044e05d81d7309e02ec27c8113095a5622089c5fb0a0a22c440f93291af902ee1968d7503be5fbc11981c6810300b402e804d000e020405d9245035e12bc10c97bd02260fc4b5a878b0b1a439c45a89a5303d06be05d8313248a086423e84e3086e086c14884af035e044e6e98dc11c1e044c45795f2835f1a1c02483f12d6a05a445891eb0b1a1dfc1dd86bb0dde0de432196790c261efc0d7872b0fc102ee10c81fb017605ae07b823d12ae083c6ea8dc30406366205dc21901760cb4257816a838b127c124978b1c2d05ae0b58d7f1b02612c27481c482d7242c9948e110a56385a05dc0492d2e0fcc0b580bb1ba608446e040bb895a0fcc05d88d1065a) (ReplayFast.packedGroup 6 0x599c2b5856928864b1c54181a105fa0ce419e87c7063a01242b684db002e001c1a4819501b612b459382f12486045c29c85990b2600941db806f0eb61bdc400845506ae21c440f80a91af9036e6be96b9118102ee06d80bb02d213e4452868709b60124b5f81a1063a0ce409784ad164e211c9b298b7092504be02481950052142c45891eb03160bf4097830b1afd04be014855909b604bca2286bb0efe16345628d7c825f23ec23a8d7c81b702ec02481690342059c024806109f2005c003834901fe036c09782ea817701240b484f9114a1a1c26d96bf002e001c1a480bb28ce05b4a42856f063a0cf492e81950346022c17e818b095a2c9c24998b7108d022e34384db05f21aec00d93590115068e0248017000e0d24b5f84f902d202ec18e8195114a15bc34384db290a05b4a958b57095a535c0c582912f0d065600b800709d646fc6c2418b802e001c165972282d3005c6f64163802e001cb3f834905920b6c3798057340e2d420a1c60f01ca099a098c5d70dad0366093814916a1030eb90955a8107460c7f74075878a40fa028c11f029500b600b800700a200b416486bd2bf23c42016c4f900a200b400b8007010a0d2416482db0106146c26e804307b612b406180d903ee09a428581591166621c03a40d9802e001c1a499352b9a621c0c2868d0de62882061c017000e0144041802d07b612b426e83490a360b6c16482ff01b207dc30891b713262c2c05880c314ba101459440d980c202141a4816d01b22c4437980b30682498c1ff925281b305b42dc806109f25afc17e80c30ec61bcc0a5868d01662aac1a0926323ca1f243db9813169202c489f94190ade29a452a83cd0e3a10e438f8753124204c453240c389f20f9a041c01720820146016808500a2020cb338017000e0d24c7883170d0e2a0cb3c850d09c6012406181eb033a15b49e786f701b2050c82940c3802e001c1a491c9269603f400d80c28107005c00382c906920c5c286868702c624142f3804308fe03f40db827304ea158cafd8017000e0d2407e82db059212d40248077268e0eac0b480831d760e7417f81348107020c2f699dd0aee16020b4c2531d79058e00b8007059200ac00b824b02c5050e16481431d6a3be477f839d05fe11743d385f306b221c443a885f119e0014a3c87de82c7561477a4051805a0c5c0248017000e02141a496bf09f24534028810b04fe0652028c02d2d7e0d3c27c8c5d062e453403084e30092021400b800706920b2416d8051045602dc38b86110536195458584ab0a2e15e43b6877b16a6104459440b7ad7e062a028c0510496005c0249563000e0b241a78349016e0c7417f9722825b12e4308829b167d014627183170d0e012416f816d290a19049a5402d80a200b474e4051802e001c028802d10d23c4202fc34905920b6c4cb405180be00b400b8007069213e4028834131ce17240968141802e001c1a481a2825b12d418091c1139e2084274916b0a7a4202028c02d002e001c1a486f300a20bbc02b86bd0a0e41d41b3907a80bf0504016c02d002e001c4348049009612d4cb78e9e805b0214016812d1c5a005c00382c902c612d417f805e82cf01842f4861e80bf005c00380493092018427c805f2e45058e00b80070d0e13e49d882c92d7e012426d834931ce05b4a4294670ade0c7425a816706aa0bf4a6f81631531059e024919f116e5c3a096c12d002e001c0248301004e12d4b928f12825b1a1c0248017000e0d24b5f84f900c24ec4164812d0ad615a4a218a8305fa4704412919f06aa017e18e805e825b005c003804900a204b427599f508cd058e35d86f705224dea096c68709f24ec40248017000e0d2409684ad2b122c9c64c8517035a162431a412d802e04b4003402d805a005c740402d805a005c0249563004e0c2c125949a805b012400b80072cce13d401681631dfa412c0308c0b00ba036c25a82d11fb23e8c10081d511ed058e0138017000e092c1a6402d802e001c1a4802d01f1050e17f95aa8283005c820412d804e32aa060c45d2b69014600b8007069200b6bd098e6802f12bc00b84ed0a0e22c444c90e5005a04b4222402d825a00b4705401780a204b40608016822713848f2402d805a005c0a0811318ca0a5a0a0c051002e0d2415b802d1b29044e028802d1c11019612683f11c1d00b6016805100c903061a4987e80cb12c46408349056e0e9a028c16900a2059c03280170692030407e847d0d0e0c5c0a1983b033a59e49a540c189f2019400b834900a213ac0b38049062e042c86e819d0c4e2a64ac484ad32c501960d9816700a207c400b834909d6138c024847d0d0e0c5c03293e528d21c948c8802500360be460b8449068e572c1e380c102c6147c65284ad137a12a2060c2f9269644dc94c4051825a38140a0801702ce04b40f1805107e20714aad88b7233e0d2407e812d09c60c5cc1d80c1182e07e418e95bb022501460b380170282078c9b184af09d604b423d8507116222dc4578899233e42cc9b98c511b5e362462a855b01420c8ccb78add28ba157c000805300a219f410b8ca50a4a148437e82ff2b7a220a0f1c017028204b40d983f12ab622dc8cf8349025a02dc18e95bb1ba106ce1a78166832b4d9416f414189ea005c0b38195028204b40d981c5869203f49c14141832a13d40b3812d0282))) (q (ReplayFast.packedGroup 6 0x7a2038c0250d260f6c256805f00c213e400b80070a1622c445b891f233e203c181862f059601c41aa866d0cea0c74324950934ce483a02fc05f01b2137427c8061008e009400b80070052142c45b880f24c6479485a84ab0c92656a06cc4dd008613e40128017000e0d2434986f3024e1f2411480d92cfe09a206cc0250d26005c0038349024e1f24023802902860e82016c0471afa137406c99a70059036e023816a81b3017c01695cd0cea0364458891f00e103660238430805b011c7028061005a011c296805f002e001c285865d0049020e0238e0a80e3005c00380e10049017e0128693095a0f6a023c123008e01c400b8007069203e400b800706920094349807105b60b4418d83031311011e06c84d900e2005c0038349008e020c06c84d909f2005c003802506921a4c37981270f9208a40128693002e001c1a486f3024e13e403082d100e20b6c02f80ff023a0c748d58025002e001c25a80713092036a08ecb672ef255ac59b87d516a1020e06c84d900e2005c00380250692011c27c85672a120b4434983490de6639c16d82e70105036625a802518b601c406c811d025a04860908e98825b005c00384b5004a04b428541218bda3a6a08ec017000e0d240388cae81b3005c003834905b60b4401286930de6048408e81270bf2036208ec071002e001c1a498e7063a0472090c0711d31047600b8007004a0c0c25a8017000e0b44038972309d63a7a06dc12d0a0d027e08e814a80e357f409080db2bfa048404f8017000e0b241a484dd00e2009434984b5027207c42f382fd0d1a047ca7c814b024e352c7874139802e001c164834905b603f488481851db204e44a7409fabfa027a097c30706b1027e0908f0d013e005c003834905b612d416884dd024201c427b8025060e1e2c8f2802b0c5e104c09f85592f2e02ec75c812f11e6105c0f6916b10c2297c2458072813f005c003834905b60b44090807109ee009434980fd222e06244cc9761096a005c00382d1004a027c439840d22d633dc7864139abfa666a097c025002e001c181909d0c4e1e2ccb583ef017504860908123804a005c00382d1096a0d2416d8693031a12e454b4121825e04e4b3f84b5002e001c1688071004a0d2434982db07b604840918f41060618bc09680ef073a63544308b2113162c142f588f3091602c4338412180c2048427b993502b104e603896ed025e01847f484b5002e001c1688071004a5d84181862f027e053c34f80bb1fd623bc2009263215e08040598f8702724bca097c017000e12d41688025013e21c48cf891f116e565c117412d916645ac458885f05a20c0c01585f681c30c0c852408386062c42038c0250d26005c00383490de601c404180e1004a005c00383490d260b6c164818d16b25b6c2804083810601c427080250d26005c00383490de60b6c164805f1286250407e81f10bce0bf407084b529e656fcc4188b1116e1564313891f233e3df4ba583590efe45dc2d981270c1a58343ec8b6281c30d14038c071004a1a4c00b800706921bcc0704117964e0cec8768bb680e3020c0128693002e001c1a4857b0de60b6c16483db1286250425681170cee13ac03895bf29e622c445b891f1202203c363812316460e241d68677095a189c24586970ce619b45a587210ec2192c2874117804a1a4c1ed8017000e0d24379805f05920b6c041967f06060eb4588848b0162045c09381630f922a8208bc4e10ace5734a1285b482170e3c09340838106005c0038025021612d483894f31162247c3178303284d042e00b8007004a0d1438c82c51161020e0128693002e001c1a486f30106038625c824b06920b6c225409f802e001cbae8024810700943498017000e0d24379851b05b60b24041861105362d42041c0250d260f6c2568017000e146c0419071060600ac04f4083804a1a4c1ed84ad002e001c1a486f300be0b2416d851b06062c440588a6301c212f42758421010503860128017000e0c0c0309723063a2edc09c40db802e3bd205dc30306e501be0eb88f4805b0394a604025804a00b47044025804a00b405d806f002e001c1a498f1002e001c165834905b61a1c18b99091506005c6d38007277e094a05dc06f009200940168085002e001c1a480bb00ee036c0708d973236384c707832305fe0c5ca49847f04263702070c017000e0d2416d80430d0e0c5c9f2947308fe14349a381b703f209d413983ab002e001c1a4847f2d6a012403b802904f20d44351838081b700940248085005a01bc05d8017000e36446fa8def1be20c8c2f682ff0596030a05dc169016f138c34394850a5d01be01680250092005c0038d951afa62ec705406589da3672012c02d1c12009427c96bf005a0214037827f0092010c271806109f25afc00b800706921a1c18b834f18ba08ac05b914d268e019430887172486195425684ab0a16145c85a88b70aae15e4070919f076e1db43ba831d0eb61ae437b880108aa3e2a037c025005a02ec00b806f1be2012427c800706920c5c1a78c5d021664248a68dcd0ada4d946d38dbb0ede2c9a05dc02d004a01bc1a78017000e0d2416d824b059604b2037c01700de599c6f7406f802e001c9a080491bea13ac6e695a71172216c45b919f0bf60bfc0764025805a02147048169009213e4b5f8017000e0d2434388a50176) (q (ReplayFast.packedGroup 6 0xb4026806500a2001c00b8ffb05de3f2c353932e809b001c00184b7007e490c001802d009a63ec28f80a300ca0144003803f01f6015c7fe99272bc5015e001802d009a028c032805101f600fcc93802d009a000c03298fb00a2001c28f85a72bc63f2419182cb05360bfc061404d80ca01440038017000612dc7fd8e6d1f964004353967d0de6556c02b81051dbd00b60038003096e00fc0269243000612dc26d917d0c7618e4032807f00b6034c01f98fb0146014407d85150e3a001c01684d100ee017c28f85530bf6142445891eb2df64f9418b81b72bc61644038877f0dee027c14c8fb2813f4f9418f81f907fa1da43f6877c80e3164455d877f016259d202fc00700ca1842026c00700ca17ec02886f30752049a016c4b72402427402d91c3094a590c016400780ca005c02f906f00be019400b8fed00be019400b907b009a001c02fc003096e016c27a84a50aa2019403f80d300e1001e032800300fe001c00b8e9c80a3000c02f806500fe0174001805f00a1017625b84db22fa18ec31c80a331f6016c0698553007e0c5428a805d0e3a5f3c89591c706be0ddc16187710775017e0328003096e016c27a84a50aa201fc069807100ca005c83d805f000612dc02d84f5094a1544032801700fe034c038906e80bf017c00184b700b613d4252855100ca005c03f80d300e23fb202fc04d00bd01c626d84690ae254aa02fc065002e000c25b805b09ea12942a8805f00fe034c03889751d39020e1da818680e3000c25b805f22fa136c74e4065800612dc02d80d3007e0024b7b80f500b247f496a83c30782031c9b29091316e558202fc4b701e2427453c9200802f005c349805100050176320832926c9014602d84b7007e4e2c26591c302c21292023c05b096e4c5200bc04720e2011c7f78051061e0144ae0881f116217ec28484bb097a005a028c047000601fc0038e9e808f6274023800300fe001c74c40479d0e011a026c4eb19cd011e186800300fe001c012955b1162247cba6402da256471a014c0ab104a208c8cf8859234a116c0924025986e3a6200bc003007e57040ea954c800f12dc02d84f5094a15448e180d309ba4274900861b0e6e510438e40038006005c0238dec8007000c27480471c0e019400184ed00be011c003802901b65e0c0384007800613a40238e07000e000c27680471b2a5e0c02f40078006017c00b8007005a0294023834901fe0094912804c804b000c27680471b2a00b40528017000e0d2407f8003097a0094184804700c2639cc00831d182a56040558825103e45fc45886990cce142a001c05f002e001c1a480250d2613dc02880830006136402e8123013e049a02ec0650007020c028802d008e00a4001810b1c09000e0238e05002e001c012802d0612017c27b9a0b095a128c611805d00a201c40238029010617ac052834901f217e46338e0d0f6e24246df80030402178c4bd855523660a1414381fd008a04cc24a408380a2017c27b80d93342036a032d8fd00bd017602f802d014a0504028805d00be01840238bf1005101762f5805f2d7e018427f802d014a005c0038349004a1a4c07f807f01b2036c607912500ba159c83c8cf509b204c434481f50bbd017e02380e100be13ac032405f805a005c003834901c2017c01286930106053c09c84d901c2017c2f58017000e00b40128309008e13d42b380fd17de06dcd0580ab296a12b40a1862709263134300414f804a011c014807109ea53dc0a1c017000e0c8c012881d103e42cc544945d0ab206a207ec56709b219dc18495930b5e1dfc29d9549234623bc000802f216643446c440e181c213ac04140e180be020c00b8007069200943498139002e001c01680fd014a0d24c73831d01c20764016810b036e5afc27c85eb008e050c8cb8567255e54242a88c530d1d050e0238e048217011c0e481db2fa503f62f580d909fa01fc01680a5002e001c1a480ff008e0094b5f8c0f224a09dc02e831d0bb2154407081b7182a1364c26950881c3005c00380250612682c05584ad104a2c9c4808ac280bf011cba88051802e001c997802d805a017c02880471af9014608584dd002e001c1a480250d26038407e80d90246014409340e1802e001c1a480250d26038409cc123025b1bcc0934123808e17cc70340e180e2011c0268017000e009428488b7115e24040708e0b023b42cc2e040e19162247c0238025002e001c6378e19060e0382085c047005203f6023804d002e001c372802480bf00b40238d7d00be137427a920700be137427a804727da47942ac807109da38140238025002e001c6df862f039665acbcb84ad294101c60238d9480bf137427a8047004a017c038856703e21824894917717de135c2f385390a661dfc33a82fd0d3645fc45b80fd2606187484e84ad29e6019428340fd808e005c0038025070e31345c78c7680e3011c0388e0481c35f841104071808e382c0238017000e00946ca8c6532c1017e0128693002e001c1a486f301fa0fb2016c047005a017c03880e1028235fa070c02d00be01c40238d8109d2009400b8007069217b4ab488b1116e22bc48f919f114e489407f84f900c20d2416d83030c5e0b2c34f83550efe0c74ab585d526d22d3c245858280e3011c6c08017000e0d2401286930de6042c6c2405f80be59fc03880d9808e) (ReplayFast.packedGroup 6 0xb401480e30106000c00480071f82643476a850b06060b2cab284ed116e5c8c7ec880f008d0196001803b00ca12b402d84f5012e129c15a90c280cb00b40328083861a000c00480290105027e004804c81071e2c0eb833e80cb001c00180091fa10086003818d00ca008403ec637000603c403dc313337901de27a805b020e0d2452c937d050e1784232855522b101be00391a080cb008400d802d00de00a4003800300ce017c45880650a1101be0168007031a000c078834900be22c40378025895a1d54012406f800e000c033850700cb13b4aec405f8f16247c317830d0d3d00b6003903c804b000c2569521004900a600391cc804b001c00180670c5e3d6418681dd073a2a2c5b980b93325008600e80210036009425780292e2a2692014d9ff00050086001800701ea00742578633031a006c74c802932e21e7c3c589fa8037159c00d84fb022600b400e82b7095e18cc01095011c4d011e336831d0c9264e2016c0033142007431984af000643147168021807259ca00dc01b004200b4023805f056e019478984ed060613842b384f509ae19d400386370326528a032c2b7044a5c6202fc0072085011e270807f0ace000c02382b700b613d4083806500de017c18686370e8e559428f85eb0bfe05b4917807d0b5a5b5478a405f80060c34b2f805f095a0cc2037ced91a020a5a032c07f1f8a000c186805b09ea041c33b84e10ace18dcb2f81092aca12b447985eb0bfe129444d90230aa2518c28f80ea80bf13ac191827b1206240443c8833116e0d5c4e0945c809b001c7e84047800613d4023926d000e0c340268ef500060c8c02f84ad1072495c324886f115209ea02fd4f3116e467c92b404d800e643467c98931da9011e003875d310900b60108e9f003a0adc7168e77191a0a5a010c003314200b200dc0470006001c0319297031a65c400e8633095e51c402d84f5020e0d2452c801b004211ac1b78c0d21de194c24e83cb044e4a7a010d47100b613d4083834914b2182407a802105a645648588a5680430cbc346947100b613d4083834914b203d41c180212162194c15f402189ea182404d8287106e54e48b8401b80b613d4083834914b24a44010801b051e044485886470795011e0019297005b00742578029ae3e227c8bf830d28623a7a00ece81000f001c02f8047003a17ec01693df06022094411919f10b203b2003c003000e00a4026804933f1007600380490006007401480091fd9017e003802900060124016967d1d39011e0148003000e0124686906e8053000c0038049005a00a402d84b7257e017c0324029808e01bc03880290006011c00e800905763f12037c0290006007400484b7008e00fc07385e48053011c014806f00e3527425e932e80df000c00e80070092343480d40298006001c00e800900b612dc01680470092343401f85eb00b20c247f485ff20e61edc8f895cf0051016600180092ede3f1a023c071000600b400e80092cfa399c0238003005a59f400e80091cce001c02c807106060124686802500dd01c60018007009200b4686967d1d310196215855680bf12dc01f83d90a2a558202cc003003a00b4b3e8e7680af4f7c40e90b3104a467c1848385059600341ac825101950136062802c808f393473b402d800e000c27b91c30c9e12dc00e8009009200fc3dc91f509ba03ea00ec003218a011c00380491e220074276804d19ce001c0168047091d00b600e804d0af6011c05280032dee001c024803f01ea12dc02d84f701a64b5499f8059022247f423283a31ef200b439783fb089a07f48f3836b12c1013600380490006343402381ab000d011e0238003096e007401f830d315e077c3c58825104645fc8738128808f011c0018007218a01246868f0c808f000c00380491a1a007418784ed2dee011c7f498ad103e22c4c2f850920e6000c00380491a1a65c414d40479a1a12dc02d80d3007e03d402c91fd267e4b542329521005a10641b5898c803b000ca1a800700923a7400e804700063a648628e67038e38b2023c0070092000c6bb8e9d00065bdc07a92d5000e012425b923700b6034c99f8c23216200fc0888179066613dc8e1864f1ad61334026801d005a11946bb91fd2b424afc74c878b008d013695883fb2ffd011e0fe88fb02aa20f45528a8f00f60ba420a8a7a805b449c3cf9971008d007600380491a1a000a00bd3bf075614e45224007805a1a4c0428003000e136401f84b700b650bc98b95ff2c6e028c02680d3297214cc31c8cfb0f22014400480fb003a005cc7296432f9e09940634051ac6e18e405195ff01ea005cc72837706d21ae200bc4b7007e005c02886db02a20ed432a80c680a35f3c0419364803b136427a876d0676135c3bc801c809b13e408b9242805b000c6868006802f5624a448a9a800f000c01f84b7000e490c00b8003096e136c8be862700ca00b4028804d1f8e3b6c7fb832305960bfc1aa887f10e20034955404d802e000c25b806500fe016c06980a300a203ec02f8553000e00b4026906d0bea0b2c18b845b05fe2e0c585835d07ca42b2026c051005a406a00bc02d00ca01440038017210e42047fa804d0de6043a026c065000e01440168017210e409c7fa90811e3264b437990b3024e22bcc0c402d800e01440328003096e00fc02680a5005a028c92180fa805b)))) (q (q (ReplayFast.packedGroup 6 0x1f6001905a80ef000c700407580063f7a038c00320b901be0018d3c80cb000c6a0406380063cba02fc0031f51015e0018dbc809b000c7c74047800637e2016c0031bbd00a60018e74804b000c7804001800641540018fdd004a001c0018f0100064a5c27094af3436536417e81ef005a000c2798ddf06460d54ad48871001a0004a34885f0cb637fa012c00700063c040019297254e686c0f8804713ea00a40269031202200942f3404d800663c46f54029800600a48089059061a30ea014c0031bbe37fc1818028808f4a9c023913d0039011e00192971bf100b661d90108053000c6ef8da91bfe0c8c01a887f06aa00340238870804b0bf461d40218006415200ec0032021006e0018fdc800f3a34001c00700420074012801b0092000c86284af27964082012c00700bd0086003801d0036012402b8e9e803b001c0128c2d0035001eab9801d0042001c275802d00524cba016c021000e0074275804d265d0086001807f000d0076001801b003a2ef40104007aae6001c016900680af006c5de8002805b55cc00190c5004300940104029800e6222012c06500c600b40128029048e13b400d80490536015c28488b910b641c483b820b2aed01960378063005a009401484ed003601248108065265d01be031802d0052006c024807109ea41c4b95841b1f6d019600d80490f01018e0328083005a009401484ed00c64cbc02b4065810600b4012802909da006c024805700e2018c28488b910b641dc10585c312a63edc63a8f7480c7006c024991480af006c0249020805b009401484ed005a018c032803333e2015c80d406580c600b4012802909da001c018805733e24022031d573005a0094014824700c60a6c032832309da142445b919f2b75019627680072012069c8054063805200b400d80070d0e3a0481e84e32e5652147ce4057b3c64f7c1808825103a467c859807c805b55cc014801b00ae00b4b33806480af00940148083009a006c00e80630a160c5c00d8247018a001c0ce8a2700ad018e003875d07d640fa02bc007115e42cca2e9006809b091c00d8007009900960318057004a006c024800703265a72031c003003651340388057aae60096012802909da001c01899f1207a00a4123801b000e00b4026d66700e900b60188b70804b001c01280028053015cd35804d000e015c00d80490052064c65488b1113200b402fc0070572006a016c03326e900a602b802d2ae601bc003800300c603d4276802900ee183c4f880312d0606dc042817b302a017a042c00706e901de014803100ed00a60038029207901de003800300c6006c37780f509da1a4c0428a732d060bf4a5b86ad06ea2c3c958932680df55cc018806f16e200c4003830b2f8a274c2f9903e80df006c26f8007000609b4031402d80ae020cab98077006213b4016806f34dd01de003800300c6006c377846f0c165f1c00d80070006018c18a80f50d260214195405780ee015c68c804c80af13b4001801b000e018ca26808900ae048425794bc8113000c00d800700c6513402b84df04da00e474d8e3f1d4101de68c804d09da000c00d800700c6020c02b84af01ea016c27a81070d26021403b803d02f6017c9be817722b2119414385eb297901de01c80070006006c031944d01ea13b42a1808f0902226c45985030bd64594377846f1812606c07a80910112273403b4083acce006a038c35b0035015e003800300c60096cc5801b8036000c0d8801b000e410200dc01b2f4e006c02b80250042020c00180550692002400380c3018e3d6482193df00e20aec8df8385293a00f440e903d00ea0c7414584c5215e5e2490780232ee63e72063c01b00ae020c8c4882510ca03ba061d89d0035015e0038025000600848629006804b006c0128057018a02941a48003001203ec18480070321027e18d89a280fb0c8ca2e825106ad015e00d80250692000c00484ed009a4cbc2768056804b009400d80070469009600d97c300490196123800700e90096032801b004a53dc40f88b1000e6162012c01b00ca0094003818d0062001c001903f009a18bccf580f5313a27dc82286ed2085019603280250036001c018989d14e60c948214065804a0134003818d0036000c07a862f006253dcc4e89f713462094539904306de45fccb889d50d3e1f6c8224025861e006a010c0071de9006e00d8021004a027c274807d00062c64257985100c902ae0de826e813f01f4257809f1aba001c8a998e2813f000c00495011f9101f6003818d00f9017ec048002804b00840018b1900360accb8c40218036008400e80030692002402f829b004a13a43724083800601fe1a4809e80bf000c01d8349001201fc00384e100be038cb5f9601325e63a40a680930de6049cbd589d680bf009400183490012001c7e88ef52ace63b4458800d0002011e42f865a804b001c81f40218036001c001801d00420094004896720163f040bf90090ee61422012c021004a184400180f10536001c0c6862f13dd009600180f100420092014c5ed207d00960018007031a40fc81e805f11620094a774021800e401cc50800280370084014801b095e011c15b8ae100cb000c0048d191db101660048fc4808f540402c98d68053008400d801d005a000c004800700ca038c014875d009a001c77a84ed1c9900a603280030012) (q (ReplayFast.packedGroup 6 0xb24412919f061e359204bc68d00f6027467a808d32e201c40108785061e025c05a40bb811a53dc412917f233e219405d82ad003902ee046801b0d1a01ec04e8cf500420754187997100e2161c3c2862f1a710276046830f006201bc032807b019613c405d8047009653d43788825103a20844118865111a42cc8b5883b21ce4ffc4d08cd10222080410a8217013a00842ad81df0f16163c31782cf05460014035828d073642e40b9409d80360c3c037806509b2476404e96e500fe006408083f303b20e7498c8429085a1e1c1e940bb819602341878031021e042403d803f0176006c00480f5065e18bc0788021016a156c41288651686124403885eb0dda4bbc19a82c105a6456415190b105164cdc97d40f180f6032c05d801b0c5e0024197808d061e1a3434984d9152601fc9ed95df08c20444145851f030607948e994dd148616f41fe860d0f3502ee046869300f653dc40e84f71a1a12dca2f8020811b1a3403d80bb19ea13ec0788007008e008426e804b27da4794088855902760074181878b0396023209dc68d00f602ec67a8021000e1a4ccb8930925fe01c430b801b0b0e1e140c840bb81e201ec00380cb008e012c09d801d06060b240b480210ab61e2c3178195027e02ec25684171a2d05a6065813b003a13c402382c900f600ac3ac811104261c6c0be952500fd04ee03d84dd0086011c037806506264c24c98992b003606dc1f9961b1056135442584592d320084adc811081e301ec3498d77000d02d6c578020815701fc2ae911d0221027e02580a10156027ca4f40aba93e12f4378409f863a130c0cc40978c5e5cd2046d9590329018e0df806280f7024401cc039007b012407e4039807200f425f8009011a007201ec039014a027c062807b003a03ec61a890d008e12b401e83b880f700e400d84f7013e4f242568c232c0e18b402d94f7104a20748bf8865216642bc03d81110376080ca4e9487098a2d1a03dd5e10a3e0c3c01e862d021200cc08698ff051642a415382c10732025c85581690f1606840104039807201ec1a48009011900e603d80070072023661a80468073006c04f80c50c5a023408882030156008401c830305964b74bcb40ab8d1a1a4ca6c84e11a6e0bf411e80aa811b027c00d8693018a079c0c98021011a04ec9f680b5031a0c0c0eb8a7680f7001c00e807b2e16011a03dc62d01e21a4c0c6807a834f4ea4668831d04021514269409f8092024407e807f034e648c04f41a7813e019c0039607186a424c316801d1142206cc19801b254e05040c682d482bb11dc3cf8aa4829b02842ae82030991027e023809101fa053431b818d014a01fc187815d00121fd404f415d897e006c8c4881d21660574b7f807082bb65c406593ff001a577a0a6c04702ba0242069c0d302990686346856d07f664ac0da83710dcd05760c680fd00fe001c31981a70012007400d83030d1a05740d080210a8605040e88b9313c602c4559415d8036032c0d480212d02156c0ae41a98036032c105868d01fa0314b368111047a070c13741a7b142087401041a3ac1a43f47be41a189c253e2075c7870f1603aa016c0090059067665384d929ba060c3449240833300bc0818175264620220cac62f23d242ecbcb41838ada135a028c05101f6028a09dc05b34ee15cc0f392b70ff1023610681e7021a00f404681832235023602d810d007a15d409d808d0dd5064e27093ed327506463cf830d08be2e7c1b68bf6828b18bc228411d91520472069c2032bb5017626d8349028a0172028c4db06920514c7d84b700b658dc29980d328861e4402841218242029a0c5d3bf07561cec7be40d1a15e55ec0684189a93220aca56413580861a1c18b812905b604d20b1c55d02c501ce0158072823b13cc08e403783ba00da0b5c315043504fe181813e82b70c2c0b54147828e056a0a8ca1b02a1061e5b68a6a82ff0bfcade416788ba059a0bdc28f065105de0eb854c806f00dcd24416b805e244a0b4c39506fd059e0ee998282c713cc54441618cee0c4493a41598c7614fc37f405d82da0172083c02d0866041a068d0b3215e0344d34819882a31a1c18a960306524bda0a6d7d701b102b61648bac810f00c40434015862202b2000c001000e05441238015022205341238185026601fc0a1c1eb028613ba00ac047009602841238203075e20ac416916b029a212c40c8047005604cc03f82a1020606e4b1c93310526130400a415182b255f40f580f1003a0544b0a91d9012208040b04151aafa03c400e83230d7e01fc0f582470286073c1ce845b150a054453e416184e251a407e415989c2044410184f328660074191845b02ab0bfca484151acc6110c1d8414f8056012c16493a4829b4424a1f94d8828713841d587350e765bd203cc25d2c6d014626c8553285e0142001c00300f1050600196168273000c2e2413380061282098c0030db904a60019a1a824b000cb4d412380064842090c0031f11045e00197668227000c74a411180063e9a087c0031a7d042e0018e648213000c6a14107800637fa082c0031fc503f6001905881df000c74740ed80064182075c00320c90386001905e81b7000c74840d980063f82065c00320ad031e00190368187000c8194091800640c2047c0031ecd02260018f64810b000c720408380063cfa03fc0031ec5) (ReplayFast.packedGroup 6 0x424002807f0d7e00e41a48a5900b900ce019807700b6001403f84f30072014400d986719a6032c40e9667216642bc8b4802080a303d48fe84ad34e500ce019847d0072001402d809900fe042408880a300360144c4e8021025603f41d9807081470d2452c80f5264e4ac493240998d7e001402d807f0222032cd3b911d09ea006c0e9830b2b1212b4d274039813211f401c807d3176007204cc09b003a002400280a5018a01fc07d80910036028c07e8d330612026431395c1258e0082051c6bf014502b6013804b000a205c41596e080f3011c04d86bf016a02ec18580ad00f2032c8c584ad0a7601142798027009600148e0857f103a20840af90b322d647849c393ff19d233bc67583d680f3012c81f91c1103a42cc03c9387040247647ce40ad861602b404d80fd238220948bf8161004102b605a8091013602ec0ac84db008a009c02584f30196043c08480ad095a462ca8b8497004202f429b9445049e54ac00d83fd305102b634382cf0212043c013804b09e602b486f83f702fa007440a801b04260c5485981a7022102d605a80ca817b009c0108b89022102d605e82472c7602d423e802100ca077cb039414817b02d404d80cd017a074c7f440bd804e012c279824f01790336279954f0416006a05ec1df1fd102d606580b50402084c05d91d9022102ee002807e816b0c2c3874051a99a014440e406ba8921292028c8a7216613cc05d400580f601f4002801b00a2245c07e4051800a006c0358051231204640a0882110762074859807b00fa13cc0e6802f016a03340059284816b001400d806b00a204640a08543039a01ec03e80a5064600740ff8315061629c2035c005003601440489189103a42cc03d807d2cce032cc96801d076604ac038405180f6001408c80a5018a02d4035804700a211a205dc5f10ab6082c1ea9655291501ae035806700f6001408c801b00fa04cc0a7801c80d70014017811900d620ac40f812080d701ec03e8005016a13cc923831d00d6006cb0d80212cce032a035c005014a031403380f7016a00bc0ed86791042208c8b588590d0e0c540bd96530dde006c18a804b02ca01ac160837b08aa097c2fe8070816b03f403d80050036245c03e40058136001403bd89d01f9001601781d9014e02d426d80770096208441d916b104a2194167830b073a437c0ad8005095a34d205ac0912e1601da04dc07d00f701ec01e4079a5863344279907680ef011c03b809b0122002407a8049014501de04d802f016a1afc03b80fd0122011c07a86bf005e46bc01084d900f102d607e807b00f9026e023800901360b0405a409b821212fc07e80f50176026cc3e818102f2054205dc4ad34d902d6319830b172d01de004810700ed017602e8b5a812f077c50f408d860a4d4a031c1d100c5022eb0384b9146d021e1459a7680e700348b6404f859200ac8b588612c1247a200bc02500fa005c02780fd257601cc00d404f809e0a0c00b4073a48a0922027c017248a005c03e8007009e03f412492bb0035013e00b804f218a011c010801b299e2074857806103aa0cb418a96972fde0fcc10092f302222edc0cf86112d020c2c53a404fa576005e00e806901fa0c0c15b8091009e001c043967f00361374021845b00e6038cc97922331d201fc00b80930de64602039c01b08b6011c164835910e221cc40c885f22d601cc03f81850266485c0a1811080e707cc8c5853b095a01ca043c021009e001c0348087056e0244b3e801b003a03f4181807d008e0b24b78974e810f0adc28d809080d3013c00380692c4a006c00e8bbd062e53640c2813305fe007402382c905b6284a034c04f000e2ef400e82ff009e001c045804300d2138c08781090d0e0c5c8a69347010e13f445285710ade15cc86c8a98810f007402382c900361844b4080868117013c0038bbd003a0bfc00e80470592011c04896070c49021e58582d707ca116c5c14069803a002407280bd197a01fc17f839d062e04d40a981410a864efc5b7404f809e627403e404f81fa0234034801d012e13f44528573022261d4010856f0212043ca338559003a0c0426d85710012011c164804f00fe05d404383f3003e022c17191ba809f0c04087810900de019408c952b095a013c9384069803a01a404b409f82b24b1c31c924d09f22292034c009008e032c04680fd003a043c084807d00d2027403f809f022215b40f2811b279e68fc9b3839d03b201c43d38a90813f0b2418081c1258a35641008825233e4bd41aa409d83de4b1c8c584f9272901a60048047003a0b2418080fd011a136c01093df104a2084432883b013a01fc0ed839d02b601a4002851f273a189cd144087a7be2074857933b04024b341f98103031e208c8738821107620948cf8301014a5bf418e835303fa1154043840702be228cb61409d803a011c180808d014a01bc0328119008a46fc938831d09f2490c25685c9009e0442046c01d011a025e00d82cb12290236048801d0012011c9ef882111364d32027c2c9273a588c692804f028d01ee04680a50d1a01ec0628031061e02742dc8cf5004202ec04b801d001203e4a658047104a2074410804b059245fc8cf90af22d601ac05a80710c1624243db82db022218bc34c899b132615740e495b306b2027c33d816e816b02340188097003a532c05d8009008e))) (q (q (ReplayFast.packedGroup 6 0x15c0318013218a011c013801b03761bec0538011104a2194187805c80af015c088405d804a43140238063004e438a01fc5a3007d016e9fa805b0fb61f5c5fd405b97fa1f7461e4057804a016c03080050092017402b90c5008e03f406580070036008454f855b004e025a030c02500c202448628063006e004a031c05b000d018601282d900090176c70802480b749140124057ac9e0092029c06100490146187802729ee42a40398820807f1db4870403d804a5e0c002403b829604a416d8b108073001c01380a91046439c01096c3022100d63e4814b162100ce0388785007900c625997ac802f005c3ed87d516d1008e01284ff0009002600490c50049005e59d87cd1671005692084d90d12060a006c015008e003401280050002147c4718032801b009400288e3000a091c01186170f6e0094018800d0fe22252006c049004a431418d800d048e2c640488001002e14fc0b881fb030e04dc9e640318f6e1fec44a4023800a009402a96f9048e012458c8091218a008c238920507ca6392011c247004a001402490c5000200c43cf873311261ecc3d0847923e2238c091800d063607ec14e8a6f0046055a018c247004a01248628001002e05c447182470246003418d81fb030e29bc53a8023826e09545034017804a43140009765002e07fc006831b030d005e012944f002d00561238047004a00048628015244600d401d80e309c216a405f809324da0004bb28025048e1cbc02a802305ca1c32011c1a505d2008a00ac025218a001c0e98031007203f400a882522fe467c43282ad004a431400e4039809201a201bc9f51215005e01299c503f22c64c758090801b0c2c17f802880030094002804916320004048400b801a0092000c001004a002c0008017000e009401c90c5006e12b400e804b03aa0e7c412880f007a0b2c01f802500aa1a34b8e8341218a00243178385051619b401191d30c922a1c0d2404b804a4314004801a806f00940248039007e4314004803700b2039c082403780720094b8e8201006e43140259681003a00f411982cb028a0442025c025218a00744bb80248073008401bc4d92bfd00d627098e8804b000401240338002005c024802101fa001c065830f0a51004e01e8004801f00040248016801b0004005c0e300aa2aac00b4005802e0006005802100f601f40058005018a0002005c005000e003c006800b01e60324009400f81fa004c04d8677001613cc050878b00660874055800e8067004c04d86770016003427980a1043a636c3c5808f0ab6003a009c00d001603cc97f80908017006c01980130016026c2798063006a00dc2ae81030406065c3d7882f2586011a01bc013022100d6009800b0066003404d84f30af651345b080fd0cee00d40a68110806b11ec0484033801601fa009c00b002600d403f4013806600340098349072202da01ac0330ae6003400984dd00360d241c8807b01fa13d40b6922f006a12b4900909d153a01aa01ac09b001a50d4023878b3066205c48f862f2f9500ce0068013286a006c005807f01961d9c02340138016003401980130016006c2bd81850266150c0a0808a806701fc3c5809b0cee024431b80ae8027513407e400b8016006a007c47b28ca00ca005c09b0026002c088800f002600d43c5809b0cee003427980c5021a06bc8e78201258620ac48f8041286e13740198090806b0034b158046802700d407e400f83ce044401a809b01fa002e005800f09e6004c0054035801a0104271944d28960c6414c8f33036e05ac145801b006a011c088802b0096026c279855d04060344999885d07e60b0c1b28361274e189c1538401170d00d6006804109c65134a25831905323ccc0db816b0522006c1a48391013613cc01a81090222157410188d52da201c4377986107761cc43c6871d0ade13d462e4035813613cc09280d3006a42cc06892c300ad00d606588c310aa17c412d841d2c31003604d801d064600342798035006e00e4a6a8201019e0b144154039806e007404d974f0072066c477811d01b100de006803518ea03f201ac01d013600d4ba78039033623bc0b18f86806b026c00e8323001a13cc07e811128d207b400d845b04060552005c55d0cee13cc0c483930016213cc05400d803a00dc00d807f073a116c0eb82ff01360c8c279800d10ba218c43090b3215e222c43990d128ba56348b4842f085205fc02982090f060e2c1fc888500ca20d2006c035073a116c0eb82ff01360c8c27995bb292221c443782030412081c44490b3115210bc21490d101021e0c1c583f9001a014c442829f058e20d201bc05101fa002401b804b008d00de00e809b21a220ac42f881900120bfc03f8047073a0b2409a80370121014600e80398012026cba788ef21664bf402340138026502a019c30d2f6d001604d803300f2001403f8047004e014400e92fd1056207c01c8cd5299e044488e801a807300cc01c805b00f10146019803900f2014402dd6670041014602881110066011c013804b00de019401c809b09e61afc03c8cd503924ff440e881f040642cc0569247095a0c749cc84f52b1101460198047000a01fc01c8079014a03142b9810d223a03dc00d831500a20084a6788251046223442c830b02ee01c437789a680a300cc03c9667007303f4c4e809a8067026c03b80330122) (ReplayFast.packedGroup 6 0xf43e48005009203740d18081019100de00187c903f21e24079402d803e011c03b40298f92001404980a6804b1f240458abb159a1f34567402387d25752005c00b0451007e0118005006e007c05d402380460094007911701b9009603d800300820094011878912da1aa44b44025801e000c01880230f9202fc07680c3222e03bc00181d901d61e7c4b64023800600b417e81b7009a008c0778d59104a467c060801c804701540248001009a00940db801d08ba008c18e84090f12007422e802901b6044c2f787a702ce1f7c447892e8047000c026800103fe07f4034802300dd0156001804d0002015404c81fd03fe01a4040806e80ab1e2400187c901161c22026c003003a1f2400780b901a21e7c045845d009a1e245fe806d015d0136001800f0f3e02fc00080c301da01340c580eb17b101160018148804b000c01e81fe80171f0c89c80a480070154012800b00ce00d40008061008a25440078002808b0094007807a804b01540058035001e02fc048800100c200740c58045004a020c16480788107016402a4079801e02fc04884d9142a281420b8425081628645128a1700fa5f4417687c91a6e039a012c0450016003c05f80910086136401240458016011402a80350002018400e80590592284a01ac03500350096011805303d602c403c80af016a0b8c99b400b801e02fc00e803d0122034c0098005002a032c084800700160c24012811080ff011c004405580ee011c016c055005901e605080df05ce34da03bc00d003501ce0068247000201843089681143901b6131807c80d70034085406780ce026a030c06703090176033807880b3019c03b404780e6011a02bc061008d015602a804680a349c400e404fa1ee0072005cca700150136000813880970204054403b80760072022c2ff0039000e001801c80830004098403f800223ea01ac001022d00c600080888053000404240198002020a00ac00100fd004601e806b1f0d002e26c8099017a07942b6819d002a060c00c8115093616d4344803e8013011c02a80ba800300240058053000a0004033809b0175000600780bf001202440188047001a0002004c00b0052003c00480050d1a020404c803100a6039405b80ab0026008403d80112146299a018c00b000d00b605d80048053002c0848035072200a40118041011e02fc26f803100ae016401e81ef005a12cc022860d3242147ca0d837d0fee12e417e80cf0c3602b2022c08f017e024c03680d4806300d4020808f017e008ccce804d001600a400681bb006101060208035012e50bc023918b095a4b1c313800b0052038c028404182120114066809e806b01040058035048e0034033809b016a0c74003845b0602113c0464041806a0b240064035801e02fc01a809105a250bc0234035801600d4180800680770c0408540358096011c03b8035008a581c25c8b09008a03dc048863316821a945a2403580ce00d4256918b2c0d00d60338077001600d431392c7097218bc4c8803b018d00d60338077019a002c01a84b9168226440c6803b8136012401e80e8806b01dc005810909b201044c48035013600f404e803b023e03d2020c109013e01ea005c00b01b2028c0f994d9008e0bf402080bf01224b1c8c5853b2c2a189c256805d00ae0414168802300a6013c47988730d3e0d543bf831d2e8e02dc2b390b5308212ac09e861b03c1017600e800b01b2536402080bf01224b1c071918b095a189c17e8047009e21cca6c82fd2aad0106c84800b801e002c05f809100820334023810901ae1374002805d1efa646428f8537243a156400e801b0026008422d878b03ae163c465919f05a204ba02ec0d701f6015c02e80970f16075c07c40fb8c4e035c00d8013008e0c34010845b0f160b44b7540f9a24e0c3403b80e31625028e02080a281ef66cc06340dd817e0242063c0bf018d021e164801c8003000429d800500ea0124082805500ae0b2c31780dd040211441c280871f0d005e00b8294804b42540124011802247b201ac011006900ee008803a81eb0044096409d813a009204fc09f004903ce008815c805b004401640f1a44a009202cc01100b103a6921802481cf004409340e58022172401240e3802204a206fcaf700490376b8e802481b3488c01240d7ad5e009206ac0112045034eb3f802481a362cc01240cf964e0092066cc7300490326012801112e503169cb8024817f009400882b6817b567c01240b38166009205dcaab004902de9078024816b303c01240afa24a0092056c011150502ae9b48024815300448f740a7912a0092052c92d0049028e8e5802481430374012409b802203fa04cc4ff0049025e008901e812700440a5401d80220072047c011200d022e00886f4809b004402640818682009203ec01108ed01ee008831a80f3004416b405580aa009203bc01105b501ce074802480e30394012406f81be0092035c233004901a610f802480cb0354012406381ae0092014c011005101860718024805700ac438887310be582a02ec0112035015e0088fc4806f496c01240278fc2009c3eb87d10fba3012013c0270faa1f6c621402798021f346014011804a4aec00d802500c6004c8628057006e024401280630026431402380270376029c41190e70022032c002868d32e233d4038925f0041004601292bb004a)) (q (ReplayFast.packedGroup 4 0x92008c7c9000218ac00583e500ba0042000c003002e002c1608001003a117400c804103fa2a943c4803101de017c017830524de146200cc003003a1174000801f0f9201c4007812303f203cc01b878701d9005e00c8045002d006600b8003007a552a00bc019002e007c00880670166001200cc003002e002c3e4801922720004016800f012a03743b4804309ba61149b8401980161f2400c401780161f2401e8017227200662a48026802f000c00f80710082007400b8019060a006400f8047003a117400582c124de356200cc003003e01c401e80db0bde03ba00bc001001655e43b4400b8006007c3e4800b002e00f40238071003a00143078b7d0032009c02d91390da60d2c010806901490086001800500421f2401980388033000c00f801704e60084001801f002e00f43e48b7d0c1e01c40208789157d005e0088001010e005c005803500c2289451187d91431005e3e4807c8023007c02b802c8017007c3e48029001609ac011400b8006007c0148065003a1f24005807104c201a401f80931139002e001800f003e00a4031801d0f920374008802d0c26015c26e800b0592005a008c0dd003e00a43e480110346019a008c0030402003402b80750032004401d890f00d500a63e48029009244e40528004805b007c033802c8093) (ReplayFast.packedGroup 3 0x5801d00260c1c0008005001a0b241ac862f00550006002800d000200f401a4001801e000c000801d000e00d402c82c900e6006a003c00b0002001c185805080030034000804700350006000800901e9002e002845b0039001600d8005001e001e000803d01ea001c03880f0800b006c1858005001602dc057831d009e011a005c003006200f4070820100d24b1402f4005800a006c03f830b00a6006c0028099238220748578015009e0c7405b80c504024cec0884001800600043e4800f0f3d000600187c90022007c038800f000209cc13e800b22a2010422084470096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42175 : (runProg 6 (evenMask 217) (s42175,get4 s42175 0) p42175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h30 h38 h44 h52 h56 h82 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s42175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3313,Z7486,(R u1 Z3 1)⟩,⟨Z724,(R (R Z4900 u8 8) u56 56),Z724,Z724⟩,⟨(R u30 Z1501 30),Z5750,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2458 u44 44),(R Z6861 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨Z179,Z3578,Z7834,Z179⟩,⟨Z825,(R Z5111 u56 56),Z825,Z825⟩,⟨(R Z1734 u38 38),Z6038,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2729 101),(R (R Z6994 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z406,Z3824,Z406,Z406⟩,⟨(R u18 Z1107 18),Z5301,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z2016,(R (R Z6321 u44 44) u108 108),Z2016,Z2016⟩,⟨(R u121 Z2931 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z608,(R (R Z4780 u8 8) u56 56),Z608,Z608⟩,⟨Z1251,Z5455,Z1251,Z1251⟩,⟨Z2341,Z6726,Z2341,Z2341⟩,⟨(R u30 Z3167 30),Z7292,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R (R Z7671 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z753,(R Z4948 u56 56),Z753,Z753⟩,⟨(R u30 Z1517 30),(R Z5839 u56 56),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u121 Z2525 121),Z6883,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3641,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u18 Z905 18),Z5141,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u99 Z1811 99),Z6091,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2784,(R (R Z7021 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z475,Z3883,Z475,Z475⟩,⟨Z1157,Z5346,Z1157,Z1157⟩,⟨Z2122,Z6476,Z2122,Z2122⟩,⟨(R u57 Z2947 57),Z7165,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z648,(R Z4804 u8 8),Z648,Z648⟩,⟨Z1349,Z5493,Z1349,Z1349⟩,⟨Z2368,Z6748,Z2368,Z2368⟩,⟨(R Z3209 u94 94),Z7357,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R (R Z7751 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z774,Z5058,Z774,Z774⟩,⟨(R u91 Z1580 91),(R Z5871 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2590 u82 82) u116 116),(R Z6909 u104 104),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3722,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z989,Z5177,Z989,Z989⟩,⟨(R u37 Z1882 37),Z6170,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2821,Z7051,Z2821,Z2821⟩⟩,⟨⟨Z510,(R Z4297 u56 56),Z510,Z510⟩,⟨(R u85 Z1190 85),Z5376,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2164 u108 108),(R (R (R Z6603 u44 44) u104 104) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7195 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z676,(R Z4838 u8 8),Z676,Z676⟩,⟨(R u91 Z1387 91),Z5587,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,Z6773,Z2398,Z2398⟩,⟨Z3259,Z7424,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3491,(R Z7805 u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨Z805,Z5083,Z805,Z805⟩,⟨Z1626,(R Z5998 u104 104),Z1626,Z1626⟩,⟨(R u52 Z2657 52),Z6934,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z352 u69 69),Z3763,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5215,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 Z1940 101),Z6247,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2855,Z7080,Z2855,Z2855⟩⟩,⟨⟨Z566,(R Z4757 u8 8),Z566,Z566⟩,⟨Z1235,Z5410,Z1235,Z1235⟩,⟨(R u37 Z2291 37),(R (R Z6646 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3111 57),Z7256,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z698,(R Z4866 u8 8),Z698,Z698⟩,⟨(R u91 Z1423 91),Z5661,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,(R (R Z6822 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3291,(R Z7463 u104 104),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3317,Z7646,(R u1 Z8 1)⟩,⟨Z732,Z4908,Z732,Z732⟩,⟨(R u30 Z1505 30),(R Z5757 u56 56),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2465,(R (R Z6866 u44 44) u108 108),Z2465,Z2465⟩⟩,⟨⟨Z183,Z3599,Z7842,Z183⟩,⟨Z829,Z5120,Z829,Z829⟩,⟨Z1749,Z6062,Z1749,Z1749⟩,⟨(R u101 Z2738 101),Z6999,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z429,Z3835,Z429,Z429⟩,⟨Z1111,Z5317,Z1111,Z1111⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6454,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2935 121),(R Z7150 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4784 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5462,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2350 u38 38),Z6731,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u30 Z3174 30),Z7301,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3382,Z7676,(R u1 Z37 1)⟩,⟨Z758,Z4955,Z758,Z758⟩,⟨(R u30 Z1521 30),(R Z5848 u56 56),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u52 (R u18 Z2545 18) 52),Z6891,(R u52 (R u18 Z2545 18) 52),(R u52 (R u18 Z2545 18) 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3666,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u18 Z909 18),Z5151,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6108,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2794,Z7026,Z2794,Z2794⟩⟩,⟨⟨Z485,Z3888,Z485,Z485⟩,⟨(R u85 Z1175 85),Z5356,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2137,Z6484,Z2137,Z2137⟩,⟨(R u121 Z2973 121),Z7173,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z660,(R Z4810 u8 8),Z660,Z660⟩,⟨(R Z1357 u82 82),Z5497,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2374,(R Z6756 u104 104),Z2374,Z2374⟩,⟨Z3220,(R Z7371 u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z88,Z3441,Z7756,Z88⟩,⟨Z778,Z5067,Z778,Z778⟩,⟨(R u91 Z1590 91),Z5955,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,Z6914,Z2594,Z2594⟩⟩,⟨⟨(R Z321 u8 8),Z3746,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u18 Z1001 18),Z5181,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6187,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2829 u56 56),(R (R Z7061 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4659 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1201,Z5383,Z1201,Z1201⟩,⟨(R Z2169 u108 108),(R Z6609 u104 104),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7200,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z680,(R (R Z4845 u8 8) u56 56),Z680,Z680⟩,⟨(R u91 Z1392 91),Z5601,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2405,Z6778,Z2405,Z2405⟩,⟨Z3264,Z7429,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z149,Z3539,(R Z7810 u104 104),Z149⟩,⟨Z810,Z5087,Z810,Z810⟩,⟨Z1642,(R (R Z6003 u44 44) u108 108),Z1642,Z1642⟩,⟨(R u52 Z2667 52),Z6940,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z384,Z3795,Z384,Z384⟩,⟨(R u85 Z1073 85),Z5220,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1960 37),(R Z6264 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2887,(R (R Z7111 u44 44) u108 108),Z2887,Z2887⟩⟩,⟨⟨Z579,(R (R Z4764 u8 8) u56 56),Z579,Z579⟩,⟨Z1239,Z5417,Z1239,Z1239⟩,⟨(R u101 Z2307 101),Z6678,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3118 57),(R Z7269 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z704,(R Z4876 u8 8),Z704,Z704⟩,⟨(R u91 Z1427 91),(R Z5694 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,Z6827,Z2434,Z2434⟩,⟨Z3297,(R (R Z7468 u44 44) u108 108),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u1 Z15 1)⟩,⟨Z738,(R Z4933 u56 56),Z738,Z738⟩,⟨(R u30 Z1509 30),(R Z5779 u56 56),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6871,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z187,Z3613,Z187,Z187⟩,⟨(R u85 (R u65 Z875 65) 85),Z5126,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1758,(R (R Z6076 u44 44) u108 108),Z1758,Z1758⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7011 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3860,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u30 Z1115 30),(R Z5323 u56 56),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2093 121),(R Z6464 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),(R (R Z7155 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z621,(R Z4789 u8 8),Z621,Z621⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5469 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2355 u38 38),Z6738,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3192,(R (R Z7336 u44 44) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3388,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨Z764,(R Z4987 u56 56),Z764,Z764⟩,⟨(R u27 Z1558 27),Z5852,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 (R u18 Z2556 18) 52),Z6896,(R u52 (R u18 Z2556 18) 52),(R u52 (R u18 Z2556 18) 52)⟩⟩,⟨⟨Z287,Z3690,Z287,Z287⟩,⟨(R u91 Z967 91),Z5156,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1831,(R Z6137 u104 104),Z1831,Z1831⟩,⟨Z2799,Z7038,Z2799,Z2799⟩⟩,⟨⟨Z497,(R Z3991 u8 8),Z497,Z497⟩,⟨Z1180,Z5363,Z1180,Z1180⟩,⟨(R Z2143 u44 44),(R Z6539 u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2977 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4822 u8 8) u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1378 91),(R Z5504 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2378,Z6761,Z2378,Z2378⟩,⟨Z3236,(R (R Z7377 u44 44) u108 108),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,Z7761,(R u1 Z99 1)⟩,⟨Z787,Z5073,Z787,Z787⟩,⟨(R u91 Z1597 91),Z5961,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u99 Z2636 99),Z6922,(R u99 Z2636 99),(R u99 Z2636 99)⟩⟩,⟨⟨Z326,Z3752,Z326,Z326⟩,⟨(R u52 Z1008 52),Z5190,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1895 101),(R (R Z6206 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2839,Z7067,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z548 91),(R Z4736 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1212,(R Z5399 u56 56),Z1212,Z1212⟩,⟨(R u99 Z2207 99),(R Z6620 u104 104),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R Z3075 u44 44),Z7233,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z684,(R Z4849 u8 8),Z684,Z684⟩,⟨(R u27 Z1397 27),(R Z5613 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2412,(R (R Z6786 u44 44) u108 108),Z2412,Z2412⟩,⟨Z3270,(R (R Z7446 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z165,Z3546,(R (R Z7821 u44 44) u108 108),Z165⟩,⟨Z815,Z5093,Z815,Z815⟩,⟨(R Z1653 u94 94),Z6010,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R u52 Z2672 52) u56 56),Z6945,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨Z391,Z3811,Z391,Z391⟩,⟨(R u85 Z1083 85),(R Z5243 u56 56),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1973 37),(R (R Z6268 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7116,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4769 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1243,Z5436,Z1243,Z1243⟩,⟨(R u101 Z2316 101),Z6714,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3138 121),(R (R Z7273 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z712,(R (R Z4885 u8 8) u56 56),Z712,Z712⟩,⟨Z1446,Z5716,Z1446,Z1446⟩,⟨Z2439,Z6843,Z2439,Z2439⟩,⟨Z3304,(R (R Z7473 u44 44) u108 108),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R Z7665 u104 104),(R u65 Z21 65)⟩,⟨Z747,Z4941,Z747,Z747⟩,⟨(R u30 Z1513 30),(R Z5803 u56 56),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2488,Z6876,Z2488,Z2488⟩⟩,⟨⟨Z191,Z3633,Z191,Z191⟩,⟨(R u18 Z896 18),(R Z5134 u56 56),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R Z1762 u97 97),Z6082,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7016 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1137,Z5340,Z1137,Z1137⟩,⟨(R u121 Z2106 121),Z6470,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),Z7160,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z642,(R Z4797 u8 8),Z642,Z642⟩,⟨Z1307,Z5487,Z1307,Z1307⟩,⟨Z2361,Z6743,Z2361,Z2361⟩,⟨Z3201,Z7341,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3413,(R Z7746 u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨Z770,(R Z5038 u56 56),Z770,Z770⟩,⟨(R u27 Z1566 27),(R Z5858 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2573,Z6901,Z2573,Z2573⟩⟩,⟨⟨Z293,Z3696,Z293,Z293⟩,⟨(R u91 Z977 91),Z5173,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z6144 u44 44) u108 108),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2803,(R (R Z7046 u44 44) u108 108),Z2803,Z2803⟩⟩,⟨⟨Z506,Z4095,Z506,Z506⟩,⟨(R u85 Z1186 85),Z5371,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2160,Z6550,Z2160,Z2160⟩,⟨(R u121 Z2981 121),Z7186,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z672,(R Z4831 u8 8),Z672,Z672⟩,⟨(R u91 Z1382 91),(R Z5538 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,Z6767,Z2382,Z2382⟩,⟨Z3246,Z7383,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3472,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u65 Z117 65)⟩,⟨(R Z799 u8 8),Z5078,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u30 Z1618 30),Z5968,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u52 Z2650 52),Z6927,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z347 u69 69),Z3757,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5209,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u101 Z1936 101),Z6224,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2850,(R (R Z7075 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z557 91),(R Z4752 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5404 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2276,(R (R Z6634 u44 44) u108 108),Z2276,Z2276⟩,⟨(R Z3101 u108 108),(R (R Z7250 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4857 u8 8),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1403 27),(R Z5648 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2421,Z6791,Z2421,Z2421⟩,⟨Z3277,Z7451,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z174,Z3551,(R (R Z7826 u44 44) u108 108),Z174⟩,⟨Z821,Z5099,Z821,Z821⟩,⟨(R Z1658 u94 94),Z6030,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u37 Z2706 37),Z6977,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z402 u104 104),Z3817,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5294 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6309,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7132,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z596,(R Z4775 u8 8),Z596,Z596⟩,⟨Z1247,Z5443,Z1247,Z1247⟩,⟨Z2325,Z6721,Z2325,Z2325⟩,⟨(R u121 Z3149 121),Z7280,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4891 u8 8),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1473 u21 21),Z5737,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2449,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2449,Z2449⟩,⟨Z3309,Z7478,Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3314,Z7488,(R u1 Z5 1)⟩,⟨Z726,(R Z4903 u8 8),Z726,Z726⟩,⟨(R u30 Z1502 30),Z5751,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2460 u44 44),(R Z6862 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨Z180,Z3579,Z7835,Z180⟩,⟨Z826,Z5115,Z826,Z826⟩,⟨(R Z1735 u38 38),Z6040,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2732 101),Z6995,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3825,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u18 Z1108 18),(R Z5309 u56 56),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z6322 u44 44) u108 108),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2932 121),(R Z7146 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z612,(R Z4781 u8 8),Z612,Z612⟩,⟨Z1252,Z5457,Z1252,Z1252⟩,⟨Z2342,Z6728,Z2342,Z2342⟩,⟨(R u30 Z3168 30),Z7297,(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3376,(R (R Z7672 u44 44) u108 108),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z754,Z4949,Z754,Z754⟩,⟨(R u30 Z1518 30),Z5841,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u121 Z2529 121),Z6884,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3661,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u18 Z906 18),(R Z5144 u56 56),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6094,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2790,Z7022,Z2790,Z2790⟩⟩,⟨⟨Z480,Z3884,Z480,Z480⟩,⟨Z1158,(R Z5348 u56 56),Z1158,Z1158⟩,⟨Z2126,Z6481,Z2126,Z2126⟩,⟨(R u57 Z2948 57),Z7166,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z654,(R Z4807 u8 8),Z654,Z654⟩,⟨(R (R Z1354 u82 82) u94 94),Z5494,(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2369,Z6749,Z2369,Z2369⟩,⟨(R Z3210 u94 94),Z7360,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R (R Z7752 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z775,Z5060,Z775,Z775⟩,⟨(R u91 Z1584 91),Z5872,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z6910 u44 44) u108 108),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3742,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u18 Z990 18),Z5178,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u37 Z1883 37),Z6172,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2824,Z7056,Z2824,Z2824⟩⟩,⟨⟨Z511,(R Z4299 u56 56),Z511,Z511⟩,⟨Z1193,Z5377,Z1193,Z1193⟩,⟨(R Z2165 u108 108),(R (R (R Z6604 u44 44) u104 104) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7196,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4839 u8 8),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1388 91),Z5591,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,Z6774,Z2401,Z2401⟩,⟨Z3260,(R Z7426 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3493,(R Z7806 u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨Z806,(R Z5084 u56 56),Z806,Z806⟩,⟨Z1631,(R Z6000 u104 104),Z1631,Z1631⟩,⟨(R u52 Z2661 52),Z6936,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z380,Z3764,Z380,Z380⟩,⟨(R u85 Z1069 85),Z5216,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1941 101),Z6248,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2856,Z7081,Z2856,Z2856⟩⟩,⟨⟨Z567,(R Z4759 u8 8),Z567,Z567⟩,⟨Z1236,(R Z5412 u56 56),Z1236,Z1236⟩,⟨(R u37 Z2294 37),(R (R Z6651 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3112 57),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z699,(R Z4870 u8 8),Z699,Z699⟩,⟨(R u91 Z1424 91),(R Z5689 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2431,Z6823,Z2431,Z2431⟩,⟨Z3292,(R Z7465 u104 104),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,Z7647,(R u1 Z9 1)⟩,⟨Z733,Z4914,Z733,Z733⟩,⟨(R u30 Z1506 30),Z5774,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2471,(R (R Z6867 u44 44) u108 108),Z2471,Z2471⟩⟩,⟨⟨Z184,Z3602,Z7846,Z184⟩,⟨Z830,Z5121,Z830,Z830⟩,⟨Z1752,(R Z6070 u104 104),Z1752,Z1752⟩,⟨(R u101 Z2740 101),Z7000,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3840,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 (R u18 Z1112 18) 30),Z5320,(R u30 (R u18 Z1112 18) 30),(R u30 (R u18 Z1112 18) 30)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6461 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2936 121),(R Z7151 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4786 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5463,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),Z6732,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u30 Z3178 30),Z7304,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3384,Z7679,(R u18 (R u1 Z38 1) 18)⟩,⟨Z759,Z4960,Z759,Z759⟩,⟨(R u30 Z1524 30),(R Z5849 u56 56),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2547,(R Z6893 u104 104),Z2547,Z2547⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3668,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z941 27),(R Z5153 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6122,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2795,Z7028,Z2795,Z2795⟩⟩,⟨⟨Z488,Z3890,Z488,Z488⟩,⟨(R u85 Z1176 85),Z5357,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2138 u44 44),Z6486,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2974 121),Z7176,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z663,(R Z4811 u8 8),Z663,Z663⟩,⟨(R (R Z1358 u82 82) u94 94),Z5498,(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨Z2375,(R (R Z6757 u44 44) u108 108),Z2375,Z2375⟩,⟨Z3233,(R Z7372 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3443,Z7757,(R u1 Z89 1)⟩,⟨Z780,(R Z5069 u56 56),Z780,Z780⟩,⟨(R u91 Z1591 91),Z5956,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2595 52),Z6915,(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨(R Z322 u8 8),Z3747,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u52 (R u18 Z1002 18) 52),(R Z5187 u56 56),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R u101 Z1889 101),Z6188,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2830 u56 56),Z7062,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4733 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1202,(R Z5386 u56 56),Z1202,Z1202⟩,⟨Z2170,(R Z6610 u104 104),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7228,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u30 Z681 30),(R Z4846 u8 8),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1393 91),(R Z5604 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,Z6781,Z2406,Z2406⟩,⟨Z3265,Z7431,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3540,(R Z7811 u104 104),(R Z162 u8 8)⟩,⟨Z811,Z5089,Z811,Z811⟩,⟨Z1649,(R (R Z6004 u44 44) u108 108),Z1649,Z1649⟩,⟨(R (R u52 Z2668 52) u56 56),Z6941,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨Z385,Z3799,Z385,Z385⟩,⟨(R u85 Z1075 85),Z5221,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u37 Z1961 37),(R (R Z6265 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2889,Z7112,Z2889,Z2889⟩⟩,⟨⟨Z586,(R Z4765 u8 8),Z586,Z586⟩,⟨Z1240,Z5431,Z1240,Z1240⟩,⟨(R u101 Z2310 101),Z6682,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3132 121),(R Z7270 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z706,(R (R Z4879 u8 8) u56 56),Z706,Z706⟩,⟨(R u91 Z1428 91),Z5700,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,(R Z6840 u104 104),Z2435,Z2435⟩,⟨Z3298,(R (R Z7469 u44 44) u108 108),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3341,(R Z7661 u104 104),(R u1 Z16 1)⟩,⟨Z739,Z4937,Z739,Z739⟩,⟨(R u30 Z1510 30),Z5780,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2485 u104 104),Z6872,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z188,Z3614,Z188,Z188⟩,⟨(R u18 Z885 18),Z5127,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R Z1759 u97 97),Z6078,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2753,(R Z7013 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1124 85),Z5325,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2096 121),(R (R Z6466 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z634,(R Z4792 u8 8),Z634,Z634⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5475,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2356,(R Z6740 u104 104),Z2356,Z2356⟩,⟨Z3195,Z7337,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3390,(R Z7742 u104 104),(R u1 Z42 1)⟩,⟨Z765,(R Z4998 u56 56),Z765,Z765⟩,⟨(R u27 Z1559 27),(R Z5853 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 (R u18 Z2557 18) 52),Z6898,(R u52 (R u18 Z2557 18) 52),(R u52 (R u18 Z2557 18) 52)⟩⟩,⟨⟨Z288,Z3691,Z288,Z288⟩,⟨(R u91 Z970 91),Z5159,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u52 Z1834 52),(R Z6138 u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2800,Z7041,Z2800,Z2800⟩⟩,⟨⟨Z498,(R (R Z4033 u8 8) u56 56),Z498,Z498⟩,⟨Z1181,Z5366,Z1181,Z1181⟩,⟨Z2148,(R (R Z6542 u44 44) u108 108),Z2148,Z2148⟩,⟨(R u121 Z2978 121),Z7182,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4826 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1379 91),(R Z5505 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2379,Z6762,Z2379,Z2379⟩,⟨Z3239,(R (R Z7378 u44 44) u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,Z7768,(R u1 Z100 1)⟩,⟨Z793,Z5075,Z793,Z793⟩,⟨(R u91 Z1598 91),Z5962,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u99 Z2639 99),(R Z6924 u104 104),(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨Z332,Z3754,Z332,Z332⟩,⟨Z1021,Z5191,Z1021,Z1021⟩,⟨(R u101 Z1896 101),(R (R Z6208 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2841,Z7070,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z550 91),(R Z4745 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1222 u8 8),Z5401,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2209,(R (R Z6630 u44 44) u108 108),Z2209,Z2209⟩,⟨Z3091,Z7235,Z3091,Z3091⟩⟩,⟨⟨(R u30 Z685 30),(R Z4852 u8 8),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1399 27),(R Z5634 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,Z6787,Z2415,Z2415⟩,⟨Z3271,Z7447,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3547,(R (R Z7822 u44 44) u108 108),(R Z166 u8 8)⟩,⟨Z817,Z5094,Z817,Z817⟩,⟨(R Z1654 u94 94),Z6018,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R u52 Z2673 52) u56 56),Z6972,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨Z393,Z3813,Z393,Z393⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5261,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1974 37),Z6270,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7129 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4771 u8 8),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1244,Z5437,Z1244,Z1244⟩,⟨(R u101 Z2317 101),Z6715,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3142 121),(R (R Z7275 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z715,(R Z4887 u8 8),Z715,Z715⟩,⟨Z1447,(R Z5734 u56 56),Z1447,Z1447⟩,⟨Z2443,Z6845,Z2443,Z2443⟩,⟨Z3305,Z7474,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R (R Z7667 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z749,Z4942,Z749,Z749⟩,⟨(R u30 Z1514 30),Z5805,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u121 Z2516 121),Z6877,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z192,Z3635,Z192,Z192⟩,⟨(R u18 Z898 18),Z5135,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1763 u97 97),Z6084,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7017 u44 44) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,⟨(R (R Z1147 u82 82) u94 94),Z5341,(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R u121 Z2109 121),Z6473,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2944 121),Z7161,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z643,(R Z4798 u8 8),Z643,Z643⟩,⟨(R u30 (R u18 Z1318 18) 30),Z5488,(R u30 (R u18 Z1318 18) 30),(R u30 (R u18 Z1318 18) 30)⟩,⟨Z2362,Z6745,Z2362,Z2362⟩,⟨(R Z3206 u94 94),(R Z7354 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3415,(R Z7747 u104 104),(R u65 Z62 65)⟩,⟨Z771,Z5041,Z771,Z771⟩,⟨(R u27 Z1570 27),(R Z5863 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2584,Z6902,Z2584,Z2584⟩⟩,⟨⟨(R Z294 u69 69),Z3708,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z980 91),(R Z5174 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z6148,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2804,Z7047,Z2804,Z2804⟩⟩,⟨⟨Z507,Z4161,Z507,Z507⟩,⟨(R u85 Z1187 85),Z5372,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2161,Z6558,Z2161,Z2161⟩,⟨(R u121 Z2982 121),Z7190,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z673,(R (R Z4834 u8 8) u56 56),Z673,Z673⟩,⟨(R u91 Z1383 91),(R Z5568 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,Z6769,Z2388,Z2388⟩,⟨Z3247,Z7385,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3475,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z801 u8 8),Z5079,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u30 Z1620 30),Z5970,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u52 Z2651 52),Z6929,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z348 u69 69),Z3758,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5211,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u101 Z1937 101),Z6226,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2852,Z7076,Z2852,Z2852⟩⟩,⟨⟨(R u91 Z558 91),(R Z4753 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1230,Z5405,Z1230,Z1230⟩,⟨(R u37 Z2278 37),(R (R Z6636 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7251,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z689,(R Z4862 u8 8),Z689,Z689⟩,⟨(R u27 Z1404 27),(R Z5649 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2424,Z6792,Z2424,Z2424⟩,⟨Z3280,Z7452,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z175,Z3572,(R (R Z7830 u44 44) u108 108),Z175⟩,⟨Z822,Z5100,Z822,Z822⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6032,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2708 37),Z6979,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z403 u104 104),Z3818,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5297,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1998 101),Z6310,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2917 57),Z7134,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z602,(R Z4776 u8 8),Z602,Z602⟩,⟨Z1248,Z5448,Z1248,Z1248⟩,⟨Z2329,(R Z6723 u104 104),Z2329,Z2329⟩,⟨(R u121 Z3150 121),Z7281,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4892 u8 8),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u85 Z1487 85),(R Z5747 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2450,(R Z6857 u104 104),Z2450,Z2450⟩,⟨Z3310,Z7480,Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3315,(R Z7644 u104 104),(R u1 Z6 1)⟩,⟨Z728,Z4905,Z728,Z728⟩,⟨(R u30 Z1503 30),Z5752,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2461 u44 44),(R (R Z6863 u44 44) u108 108),(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨Z181,Z3593,Z7836,Z181⟩,⟨Z827,Z5116,Z827,Z827⟩,⟨Z1736,Z6054,Z1736,Z1736⟩,⟨(R u101 Z2734 101),Z6996,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u1 Z417 1),Z3830,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u30 Z1109 30),Z5314,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6340,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),(R Z7147 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4782 u8 8),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1253,Z5458,Z1253,Z1253⟩,⟨Z2345,Z6729,Z2345,Z2345⟩,⟨Z3172,(R Z7299 u104 104),Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z7673,Z35⟩,⟨Z755,Z4950,Z755,Z755⟩,⟨(R u30 Z1519 30),(R Z5843 u56 56),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2537 u97 97),Z6886,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z247,Z3663,Z247,Z247⟩,⟨(R u18 Z907 18),Z5146,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6102,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2792,Z7024,Z2792,Z2792⟩⟩,⟨⟨Z481,Z3886,Z481,Z481⟩,⟨Z1173,Z5350,Z1173,Z1173⟩,⟨Z2134,Z6482,Z2134,Z2134⟩,⟨(R u57 Z2949 57),Z7170,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z656,(R Z4808 u8 8),Z656,Z656⟩,⟨(R (R Z1355 u82 82) u94 94),(R Z5495 u56 56),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2371,Z6752,Z2371,Z2371⟩,⟨Z3211,Z7361,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R (R Z7753 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z776,Z5061,Z776,Z776⟩,⟨(R u91 Z1585 91),Z5953,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2592 u82 82),Z6911,(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨Z300,Z3743,Z300,Z300⟩,⟨(R u18 Z992 18),(R Z5179 u56 56),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u37 Z1885 37),Z6185,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2826,Z7058,Z2826,Z2826⟩⟩,⟨⟨(R u27 Z515 27),(R Z4539 u56 56),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1194,(R Z5378 u56 56),Z1194,Z1194⟩,⟨(R Z2166 u108 108),(R Z6606 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7197,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z678,(R Z4840 u8 8),Z678,Z678⟩,⟨(R u91 Z1389 91),(R Z5594 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2403,Z6776,Z2403,Z2403⟩,⟨Z3262,(R (R Z7427 u44 44) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3495,(R Z7807 u104 104),(R u99 (R u65 Z130 65) 99)⟩,⟨Z807,Z5085,Z807,Z807⟩,⟨Z1640,(R (R Z6001 u44 44) u108 108),Z1640,Z1640⟩,⟨(R u52 Z2662 52),(R Z6938 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z381,Z3787,Z381,Z381⟩,⟨(R u85 Z1070 85),(R Z5218 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1957 u104 104),Z6254,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2857,Z7108,Z2857,Z2857⟩⟩,⟨⟨Z576,(R Z4761 u8 8),Z576,Z576⟩,⟨Z1237,(R Z5413 u56 56),Z1237,Z1237⟩,⟨(R u37 Z2296 37),Z6654,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3116 57),(R Z7266 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z701,(R (R Z4872 u8 8) u56 56),Z701,Z701⟩,⟨(R u91 Z1425 91),Z5691,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2432,Z6824,Z2432,Z2432⟩,⟨Z3293,(R Z7466 u104 104),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3322,Z7649,(R u1 Z10 1)⟩,⟨Z735,(R Z4917 u56 56),Z735,Z735⟩,⟨(R u30 Z1507 30),(R Z5775 u56 56),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2477,(R (R Z6868 u44 44) u108 108),Z2477,Z2477⟩⟩,⟨⟨Z185,Z3603,Z7848,Z185⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z5123 u56 56),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1753,(R (R Z6073 u44 44) u108 108),Z1753,Z1753⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3841,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 (R u18 Z1113 18) 30),Z5321,(R u30 (R u18 Z1113 18) 30),(R u30 (R u18 Z1113 18) 30)⟩,⟨(R u57 Z2067 57),(R Z6462 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2937 121),(R (R Z7152 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4787 u8 8),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5466,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2353 u38 38),Z6733,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3186,Z7333,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3385,Z7680,(R u1 Z39 1)⟩,⟨Z760,(R Z4962 u56 56),Z760,Z760⟩,⟨(R u30 Z1525 30),Z5850,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u52 Z2553 52),(R (R Z6894 u44 44) u108 108),(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3670,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z954 27),Z5154,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,Z6124,Z1818,Z1818⟩,⟨Z2796,Z7029,Z2796,Z2796⟩⟩,⟨⟨Z492,Z3891,Z492,Z492⟩,⟨(R u85 Z1177 85),(R Z5359 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2139 u44 44),Z6487,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2975 121),Z7178,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4812 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1365 27),Z5500,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2376,Z6758,Z2376,Z2376⟩,⟨Z3234,(R Z7375 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3446,Z7758,(R u1 Z90 1)⟩,⟨Z783,Z5071,Z783,Z783⟩,⟨(R u91 Z1592 91),Z5958,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2620 u35 35),Z6917,(R Z2620 u35 35),(R Z2620 u35 35)⟩⟩,⟨⟨(R Z323 u8 8),Z3749,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u18 Z1003 18),(R Z5188 u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1891 101),Z6194,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2831 u56 56),Z7065,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4734 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1203,Z5388,Z1203,Z1203⟩,⟨(R (R Z2194 u35 35) u44 44),(R Z6611 u104 104),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7230 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z682,(R Z4847 u8 8),Z682,Z682⟩,⟨Z1394,Z5606,Z1394,Z1394⟩,⟨Z2407,Z6783,Z2407,Z2407⟩,⟨Z3267,Z7432,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3543,(R (R Z7818 u44 44) u108 108),(R Z163 u8 8)⟩,⟨Z812,Z5090,Z812,Z812⟩,⟨Z1651,Z6006,Z1651,Z1651⟩,⟨(R (R u52 Z2670 52) u56 56),Z6943,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨Z387,Z3800,Z387,Z387⟩,⟨(R u85 Z1077 85),Z5240,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1962 37),(R (R Z6266 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2894,Z7113,Z2894,Z2894⟩⟩,⟨⟨(R Z587 u44 44),(R Z4766 u8 8),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1241,Z5432,Z1241,Z1241⟩,⟨(R u101 Z2311 101),Z6710,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3136 121),(R Z7271 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z708,(R Z4882 u8 8),Z708,Z708⟩,⟨(R u91 Z1429 91),(R Z5703 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2437,(R (R Z6841 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3299,(R (R Z7471 u44 44) u108 108),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R Z7662 u104 104),(R u1 Z18 1)⟩,⟨Z742,Z4939,Z742,Z742⟩,⟨(R u30 Z1511 30),(R Z5783 u56 56),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6873,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z189,Z3620,Z189,Z189⟩,⟨(R u18 Z887 18),Z5131,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R Z1760 u97 97),Z6080,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2758,(R Z7014 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z450 65),Z3863,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1125 85),Z5333,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2100 121),(R (R Z6467 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),(R (R Z7157 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z639,(R Z4793 u8 8),Z639,Z639⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5477 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2358,(R (R Z6741 u44 44) u108 108),Z2358,Z2358⟩,⟨Z3196,Z7338,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3403,(R Z7743 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨Z766,(R Z5008 u56 56),Z766,Z766⟩,⟨(R u27 Z1560 27),Z5854,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2558,Z6899,Z2558,Z2558⟩⟩,⟨⟨Z289,Z3692,Z289,Z289⟩,⟨(R u91 Z971 91),(R Z5161 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1837 52),(R Z6139 u104 104),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2801,Z7043,Z2801,Z2801⟩⟩,⟨⟨Z499,(R (R Z4035 u8 8) u56 56),Z499,Z499⟩,⟨Z1183,Z5367,Z1183,Z1183⟩,⟨Z2150,Z6546,Z2150,Z2150⟩,⟨(R u121 Z2979 121),Z7183,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4827 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1380 91),Z5506,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2380,Z6763,Z2380,Z2380⟩,⟨Z3240,(R (R Z7380 u44 44) u108 108),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3469,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u65 Z115 65)⟩,⟨Z796,Z5076,Z796,Z796⟩,⟨Z1606,Z5963,Z1606,Z1606⟩,⟨(R Z2642 u116 116),(R (R Z6925 u44 44) u108 108),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z334,Z3755,Z334,Z334⟩,⟨Z1032,Z5193,Z1032,Z1032⟩,⟨(R u101 Z1901 101),Z6210,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2845,Z7072,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4747 u8 8) u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5402,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u99 Z2214 99),(R (R Z6632 u44 44) u108 108),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7236,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z686,(R Z4853 u8 8),Z686,Z686⟩,⟨(R u27 Z1400 27),Z5636,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,Z6788,Z2418,Z2418⟩,⟨Z3274,Z7448,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3548,(R (R Z7824 u44 44) u108 108),(R Z167 u8 8)⟩,⟨Z818,Z5095,Z818,Z818⟩,⟨(R Z1655 u94 94),Z6020,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2700,(R Z6974 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z396,Z3814,Z396,Z396⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5264 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z6282,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨(R Z2909 u104 104),(R (R Z7130 u44 44) u108 108),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z592,(R Z4772 u8 8),Z592,Z592⟩,⟨Z1245,Z5441,Z1245,Z1245⟩,⟨(R u101 Z2320 101),Z6716,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3143 121),(R (R Z7276 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4888 u8 8),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1450 30),Z5735,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2444,Z6846,Z2444,Z2444⟩,⟨Z3306,Z7476,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R (R Z7668 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z751,Z4945,Z751,Z751⟩,⟨(R u30 Z1515 30),(R Z5813 u56 56),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u121 Z2519 121),Z6881,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z193,Z3637,Z193,Z193⟩,⟨(R u18 Z901 18),Z5136,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u99 Z1799 99),Z6089,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2778 u38 38),(R (R Z7019 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z471,Z3880,Z471,Z471⟩,⟨Z1148,Z5342,Z1148,Z1148⟩,⟨(R Z2112 u97 97),Z6474,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2945 121),Z7162,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z644,(R Z4800 u8 8),Z644,Z644⟩,⟨(R u30 (R u18 Z1324 18) 30),(R Z5490 u56 56),(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,⟨Z2365,Z6746,Z2365,Z2365⟩,⟨(R Z3207 u94 94),(R (R Z7355 u44 44) u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R (R Z7748 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z772,(R Z5052 u56 56),Z772,Z772⟩,⟨(R u27 Z1571 27),(R Z5869 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2588 u116 116),Z6905,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3713,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z982 91),Z5175,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),Z6158,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2805,Z7048,Z2805,Z2805⟩⟩,⟨⟨Z508,Z4163,Z508,Z508⟩,⟨(R u85 Z1188 85),Z5373,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2162,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2162,Z2162⟩,⟨Z2998,Z7192,Z2998,Z2998⟩⟩,⟨⟨(R u30 Z674 30),(R Z4836 u8 8),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1384 91),(R Z5573 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,(R Z6771 u104 104),Z2389,Z2389⟩,⟨Z3257,Z7389,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u65 Z125 65)⟩,⟨(R Z802 u8 8),Z5081,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u30 Z1621 30),Z5982,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u52 Z2655 52),Z6930,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z349 u69 69),Z3760,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5213,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u101 Z1938 101),Z6245,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2853,Z7077,Z2853,Z2853⟩⟩,⟨⟨Z560,(R Z4755 u8 8),Z560,Z560⟩,⟨Z1232,(R Z5408 u56 56),Z1232,Z1232⟩,⟨(R u37 Z2285 37),(R (R Z6642 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7252,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4863 u8 8),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1421 91),Z5656,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,Z6819,Z2427,Z2427⟩,⟨Z3283,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z176,Z3574,(R (R Z7831 u44 44) u108 108),Z176⟩,⟨Z823,Z5102,Z823,Z823⟩,⟨Z1712,Z6034,Z1712,Z1712⟩,⟨(R u37 Z2712 37),Z6980,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z404 u104 104),Z3820,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1095,(R Z5299 u56 56),Z1095,Z1095⟩,⟨(R u101 Z1999 101),Z6312,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2929 57),Z7135,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z603,(R Z4777 u8 8),Z603,Z603⟩,⟨Z1249,Z5451,Z1249,Z1249⟩,⟨Z2335,(R (R Z6724 u44 44) u108 108),Z2335,Z2335⟩,⟨Z3155,Z7284,Z3155,Z3155⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4898 u8 8) u56 56),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u85 Z1493 85),(R Z5748 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2451,(R Z6858 u104 104),Z2451,Z2451⟩,⟨Z3311,Z7481,Z3311,Z3311⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3316,(R (R Z7645 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z729,Z4906,Z729,Z729⟩,⟨(R u30 Z1504 30),Z5755,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2464,(R (R Z6864 u44 44) u108 108),Z2464,Z2464⟩⟩,⟨⟨Z182,Z3598,Z7840,Z182⟩,⟨Z828,Z5117,Z828,Z828⟩,⟨(R Z1737 u38 38),Z6056,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6998,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u1 Z424 1),Z3833,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u30 Z1110 30),Z5316,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6343,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2934 121),(R Z7149 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4783 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1254,(R Z5460 u56 56),Z1254,Z1254⟩,⟨Z2348,Z6730,Z2348,Z2348⟩,⟨(R u30 Z3173 30),(R (R Z7300 u44 44) u108 108),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,Z7675,(R u1 Z36 1)⟩,⟨Z757,Z4953,Z757,Z757⟩,⟨(R u30 Z1520 30),(R Z5847 u56 56),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2541,Z6889,Z2541,Z2541⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3665,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u18 Z908 18),Z5147,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6106,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2793,Z7025,Z2793,Z2793⟩⟩,⟨⟨Z484,Z3887,Z484,Z484⟩,⟨(R Z1174 u21 21),Z5352,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2135,Z6483,Z2135,Z2135⟩,⟨(R u57 Z2954 57),Z7171,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z657,(R (R Z4809 u8 8) u56 56),Z657,Z657⟩,⟨(R Z1356 u94 94),Z5496,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2373,Z6754,Z2373,Z2373⟩,⟨Z3219,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3439,Z7754,(R Z87 u82 82)⟩,⟨Z777,Z5066,Z777,Z777⟩,⟨(R u91 Z1586 91),Z5954,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6912,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z317,Z3745,Z317,Z317⟩,⟨(R u18 Z1000 18),Z5180,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u37 Z1886 37),Z6186,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R Z2827 u56 56),(R Z7060 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4657 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1199,Z5379,Z1199,Z1199⟩,⟨(R Z2167 u108 108),(R Z6608 u104 104),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7199,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u30 Z679 30),(R Z4842 u8 8),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1390 91),Z5596,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,Z6777,Z2404,Z2404⟩,⟨Z3263,Z7428,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z141,Z3496,(R Z7809 u104 104),Z141⟩,⟨Z809,Z5086,Z809,Z809⟩,⟨Z1641,(R (R Z6002 u44 44) u108 108),Z1641,Z1641⟩,⟨(R u52 Z2663 52),(R (R Z6939 u44 44) u108 108),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z382,Z3794,Z382,Z382⟩,⟨(R u85 Z1072 85),Z5219,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1958,(R Z6262 u104 104),Z1958,Z1958⟩,⟨Z2858,(R Z7110 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z577,(R Z4762 u8 8),Z577,Z577⟩,⟨Z1238,(R Z5414 u56 56),Z1238,Z1238⟩,⟨(R u101 Z2304 101),Z6664,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3117 57),(R Z7267 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z702,(R Z4874 u8 8),Z702,Z702⟩,⟨(R u91 Z1426 91),Z5693,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2433,Z6826,Z2433,Z2433⟩,⟨Z3294,(R Z7467 u104 104),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3326,Z7650,(R u1 Z11 1)⟩,⟨Z737,Z4922,Z737,Z737⟩,⟨(R u30 Z1508 30),Z5776,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6869,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z186,Z3604,Z186,Z186⟩,⟨(R u85 (R u65 Z868 65) 85),Z5125,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1754,(R (R Z6074 u44 44) u108 108),Z1754,Z1754⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7010 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u18 Z1114 18),Z5322,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u57 Z2070 57),(R Z6463 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2938 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z618,(R Z4788 u8 8),Z618,Z618⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5467,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2354 u38 38),Z6736,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3187,(R Z7335 u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3386,Z7685,(R u1 Z40 1)⟩,⟨Z761,Z4972,Z761,Z761⟩,⟨(R u30 Z1526 30),Z5851,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u52 (R u18 Z2554 18) 52),Z6895,(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩⟩,⟨⟨Z285,Z3689,Z285,Z285⟩,⟨(R u91 Z964 91),Z5155,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u52 Z1830 52),Z6130,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2797,Z7030,Z2797,Z2797⟩⟩,⟨⟨Z495,Z3892,Z495,Z495⟩,⟨(R u85 Z1178 85),Z5361,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2140 u44 44),(R Z6538 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2976 121),(R Z7180 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4815 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1377 27),(R Z5503 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2377,Z6759,Z2377,Z2377⟩,⟨Z3235,(R Z7376 u104 104),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3449,Z7760,(R u1 Z91 1)⟩,⟨Z784,Z5072,Z784,Z784⟩,⟨(R u91 Z1596 91),Z5960,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u99 Z2632 99),Z6920,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨(R Z324 u8 8),Z3750,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u52 (R u18 Z1005 18) 52),(R Z5189 u56 56),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u101 Z1892 101),(R Z6202 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2837,Z7066,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z546 91),(R Z4735 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1206,Z5397,Z1206,Z1206⟩,⟨(R (R Z2195 u35 35) u44 44),(R Z6618 u104 104),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨Z3052,(R (R Z7231 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u30 Z683 30),(R Z4848 u8 8),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1396 27),Z5607,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2409,(R Z6785 u104 104),Z2409,Z2409⟩,⟨Z3268,(R Z7445 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3545,(R (R Z7820 u44 44) u108 108),(R Z164 u8 8)⟩,⟨Z814,Z5091,Z814,Z814⟩,⟨Z1652,Z6009,Z1652,Z1652⟩,⟨(R u52 Z2671 52),Z6944,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z390,Z3810,Z390,Z390⟩,⟨(R u85 Z1079 85),Z5241,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1972 37),(R (R Z6267 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2900,Z7115,Z2900,Z2900⟩⟩,⟨⟨(R Z588 u44 44),(R Z4767 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1242,Z5434,Z1242,Z1242⟩,⟨(R u101 Z2313 101),Z6713,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3137 121),(R (R Z7272 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z710,(R Z4883 u8 8),Z710,Z710⟩,⟨(R u91 Z1430 91),(R Z5713 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,Z6842,Z2438,Z2438⟩,⟨Z3303,(R (R Z7472 u44 44) u108 108),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R Z7664 u104 104),(R u65 Z19 65)⟩,⟨Z744,Z4940,Z744,Z744⟩,⟨(R u30 Z1512 30),Z5796,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6875,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z190,Z3632,Z190,Z190⟩,⟨(R u18 Z894 18),Z5132,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R Z1761 u97 97),Z6081,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7015 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨(R u85 Z1131 85),(R Z5336 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2102 121),(R (R Z6468 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),Z7158,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z640,(R (R Z4795 u8 8) u56 56),Z640,Z640⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5481,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2359,Z6742,Z2359,Z2359⟩,⟨Z3198,Z7340,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,(R Z7745 u104 104),(R u1 Z44 1)⟩,⟨Z768,Z5012,Z768,Z768⟩,⟨(R u27 Z1565 27),(R Z5857 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u18 Z2560 18),Z6900,(R u18 Z2560 18),(R u18 Z2560 18)⟩⟩,⟨⟨Z290,Z3694,Z290,Z290⟩,⟨(R u91 Z973 91),Z5172,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u99 Z1848 99),(R (R Z6142 u44 44) u108 108),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2802,(R Z7045 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z501,Z4093,Z501,Z501⟩,⟨Z1184,(R Z5369 u56 56),Z1184,Z1184⟩,⟨Z2152,Z6548,Z2152,Z2152⟩,⟨(R u121 Z2980 121),Z7185,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z671,(R Z4828 u8 8),Z671,Z671⟩,⟨(R u91 Z1381 91),Z5535,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2381,Z6764,Z2381,Z2381⟩,⟨Z3245,(R (R Z7381 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3470,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u65 Z116 65)⟩,⟨(R Z798 u8 8),Z5077,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1608 30),Z5966,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u52 Z2649 52),Z6926,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z335,Z3756,Z335,Z335⟩,⟨(R Z1036 u82 82),Z5202,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6222,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2847,(R Z7074 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z555 91),(R Z4751 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5403,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2219 u108 108),(R (R Z6633 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3100 u116 116),(R Z7249 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u30 Z687 30),(R (R Z4855 u8 8) u56 56),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1402 27),(R Z5639 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2420,Z6790,Z2420,Z2420⟩,⟨Z3276,Z7450,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z172,Z3550,(R (R Z7825 u44 44) u108 108),Z172⟩,⟨Z820,Z5096,Z820,Z820⟩,⟨(R Z1656 u94 94),Z6022,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u37 Z2703 37),(R (R Z6975 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z401 u104 104),Z3816,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5292,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6284,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7131,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z593,(R Z4773 u8 8),Z593,Z593⟩,⟨Z1246,Z5442,Z1246,Z1246⟩,⟨(R u101 Z2322 101),Z6719,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3144 121),Z7278,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z719,(R (R Z4890 u8 8) u56 56),Z719,Z719⟩,⟨(R u30 Z1457 30),Z5736,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2445,Z6847,Z2445,Z2445⟩,⟨Z3308,Z7477,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R (R Z7670 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z752,Z4946,Z752,Z752⟩,⟨(R u30 Z1516 30),(R Z5819 u56 56),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u121 Z2523 121),Z6882,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3639,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u18 Z904 18),Z5138,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u99 Z1801 99),Z6090,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7020 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,⟨Z1155,Z5345,Z1155,Z1155⟩,⟨Z2117,Z6475,Z2117,Z2117⟩,⟨Z2946,Z7164,Z2946,Z2946⟩⟩,⟨⟨Z647,(R Z4802 u8 8),Z647,Z647⟩,⟨(R u30 (R u18 Z1325 18) 30),Z5492,(R u30 (R u18 Z1325 18) 30),(R u30 (R u18 Z1325 18) 30)⟩,⟨Z2367,Z6747,Z2367,Z2367⟩,⟨(R Z3208 u94 94),Z7356,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,(R (R Z7749 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z773,(R Z5053 u56 56),Z773,Z773⟩,⟨(R u27 Z1572 27),(R Z5870 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2589 u82 82) u116 116),Z6907,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3718,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z985,Z5176,Z985,Z985⟩,⟨(R u37 Z1881 37),Z6160,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2806,Z7050,Z2806,Z2806⟩⟩,⟨⟨Z509,Z4195,Z509,Z509⟩,⟨(R u85 Z1189 85),Z5375,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2163,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2163,Z2163⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7194 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z675,(R Z4837 u8 8),Z675,Z675⟩,⟨(R u91 Z1385 91),(R Z5583 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,(R (R Z6772 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3258,Z7390,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R Z7803 u104 104),(R u65 Z126 65)⟩,⟨(R Z803 u8 8),Z5082,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u30 Z1622 30),Z5990,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u52 Z2656 52),Z6931,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R Z350 u69 69),Z3762,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1040 u116 116),Z5214,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1939 101),Z6246,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2854,Z7079,Z2854,Z2854⟩⟩,⟨⟨Z565,(R Z4756 u8 8),Z565,Z565⟩,⟨Z1233,Z5409,Z1233,Z1233⟩,⟨(R u37 Z2290 37),(R (R Z6645 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3106 57),Z7255,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z4864 u8 8) u56 56),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1422 91),(R Z5659 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,(R Z6821 u104 104),Z2429,Z2429⟩,⟨(R Z3288 u56 56),(R Z7462 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z178,Z3575,(R (R Z7832 u44 44) u108 108),Z178⟩,⟨Z824,Z5108,Z824,Z824⟩,⟨(R Z1733 u38 38),Z6035,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u37 Z2714 37),(R Z6993 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z405 u104 104),Z3823,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u30 (R u18 Z1106 18) 30),Z5300,(R u30 (R u18 Z1106 18) 30),(R u30 (R u18 Z1106 18) 30)⟩,⟨(R u101 Z2000 101),(R Z6318 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2930 121),Z7136,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z605,(R Z4778 u8 8),Z605,Z605⟩,⟨Z1250,Z5452,Z1250,Z1250⟩,⟨Z2339,Z6725,Z2339,Z2339⟩,⟨Z3158,Z7285,Z3158,Z3158⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4899 u8 8) u56 56),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1496 u94 94),(R Z5749 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2455,(R Z6860 u104 104),Z2455,Z2455⟩,⟨Z3312,Z7482,Z3312,Z3312⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42175 ok42175)
