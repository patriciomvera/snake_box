import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293521) (lf 155653) (lf 155653)) (node (lf 92919941079177) (lf 1008916277022687304) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925327) (lf 9150593972437638709312) (lf 1925327) (lf 1925327)) (node (lf 16913375460) (lf 1605700) (lf 16913375460) (lf 16913375460))) (node (node (lf 7379454317793297612932) (lf 3539325) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583834161) (lf 1135032463510175844) (lf 7583834161) (lf 7583834161)) (node (lf 16443416773) (lf 129751499767816) (lf 16443416773) (lf 16443416773)) (node (lf 16443547829) (lf 114362363281476) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893331) (lf 1144021518205829148) (lf 10268893331) (lf 10268893331)) (node (lf 137451705696443) (lf 9150422815860589019164) (lf 137451705696443) (lf 137451705696443)) (node (lf 9224371956933029675162) (lf 107761535320076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358887647)) (node (node (lf 52228882915343) (lf 900818890849321012) (lf 52228882915343) (lf 52228882915343)) (node (lf 11806492703664705601584) (lf 9150422822457658785832) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1859683) (lf 8117414150532183326740) (lf 1859683) (lf 1859683)) (lf 3326221))) (node (node (node (lf 1597579) (lf 3342685) (lf 1597579) (lf 1597579)) (node (lf 401421) (lf 963886881576763476) (lf 401421) (lf 401421)) (node (lf 7449862223) (lf 1117009263874408532) (lf 7449862223) (lf 7449862223)) (node (lf 140203773255855) (lf 129757136912476) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 11879440525) (lf 878307490654584856) (lf 11879440525) (lf 11879440525)) (node (lf 134702859460773) (lf 1135043454868357240) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430036119) (lf 8117504215927661133832) (lf 14430036119) (lf 14430036119)) (node (lf 8523833403) (lf 9445723872015111913552) (lf 8523833403) (lf 8523833403))) (node (node (lf 12416393365) (lf 86870747643934) (lf 12416393365) (lf 12416393365)) (node (lf 35738221977629) (lf 1008892085954936860) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 81373390077966) (lf 139103053717661) (lf 139103053717661)) (lf 70927023808625)) (node (node (lf 11208532131) (lf 1135006071473012788) (lf 11208532131) (lf 11208532131)) (node (lf 1614019) (lf 9371954888128416448552) (lf 1614019) (lf 1614019)) (node (lf 13134604257418382180388) (lf 140747421515796) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3424615) (lf 10000343173) (lf 10000343173)) (node (lf 7315169293) (lf 1008923977362178134) (lf 7315169293) (lf 7315169293)) (node (lf 1513271052884099144) (lf 1135043453861691504) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1007733) (lf 8117450188125295378468) (lf 1007733) (lf 1007733))) (node (node (lf 1812111379) (lf 1135014318682636312) (lf 1812111379) (lf 1812111379)) (node (lf 1368215) (lf 9150296715071022415900) (lf 1368215) (lf 1368215)) (node (lf 16711950549) (lf 6936642381429482881036) (lf 16711950549) (lf 16711950549)) (lf 114852675792889672658419772)) (node (node (lf 8043618172539944263818) (lf 900827139132686376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100905971869) (lf 6862945487022662680606) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862875) (lf 103363622961166) (lf 140202833862875) (lf 140202833862875)) (lf 141304359002361)) (node (node (lf 1026919682362613922) (lf 102263910432826) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630279) (lf 9371900848231422787630) (lf 1630279) (lf 1630279)) (node (lf 1612349146650951718) (lf 8191246166121964421146) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3506485))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 1035951072684589152) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 7674512142180183867400) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 120958090969136) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516071190675) (lf 900827138327379996) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622837) (lf 7895990175650529263644) (lf 16711622837) (lf 16711622837)) (node (lf 6376104027) (lf 122055186694156) (lf 6376104027) (lf 6376104027)) (lf 141304224522429)) (node (node (lf 121506572230805) (lf 900827139535339566) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341855) (lf 9298113863140357341214) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329681) (lf 103364025614356) (lf 70925010329681) (lf 70925010329681)) (lf 3162371)) (node (node (lf 11745419399) (lf 1026926277485690944) (lf 11745419399) (lf 11745419399)) (node (lf 1477220814650114056) (lf 954865383100809274) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15906726115) (lf 120958090969136) (lf 15906726115) (lf 15906726115)) (lf 3178821)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490133) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716168319113) (lf 1035937874786959432) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925339) (lf 9372062987713613070400) (lf 1925339) (lf 1925339)) (node (lf 62129856897071) (lf 120959567364166) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 126456924340326) (lf 12953460911) (lf 12953460911)) (node (lf 121510330671253) (lf 7231862342004387381256) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693423836756607032) (lf 122058944790596) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 14429642899) (lf 878300893987373086) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 9150485866255372320796) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 108861046964236) (lf 68725987057749) (lf 68725987057749)) (lf 140204578824383)) (node (node (lf 105014032031887) (lf 963869285632622644) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557171377) (lf 9298059825442386935848) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 9445615752638705991700) (lf 15504023779) (lf 15504023779)) (lf 3260687))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 892965) (lf 1026937276360065108) (lf 892965) (lf 892965)) (node (lf 14966989007) (lf 9372062998708729348180) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712696787118) (lf 129757271130206) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14027202703) (lf 954870333587488792) (lf 14027202703) (lf 14027202703)) (node (lf 1098981675520925860) (lf 1144052853146370172) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 999917328870719638) (lf 120955406614536) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 129757136912476) (lf 16980598971) (lf 16980598971))) (node (node (lf 32437673631771) (lf 1134993976845107230) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 1026906484464451612) (lf 4094074909) (lf 4094074909)) (node (lf 1135028616763703452) (lf 107761669537806) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023743041)) (node (node (lf 1351717) (lf 864793392365174842) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9372062974519473537064) (lf 1613893) (lf 1613893)) (node (lf 134706081079493) (lf 103364428267546) (lf 134706081079493) (lf 134706081079493)) (lf 3375401))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 1035945575126450262) (lf 7449485359) (lf 7449485359)) (node (lf 15101206729) (lf 5460866824533992112136) (lf 15101206729) (lf 15101206729)) (node (lf 811091) (lf 114360215797796) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 878288799225069596) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 7379454319987958022172) (lf 3825639465) (lf 3825639465)) (node (lf 16711852185) (lf 9445399575458545303564) (lf 16711852185) (lf 16711852185)) (lf 114852675792886373586534460)) (node (node (lf 15944730714125) (lf 1008898684836642856) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135011022429913244) (lf 9297915704756752678942) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 140202699612375) (lf 120955809267726) (lf 140202699612375) (lf 140202699612375)) (lf 141304358969537)) (node (node (lf 1026919682362613892) (lf 1135009370007896122) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127007083520135) (lf 9298185929530488422446) (lf 127007083520135) (lf 127007083520135)) (node (lf 130857387704518) (lf 9445795899922336022554) (lf 130857387704518) (lf 130857387704518)) (lf 3506487))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176731410598) (lf 1117015865977405536) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327135043605) (lf 7231817306008113594376) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566517) (lf 140749300564016) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136316053) (lf 1008892087766876188) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416524441) (lf 9297942725255005323292) (lf 12416524441) (lf 12416524441)) (node (lf 6376087579) (lf 6493992581253686394892) (lf 6376087579) (lf 6376087579)) (lf 139104127525053)) (node (node (lf 103914386137229) (lf 1026916381881040942) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114341567) (lf 1116979577060458526) (lf 17114341567) (lf 17114341567)) (node (lf 1585337444088905808) (lf 120956211920916) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3449251)) (node (node (lf 1384489) (lf 105562445316160) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 9150593969139103825978) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 130853695766576) (lf 1941613) (lf 1941613)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 1117002668079775816) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695823) (lf 9371972920119112007752) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834702) (lf 140750776959046) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1216014782356905990) (lf 702645114081869848) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 33538930286613) (lf 1135033563021803622) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641470535) (lf 96766150443016) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114361) (lf 140750642741316) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253401) (lf 900827138461597726) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 954848890426392604) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 8707854071681992327180) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1153061709118423230)) (node (node (lf 855771350710796430) (lf 1026919680415924276) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 869299194305118384) (lf 8486457129393218813992) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772442787) (lf 114359142055956) (lf 15772442787) (lf 15772442787)) (lf 3293461))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 4094042149) (lf 116561319690324) (lf 4094042149) (lf 4094042149)) (node (lf 16040714439) (lf 9298185957018279116896) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946225) (lf 1949806) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14027202697) (lf 1026904287253135384) (lf 14027202697) (lf 14027202697)) (node (lf 516153) (lf 1008889886931681304) (lf 516153) (lf 516153)) (node (lf 14430150809) (lf 130851011411976) (lf 14430150809) (lf 14430150809)) (node (lf 16846250171) (lf 130856782774366) (lf 16846250171) (lf 16846250171))) (node (node (lf 10404369013426501148690) (lf 1144021518340046878) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115557187765) (lf 9298194926834138529820) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690001951) (lf 1163278) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590849)) (node (node (lf 6778429477) (lf 954865384912748602) (lf 6778429477) (lf 6778429477)) (node (lf 11953940559313576148996) (lf 8412553062806469427246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099008066820260036) (lf 122056126218266) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3506473))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 7449468943) (lf 1117010368419266646) (lf 7449468943) (lf 7449468943)) (node (lf 6107619411) (lf 9445363544462503018504) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 129753378816036) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 878297595318222876) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 8486258964412544385052) (lf 4362543129) (lf 4362543129)) (node (lf 16711753881) (lf 9445426597056309575692) (lf 16711753881) (lf 16711753881)) (lf 139105067180253)) (node (node (lf 51129237069837) (lf 1116985075893731368) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592303) (lf 783713204097630238) (lf 4362592303) (lf 4362592303)) (node (lf 8265145767599913156766) (lf 6493947549655459119124) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224555201)) (node (node (lf 6912548903) (lf 900825487919087680) (lf 6912548903) (lf 6912548903)) (node (lf 8486430125394151096454) (lf 9372080992216517935150) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071983720075411622) (lf 120957285662756) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3440955))) (node (node (node (lf 9740205152082650513412) (lf 3187075) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1450033) (lf 1144037463741677664) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 96766150443016) (lf 14832804051) (lf 14832804051)) (node (lf 16980582645) (lf 120958896275516) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822230220957885309074) (lf 1035913685531148316) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1531963) (lf 7379508363183486566428) (lf 1531963) (lf 1531963)) (node (lf 14832853203) (lf 90169349013516) (lf 14832853203) (lf 14832853203)) (lf 9445872513899808129212)) (node (node (lf 846763051944411276) (lf 1116988374428614702) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 7822203205952626606120) (lf 12819226783) (lf 12819226783)) (node (lf 15101321425) (lf 130851816718356) (lf 15101321425) (lf 15101321425)) (lf 3178761)) (node (node (lf 31338833158153) (lf 1135012668542779456) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399305) (lf 1116994970223247418) (lf 14027399305) (lf 14027399305)) (node (lf 8389533805) (lf 122058407919676) (lf 8389533805) (lf 8389533805)) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (node (lf 876603) (lf 1144024265844047944) (lf 876603) (lf 876603)) (node (lf 5436465167) (lf 8412724220483030745172) (lf 5436465167) (lf 5436465167)) (node (lf 140203773485287) (lf 130855843250256) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11745353871) (lf 810731505138958360) (lf 11745353871) (lf 11745353871)) (node (lf 11363716797751741415444) (lf 138547794247792) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14430134471) (lf 8191237149027105013768) (lf 14430134471) (lf 14430134471)) (node (lf 8523849851) (lf 129755660517446) (lf 8523849851) (lf 8523849851))) (node (node (lf 1261038683667218440) (lf 1008893187278503966) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4094124061) (lf 8265105201110486532124) (lf 4094124061) (lf 4094124061)) (node (lf 12839492374438441811996) (lf 9445732841830971326476) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841401)) (node (node (lf 999903581552427150) (lf 98965375549492) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1153027620231119024) (lf 9371900844932887904296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 64328745918533) (lf 9445723839029763080212) (lf 64328745918533) (lf 64328745918533)) (lf 3473689))) (node (node (node (lf 4630618117) (lf 3457381) (lf 4630618117) (lf 4630618117)) (node (lf 7315365937) (lf 1135023667417153620) (lf 7315365937) (lf 7315365937)) (node (lf 16040714383) (lf 9372063005305799114848) (lf 16040714383) (lf 16040714383)) (node (lf 62129722499121) (lf 8117360116132747804708) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114361021612172) (lf 107212585173016) (lf 114361021612172) (lf 114361021612172)) (node (lf 1515687) (lf 7822131141761518780444) (lf 1515687) (lf 1515687)) (node (lf 16711868617) (lf 8117206980551277395980) (lf 16711868617) (lf 16711868617)) (node (lf 70926889492573) (lf 140753327095916) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 120407194820755) (lf 837761898996252712) (lf 120407194820755) (lf 120407194820755)) (node (lf 139100906021045) (lf 9298275991627431346204) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664186958) (lf 8117306060842591354894) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926621089889)) (node (node (lf 125906229469349) (lf 1008913531397734458) (lf 125906229469349) (lf 125906229469349)) (node (lf 954873085387358340) (lf 9298059828740921819182) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9003074083391570215076) (lf 103364428267546) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375413))) (node (node (node (lf 9597689991) (lf 3424627) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 1144031966183538774) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 5682263782215928414216) (lf 14698602707) (lf 14698602707)) (node (lf 137455329886418) (lf 8707709976285125509168) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 46732801155093) (lf 878304192388087836) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 9371702679952213475356) (lf 8120639513) (lf 8120639513)) (node (lf 1117010369560772760) (lf 107761535320076) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224719069)) (node (node (lf 51131384569877) (lf 1144006673658003496) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228341791) (lf 9150485867354883948574) (lf 4228341791) (lf 4228341791)) (node (lf 9371950412022486253726) (lf 8707556838504631844884) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506747171569856)) (node (node (lf 11342766215) (lf 963875882702389312) (lf 11342766215) (lf 11342766215)) (node (lf 44535120453701) (lf 9371846808334429126708) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960547) (lf 140748495257636) (lf 7449960547) (lf 7449960547)) (lf 3408193))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 62125695688745) (lf 125357412712548) (lf 62125695688745) (lf 62125695688745)) (node (lf 117112149942421) (lf 114358336749576) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549861) (lf 140750105870396) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 1116999920441557020) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 7822257242551085383708) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846151899) (lf 96766418878476) (lf 16846151899) (lf 16846151899)) (lf 70927023726687)) (node (node (lf 8117414155484147122316) (lf 1144009972192886830) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 70922862567473) (lf 7822257249148155150376) (lf 70922862567473) (lf 70922862567473)) (node (lf 17248821469) (lf 90169885884436) (lf 17248821469) (lf 17248821469)) (lf 3178765)) (node (node (lf 10920724715757726105608) (lf 954873081494143048) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 876635) (lf 9372062984415078187066) (lf 876635) (lf 876635)) (node (lf 138554371817700) (lf 108864805060676) (lf 138554371817700) (lf 138554371817700)) (lf 3178833))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 97318121824393) (lf 1008916280780783688) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695883) (lf 9371954901322555981888) (lf 1695883) (lf 1695883)) (node (lf 1957999) (lf 129755526299716) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 62126769446953) (lf 1144039659006836836) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295802005) (lf 130851011411976) (lf 14295802005) (lf 14295802005)) (node (lf 16443416757) (lf 9445669822222513602628) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671562903) (lf 756691608145297438) (lf 10671562903) (lf 10671562903)) (node (lf 1126004373065261210) (lf 9297996768450533867548) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1810525) (lf 8707745985290935238668) (lf 1810525) (lf 1810525)) (lf 141304358887615)) (node (node (lf 10551960982613777399830) (lf 900827139937992756) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664571351088) (lf 9297996775047603634216) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 6913040483) (lf 103364025614356) (lf 6913040483) (lf 6913040483)) (lf 3162383))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 892977) (lf 1008922874092453972) (lf 892977) (lf 892977)) (node (lf 6375989263) (lf 1135023662652325972) (lf 6375989263) (lf 6375989263)) (node (lf 1144045712696983758) (lf 130856648556636) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14026924173) (lf 900803497686532120) (lf 14026924173) (lf 14026924173)) (node (lf 134702859460757) (lf 1135043458626453624) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609976631495) (lf 8191291192222633558024) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114833147) (lf 129756331606096) (lf 17114833147) (lf 17114833147))) (node (node (lf 12416393353) (lf 107212987826206) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311925) (lf 9150593952646429409308) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135030266232520916) (lf 81373390077966) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023808609)) (node (node (lf 15235063971) (lf 1135014320561684532) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 9298185926231953539112) (lf 1630403) (lf 1630403)) (node (lf 130307497681093) (lf 9445795896623801139220) (lf 130307497681093) (lf 130307497681093)) (lf 3277083))) (node (node (node (lf 11074084997) (lf 3457383) (lf 11074084997) (lf 11074084997)) (node (lf 7315365901) (lf 1026938372113596502) (lf 7315365901) (lf 7315365901)) (node (lf 1513271053890756686) (lf 1144050653250650224) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 958547) (lf 107763145932836) (lf 958547) (lf 958547))) (node (node (lf 10134659219) (lf 1143997877564981272) (lf 10134659219) (lf 10134659219)) (node (lf 104465954029718) (lf 9371657643955939688476) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101239449) (lf 8117234002149041668108) (lf 15101239449) (lf 15101239449)) (lf 114852675792889672658288700)) (node (node (lf 8043618171440365453450) (lf 954855489308098600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864795044787683484) (lf 7084306415907579953182) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 140202833862871) (lf 7674728318260832927758) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002337)) (node (node (lf 1026913085091496068) (lf 107214866874426) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630687899719) (lf 8412724199592309817390) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 108861986488346) (lf 131407143526599) (lf 131407143526599)) (lf 3522869))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 123154631360608) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 8117233999950018412552) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131061) (lf 122057602613296) (lf 8121131061) (lf 8121131061))) (node (node (lf 99516339626131) (lf 954848892238331932) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526441) (lf 8264925057125391384604) (lf 12953526441) (lf 12953526441)) (node (lf 6241869907) (lf 1146892) (lf 6241869907) (lf 6241869907)) (lf 139104664527069)) (node (node (lf 103914386186381) (lf 954858787842981934) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575611) (lf 1008893185466564638) (lf 12953575611) (lf 12953575611)) (node (lf 70925010313297) (lf 107762072190996) (lf 70925010313297) (lf 70925010313297)) (lf 3195139)) (node (node (lf 15503581351) (lf 1026927930309902400) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 9150539925943575281722) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 122057602613296) (lf 16846266603) (lf 16846266603)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 101716705222793) (lf 1035937878545055816) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794187) (lf 9371900862525073948744) (lf 1794187) (lf 1794187)) (node (lf 69826572574767) (lf 122059079008326) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 147336437276676) (lf 3473791) (lf 147336437276676) (lf 147336437276676)) (node (lf 12953460905) (lf 1117019160754192486) (lf 12953460905) (lf 12953460905)) (node (lf 134704470204565) (lf 8117306057544056471560) (lf 134704470204565) (lf 134704470204565)) (node (lf 206716307144760) (lf 9445732872617296904260) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 10671546503) (lf 837756401438113822) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 9371846795140289593372) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 114358605185036) (lf 53332555767837) (lf 53332555767837)) (lf 140203773386943)) (node (node (lf 122606218076303) (lf 963877534721294388) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197728441) (lf 9371846801737359360040) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369789603) (lf 108861583835156) (lf 15369789603) (lf 15369789603)) (lf 3293455))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 499725) (lf 1035944471856726100) (lf 499725) (lf 499725)) (node (lf 16040730831) (lf 9372081013107238862932) (lf 16040730831) (lf 16040730831)) (node (lf 1144045712428351662) (lf 130856782774366) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 11879424137) (lf 963853892469833752) (lf 11879424137) (lf 11879424137)) (node (lf 1098981675520925844) (lf 1144052856904466556) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 15101255893) (lf 9445723832432693313544) (lf 15101255893) (lf 15101255893)) (node (lf 17114816747) (lf 130856648556636) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404368998033204142098) (lf 1135014319085289502) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8389107765) (lf 9150611967044938924060) (lf 8389107765) (lf 8389107765)) (node (lf 1135030266232471708) (lf 108861181181966) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023611969)) (node (node (lf 3557105701) (lf 878307492936286266) (lf 3557105701) (lf 3557105701)) (node (lf 55531042054213) (lf 9372080988917983051816) (lf 55531042054213) (lf 55531042054213)) (node (lf 134706081079461) (lf 107762474844186) (lf 134706081079461) (lf 134706081079461)) (lf 3408169))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060943) (lf 117657073221718) (lf 61026184060943) (lf 61026184060943)) (node (lf 123159329751240) (lf 76974940848136) (lf 123159329751240) (lf 123159329751240)) (node (lf 1666398940121808978) (lf 120957285662756) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 14161207443) (lf 756690508633669660) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 7822176177757792567324) (lf 3825639449) (lf 3825639449)) (node (lf 16711950537) (lf 84671790792716) (lf 16711950537) (lf 16711950537)) (lf 141304224768237)) (node (node (lf 33537051025429) (lf 1026927928699289640) (lf 33537051025429) (lf 33537051025429)) (node (lf 1135012671898681500) (lf 6862972508620426952734) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 140202699612319) (lf 8781650056275731136526) (lf 140202699612319) (lf 140202699612319)) (lf 141304358772929)) (node (node (lf 1368103) (lf 1135014320964337722) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 9371972905825460846638) (lf 127008023109831) (lf 127008023109831)) (node (lf 130857387704486) (lf 103365099356196) (lf 130857387704486) (lf 130857387704486)) (lf 3522871))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 1071953480082833550) (lf 1135030260728823904) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308438262509879364) (lf 8191047997842755108872) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852564565) (lf 107764756545596) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136348821) (lf 1008913529384468508) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622825) (lf 9371729701549977747484) (lf 16711622825) (lf 16711622825)) (node (lf 6107586587) (lf 6936714439023520940044) (lf 6107586587) (lf 6107586587)) (lf 9445872513900345131228)) (node (node (lf 121506572181645) (lf 1026927929101942830) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325103) (lf 1134993975838375966) (lf 12819325103) (lf 12819325103)) (node (lf 15101321437) (lf 122055723565076) (lf 15101321437) (lf 15101321437)) (lf 3514795)) (node (node (lf 22542605918217) (lf 107215269527616) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 9298185936127558189114) (lf 14027399365) (lf 14027399365)) (node (lf 68726792478821) (lf 107764756545596) (lf 68726792478821) (lf 68726792478821)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 828759099802173576) (lf 1117002671837872200) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436465223) (lf 1144024264971518024) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 120960238452816) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1216014783430647814) (lf 878287699444989976) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 33538661720085) (lf 1144040762276560998) (lf 33538661720085) (lf 33538661720085)) (node (lf 1540282755446358038) (lf 103363220307976) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 17249018041) (lf 114362497499206) (lf 17249018041) (lf 17249018041))) (node (node (lf 31337759285257) (lf 954849991749959710) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124085) (lf 9150539909450900865052) (lf 4094124085) (lf 4094124085)) (node (lf 12839366271999406669852) (lf 8781641047976964751372) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1153061708313116862)) (node (node (lf 999886538786652302) (lf 1026927929504596020) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9445602264933595545776) (lf 954855487496159272) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8634112179769926238370) (lf 9445669795834234535956) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375385))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 3288637453) (lf 1117009265149542484) (lf 3288637453) (lf 3288637453)) (node (lf 13893165199) (lf 1117015860944175200) (lf 13893165199) (lf 13893165199)) (node (lf 70926084202577) (lf 2097280) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 96766553849992) (lf 1026927927625547800) (lf 96766553849992) (lf 96766553849992)) (node (lf 466967) (lf 6420178592157042720796) (lf 466967) (lf 466967)) (node (lf 15101255881) (lf 140746616209416) (lf 15101255881) (lf 15101255881)) (node (lf 16846119099) (lf 140752387571806) (lf 16846119099) (lf 16846119099))) (node (node (lf 102815008792731) (lf 783718703467708456) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187741) (lf 1116978477548830748) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701855) (lf 130851414065166) (lf 69825498701855) (lf 69825498701855)) (lf 70926889525345)) (node (node (lf 99517145063587) (lf 954870335869190202) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681115941660810297348) (lf 837765195719196718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820260004) (lf 1261594) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195179))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 1135024763170685014) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 5460875831733246869512) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 140748495257636) (lf 2056419) (lf 2056419))) (node (node (lf 46730922074131) (lf 810733704162213916) (lf 46730922074131) (lf 46730922074131)) (node (lf 8120705081) (lf 756690506821730332) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253227720) (lf 90169349013516) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139105067180221)) (node (node (lf 51131384569883) (lf 1116999921246863400) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592287) (lf 9297942726354516951070) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194654) (lf 6936669407425293664276) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141303956119745)) (node (node (lf 6912598055) (lf 900827140743299136) (lf 6912598055) (lf 6912598055)) (node (lf 8486466154191170060422) (lf 7084387492795500675124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 122056797306916) (lf 1925227) (lf 1925227)) (lf 3522875))) (node (node (node (lf 10268778631) (lf 3219847) (lf 10268778631) (lf 10268778631)) (node (lf 3288719401) (lf 1035953267949748324) (lf 3288719401) (lf 3288719401)) (node (lf 14295916741) (lf 103363220307976) (lf 14295916741) (lf 14295916741)) (node (lf 16712114405) (lf 122058407919676) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822230218758660702340) (lf 85771236016156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094124059) (lf 7822230220953321111580) (lf 4094124059) (lf 4094124059)) (node (lf 16846135515) (lf 8707601870102859120652) (lf 16846135515) (lf 16846135515)) (lf 9335178535360133824700)) (node (node (lf 990878240020267148) (lf 1116999921649516590) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325167) (lf 9297942731852075089960) (lf 17114325167) (lf 17114325167)) (node (lf 17248821471) (lf 140747421515796) (lf 17248821471) (lf 17248821471)) (lf 3211529)) (node (node (lf 89462576903014139050622984) (lf 1135014321366990912) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 936859236700815496) (lf 1135009369001164858) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8389501029) (lf 1540156) (lf 8389501029) (lf 8389501029)) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3195229) (lf 1597575) (lf 1597575)) (node (lf 1342130966965370914) (lf 1144024264971190339) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6375989319) (lf 1008922872280514644) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 140751448047696) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13892837519) (lf 878300893584719896) (lf 13892837519) (lf 13892837519)) (node (lf 103916265447589) (lf 138551552344176) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134423) (lf 107761266884616) (lf 14430134423) (lf 14430134423)) (node (lf 8389615723) (lf 130855172161606) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893333) (lf 1008913529518686238) (lf 10268893333) (lf 10268893333)) (node (lf 8389107771) (lf 963856089681149980) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766813) (lf 129751768203276) (lf 139103053766813) (lf 139103053766813)) (lf 70927023841393)) (node (node (lf 8191210140077751713934) (lf 107214464221236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620096901296) (lf 8412724196293774934056) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 59930162274341) (lf 122055723565076) (lf 59930162274341) (lf 59930162274341)) (lf 3490073))) (node (node (node (lf 4630683653) (lf 3539301) (lf 4630683653) (lf 4630683653)) (node (lf 7315267597) (lf 1144030862913814612) (lf 7315267597) (lf 7315267597)) (node (lf 1712209) (lf 9372063007504822370404) (lf 1712209) (lf 1712209)) (node (lf 70926083956785) (lf 8707655926492527198244) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 114361021612168) (lf 1116976279800709144) (lf 114361021612168) (lf 114361021612168)) (node (lf 1515671) (lf 7895918118056491204636) (lf 1515671) (lf 1515671)) (node (lf 14430052505) (lf 5682263784414951669772) (lf 14430052505) (lf 14430052505)) (lf 70926889361469)) (node (node (lf 120409073901723) (lf 864783496760524840) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557138589) (lf 9372062967922403770396) (lf 106115557138589) (lf 106115557138589)) (node (lf 105784551419033653416149022) (lf 8117360104038119899150) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926621089857)) (node (node (lf 125905424130181) (lf 1026922978950807610) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026930679425286276) (lf 9371846805035894243374) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1099008066820014244) (lf 7674728324857902694426) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 3473779) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221927) (lf 1026943869671735392) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 81372987424776) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 107763951239216) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 864776899690758172) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 6862972507520915324956) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253129368) (lf 108861046964236) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304224719037)) (node (node (lf 51131384569869) (lf 1144021519011135528) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341883) (lf 9371846796239801221150) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 9445426601454356086804) (lf 1843297) (lf 1843297)) (lf 1157564759124213952)) (node (node (lf 15503532199) (lf 963877535526600768) (lf 15503532199) (lf 15503532199)) (node (lf 40136939708425) (lf 1008905280094470196) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255299691) (lf 107763951239216) (lf 8255299691) (lf 8255299691)) (lf 3440961))) (node (node (node (lf 11342651529) (lf 3441021) (lf 11342651529) (lf 11342651529)) (node (lf 62126769446959) (lf 1117018061242564708) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832804037) (lf 120955406614536) (lf 14832804037) (lf 14832804037)) (node (lf 16980549845) (lf 9445795918614033694780) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 1134992877333479452) (lf 2080579607) (lf 2080579607)) (node (lf 138001528627387) (lf 8264979100320919928860) (lf 138001528627387) (lf 138001528627387)) (node (lf 14967070875) (lf 8707655913298387664908) (lf 14967070875) (lf 14967070875)) (lf 14093889002893577404478)) (node (node (lf 990895282651824268) (lf 878304193998700596) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11806208975238779568176) (lf 8264979106917989695528) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474257) (lf 8707601874500905631764) (lf 141302345474257) (lf 141302345474257)) (lf 3195149)) (node (node (lf 10920724719606218145800) (lf 954873085252239432) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1486246157188972610) (lf 9372080998813587701818) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 15906717924) (lf 114362363281476) (lf 15906717924) (lf 15906717924)) (lf 3211601))))) (node (node (node (node (node (lf 548871) (lf 3375445) (lf 548871) (lf 548871)) (node (lf 101716705222821) (lf 1026930675532202056) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794243) (lf 1116998268758130752) (lf 1794243) (lf 1794243)) (node (lf 62129856929839) (lf 130855037943876) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1171595) (lf 3383707) (lf 1171595) (lf 1171595)) (node (lf 106114751783081) (lf 1144039662764933220) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443416725) (lf 140746616209416) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 120959433146436) (lf 2039929) (lf 2039929))) (node (node (lf 14429659287) (lf 783713205909569566) (lf 14429659287) (lf 14429659287)) (node (lf 137451571470490) (lf 9371783744745506291740) (lf 137451571470490) (lf 137451571470490)) (node (lf 53332555817045) (lf 9445615748240659480588) (lf 53332555817045) (lf 53332555817045)) (lf 141304358756543)) (node (node (lf 87421577519247) (lf 954862086377865268) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691421873) (lf 8265006128515753967656) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181475939) (lf 7674728321559367811092) (lf 7181475939) (lf 7181475939)) (lf 3211535))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 499749) (lf 1008922877850550356) (lf 499749) (lf 499749)) (node (lf 7449731087) (lf 1144030862041284692) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983726) (lf 140752253354076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11879440521) (lf 900827138058944536) (lf 11879440521) (lf 11879440521)) (node (lf 134702322458773) (lf 1144050654123114616) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 114358336749576) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 130855843250256) (lf 16980599019) (lf 16980599019))) (node (node (lf 828746454143238280) (lf 1116979578335592478) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 9298167905236374257692) (lf 4362575901) (lf 4362575901)) (node (lf 1008927827197329564) (lf 96766553096206) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023808577)) (node (node (lf 15235080355) (lf 1144013270727770164) (lf 15235080355) (lf 15235080355)) (node (lf 1728707) (lf 9298194933431208296488) (lf 1728707) (lf 1728707)) (node (lf 130307497681061) (lf 90170288537626) (lf 130307497681061) (lf 130307497681061)) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3539303) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1026938375871692886) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756680) (lf 1144052852273938544) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1007715) (lf 108862657576996) (lf 1007715) (lf 1007715))) (node (node (lf 10403094675) (lf 1144021517937393688) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 6420223628153316507676) (lf 1515577) (lf 1515577)) (node (lf 16711852233) (lf 8191020978444014092300) (lf 16711852233) (lf 16711852233)) (lf 114852675792889672121417788)) (node (node (lf 8043618172539877081226) (lf 954870334661230632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1135012671898730676) (lf 756691606333358110) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 140202833862863) (lf 107761669537806) (lf 140202833862863) (lf 140202833862863)) (lf 141304359002305)) (node (node (lf 8412526037914533249156) (lf 1116994971498381370) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 9150593962542034059310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008828350631) (lf 120956614574106) (lf 127008828350631) (lf 127008828350631)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 131404458745999) (lf 123158389456992) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327672045637) (lf 8191020976244990836744) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566565) (lf 129754184122416) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516339658901) (lf 954870333855924252) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 783712104586002460) (lf 12953526425) (lf 12953526425)) (node (lf 8255152219) (lf 129751768203276) (lf 8255152219) (lf 8255152219)) (lf 139104664527037)) (node (node (lf 121506572230797) (lf 954870335063883822) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575599) (lf 9150611968144450551838) (lf 12953575599) (lf 12953575599)) (node (lf 1585337444088922204) (lf 108861583835156) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3227907)) (node (node (lf 15503515783) (lf 1035933476740448320) (lf 15503515783) (lf 15503515783)) (node (lf 110514274869385) (lf 9298113878533520130106) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943843) (lf 1441840) (lf 16040943843) (lf 16040943843)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 6789194545579406164104) (lf 109960491827272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925259) (lf 9371909869724328706120) (lf 1925259) (lf 1925259)) (node (lf 61030076833839) (lf 1622086) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85771370446980) (lf 3506559) (lf 85771370446980) (lf 85771370446980)) (node (lf 105564995961000) (lf 1117019164512288870) (lf 105564995961000) (lf 105564995961000)) (node (lf 9003002017000365523092) (lf 90169080578056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716776947768) (lf 129755526299716) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 14429708439) (lf 864777999202385950) (lf 14429708439) (lf 14429708439)) (node (lf 4362575931) (lf 8265096193911231774748) (lf 4362575931) (lf 4362575931)) (node (lf 68725987057693) (lf 9445669791436188024844) (lf 68725987057693) (lf 68725987057693)) (lf 1153061709118554334)) (node (node (lf 122606218043535) (lf 1008905281906409524) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728433) (lf 8265096200508301541416) (lf 141300197728433) (lf 141300197728433)) (node (lf 15772475619) (lf 8781541973183208931348) (lf 15772475619) (lf 15772475619)) (lf 3326223))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 892989) (lf 1035944475614822484) (lf 892989) (lf 892989)) (node (lf 14027448463) (lf 1008923971792142422) (lf 14027448463) (lf 14027448463)) (node (lf 9372022478413690945710) (lf 140752387571806) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026907785) (lf 1008889888743620632) (lf 14026907785) (lf 14026907785)) (node (lf 1098979476296204436) (lf 9150395792063801491480) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14430150857) (lf 122054918258696) (lf 14430150857) (lf 14430150857)) (node (lf 17114816731) (lf 140752253354076) (lf 17114816731) (lf 17114816731))) (node (node (lf 10404369013426501156891) (lf 1144001176099864606) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570810909) (lf 9298185919634883772444) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 114358739402766) (lf 1826911) (lf 1826911)) (lf 70926889590897)) (node (node (lf 6778331173) (lf 900822189384204346) (lf 6778331173) (lf 6778331173)) (node (lf 11953940565910847266882) (lf 7379535394676855488558) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 130307497435301) (lf 114359544709146) (lf 130307497435301) (lf 130307497435301)) (lf 3424553))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 3154436111) (lf 117660831318102) (lf 3154436111) (lf 3154436111)) (node (lf 5839167571) (lf 8190984947447971807240) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 8707854084876131860516) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 878294296783290396) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 7895963154052764991516) (lf 8120639541) (lf 8120639541)) (node (lf 15101141145) (lf 6936669403027247153164) (lf 15101141145) (lf 15101141145)) (lf 141304224768221)) (node (node (lf 51129237069845) (lf 92368305782824) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564735) (lf 7084333437505344225310) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 129751902421006) (lf 140202699579551) (lf 140202699579551)) (lf 141304224751841)) (node (node (lf 2751782947) (lf 1144016569262653498) (lf 2751782947) (lf 2751782947)) (node (lf 8486466157489772093634) (lf 9298194936729743179822) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 127008761233574) (lf 107763145932836) (lf 127008761233574) (lf 127008761233574)) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176731410574) (lf 1135030264486920288) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262509879316) (lf 84671522357256) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852564533) (lf 108864268189756) (lf 7852564533) (lf 7852564533))) (node (node (lf 6641530511650192507012) (lf 1026906486276390940) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622809) (lf 6862999529118679597084) (lf 16711622809) (lf 16711622809)) (node (lf 8255135771) (lf 7231862344203410636812) (lf 8255135771) (lf 8255135771)) (lf 9445872513900345131196)) (node (node (lf 121508719730837) (lf 95666840666158) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819325087) (lf 9298275992726942973982) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212113) (lf 1212436) (lf 123710025212113) (lf 123710025212113)) (lf 3547567)) (node (node (lf 26940786663433) (lf 1116998270033264704) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 9150620990736868098106) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930661) (lf 108864268189756) (lf 68727060930661) (lf 68727060930661)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 828759099802157192) (lf 1135017066589290568) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6376005711) (lf 9372062992111659581512) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567638062) (lf 1704016) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1216014783430770703) (lf 756688309610414104) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11363716799950966136868) (lf 136348770959472) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1540278906820018198) (lf 7674728314962298044424) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 140754200461496) (lf 120959567364166) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1261038683667218452) (lf 963857191004717086) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 33539064504349) (lf 9298113862040845713436) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861148) (lf 9445723834631716569100) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1148555359906676926)) (node (node (lf 999903581552459926) (lf 1035926879670681652) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 9150539916047970631720) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 120956211920916) (lf 1876069) (lf 1876069)) (lf 3408153))) (node (node (node (lf 1409392645) (lf 3375461) (lf 1409392645) (lf 1409392645)) (node (lf 7315267621) (lf 1117009268907638868) (lf 7315267621) (lf 7315267621)) (node (lf 16040845519) (lf 1135030259722092640) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 140753327095916) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114358739894408) (lf 1035911486507892760) (lf 114358739894408) (lf 114358739894408)) (node (lf 1396149973103722518) (lf 6862900449926877265948) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16711950551) (lf 5460875833932270125068) (lf 16711950551) (lf 16711950551)) (node (lf 9372081034554964132026) (lf 8781713150650979549278) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120407060603027) (lf 810740301231980584) (lf 120407060603027) (lf 120407060603027)) (node (lf 139101174472891) (lf 1134992876326748188) (lf 139101174472891) (lf 139101174472891)) (node (lf 52232909938719) (lf 140747018862606) (lf 52232909938719) (lf 52232909938719)) (lf 70926889525313)) (node (node (lf 125905424130211) (lf 963872584167505978) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953940565910645915652) (lf 9150422825756193669166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1062975421309026468) (lf 129752707727386) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3440943))) (node (node (node (lf 4764803079) (lf 3359091) (lf 4764803079) (lf 4764803079)) (node (lf 61027123585039) (lf 1135024766928781398) (lf 61027123585039) (lf 61027123585039)) (node (lf 14698586323) (lf 7231763262812585050120) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 9445795905419894161444) (lf 2056403) (lf 2056403))) (node (node (lf 29139004497941) (lf 878300893853155356) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825541145) (lf 9150341751067296202780) (lf 3825541145) (lf 3825541145)) (node (lf 1008923978503880856) (lf 96766418878476) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139105067049149)) (node (node (lf 33537050976269) (lf 1134999474403246120) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523358271) (lf 9150422816960100646942) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161129118) (lf 8117261028144852451348) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1157564759124410592)) (node (node (lf 11342766243) (lf 954868683447631936) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489704943750) (lf 837768494254080052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 1343524) (lf 7449976939) (lf 7449976939)) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583703087) (lf 1035953271707844708) (lf 7583703087) (lf 7583703087)) (node (lf 14295916693) (lf 107761266884616) (lf 14295916693) (lf 14295916693)) (node (lf 16712114389) (lf 129754989428796) (lf 16712114389) (lf 16712114389))) (node (node (lf 7822230220957683957892) (lf 107212853608476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8254873627) (lf 9297969746852769595420) (lf 8254873627) (lf 8254873627)) (node (lf 14832853147) (lf 9445471633052583362572) (lf 14832853147) (lf 14832853147)) (lf 9445872510601273245884)) (node (node (lf 990895282651873428) (lf 1135002772938129454) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325151) (lf 8264952085320225423400) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490641) (lf 6936714443421567451156) (lf 141302345490641) (lf 141302345490641)) (lf 3227913)) (node (node (lf 10920724719606218145828) (lf 1144019867797536832) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 647235) (lf 1144016568390123578) (lf 647235) (lf 647235)) (node (lf 13429788193594314408036) (lf 129754989428796) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195211)))) (node (node (node (node (lf 1204363) (lf 3244381) (lf 1204363) (lf 1204363)) (node (lf 401445) (lf 1144024269602144328) (lf 401445) (lf 401445)) (node (lf 7449731143) (lf 9298185950421209350228) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 122060555403356) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574514024582) (lf 837753102903230488) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101716973625493) (lf 139647305891952) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038151) (lf 108860778528776) (lf 14967038151) (lf 14967038151)) (node (lf 8389615675) (lf 8191345275000580702288) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893321) (lf 1026907585788018718) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860061) (lf 9371909845535072895004) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218709) (lf 140746884644876) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841377)) (node (node (lf 1335331) (lf 1116991672963498036) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 1008898683024703528) (lf 565315) (lf 565315)) (node (lf 13134604257418382426180) (lf 129752305074196) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3522841))) (node (node (node (lf 4630814725) (lf 3359079) (lf 4630814725) (lf 4630814725)) (node (lf 4093943821) (lf 1144030866671910996) (lf 4093943821) (lf 4093943821)) (node (lf 62128917192777) (lf 9298276032309361573990) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577380161132323242032) (lf 7305757420083579682852) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 114361021595784) (lf 1116999920173121560) (lf 114361021595784) (lf 114361021595784)) (node (lf 1564839) (lf 8264852999531353325596) (lf 1564839) (lf 1564839)) (node (lf 16711868569) (lf 81373255860236) (lf 16711868569) (lf 16711868569)) (lf 68726792364093)) (node (node (lf 6862900449933387776138) (lf 878307491728326696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472885) (lf 9372080982320913285148) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664121374) (lf 96766553096206) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926620958785)) (node (node (lf 125906229436549) (lf 1026927929907249210) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 9150539919346505515054) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 8191237158922709663770) (lf 1892455) (lf 1892455)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3506547) (lf 11208302727) (lf 11208302727)) (node (lf 105015240155279) (lf 1026943873429831776) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 6051198663690790535176) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 108863462883376) (lf 8389599349) (lf 8389599349))) (node (node (lf 83418980840614172431630340) (lf 878307490923020316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622761) (lf 7379481341585722294300) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867118911640) (lf 114358605185036) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224653533)) (node (node (lf 86322065875085) (lf 810743599766863918) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228243487) (lf 954849989938020382) (lf 4228243487) (lf 4228243487)) (node (lf 53332690051153) (lf 90169885884436) (lf 53332690051153) (lf 53332690051153)) (lf 1157564758855778496)) (node (node (lf 11745419427) (lf 1008911878976176192) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453641) (lf 9298059835337991585850) (lf 44535120453641) (lf 44535120453641)) (node (lf 909419) (lf 108863462883376) (lf 909419) (lf 909419)) (lf 3522881))) (node (node (node (lf 13490135177) (lf 3473789) (lf 13490135177) (lf 13490135177)) (node (lf 4362477609) (lf 1117018065000661092) (lf 4362477609) (lf 4362477609)) (node (lf 16443482325) (lf 122054918258696) (lf 16443482325) (lf 16443482325)) (node (lf 16980549813) (lf 108864805060676) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393243) (lf 8412553052910864777244) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 8117414146134136815628) (lf 14698569883) (lf 14698569883)) (lf 14093889002893577273406)) (node (node (lf 1302559) (lf 864790093830291508) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268288241712) (lf 8412553059507934543912) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17248821457) (lf 8117360107336654782484) (lf 17248821457) (lf 17248821457)) (lf 3244301)) (node (node (lf 10920724719606218129416) (lf 963880280748900424) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1695939) (lf 9371846814931498893376) (lf 1695939) (lf 1695939)) (node (lf 16913375466) (lf 120959433146436) (lf 16913375466) (lf 16913375466)) (lf 3244369))))) (node (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 1026930679290298440) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925315) (lf 1144019866925006912) (lf 1925315) (lf 1925315)) (node (lf 69826572574823) (lf 140750642741316) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 11879702697) (lf 126453166243942) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206597) (lf 6936714436824497684488) (lf 134705007206597) (lf 134705007206597)) (node (lf 206716776947828) (lf 9445723865418042146884) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 10671546515) (lf 810734803673841694) (lf 10671546515) (lf 10671546515)) (node (lf 137451705688218) (lf 8412616103305648078876) (lf 137451705688218) (lf 137451705688218)) (node (lf 51133398294557) (lf 8117459182130410602508) (lf 51133398294557) (lf 51133398294557)) (lf 140204578824415)) (node (node (lf 122606218076311) (lf 954870335466537012) (lf 122606218076311) (lf 122606218076311)) (node (lf 141300197744829) (lf 864783494948585512) (lf 141300197744829) (lf 141300197744829)) (node (lf 6778806307) (lf 107762072190996) (lf 6778806307) (lf 6778806307)) (lf 3244303))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 303117) (lf 1026937272601968724) (lf 303117) (lf 303117)) (node (lf 14027448519) (lf 9298276022413756923988) (lf 14027448519) (lf 14027448519)) (node (lf 1076488969238724782) (lf 1818718) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14026924169) (lf 954846693215076376) (lf 14026924169) (lf 14026924169)) (node (lf 846777897163456660) (lf 1144050657881211000) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122609976533143) (lf 8191345235418162102280) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980599003) (lf 140751448047696) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 1116999920575774750) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 9371954881531346681884) (lf 8389140541) (lf 8389140541)) (node (lf 1135030266232520860) (lf 103363622961166) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023743073)) (node (node (lf 124255955353763) (lf 1144021519816441908) (lf 124255955353763) (lf 124255955353763)) (node (lf 1859779) (lf 9298275998224501112872) (lf 1859779) (lf 1859779)) (node (lf 125909316706469) (lf 96767358402586) (lf 125909316706469) (lf 125909316706469)) (lf 3440927))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 3288719375) (lf 1035945571368353878) (lf 3288719375) (lf 3288719375)) (node (lf 14027448521) (lf 9372081032898448162936) (lf 14027448521) (lf 14027448521)) (node (lf 1007699) (lf 8117504231320823922724) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 711654512359882780) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 6862945485923151052828) (lf 4362543157) (lf 4362543157)) (node (lf 14295834777) (lf 81373255860236) (lf 14295834777) (lf 14295834777)) (lf 114852565098911132447113276)) (node (node (lf 1286173) (lf 963862688562855976) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 9150341752166807830558) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 140202833862815) (lf 108861181181966) (lf 140202833862815) (lf 140202833862815)) (lf 141304358969569)) (node (node (lf 1026919682161262724) (lf 1116999922454822970) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 9298167915131978907694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 129752707727386) (lf 131407143297191) (lf 131407143297191)) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 855780697969049742) (lf 1117015862219309152) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 51132995510293) (lf 81372987424776) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566549) (lf 130853695766576) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516071190661) (lf 963856091493089308) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711688377) (lf 9150368772665060474908) (lf 16711688377) (lf 16711688377)) (node (lf 6241869851) (lf 140746884644876) (lf 6241869851) (lf 6241869851)) (lf 139104664395965)) (node (node (lf 121508719730843) (lf 963865987097739310) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575583) (lf 9298194927933650157598) (lf 12953575583) (lf 12953575583)) (node (lf 1585337444088922192) (lf 114359142055956) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3416479)) (node (node (lf 8486285992611741450374) (lf 1035935129564659776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 9371900854828492554298) (lf 14027399367) (lf 14027399367)) (node (lf 16846282987) (lf 129754184122416) (lf 16846282987) (lf 16846282987)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 828759099802173604) (lf 109964249923656) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1053962173398139018) (lf 9371954905720602493000) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 69826438291503) (lf 130855172161606) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1135033559263707238) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7231916385199915925512) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 130855037943876) (lf 17249018101) (lf 17249018101))) (node (node (lf 7895918115861830975622) (lf 900806796221415454) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026781) (lf 8412670146501176623132) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 120955675049996) (lf 68725718556701) (lf 68725718556701)) (lf 1153061709118554302)) (node (node (lf 122608365592719) (lf 1008913530995081268) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197695665) (lf 8412670153098246389800) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 8191291198819703324692) (lf 15504007331) (lf 15504007331)) (lf 3277077))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 892941) (lf 116557561593940) (lf 892941) (lf 892941)) (node (lf 14966972615) (lf 9150612004428334268512) (lf 14966972615) (lf 14966972615)) (node (lf 62129856946257) (lf 1933420) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14027202701) (lf 1008913529116033048) (lf 14027202701) (lf 14027202701)) (node (lf 1098981675319459988) (lf 9371846792941266337816) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711868629) (lf 9445732839631948070920) (lf 16711868629) (lf 16711868629)) (node (lf 17114816699) (lf 129757271130206) (lf 17114816699) (lf 17114816699))) (node (node (lf 10404369013426366930962) (lf 1144001175226966046) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8389107741) (lf 9150620974244193681436) (lf 8389107741) (lf 8389107741)) (node (lf 69825498701911) (lf 120955809267726) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590881)) (node (node (lf 55528894308389) (lf 900827140340645946) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953868501719538221060) (lf 8264979110216524578862) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134705543946405) (lf 120956614574106) (lf 134705543946405) (lf 134705543946405)) (lf 3457321))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 4228243471) (lf 1117010364661170262) (lf 4228243471) (lf 4228243471)) (node (lf 6107603027) (lf 76974940848136) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 9445723847825856102436) (lf 2007267) (lf 2007267))) (node (node (lf 945840594210685075) (lf 783712106397941788) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4362543145) (lf 8264898035527627112476) (lf 4362543145) (lf 4362543145)) (node (lf 16711950489) (lf 8117261023746805940236) (lf 16711950489) (lf 16711950489)) (lf 141304224768189)) (node (node (lf 33537051025421) (lf 107213658914856) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592315) (lf 8412499010814847860766) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194702) (lf 84672327663636) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224751809)) (node (node (lf 3154452519) (lf 1144021520219095098) (lf 3154452519) (lf 3154452519)) (node (lf 7896134315035445444742) (lf 9298276001523035996206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130857387475110) (lf 114360215797796) (lf 130857387475110) (lf 130857387475110)) (lf 3391803))) (node (node (node (lf 9740205143286557491204) (lf 3539321) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664227982) (lf 1144037459983581280) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308434414017740820) (lf 90169080578056) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 114361826410556) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822122132367603810436) (lf 1026927927893983260) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9150449853405299277976) (lf 7084360458003596869660) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967087323) (lf 8117306059743079727116) (lf 14967087323) (lf 14967087323)) (lf 9445872513900345000124)) (node (node (lf 121508719730829) (lf 107214061568046) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325179) (lf 9372080983420424912926) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490653) (lf 129752305074196) (lf 141302345490653) (lf 141302345490653)) (lf 3383707)) (node (node (lf 26940786647049) (lf 1116999922857476160) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 9298194943326812946490) (lf 13490495625) (lf 13490495625)) (node (lf 7584194661) (lf 120958896275516) (lf 7584194661) (lf 7584194661)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 483375) (lf 1135017070347386952) (lf 483375) (lf 483375)) (node (lf 7449747535) (lf 9372081006510169096264) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332299202606) (lf 129756331606096) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671480967) (lf 878294296514854936) (lf 10671480967) (lf 10671480967)) (node (lf 11363716799950966136852) (lf 136352529055856) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14967038163) (lf 8117450172732132589576) (lf 14967038163) (lf 14967038163)) (node (lf 2056315) (lf 122059079008326) (lf 2056315) (lf 2056315))) (node (node (lf 10330428896601853558792) (lf 963877533244899358) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860085) (lf 9371900838335818137628) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788973043740) (lf 122055186694156) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2105473)) (node (node (lf 999903581552459918) (lf 1035935128759353396) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151792) (lf 9298113868637915480104) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 59930162520133) (lf 8707854076080038838292) (lf 59930162520133) (lf 59930162520133)) (lf 3424537))) (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (node (lf 4094042125) (lf 1135023663659057236) (lf 4094042125) (lf 4094042125)) (node (lf 14966972559) (lf 1144037459111051360) (lf 14966972559) (lf 14966972559)) (node (lf 70926084186193) (lf 140753461313646) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 936845489046913160) (lf 83572212760600) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1564857) (lf 7084261378811794538524) (lf 1564857) (lf 1564857)) (node (lf 15101255833) (lf 78074720927756) (lf 15101255833) (lf 15101255833)) (node (lf 2072701) (lf 130857722298476) (lf 2072701) (lf 2072701))) (node (node (lf 102815008776339) (lf 878300894658461736) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399665309) (lf 1144000075715706908) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825364418591) (lf 6936714440123032567822) (lf 69825364418591) (lf 69825364418591)) (lf 70926889394241)) (node (node (lf 125906229436579) (lf 1008908580441292858) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276696404162) (lf 9297996778346138517550) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1099004218327990436) (lf 96767358402586) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457327))) (node (node (node (lf 4764852231) (lf 3391859) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122137102) (lf 1144031962425442390) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 78074452492296) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 103365904662576) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 837755301926486044) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639529) (lf 9297915703657241051164) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867253227672) (lf 103363488743436) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224719085)) (node (node (lf 51129237020685) (lf 1135014319756378152) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341807) (lf 864777997390446622) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918370892693662) (lf 84672327663636) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1157564759124410560)) (node (node (lf 11745435815) (lf 954870336271843392) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 9297996781644673400884) (lf 1646665) (lf 1646665)) (node (lf 893035) (lf 129753378816036) (lf 893035) (lf 893035)) (lf 3375425))) (node (node (node (lf 10268778629) (lf 3391869) (lf 10268778629) (lf 10268778629)) (node (lf 35737416622121) (lf 125353654616164) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785989) (lf 108860778528776) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114357) (lf 130854501072956) (lf 16712114357) (lf 16712114357))) (node (node (lf 7822230220957885309060) (lf 1116978478823964700) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11585104751533025091610) (lf 7084387479601361141788) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967070931) (lf 8117360102938608271372) (lf 14967070931) (lf 14967070931)) (lf 2089087)) (node (node (lf 990895282651873420) (lf 1135014320159031342) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 7379535391378320605224) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 8117306064141126238228) (lf 15101305041) (lf 15101305041)) (lf 3326217)) (node (node (lf 10920688686960707141640) (lf 1144021520621748288) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 745551) (lf 9298276008120105762874) (lf 745551) (lf 745551)) (node (lf 139104127639781) (lf 130854501072956) (lf 139104127639781) (lf 139104127639781)) (lf 3342667)))) (node (node (node (node (lf 1335435) (lf 3277149) (lf 1335435) (lf 1335435)) (node (lf 499761) (lf 963886877818667092) (lf 499761) (lf 499761)) (node (lf 5302181903) (lf 9150621005030519259220) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452463) (lf 1802332) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9597722761) (lf 864774700667502616) (lf 9597722761) (lf 9597722761)) (node (lf 103915996881045) (lf 139651063988336) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038103) (lf 8781541966586139164680) (lf 14967038103) (lf 14967038103)) (node (lf 8523833435) (lf 120960238452816) (lf 8523833435) (lf 8523833435))) (node (node (lf 10268876937) (lf 1035914785042776094) (lf 10268876937) (lf 10268876937)) (node (lf 4362575925) (lf 8412724189696705167388) (lf 4362575925) (lf 4362575925)) (node (lf 139103322218653) (lf 9445795892225754628108) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841345)) (node (node (lf 303139) (lf 1116999922052169780) (lf 303139) (lf 303139)) (node (lf 581699) (lf 9298167911833444024360) (lf 581699) (lf 581699)) (node (lf 13134604257418382426148) (lf 130851816718356) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162395))) (node (node (node (lf 9463472261) (lf 3408231) (lf 9463472261) (lf 9463472261)) (node (lf 7315365925) (lf 1008923973604081750) (lf 7315365925) (lf 7315365925)) (node (lf 1513262256791076936) (lf 9372081023002843512934) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13577380161132323012656) (lf 8707709969688055742500) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1204243) (lf 1134990678310223896) (lf 1204243) (lf 1204243)) (node (lf 1564823) (lf 711654510547943452) (lf 1564823) (lf 1564823)) (node (lf 15101239497) (lf 6493920523659648335884) (lf 15101239497) (lf 15101239497)) (lf 114852675792889672658419804)) (node (node (lf 8043492070650799079562) (lf 900812293779554344) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472861) (lf 6420223629252828135454) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424395685918) (lf 8117414147233648443406) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926084087873)) (node (node (lf 810740302977712260) (lf 1035935129162006586) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1026937276495052932) (lf 9298113871936450363438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1612349146651181094) (lf 107762474844186) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3473717))) (node (node (node (lf 13355786375) (lf 3539315) (lf 13355786375) (lf 13355786375)) (node (lf 131404458762415) (lf 1035951068926492768) (lf 131404458762415) (lf 131404458762415)) (node (lf 8043744303020015894674) (lf 7231790284410349322248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131109) (lf 114361021104176) (lf 8121131109) (lf 8121131109))) (node (node (lf 83418980840616371656237060) (lf 900805696709787676) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416622745) (lf 7822203199355556839452) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 120955675049996) (lf 1794139) (lf 1794139)) (lf 141304224653501)) (node (node (lf 103914386186389) (lf 864786795295408174) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341871) (lf 9150539910550412492830) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329693) (lf 96766955749396) (lf 70925010329693) (lf 70925010329693)) (lf 1157563659344150720)) (node (node (lf 15503515811) (lf 1008913531800387648) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 9371846811632964010042) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 114361021104176) (lf 16040960235) (lf 16040960235)) (lf 3547567))) (node (node (node (lf 13490266249) (lf 3506557) (lf 13490266249) (lf 13490266249)) (node (lf 7583703081) (lf 1135032459752079460) (lf 7583703081) (lf 7583703081)) (node (lf 14832803989) (lf 1114120) (lf 14832803989) (lf 14832803989)) (node (lf 16443547861) (lf 8191291225207982391364) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838725143) (lf 1144000076588236828) (lf 5838725143) (lf 5838725143)) (node (lf 104466222637210) (lf 837755300114546716) (lf 104466222637210) (lf 104466222637210)) (node (lf 16846119067) (lf 103363488743436) (lf 16846119067) (lf 16846119067)) (lf 14093889002892771967038)) (node (node (lf 52228882915351) (lf 878307492533633076) (lf 52228882915351) (lf 52228882915351)) (node (lf 11806492703664705601592) (lf 837761897184313384) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942032) (lf 96766955749396) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260685)) (node (node (lf 97318121824421) (lf 963880284506996808) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794255) (lf 1008911877164236864) (lf 1794255) (lf 1794255)) (node (lf 138554371817700) (lf 122058944790596) (lf 138554371817700) (lf 138554371817700)) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p28633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x258c2e7861f145e1ca451d496785760adc043808501b23ce479b819b121e22ae6cd8d230302355a44ec76f0f8a0ad2136c951003a0054006826d0d2a0bb4170889d098212d426580f3143e262445589fd0102294a44ec26d0d2a0b9c44e84b912cd22761368695113a0bb41738951002a003404089ad095e259a523c8690f5926b634a82e105da007400680f3135a263451188ad14a628024d6c69505da135417082e705760adc0438085135a291c4be88990e5603ec4d28f19120d291e006801d0d2a0b8417680f305ce291c4ea889f13a2294e06c8f38948f003400e869505c20bb407982bb056e021c042872b148e03ec52989131e3228ea62ec8851079294e07d80d914a63ce450c4a538d461c442a68f39121d26b600e800d01e6102c04380851e26148c07d89ad147e036452989f112521cac0cd854d1551294e39b850914a6274251fca370e6e27524d6c9a10e6e25f2136c9510816005400686710cea19dc13689851312268425c84b5097a02044c0898d0a4622640368509195109b600f8677001a19cc0e286750ce22544205801d002a26b425c84b5097a020429180f304da28fc629c8a7144e27e40d7806d191928fe51f81af116229fc50280d90a12294e0368c62947f28fc45fcc53117d28fe06c8d7718ba14240368a14935b007c33b800d0ce6071433a867112a2102c50f8a4314a606bc4d68a3f0a46314e2848e4a935b19cc52181af0cea287c00f8677001a071400e8015099e132c07988ab010227f406c806d18b92276173889d095e13044b3c9d9147e1cfc525489d92ce0b9c44e8a1f13aa12d4511873f145d259e17082e712fa262425a898d123f1cfc4cc489d85ce0ae415b8951010a22744d689d9123e3cd40e7896704de187c525872914ad26b64a88a4701b2007400682e105da03cc17380150972020479d800d002a0bb425c8081096a254444e8a4701b219bc00e82e101e60b1415d82b9056e100c043808500423cf432985cd1dfe066c4d6873f0e6e22d43518a98935b28046298918916b1cdc39589cd0d522aa244ec89d003a003417082ed01e60aec15b8087010a26b40cd88b49e7b0adc0438307096a291c06c866f058a3cf44e68a6f0e52298a4e6c72b139a0454185879b052e1dac3e04f3d856e021c183800d002a0bb425c8081096a0b843488951003e1c3c388861f092e19642c481c504da1cfc4e0896d039e3cd2523c2ed05ce227c45584b5141322b439f88b6913b007400682e105da03cc17382b7010e074479e8f35113a247e15b8087136a0c1c35786a914ae1c7c52948b5802a003445a8a47123e036425c80811412314e0368c52935b007400682e105da03cc00a89ad116a291c06c84b901023ce450449ad803a003417082ed01e60b9c15b808703a23cf479a8f3f113b12d44d6889d1e261aa418349ad81b226b279fc2bb056e102c2018087010a26d418386af032215624d6c2ed056e021c00a800d097212d40408f39140226b439583070d5e286279ec2ed05ce005400689d9113e12e406c80811e77274479cc06d18cd3cd633782c5069e0c2c15a87c50ede1ee40d5829492a3254479a894c90af113442b8ed09e6b00540068f351292133c26580811e6e3ce449d82e70d2a19343388f0512aa1c6c4ac4f398e6a1ca44aa89590ce21a8c34a82b70e213cde04280830ae202d279ac73f0e6624ec4aa82e71e6719c434a485190a62142798c3690d463cbe08087109e5b25e410b89cc9e570cfc0bb479985aa07ec08c87af10a61e62080c40b0806021c0428021003e0054006855102020642791c68105593196794828c98b33c8c1464c53810e02146298c6503023162794c3730e26096c161426d801a00841dd88ad1446296c4c68a01075606bc1364d7581aa35d2793c1910aa13c964f6873f14cd3c8e44f87350e5222fc46186a306e61c42790ccbd1e3f05446b44d8d8786363278ec76b0f353c6e550830513893c662a6819a9e2f1abc32c4f15835a06ac4c84f13915a22fc39b889e9e2300540068f0f823e020271dc227045233ea674ce3b045e33a2786c085010602e2785c6a30e213c260d681f499132214406478f8d461c3a136c06d191109ae13582bd04d91bd60d081e68de321243c745bb8dea193437843058d520c122dac1df0b1e172a1cdc5b50c9e16ea1cbc39b056e0e5a61bcc03186e1cec61c4f078cfe16c2782c74b1e070da43884f0185d2084a77fc49d079d1f9643087e48f6b012c1dd425784ae0ad43da88690f8d0f461d183d09dfb2a94533872b13d91ede1af86ff04ae222c42987b6842b076c2e7421184220ae410a4101820604042a8840b00513bee0f18ef98b12172a77bc2db07293bd63bf8ef39092207a01ec39d0b3600f41d84ef18bbe103a777c4f70cb13bb62ef85fa8f6721cc3d94eeb8496024a774c4fb081d3b9e21586269dcb01540384ee385ca0e62770c49310af192c407887910ad1fae43887ea9dbf22143e24edd80ae024a767c3750d463b3a76dc7791db321c43c14ed790e21e7a76ac7a110e61e12769c5090cce1b0a418c83310613b4622684929d9f151c3a187109d9b076c1614ecb86de1abc1814ec988720272763c1b5037600a2762c61f03c61742761c4a9020a1372760c5830b3d3afe16381b1063e0a5275ec2c706160df275dc5830b7d2ab616382d11559) (ReplayFast.packedGroup 6 0x142c70f4a01828e04041368a110f3228cc20580831402149429484cd1176035c5118cc7029e35843748a3f845e35ba511c0871a9d2806080826d14221e645198a15010e020c2858a67099a22ec06b88439e42353a136c1010f3228cc20583d714023c441368a670ed223dc292850b14291eb61b483988ed3102c043808302e605c41a0852284db04044a88799108622ec500811d07ae3c4403582df1466021c0418a3f1e1a1da455087ad11ee05cc0b8833b0ad60cdc4f689c50e3e2a94794826c8f5b102c0a38a228ed309c433e82ad055606a4184833d067227b44e282cf069e07f43d687690fb60dea51fc087010a020c05885770ae205cc0c988f7124a28542878aa10cfa0aac19e833913da271413e81291b4d280608089510f32210c45d83d7146602140418a0101ca02d447b8a3f14be294c550850f1c3d297e201844a94a71e640808951108622ec50080e50106021447b80b302360b7c0438f37032624945298305138a04a418c8db894a72a5419e89ed051a1ca47948aa4947f102c515c5770a4928061eb82df001a28cc20580850106007c50088f7145619f415682ab067a070c51f89b10a4928fe2068403010a020c0108015142a142c53384b71e6e0f3c09280b3057e0b041468c6304de3c2c3114a2b91ee28cc2058aa1144714a42878a15810e020c6ca8dc50292343a500c40b010e0214041817302e202d41a085770a45210e006802107ae0ee45198087002a0444036808109ba210c6368c9b1952119c6338a0119261aec1798f1a9403020c627829f117f089c646479790d21e5a421c085010626c23ccc10112a2005400686831086130c25f88bb14220204036879905b622fc155847f01d6247c47b49e586c60bfa48fc087010631b46278151195122fe036808701060cec47b8c6d189e05240a88c6708fe32a2451c683067a147437747998202210c4f68799154a1ca454a479992a2040426188bb097e28442558015149e03f4006808113da1e6454a873515421a8c79b87108f3301b41b98971152a09e40e787989087040454a8a670d061ccc3938f2515422a9416d833d0d460aac23f86ee84db085c4b8410182020bd4136867509821a5445f898c84db0404136895111460bd44c688430d2a22fe173891f12f9210e33889a10e662662409c81310a6210a451c2f5130a123c2018021002a003426784cb01020f3c1dc8899130201b45158995116a228c4c848b58ce6318c15c869491470eac64d42f58cee0b8434a410192a2008400f801d002a003414782f50d2a19cc33a83bf038a040426784cb01e6020462988a31162294c50248a3835e27944e688a28203007c147800d05ea1a5433981c50cea19c44a88a01020228dc3998a2e8203254413682f50d2a196c33986710cea007c147800d038a280445a840b0a4600841df864d0592123c00e88bf14fe1c7454183690e22040407988b11e2a288a45fc40b0a46123c0d789e5117e134450a871d14320da479748bf835e0b24147801d001a03cc45f8a2381fa036414c8d770f72157c50fc76f143d2806010800d077e0a3c00e8a2314b606bc4f28a0109a203cc4e688ac916b008400683bf051e007445a8a2314b606bc4f28a0109a203cc78989cd81b235e245ac8b5004200341df82c90e6e28fc53f81af139a3c4c2688a1513cb0eac72149cd81fa036414c89639412045245ac40b0a46008400683bf051e00744ea89dd13c227c40d785091c820eac4e884d101e63c4c06c8d7685eb2544147826d091e102c2018087010a007400682b705760b9c34882ed12c6132c26280f305ea27544ee889f01b222d44fa8a5f13aa2774205852313e214246ca48b5891e102c20186f70a5e153c6cd42f5891e008400e840b08be003414780f305760adc62c80fd116a288c226866f01b20bd432989cd136e1aa478b8a6b0e3e29ba4e6c66f0592021c042830b052e348c6ab87b90ede2034768852d0302066c48c42f58592021c1838659136e160418582971aae1ee417a88558ede215432548b581fa0aec15c82b70592123c043873f0e5622d44f28307145e03f433780d9022a27343c987110ede14b450fc80d1da1279607e8653143e173422680d90782045424a896799121e4a45ac72b00420074205845f0592259c3298a1f0cde03644f28f171169287e51f86a31475279639b82c90cde036408a89cd0f261a8c3b78a8f13921f140e88a1e92cf100c395840b0592021c18389670aa21c444f24c598816100c04380851e2622b439588c314bf1a8c7938710943f0d3c15a4a0993f21e524f2ca3b0cde03644e6496385da0b9c15c828f04da123c4a884030042007c00a800d01020f3c4b184c11412287c0368a2b14be279463181c518b2278252fc06d0806005401083cf0572297a631c5890b99297e2018021001a112c631873f14be327465285cd07b216241dd8c9a98c70a3c00f800d150e17342c481c514ee31660d78c8c94570f0c64e4a1f93a2280439f8a0c9413282444f496384da123c00a800d05da02041738951051e0214041801d01e613544b18f370166316445b49fd8fb227e643c87ba936315dc05a4967810e02140c849638042123c2018015079e0ae415b82c901fa259c4fc89d500da258c08c87930ede1f1415a8355069e0d4c51d89b11226151c4d6c6af0e21258e0e881cf1456)) (q (ReplayFast.packedGroup 6 0x229e48f88fe9147187c13681011146229c068895f11e21cec3928a9c91e327d444f88f11275257e0438083003a003407780f3068205da478c2d9010e021425f84ab13a2276403680fd022e1e4c3cd876f0ed62034436868b0c86124c296853703262432453c8a31132020c04381730e4a2a8447f48a3810e021400e800d0ad6147c28e819301de225439288c311fe28ec448892c912b007400680ef010e02140c988db13aa227c448890c8c3f09b4080801d001a3d54351861f0ad6147c28e8f491e0a03bc7ae889511b62754448889e912b007400680ef0e7622dc4798a2f1123035c455461f820209b47aa80870106257c29685710a86151c7ab861f112a24ec1b48891139a0e540bb82db1e4d224644a801d001a0cfc19e8f408c3f04041368f5512be15c42a3852d0a863d5c30f8f5d113222444e64899810e020c0b98aa111b522460438083113225f41a08339053e236c4d481291996089c6d2461f8d46224479f88f10c3e19ec45186ef120e22661848d8091231a8c1b4808701063d0c4e6839502ee1bbc16d88910cf6226442180db114d3d0e184833d1b022262478c0850106005400680fb0c3e12fc04080b48c3f1a8c1b4870f0c063d1c16b801d001a3d2c19f833d01de234c7a18663136e187c3e288f09e970da43518087010627341ca81770dde0b6c32d868b10c61dbc40688d3136e238c76888e69e87020c0438173067a3d0c469c9851e96234a7abc0850106005400683770e760b4c7ae88b714963d5c07d8119016a1e4c040876f097e20347688a2e92bf1a8c782871106de0dcc4af4f5f92761cec4a6495f92be1cec4e0821712d9257e4d4821712bd3d76486873b124126d60948db29157021c04288aa907b09c405c47c583a21a2c431876f0f8a203441e82b50b7e192424989b506b224527adc88510c53d6632184929eab1da47aa4f57810a020c6ab4f55820227c64f887310e5a27a24f8ca990e7627c2789c2d71e253d4648c81fa8f5f214c3d7476986d204043b48f5092ab2554396894c9ea728dc3968a2e9ea33cf47a7c08505123d361cc82b904cd3d2e06b88428ed30da47a38101042e1da27a4c087010a151c0c94f47810e1abc1834f4591f61cb447949a193421cb44cc4f4385b2198c4db88cf11ae231c0e7835701f60ad43e2876f10c61a2a7a0c0ed1e4d3cfe07e80fb12293cf64b6872d12e93cee331868a94df27d439e8a6e84db04041368d751c853cd63ed8f2f90d2219a794c31f1b0135d66ba810084db04041368a6b94d6298c3978a9894d71cb439c8a6a8ed3272439689c084db0404136876906120cf46d8800d003a04041368769067e0cf407688951e4f232c49a89b781aa210a3b4c7690e721cbc39189b6939b007400686a30dde19ec33e80f2936f103454e8a990b761a8c2fd898d8cf21bba3b4c9e5136e2524043808302ee23a418c8a630e421cb45378a6b1b021a8c62c898c84db0404205801d001a09b4292876902da03cc4e682db072a0da478acf151e4329bc3908a629e2b1ce43918a9c939b35d47214769820209b420585230a4a021c041801f001a05c43b48309067e06fc78a873d12fa275449d889f0356273278dcf1d10d909b6080847f08fa09b278cc7230e4a2772725c2cd0cc6392a78acdb91291279604389e49e2707ec788c68b12331ebc429886a915b0b6c155426d84da021c205808302e2149c1828085115a0aac15b82bb05b6064448c8d758e72354e39e89e89233021c47489b713ba246419281291b5122b6043840b010605c42938305003e00340df8d531292263445688e903563c4c6ba4d53803e00340df87391aa626640d58f109e270ca418988d69e23020c6e5822b19a5354e043808302e222544658935065203546b0426d8106007c006826d0a42354c44a894911961cf449d833d126a06fc06a8d5d044e32f2725c2970f7637163b388650d15354e6e2833d1aa6390e4ee873b14c5354e04380830e7a236c6a98d6c9b8b0c246d8cdb11b7336044c64db18e7236044cc426d8612102c293826d1b720cec6d84db992921cbc4aa4db19b02263439789a09b030b5c33181ab1af31a2c14a895193f22192136c26d14d61cc44ee426d8e5e1cf44f84101820209b44ce8951003e00340df81ab1ba935de1ba8190862b0c546c1419786ce06420c9c193057e065a6a9cdb30292338a646c17311ee2a864218a15942a055c547c14d1995210e04380831085258e4b182969403112c21e8e148f33354c0a88d8084db04040438083140223dc5478173151e040450088f704da28443cc89511466021c042808302e21da41848341066e0cec26684b30ad62a844e289ed1176293c13e869d059e0d3c38f80fd154a3234492837b0fae1dbc3e6880d05ee3b440c08d30991b021c0428375032d2a3e0808a0111ee09b4508879914662544042808301a2039445d82d5151e140c0b68c8d096615dc28f8a4f1542113407e866708da201c3b38795022e355e03580b4991b102c0438523060a27146468f2515293236533840b0806021c16d839506d20d9c5528555124a14cc6f882f31b612a3e0808a01151e23da62cc67d0ddd314e33e86a30ddd2a3e043808302ee0d0419d8aa113da1cd454a4a5f902e0dec529c76d0fb92806080826d14221e64519840b003a00340a38a0101de133453385251447) (ReplayFast.packedGroup 6 0x2626206851f130317ec375495d926a150c136c01508060f445088a8b04da293a49ac6a3081a100c49a49598e521cec08089391549174608085d11272241a2e8c5d102020b8c19f895d0cf21a544ac8a9511e6262478a495982020b8c4ae86790d2a174419f898113123c544ac49898cf20cf419f840d08060214010801d002a003435183690e221e3c4c2862703b616246318eff093a0f8c79885b101da1ba430f498583ae0a14133498191d21ce447b495d8ba20404006833d003e071c171895d0516083a4aec40d08060af40eb81db0c4e1e3c78a8f33152a2566552872714cd250e331894292ab12742a8494985d201ec092494788e219623d6c2e30f59250e1668d78927f195437745d18202174449cc2eb1e6524d63888903123f0dcc3134907920e298c6a98a94920f3c9448f873913b9174608089350ba2299c3938907154917460808f15123e1ce42e889dc926b04045318a950e7a3c542e889e8923f1cec39e8a62922b0af415b82129087210c77e4907952a1744792476b85d61a522e8c2e306d20a2c1c94101820235d4483426d87863832080c101120e1c8c39c876b0ba209b4172894d153a0da41ca8309067a36c2489c6611da21a2c7ad880c920f1744080826d0ed625244838f2105ca0da41ca8309067a36e2483c1010ba2390a473c1f511c70ad476f87a891a719f415648c381fe3b42421cf1914dd201e4d280db147520160ad8d828f870564667476b82021744535464391d21cbc47d461f9186210a2e8c26d0202021c04185d10c8605cc2bb851f0ed6187c4f8476b810602143b580b48f77073c789476b80d63c3413889a10cc625544f882891e26073c79e476786de3d1a321c087010a1dac0c984b7099a130c06880e5023e190c33086631309190e32187671286251c49a876d889a371404380830f76201c14b846d0612140c0bb47678c86100c00a8021079e0214041876d120e26144c0898901fe1134345886310ca1dbc3b3880d100e3b4424a846f0a6e0f6c1e183ab134a26544c885891d8a25740e78f1304e202ca3b6c68b10ca1d9c3dd81ab05311dae04380830ad605cc08f8f368ed31db43e1464385ae0b3449a45d1820209b426185d111c6198425b88e711960b5c34588630ede203450a8f448ba3234c13684b70986040404280830ba2190c08d8121023e1da479b880501663d7c16b8c6501fe1dac330868b10c61dbc4068ed10a6e27d439d8a9c92071a8c386480593b21cec52547c581fe021c0428661089a11b4402876f101a125448f89b71b560f646d6476984da040426184b70c86047c79b87688ed728ec39289d48ed3021c04281931eb9190e04380851086140c2b581931156240c489891505ae198450c45d18c86234c13684b70986040404380850ba2210c49d85030ad6064c3b482d71156244c330868b10ca21e448a844d100e11b23b4c8430a0612dc2618943128e24d4330844d059a11b4404876b0f820ca414b45d184da0b9432184c3001a008426683b9096e100c00a83cf0816021c00e811f01ea0cf44f2839506d20d9c2ac85d1127e251c49c8959120604a429b8dbd1b820f6c63545d1803a003413684c301ea0b9433e833d072a0d941b38369057a279408f8021099a12dc2018015079e0404042808313620b5c201840d0dde194c79686290e421744517896d1242292c54386610c1e03fc29b87c48c87234c13684c302023d4c08089f1020209b44aa84b70ed2190c33082d71552295c2878a19889a1a2c236886511e321e440348d384da130c20588d3119623c429488c291a709b425b84c302020b5c46988f111c6239c330868b10c61dbc4068a15942a231c07f8ed10a5a14dc47f86a31e0a236c39d88f2942b021c04281930206151c0c888ff06ce1c9446d49b781fe0604768491f9a5a0f64694490f99b633641ec8cdc91e3130c0068021099a0ee425b8403002a0f3c04380850106230c2bb856b032623c40a48cb719b633646708cdd0302243a478c087010623c4665490f87b2243a478c8c3010e05546d486e9045e36d2469c26d0986040420585291e8a230e0688087010628523cdc8ab1259187e0438083067605c2136c1010c3e09b43cd8aa90e5a2a72451cf1b022d1e6e080826d0c871c8438c8a9884db187c080826d11861c8445b426d8c8601ac1368085010626c4080826d0c3e228c3c98a190f3624ec47889b711a523c6451879b1276190c1368793097e247c0368981136e237a3cdc6431146187c1368101003a00343c980ef097e247c03688f08c87040416c88a304da007400686430f261e6c06880ed01de045c19e82db09560e541b38f3e8f3709b4451810105b2190c3c98087010a24ec3cd811701f203ec5508197118d2a860438085002a00344218c5b0ad602040c984b31e7d1e6e13688a302020b6432187930c3e021c042879b06ce064407c81188f370b643cd8a1991fe1c84479479b81aa241c07d81188c87040416c879b0ed621b432189cd8cc21a2a321c61f0202190c51d8721145d1e4e28f879292770cf416d88a78cfa0aaa321c1011146187c1368015001a147425f80810f26190c39088a68c872a7425586428f27021c0418f2a8c871e6c3b5886d0f261dbc40682d9010e0214525868b01fa190c249852d0a6e064c490491f8c3e04044ac8721129923c650c87211419))) (q (q (ReplayFast.packedGroup 6 0xad43ef87ca8f4321cc3d04a5f9e5e1a1a52bc3a10771293e66b8def02a236a2525c2231be91dee439877a94770e942074a338ae2112a517c3a100a20eea1fac03b07ee0fd42338517075e207e40f88490fcd28662778524942b1ab43884a119b3a119c7464a0d8e060994314430386da0c0a4fec9fd02b6054c66549fd99be053c6d749f588fe148a420c8691081114e229865893e3011c0ae80c501e927b60818371032127a628989dd90361fea3cfc79f10e21f82408c8691021276620789d58bce179432c49d1801600640e149c5804a103a4e0c11101dd26de380862893631aa418049ad874e19624d4c2e5072126962af851487270b8c1c949a1853a03ca3c0c7d50f01206e439881a932b10ec4ca499d89de1c042b78554933310ec05d499584e202f24c4c02d00e12616077833b01e51e8e42487a293031b3c36d865892fb017c1f283d0900f00e44034979803a003c0464489809e12241dc484783a23aea2abc829108d154e2ab83ff0aa525d620084090aa1258e1b789ac92bb01141f783bc92b31a6438d860b0df524d6072892d85be0aaa469c08711a51e0e3c188710ee11fde3fb83fa92531f8c3fd4921887e23fe3c087d51005234e1b682fe8eeb21843ba46438c8623da448c26703c6188a406c9250106021405c880d06d21d2c47f8398901b24940428083017234940438da7081a100c40681811bc615d473488d30c5237a4128897912ea1c6c4b6480d810a020c05c8925010e369c66a89210ada15d46f0880d112205444634921810a020c05c8925010e064c4908929125a1c6c2be8e68924b02140418905920a02e2441cf5b110509b638b826c921b27f414b490b8fb61974433c86910ce1a2224fc087010a0d9c0868190832f102c0438403010a15542a7849f032d24160418403010a112c1f880b291ff0b8c1728083001a005404280b308920202469c08506ca3d3245bc12905ed22ae15d82b7032120360438085101922164428882913313a40c0812a912b0afc1cc47e390e61f8a448c3970666242c10b890506ca3d3a406c36707320aec0c8480781160ebc3eec7810faa1fa23e6c33d01d91f163f788610f0d1ef641188710ff1046603581188f371f743ef88808f2721a43de476f81b20a5a3b6c8850f99174607f8912867306e41a14315810e0ce418241db83b61732136c5d10202021c041826d062a27a43b684c10cf6130c28e84ab152a22dc52582d90e4a03f454e86a30dde0c243b783411332198c0b980d112c51dbe76789210ece270444c88f28edb09b408085d1010e0214010801d001a28bc3b685030aee15ac28f819311e624843b780d101de133c26684b7152a0ee450687c514951dbe04380850326248451784030106008400a800d1156035c06d88b713320ba426684b711a60ee41e78a0d0372243c53b814912b91db604380830ede05cc3b7826d0202174418a89e901a228bc043808302ee257c1a084cf096e266454a8a4b058e19bc3b6476f84da04042e8831513d2021c00e800d11e6187c07784cf152a1c9454e87671d9e27044da8920862b0c543b7828b072d1dbe517879311e6021c042801d001a0cf407a899901b6187c2b581931156248218ac79311e6007400684c30a3a201c26188b70a3a1e4c479840d010e007400683050b76270440680ed1332035418a426d8ba204042068403010a008400e8015001a1dbc3c9826d098219ec261851d097e12ac1e7879b112a16ec40680ed1121227e1b28984901b20342fd48918f26224428e861e912b1e4c448801d001a201e19e80ed0c3d1e6e35183690dd626143c785fb0c4e076c631426d82021dbc171826d06d20a2c1cc426d82021dbc17185d10f26103420180870042007400a800d12721e6c33e833d1276203418282a901de133425b85fb079e0e5c376828503fe194c2e68f2d0e4209b23cdc7931122021c042801d001a03d444a856b0326227c39088070f35227e0438085032628cc4ce892501b622aa44ac01d001a1e4c07a861f112323dc39088fe901b19e4171833d03720aa23b7c8910ba20404010801d001a24e44f6872113ea1a8c767890d112a193c32d867b0cfa19e44ea897d077e2784166868b10c61dbc40689590e2224d415e85cd078225c44ec84b3096e274444f80f3075603646c3497181fe113424a49598a5a150c46189d8912b3b3c486876713521a8c49c89ed081a021c010800d112a27444ac8711126a0af44ca83bb1302278428f851d11b62754094895d875636fa4acc087010615ac37783091132236c0b9834101a2392c4be48bb92a20a5a44cc0871369225625f84cd112a15ac4af8898912b12fc010801d081612cc22f84cd0d46103449a86590b12260428f889491231744080840b0042007439d89590d461d9c49c89c5069e257425f84cd096628cc45d8a4f08be0b4407e844d13121c4449a82bd06ea0dcc4928971112209ec327867d0b9a26741e0830b14be12524c4c087010615ac4af8c8c912324e445d8a330d46103400e800d126a19642c489810a3e23dc077889093031a8c4c0495d927225740ed8988932b100c01080150b12318c32c8499079d26264ae8767138a1a8c2018021003a00540068f49124a262477f83cf120612ac25b84990b8628cc45d86590cfa267407980d91155262604385cd18c6193c4c489b511ed) (ReplayFast.packedGroup 6 0x3fae27a8524906f20dc3d54fe98d123cd41be4fe78ade3afa7f2c04702d60232245c47108fa3db223cc48b08f13f8e27d815d15393afe21a8ebe9ed73af43b84009833a0022243c6010bf61a947b544778bc6178424384770cb13f8675e87f890071e344014fdf8eee200a7eec7010aa53f6e36e85229fb326c40a24fd78b5a0efc7eaceff0bf53f4e3f787fc9fa3139c1fd4f1581823c524ecc3a313b13f3e27d81989f9b177c3144fcb8f1a1fda7e4c0c305850d5e2ca86b70bfd095e1ab82569f8f10747ad4fc58eee01c276fcedf07613f0e2c486589dc313e427b8faa9383015c20f809089cb12841e744e380660ebc4e0806e88cb1394271803307b60f1403780fd08c9270623089c088cb0ebc1d883c5078e11942c18ee09f83175c1fd4fbf8e02188a7d2c4831f49276621889d89f07050c7c1813e9f7b017c1d183e910653bae2128eea9f770b343444fb984a235e27dbc58d07a93ed641188189f67149c292867b0d4a196230cc4ef093a15ac1ea86190a9d3ec61b681429e6300ec7984faf90b21b027d6c4ff09fa3eae2d185a90cb13ea630988290f153e9e23d8fa587c6295a7d1c1df0b1e069a091c56b0a450476091811d058516ce33c85b29f4310843e34f9f8756278a7cec26304ca0b0a7cdc18d031e0b0a7ccc161018a050a7cbc40f02861ac41804f958ee61dec54a4a6f836e00a24d0c1a105851fd62bc8522824304844d0406180c2018c16144ed831229ba275c4eb09da11b440487f49f273db42074f91889a124c23688f1101d3e3e2418a569f1b048408d82c29ef30e8c7bc4f0f80823c3a7c5c0430102081c05c4f8980d20b0a7c3c0c5008211fc08f80ee9f0b125c22f4edb81223b6c0454e438bbe021c7214f8386da26c27c0c5ad1dd93dfe029806e9edf3dbc0454f7d8abe14427bdc04901193de62ef8c8c8fbb1f746d64f778de21dfa7bac423030202527b9c1b300513dc6076868301dd3dbe3ee83b09edb178c7b5c5e10cb13da62fe840f0d6e137c28b4f678182052444c4f65837e070c2d582aa9ec7008c05f81bf051e03727b0c3c7048a16f43134f5f94d619642f1840e9ebb17743e34f5b8bba0fea7abc3fb10493d561d0840e9ea7126422f4f4388463d0a7a7c0c708bd28be01181c28f8b16b4517405d80ba0aaa07bc3c70f8a35e2078c0f7001e03c27a5c5ab0b4a3d2a7a6c4fd0cb120fe2c181d10b7e19ac41f88370b3d28ee37186d114d628ec32c4f4b94d6149c29286d1128d3d261b589b09e8f055c23388069e8b1f8c3ba8edc9e8706040484f419db23c9a79fc3bb14ae103c2d185a908aa13e432c4f3d8dba17e279bc3e50b5a35d2798c467075d3cb602885ad077d3cae351871486df0dbc35787148f93167c41c87c89e4f091c6bc4f258e821bba790c42504a221e278fc4010bf53c6e24183be9b8310946e04f198b2a17ea78ac4e90fee1e940954eff8bc61784240c4730902196277ec7e91dd31e040454edf8fd61f8276ec03907b60724767c1ad07613b2633d86ee9d7f1c042a746b38182053409543038d660c0a085c107021600a275eced9012117ae2f585169c971f8427387c69c8710d47744dc594ae19fc2d943cd893a0f32667cccf076137060298eea9b7b13843fb4db9834200a2096c4e7025911e623c8658911f1f4c4474db18b4e16bc32c4dad88ce0ed26d5c6730b1216ca6d4ced709ce04ac00387c69543139c060812e953b031409f4a95805a022a506c0530121267621883ce90f3014c04948778866019404e48738aaa21c6357836f060121a61258d788007060444c80030121082e01180ec8407080c10582c290c300b4550485f88262a7242ec4131529216e21c8a0c90a7052478f4833885e3bfa1d7c39d075d0ece1ce83b2876b0e741da43ad873a0eb21d8c39d07610f1e1cf83c6878b0e7c1e247f3869e3af23efc43513391f4e3ef87d28f3b1f7c3ce47d590d21fca3b1c8690ec51e963ea87a48f1b1f543c643fb90e60fea004c873001120564198814901320cc404483990a620e23f8c8530fe1216643c8876906f21e441b47cf90f21f3a3b2c8610ec91fbe43087ee8f8f21c43e3476190e21d82411c8711045192e42f864a8feb217432547f390b2192a3e4c85b0c950fee3fa83fa8f8f1fcc1fd42b58f920ad23b1c7c7056900263b180088ecb1d9400447618ec200226d3c087010a064a6bcc41f1db935d602283ba92bb0e844ae495986be25620a0c087028104f6043813c8287021c0a14145810e05121eac3a307a90f361d183cc9aa70214764409d810a0272556c2d3155904fe043813e88bf0e9422f408d81060232696c66d1d7d0f4e1d183d2879f0e8c1e74593874e164a1dbc3a1076d0efe1d083be877b0e841de43bb87420eea080c71702011ed61d087b49093118429248279092209a692c5c703cd333e3f18772991b10c42074a6b89e629aa244c3a307c612224aac42f12a931961ff85249097096437a48299052212a552c6f90c290ee602283a108f60fbc1dc405d809a070a02dc05b00ba0b0a550c98900de239e16a88e695330f6401c8a9908812a760168a9c8eef1f543bb4a9d952a2a663fd877b01152a561ee844095170e8423d805107712a1e35e8514839301544c441c1839200440e04a6f830a0b0a535c4f10cb1299e66e814f1b59298e43186868f97)) (q (ReplayFast.packedGroup 6 0xcdc080828b1a3f1d9c68f833704da29fc4f0873114f60bd41a24d1f866e09b453f8d1f13c21cd453b4da3842e25a268fc337225e04021b5c36b137533d61be86631f750cde20685fb010e020c00f800d1caa33d40e381c3224e347c6e48221045639a473d829f1b4605244768287066e44ac4b45127803e00340e381c3044639a48938a7f062a26ec10b828712d1449e2f88a769cab089c1148d1e99eb020c72a822f19e9448e8939122a27b1974344513b839e07d289cc669052d44de043808302ee23b41878a4ea23f1f5c442911f0df625a4301826aa26b198c14a513385b644c633e82a8a247020c00f800d038e334c00f800d038e448a897c085113e25a4896c9e52257085c4dd512981ca05c2893c227010644961148ce493db021c04289eca24708bc6eb5121840e070a88fc60b0e521a841af436b810e0daa88ec71f22371a6437e51198e6a0e0a7ddcf351f753af675e8a94a22f221437d51158d86444e42c88648f1710943c54f7590063dd224fc087010a064c2058403093e1d443a2854ea2231b84293510f858209ba886c40b010e020c0b8817701d6148a885c6a10df9442604380830682147c0bb4f95805a014c7ca8070a20f0b7434081b9055944162ca8f6ea2071a8429986fca2030d9c1ca50ff85c20aaa87ec2e10cee0aa27b0c41f1ec143ee20685fca1f31a0c07588aca1ef1b7c2fe436b86d60bfa87ac6e90bf900160028092a1e705bc7bd46e78dce1962878c4ef085215b42aa50779db241da845c423211543be32c89d5074e3fe2870c05507ba4382876c2c104194386870885ca1ab0b7c153461180ca200486a882907f218421e6c42f07991e2e3c58092a15f127485749dd93ba1452875c40700513dae7b5806ea1bb43743bc478b8f1620a430a50e9803216d41e850e780be0f42872c5890b91438e20c8053088243867ef8070a1bf1fec22150dd9db23c82097c2f302a604ba86dc29f037d436610081a1037d435e2d585a50cb1435621988010ff220a4411853d0a7205f4247809d07aa09142de8616a1a7157420a8442a1a30b3414c50cf887201942e183d0a19b105c3178442938b021c27f82fd1389412620f9048a197105c22045db8baa176c3e44f6180ae3b643f58f61012543260e181c103460a8432c4a8789c22a1a863c03307be0eba862c039075d41263f58ed900ae0f14048848f2091430e2bb844aa18301541e34849828e2122774c3af0a23207c28848218a2a3ba441045758aea112a419c3a307c620ca1c4c389051942fe36f8600a17b13bc4274ffd85963ff27c4c0671f113fae0b28feaa177252485cc2c1042542de0018778a16b109c21484a8a1673a8c1ec8e98a16305546fa50af89de10bc2a7439385160e4a1dfc04b077d42b602a83db00dd0046011801101e542ae78881f4a1530f5c7b750a78142346a852c44d08d9428e1b3909aa1431ffc21f509f86ce065415d8394924324840454c8d8746323284ec06508660f3a84dc2e5072942661d58e8c938b27140a1509787c60eda84ac3df087d424e20b8635088142464a88298a11f107c1e2508d883210fa845c181141942260b680f0a10f198434446eb8a3a19ec37547138a8e0dd4389508582de02325e9cdb100a20efa192c32506520c645e9508380a63dac0385081845e08ac73a4f918a623e4283fc033199e41f2837c0e920dd41f61ef803300dd41ee20c8092a0f31b8429550778ff2110283ac59b1a01000e76b8ed90846000a839c07f04213dbe01c8f6ea0e3170c1ea506f8d060ab2678ccf10b36346a836c699201a1b0c835c859110d41a62978ed0a0cf2214416506588320252831c441007640c2830c6631f750cb6334832d052e1b2482fc769110141763b68874a0b7104c22050598062415e0298070a0ab013407650538182052c828cf75209f3b5444c4fc9809a3f24077504d8856112a825c5d5082e1f1a75ec0531d7a1de229fc17d091e14fa824c17d0aa13bd60ab90351dea144a823c4a11d994116270841507f5410e02b83c6a083127475f503f9de614621e2c05707891ace27386b2a07b207c28b503b8f4a208281cc81f0a2540de47f8442931300b4029887901222624037835d01f609cc0e78860a06b00d40ab808aa06701541e2503192520eba817c151205b00e404545eb873a00e4233815701161de43be877f0f8e1f9477985eb076940ae005902982ca0232813c3e9010212f41e7502583a207e2811c2f5037d408632f8686a03f078c2e5501d80da3c4a80dc5431e09083e0eb820e8d4f13ec0a041dd8052077416146a58d4a1a9c2074fa5809e3e9280cc09903310d7e1af86faa02f002c00c81c6a02b0f6421f50138d420bda808c6670a1e1b0a807c33b0729403634c86faa017199c16883230edd402638f900786aa0dfa802c35306fd400e1a089349fd319843928fe8a00319f449a4fff81f63ff606c81149ff7177c2fe49a589c226927e5c18109d23f2c0484ff989de16fe21a840e83d710fc0f580fd0b7d3fde7e9885c9feb174c2fe4ff386ea1c527edc45f090d213e2bc8fda8b7f15742b185be908309443c28d788c93117c7b645bf8c7a213c42088110b7e19242494ff1880225d64ba854f06ea1c3a004c0090385119602a84e108c91efe3d787be9f633ec454e483783ea20dc2cf4fef8a0a0eba7f6c4090bf5) (ReplayFast.packedGroup 6 0x5446d2515187b2110282dc3d920b5453e2be844aa29b03140af804d053e03d28a5c4ff1e9945262048526a28f10242ff51458ff6434a81bd0370115450e0098027037d450621b809c85370a6c0e0513f818a051289ec681055144de32686530b6d44d608682c2a2670d14099834aa25f1b7c785510185b64402552c421154944b633c85b692530ec44948a7ea2571adc3005127853e07027e5c4231f953fa61698fe8912319bc448462d8cca18b283fc3df20fd409e02f90269fff0b2c7ff4619885e18621e2c41f078926ee16689ba85671994159412f89ce04ba891c72d2279403e16d900ea2430bac107501986e240627a3c39d1e8d36b601d8daca23f0b3489a50d980864362821c41f2085442e1ad910aa1a3198c8684575885215d2838c43120e13cee1668f3aa0270d6c8094f8589ee3e12550c14d1541063e21b818f06e6027287cc33b21f1447619e9132a21f012c52b506f85be41ba801c67d20054436339876aa21310042fe51038ab6149a098ced50261436e86d844080bb01740e050db92520ec27c3c1611f0d431608181988a77138429d50a18f7a14f23b2c7650f0d41f634085b0923f247c311506980864482804c0c521d200a2787c3e91e1d400602690da8fbb00e43ee903490934314424902c9f8b0e744034fbb8096023278dc3e51ae939ee1f68d749cab13cc7d54dc980aa41f26dcc41307ba4302091c4ef0245369e27a81670a51368e21490c29b1b04740404d1f885e103a01ec3d900792a1e3f087e91db21ddc4c44a8381c200a253fc4150aba10fa4d6c3a51359138e0ae80c509c529ee0f790e094ef01944194a73882e18bc2204a5f8c4e18941ba85e714b7151c3884a4f809e3c6a521c513082a3bcc8504a27808a0f9452b43038fc21fa43f28ed90eee1ff4049807104f2110209dc13b06050f161ed83c4940b012c23d8a569403108c04849fd808e02324f6cfc50fd127862708fa08c5710bc21a85c88c4b18ac2008624937744d44a89060932315748258819150d25a6062813c923b0e8c0348db88c37186c310840e92171a7436149058cca1a742f686c091db19b414b419b8cca066a469c087010622c64fe8a4e913f14c4461489181b6142c852483d8d0603a4496476783a6182475d462d864e17cc36044038cbe0cde16b868885670cac0d88294833717cc34e831b0d81065e04383370e2e0acc53f819706120c144dd830d06260c644f0899111da1d3c0cd90f9200229ec4448a2711623cbc1b5c2d9210d0c5616b868c8337021c1598a7f032e0c2418284031375065e1598a7f066e1c5c0cb89e103362a0c3b38741137629ec31682d30fb63cbc346419b866e0acc53f836b0dbe066c4dd83152245066e0cb89e106aa0cdc1598a7f06d61b7c38b8087010a18b435087d70eda2214809910b0df614b4301821712d220f448e8371221e066a41ec2b314fe14cc0948a5b11da4424891436b856629fc19b883d06d62a0c3a1892486d720f40cb89e1010e0acc53f830513760d3c19b8717010a1a8453b8891223e0daa448ca77032e0a044f0483d832e2784138836b0fae22143ed8f2f010e0acc53f830513760d3c19b8717226e15e452d883d15061d0453d82d30d1920f619b8717221614b42998da71239065e1598a7f066e1d443a28a5b150620f424f8197123a14cc6f8483d866e0acc53f8751010602141c689048c5b18b41408a768c5b0cdc38b834f07010dae04382b314fe0c144dd83370e2e0d3c1be883d05a60b4453d836b1161100e1598a7f066e1c5c3a88745093e296c541891d063b0d6c88142b3866e1c5c159840313c21d2453d865d063a18b43acca5f10f50c7635b82b3066e100c4f0874b0ece26ec1848317063a264488688ec8c5b0acc19b840313c21d2453d865d14ee1d9c4dd869d0e2e15462f886c088070acc3b389bb1b4618b452d82b3066e1d6453b876713760d3c188869d0e2e100c2a888b105a20dfc3ec88591da6289c2628a011409154652d86b70816100c26484bd13da289c2918a43123a154428485311c391d6631683770d6e1d7c19b462d85661d9c4dd834f06220cdc38b87470eb220f44858a7a86d729dc52d840309a22814225843d1cdd0ace31689e1056625a4448830906220daa448c62d0d6e0cdc3ad82b312d22a0c31689e106aa1a6419b8717010a15cc3ac8da7123a20f43eb88850df64474301853704d6290c13884ab096a289c7f48a7a907b0cdc3ac857d0e2e020c042883c85672a0c31689e106aa0cdc38b8083010a0c9c159857d0eb2224441ec83d06f922463eb888512b229da3acc2d305a229ec26788b085670cdc31686b70eb2296c4f08a830d321c5c44882b305a222c426484bd144e290c7699069191221d2448c8910c5a27848048a8291230cdc31686b70eb2296c54189e106aa1f5c4488885144e4474257852f14852246541862d13c20d5434c83370e2e1f5c3ec888510b24474769853306120c4448e88d3137518b6448862d12d122461b282890c9f10342018085112209aa316c6b714ee18b413a880c8c5b0cdc1c6912c866f10340068015080600740428337020209b453f8d1f15061c7c38c871d13c229ec52d889f05c60bd426784cb098212d44b489910d2a22c45028a2701e6290c1e7864f01b2076c539862d0c1e363268fc3370202347c17183690732)))) (q (q (q (ReplayFast.packedGroup 6 0x1dec3f18775152a431c06b8dc8a3ef47dc67145198d6e14628fbd1eb23e238047ebc0511fad47d636e915ea3e715e436e915f091617e28f8d15919c5395623d85790dba213c8af84f11ca947b6143809c9fb7123c7ed51e7818a461a8e1c0a518fd452616b81f49057371c1798e748f4b1e9441550b187b23a6a83cc3a7080e17f489685fa9aab1574670493f8ca224fa3ccc799029e056c6aa506980721f8c82a4e4982da4522373c47f109d059e37481668dc31b840b346d58daa1b9a71fc22f1c7d391672483d91c8936d68e18db49f9f3f3c0a14e3f845638fa657d0b11add2126657856d0ef21f844244f6b88e2117a78fc4251ed53b7627789549beb08140ff82c29b9737d40ad8e20945711fc83c483f89ea11fc515411382263c7c6b68f471c3d044e089883f23cd32ae2b08e26907f47ac6988f1f022620fc8d48cab0b2a3dbc0aa8df29957372c7768601040e070483486e3115a0aac0d08caa82273c7c8f58d311ada47b463f822f04e2044c0a381551c2a3b746f951ed8112477621d80b4a35308ac6c15055876216543004dcb8456372a403c6dd100d405620990149f2b07740f082c29dbb15dc8a4411380720e74089483fa2ce41548f648078c0245ac82a852688c7104c84a81cd882600e43fd87f90ffa1f8c3ba8edd107e0ec41d791a90cd6118c2ec41139ede201c045877d0eea1de433580531f2a3dfc06981ad0226073224dc49b08bd47360a88002a24f109c8ee4caf885215b48e64cab851a0adc1374ca7995e329c2b08caa9be339e42b08df0a20b180437284868f3b1e7408a4187830e0b0a6a5c4090a51204e20b8d4a8b0f3b643f58812839b07342c388369e3f08ac78f5055828e441250cc56d14313c7e78f8df29c7f089c71f4f1f9e3e02c482a814718fe34c47ca8f6f03d216540d691271ba941568f58d31007241540f48c7f20ae1dcc3b887e31db20ec42ca8eed1e4238c282acc7f20aa45628f7ce2102a236d27edcfed1fb547b601c91670b2a0ec43f287fd211a156c8a44f1f9a62476c78f8df2902747844094f1f9c2a47ac78f91ed040e456278fc039028e057c7b7808b1b6616543bc877b00061fec713908d1f7a156c7068fed1e3e41228f6c04122b20a7c8008023023e03b28f5c22f1c5d45561138dd8a25744ac8aa4dcb844e372a8f4c55b087d39461138e50a34b09140f4828c974318cc8654b9d973a2e843948b84a087081c787c05f1e1d3aee2de91a49027410c84789c11af2074c75d8813113d478e1b4862884b7096c8f151e7816238528f2c15f1539478e12f82c2a3c335e43049042a3bf109c1f390c2a3bb0f9c22550558072449c14f90010b2a008c1d890550fd204443bb8f7e909701940ff85c71095476e04480b4a3b3040c09251d78a02103a855c2d72155394e2cd8e52a3ab324c1ed8e6ca3a71f9c37880dea3a31a0449651cf80be0f4a725ce4b1e6146be2b191ae900b20146ca4d4f9a9e39ba7b5c0531ed526263b9878513114736277904890c3109402987790efa3b643ba80910126218403751cba2960512818d031088147264d888710eb5189612f87030c49218607d835d04a621828e3c77b0fc621224a3c47d128d059e27a81670a4d45de14f917693eb15dc4fa4f63801e3d8a8e2c16d0a55470e0a78df4a0f305b483c44eb89ce13aa19ac363066a26c2069c0d300dd04860268120a2af106c8ab51c1874e068c0144fdd8ae63f728dfc6391c5d46f633c85b8a0cf1bf48338564a363105c8d8508987b20f7c64e4f45823e422241fc7fb0ffa3d1441f51bb9b3a05246e351b985b60b0a8dbcfbd1c4d3ad620a8eb4a36b05246b751b3890a0a94079503ba35640ec35951b18baa184a8d7cf31103e46aa8d6c48f02fa14ea8d5c4e708ce053428945db853a03c2222c563088917662ec85daa3530e743f584650f8d467623a919ca11311fc84451a7a33e37928d2c2450c4943be36686d921dd40fe81f87e6a347148c2578754a183171c1ea483f80aa104c01987fb0ff21ff43f187eb0eea431c1d890c1107e01c28d0c2351ba9467e1118e2ea33b031c7c2519b83d243828ccc1a30b2518661d18618a32f157463e519580ca12741ea476180921d8230cc6191ff11d860b4829f01ea008c0e340d381a61d828c9c66b23233b0475d8c5d1069463e3188ea4a097139c825518d8b3637528c5c9190d11462610482010585461e0af8142a30b040c1615183831633828b8c10722e146063178e66a2ff18d475b517d804606fa844c29f211145ee1328876a2f303140ae80eea2ef03140af9054a2eb13d40a0513f89f644fa8b9c367072145c61b681370329329674983db19493e6604f8ce29b5f13d47cc4d4f82aa359a429c8531a9e055c6d74d4f90a6353a537c1bd14dd28be0078a2ea2df081414e81c0a2db05ec89f8176a2d710242fe4d61a2d6056c0ab8d60a2d737bc0aa8d68a073119c81c8f309c8b089c7224c6b89ce138463551699e621e7c3594caf8aba158c65751678dd21802707c4170826383a8b2c5470a9a135a8a4c6e9229243d28b1c55d0ac638b28b0ce1f02ae35b28afc5f90812148a8aec41d206526de21b82610bbe26da8adc22b192545661138dd49c93089c724515789d21f1a7d0c4e10bba3e8214dc2050535455628a851907ee0eac21f5153820e040c82a4da59ba2) (ReplayFast.packedGroup 6 0xc068a4865d123107662b98755097a153c2148f7b016904de59389e505be0d8c18082c307222af454e82ff026e193415580e7123a37d4358865310e226840ec81e707fa18a42e4491992321a1a7c9c5730ea92c9e16f836306020b0c32682ab072237d43588653136226844f281e100ba076458ec3a1163317f42d84ac38be239d255ed25d12692a7692f8363157a2a7417f4abd87fe10147c94abb95762af458c8537164d2af6299853116392aee55e8abb0a5e2b0a930c06303b1497e16f8363055649763268300a4b71af40ac84671629496625d83d1095145c61b189a1033245c41c88063014a00a40268124950729bc89e41d981ce2a0a0eac1d903a93ebe34e835b201a221c1118faea1db0ba44a4807b21d9495e350888504920d7a92ac4e10aba4932847c5e7081d24861ee89209d7f123c2048ebe909313bc42445a1822633fa26dc11109b5167620c87e10fca3b643f587fd1382423c298843e854f16842ce81a90c8a0a9c18486c083ab075401452538cbe1a22928c6ab0e19493e27786dd217a149c23081471f893cfe217883307c63cfc034885f079949362338ef4a497157c77a4ef1810a10e477852498dba14aa6bbc0671aed491e4b183750326066450a810702854916331906124873ebc43252418b16069a91fc6570ca614028ebd18d1c5d2dbe5b58b530c162dba2c8c027034e195c329859123ad48f60818547032948ee35086faa46f181c91b52398c1648de37d863f10a2222a89fc1af1ba9327e1e18c9e93fb05a44fe4f9385fe0c0406284ff1f2d2a661d08ee11f25161e7e28f6f15321dec2c387fb202921ce27d913f23ca21ca91ac5df086a3d527b3c6290c46078c2e64ed59ece3b54845523382ae24823d2c6b30f4a14ea918c4091ec148be214844a9aa710b4861406f80de471c3b945eb89c2108c2f545878b0e1de223ec47d024509961328d52920b480c0a890b68f371cd4188837d0f36241282ec69d0d82417417b4f09839e09cc78446c58d8a19043644f2b85ba0b0a5ebc36703312bd61b98f2a87071d04481438187060ac41c04aed858e2434803432995da0c4c195832916052bb657a8aed065e2f5a57ac31b06322bd271dc42d089533a61ff84010d6925b65758279166d22ee33188bb20c1253671d8ce8926725b44998275129925b613f827312d938fe73a8e3f045233aa7afc3a10b463d7a916c63521c13b9601881ef1dc948ae02283e500be0202914cc93236707bc6ea4e598456396276fc3171dbd40161689004a0f30e8483c5157873e455a8c7c639231d460602691b2a2ff18e48bf50898c724602652d08919493f1e1cf8fc68f4f16943d34fb1818a3ec257bc66f15ed107627e841ca2470b5c8915019820640627cbc0871f2d184621086109f6710247d952278d56103a912c3eb1515488e3bc902ca44315f48265051818205348284fe18832014c7f0909481ef015c38084350c52188c12285bd01ed46c631791b09cb308bc1108e58a40f0ec440f85148f4f068c2e1920683071e9c0c1505983de416290fc4411fbe3dfa90ec0330eea1f94767905684cf247c133521b8c46247c50a521987e2453a90bc3db1ec13e3e0278f8ea42b0f5c7a34a0587d62812909c5d51f954846119823b1c993fa61aa8fe89dfb00e477e83b49f1f0fac7c7520f8746020c0b284f50aee1074207902b1f6616341e8520d83021acc76a89c085fb13fc17e40d3805e034a905c58909013cfe1d0800b002a3cfa8b6d16d0d4d347e27d80870746347a904c039073a139c3e38779240521863bc8ed91b8221828d1c56f09de3afc380849721de468a8a0c4f709f2102421a87011ff617ec31186d71f8530e636f8ffa981302848d3405980b245022c7c1df0b1e1732601c2950f7e07e257bc2cb01b20a62577d1090c510c961928af715da0c345774af7863e0c4c57b4c0198063024600872918713026393873f1811300e39d87390e42300a903c5e10b2515168b08ce28a8315142a0840ea40b1b747fd520382a2022a084c45b0212033a888c579222128060298a009fef3fdc6dc520186d20d8c35a51ff80ca10cc1e8412b8f4204aa43cc41910f147f60528112a3f7177c7fc51f9814a469a8f6c43b01711c5638a8754a30f10ec05e50098906443a7b5c2610872177c3134921806a248276fc6691215372607782df01e907fe032843303fe08146e442fd818a0bf48c34dc99f3647b2539c43307c6019402783a3010a4022527c0511f4d217e2c685ca88c71a0432c441d89323daa0b6c0a102d907361168df282db02940b68c7e80233e3400841c98b5a293a0b6cdc902da338c70a822b1be607247178a4f0b5a45620e4c3dd0c5e29cc120885f0ffa37540a38775039105b66e48e1507ba338c700822f1c5e05b470f81cd08c62e8453f855b1c66389c8ce9159045637cc14f90bf0dbe0e342d585a5068a3c5c3ad416d9c020f7420e839f0bba08ac0b68df28b6b3b7c8194215842a43942da81c2a3ef03140bb51038d521bba105c3ff0a510726016829f009a01540e4806f03d20444105900082db00cc0b686e920aa1f843f287c70ffa137c8819094a387178c1834dc9814237227b5c0cd1ed537266e48e1492eb10042b5849712e9372667191f7238608bc1ec841d1c5e35b46e48f47212a2e8470f855b100e38ca6e4c7fb0ffa)) (q (ReplayFast.packedGroup 6 0xcf42934075808601d47b94919807e0232477c36723711bf683586fc91bf02e4039809c907b20f46d948b7830240ea41ec83d1c3d219e08480cf08ae134a41ec15119c51ede3db8151029a33223dbcd150292366237fccf7043a33ba1f0c4070bfd037e0ab90351eee037a1acc137067a1802154cb2d161e142458f413785be0aa409b82bd07210d3634c853306c2419a18ec359116d0766433887a832f23bc0cb80288337237c4708028826f26440cd9129183a499c1b3834d24c62a741548137107a0b7c0ec9131035224d448c86ff0c820f84525871712da2ad418e8ac116762cac29981b90f6d0c7641e896d0c822ad41f0866115722c5c587831d037222245658f2f062925b65868661164524663a783968dff0aa40ec8935127626440cd9129183a499c1b3834d24c62a7409b891914961c5c37f8abb023e02f405984bb1c751bfe16f91310352047c3438863110a084c4b68adb160a2bfc30586fe94970aa41cb49358ea20e5a48ccc1d1322066c894813724c61fd6580821715cd0f8632f866b162507664c8819b2252307493182a9026e07642ca87f107c21fd4300882f0be6396467d482f842e2c0a3fac19b0552087c3f841d983360aa40ec87f19cae088467f41d99322066c8948c1d026e076416f913d037230744c8819b2252499c1b38a9d05520e5c3f88753097a154c55d8d17046e398a3f8c2a9072e06a441e8137183a26440cd9129160e498c15383e10fe22ce45948ad68fe31c5c92e831b04e62b1a1f0cadb06362ba2153c6610cce2ce20fcc8852215066e9338367069a498c54e82a9026e20f416f8a4b0a062c94801893501ca24641cb86510cb619dc34090d500d60ee438b81a90af2048c3fa8949081217fc03e84d309520f040cd8e73169607e45a082a704e6378a153cbc906362ec20fcc1f9169e0a9c5e7831b17690a9e153882f0ac90a9e0e787af04e607da0fcc68710c621ac44287af0fe22d4c1f083ab16aa0a9c16b81cf03f12d565aa911b177d2d4e343886b0f5e0a9c16b81f9039e2eb418d8bb8969f2e0418d8ba696832e8c18d8b7c83370f045a58b4f16ca2d643438b2910d621943f8885916aa14cc5a0819b16a52d565dd8b5517812d665ac8533182a311c5bb8c2896b32d645b68b5f16ef0eac2f98e8c96cb0a9c8108b470a662ea2153c86b10ca20e43f8885916ca17cc0cd82a716ee0eac5bc4b6597122e5c5aac3ab07c12d3e5aa868710ca21645a78b2917462df45c7869d06363b4a5a7cb4f0a662f2a5aacb650a6630ea5a5cb4b185e2e6c5948bc296972d2c5e2821717d12d2e343886b10ca1ebc42c8b4b16aa2e7c5bd831b12152d5616b8f0896972ebc0cd8bc696832d545a58b41165309cc5944b2594963f946cf4afd85ae421a3dbcac116762b9c5998ad5063a182c0e78279111248e43db8a470876023c0fb806b017525b6343886310d622143d7910b15d62b644b681cf22912ad655a8b05160214cc37e88891e5e408418a8afd03722b1a525cdb51322039c525808c95f72bec18d8b249b6b26445258d9f9ef64352525c0e502e926469338367026e26442048141028a24d4072868121aa252451749918552264480189350d0217fc6f28a4b186308e47174991a4c604dc933836702820ffc09e82df12d20aac3408677107a033427f90d517a613d426f893b0d4e307454e82a90c5217e41cb87550afa380470f8df31c5e0e7492d8d911b3e26446cd4c1da4ce0d9c154813705be051c60e83970ea230c44b481410556102427a86810bf237cc9348e1e98630aa460e83970af23f3a60ec14724ce0d9c1548137107a0e5c935896924da22c429586dd1b6a08b41118e5698333064285850d1839306660c850f186149b69358fe5026e499c1b3814724d625a47e7526b85520e5c54e893b05be0aac33b8754a4d305646af82231add292e5258e56971b2e342878b9ea4cf0b7c1548390a4c70aa416f8365072145c61b3819483c30d940f091b8a18301a421890c0a1331cbc59a50818e5a45c2652c3a307420fca154c2a921023292154c2a900fa246616f8918a1033dec86a80e701193c4667191fd1c0138fe03e8124834306840e14db59b6a3392594c1cf21552b0e0e7914905ae198478847998f320c666c18cff02ae39c2154c137107a0aa433e868124c6435407380e5077a0c646d78fe524be2b0a583caf906362c52561c28b15863752461c53711850c661548681107a498c86a80e7077a0394070867d026e0a2c3008dd515863f3c4b489a101420c648408ac999e2340218cc3191c7d2b0e3008ac9160e2ca40ec8ac316592c1e0d68ad3159617bc84c4ac9959206b4583526385520a94931526582ae361a931c2df024a02ac652525f99c636cc0a78df2a4bb0c6c5808adb158e073c180517196721ce459242a985be24d41548f7b19493f3e6f98db302a6387a652cce3045637ca5f5cabb1c4d2c9e6528e008c9317f48b5864893430d9c4d04abd88be1ad432c4a9d86d246e20f9c2d7231607ca4f2c36503c646e24d0c6b10321246607281248f87257409247998f321f0c65d815319851f0e0a587c28f3305543cc4319865e0c645f546b19f9e04f20eccb2d06362bf209bc2df06c604dc92e82a88277143c2868a24826f0d8c4f282df21362af454e813b136221c416181370036016c03181d922e1) (ReplayFast.packedGroup 6 0x3c8c09281a900d646e40e581f6921f029c09b833d15461d2c1c3838d0b36193c16f80e701c2077410b8bce91df04a43a581370e2e130c0538331067a0c244778be51856309c3be886306291df6350876d110a0c74809910b0efa2d82477c1290e961c5c26180a7026e0cc418488ef17c62f845f3865d22461a6488a48ef82521d2c38b84c3014e04dc184869d03b2308461485f10d8a21d43b68885063a404c885877d16bd076609b871706120b5c32e81d9121504a62cd874b0e2e130c053813706620cf41848129172a2e645c98b79172e0d6c32e906d0c0e182c5c889e516e1166e09b838d00ea0cec0dc910701ce15e4046859a825304dc0538331067a0c2409447d3a026442c3bec1270a5a45c2094c74b0e2e15cc3e9877d024e04a48b88b471692198458b47d397062e045bf85f10cce1a1c3e8d1130d891df63be8ba91756198434e875920211df680986a10fa21f4c797888120222e9c37fc6610d0d1bf63308b0f066d166e37f8221044e38e20f0c2271b49029e09b8075014e03a4070829f097a039c268833d0d02192452b839a83bb0d940f081dc81bf0e841d386490b71029e03a813706760b7c79181bd011a0b7c09b80751e46441c26884c9099e12f44b682a906760cf429583310612029c17a871701be1df42cd86fc8efb2c445908b37166a2bfc58d86991da614bc58346fd8dea2b3c56c8ac715ae2b341ad869d0be21b1429786fc8deb09fc730459ba20e243c1ac885281bf037c0d0435984fe3792154c3690e920e62053c075220e0b7c79181bd024a0aa42cd813709a2132426780a712da0cec19e8111051e41341ac459b884e409a1acc52b0b2a0d643be88ef126a33dc2cd86f4926b00ec6d6846723a523be2958cbf1986243c13f885396222c842848b348efb14ac2a246f59a0e32e44348d128b3716543c287e31b5a343a1acc5950a8a40b43bc877d1db21f941ac8dad1abe34846b288691ae10d666978de11c4621a470442a9826e01d416f8f23220e134426484cf097a0494039896d06760cf4295833101721f0c84e85a5221245ac17a83870e9246e42a782a90132050403c8bea85531bd42e485df15dd06865608cd881bf06f452b407990a62a3c66f40778d5a3bba03ac07901d241bc09b82df00ea0e1409291b9008624d203ac07506b2037c03b81a119ee088c68841a19c4208ec6f0407781be04dc03c80e9129241bc16f812500ee068451784c30962118403a811111de2a7419d8331051e04f42a982a91592214c55d8d6a85532a742a9833b151e2aec67040df826e01e407482df024a01dc5a040979c5e37542cd8e0080f32d2c5a78079164a039c09b829f01c2037c03a835906760cc419e8b5305522d642678d1b16ca0e1404b8d1d107a1ae45964b65a34233e25acc38d16ab33e48d08d1a96a72c940738137053e01e41de80df06b22d4c67690751a052d4e1ac80df026e2c9414f8cf0969f037c03a8cdf169704dc59280e716830cec0464b2b870a39a2547ca8f19792c9659283591c5d2c9616f812500ee037c09b833b164a0e140468b29844633e2592c2df024a01dc4a482291baa06848dc4b1f815a338a58bc687161f444c4854b0786b61bf2560d2651bf925a603d828b0421025e043896923ce1ac404d840509f613f404b80a9005215fc7d1925909a51f0e05e91f90171037e1ac813701be0a7c55c40df95820d6416f8111051e1f0c1178d9d006a284406f4ac9806a037a560c07506b22af61178ea8957308bc728496d871a0bd203cc4d100f125361ad860720d901e603c84cd07ae01f44a6813705be049403a829f071a0d6419d811112da2ad61148ea892db322c7268e4f045e33bc7dd80af014239047238d39006618dc4c8494d826e0a2c1c28271026e0cf419d82a9121e06b416f8125053e0d648dc8dd7039606b42f785f31882197c855407986b204dc19d833d05be253403e8079024a0a7c4b684cd055201f4110808d017a0fac564496d826e0b7c03e8125053e01e44a6807506b20cec046896c949710bc1f9494d80f204dc1ac833b149602344a64a4b826e0b7c14f8e3e80f30b7c07380790249264620c921e85533064154490f9322243c2868509159526465cb8b9f0a162b5a4b6d2111a2208d46774933a3ce0bf47a6490f971a2b3a327c80d0c9e24ca279c40d21d50ab6205840500510a868928cd28407085c5624075826e25b4279833b06620b7c03a800f004603842bc856b0406082c0a080cf0ca20ab44a481c284170d9c5eb80a50731080e27a84f1019d01d627984b709e601d41b4896d05be1d2c1cc82a104062a7403b81a1149501d609b896d09e6130c19e833b04160b7c03a85790aee0a841cc836706ca243a4aec03f2109243e03b908511bd0a8609b82a105be13cc19e833b0986082c4b6895d099a15dc1c2805b079e02ac788890f1c8a380203ac137067a0cec27984c312da352c19882df132201d4525c11f0559195e110894c80eb194c1d386570086432403a840b0a5125b627982df024a3f942bb896d017926465358abc92db04dc19e833b09e6130c10582df024a0cc46d78fe50aee15ac8b88385016a0a2404e8063237113ce09b833b067a0b7c29580e909e6049249ac201034113ce09b833b067a14ac837804301d211c449a840b080a13d427980cf00ea432249ac1370676))) (q (q (ReplayFast.packedGroup 6 0x1d409b833b06620cf416f81d91e4606f40468ce283b30a7c6ea89fd224a45ac8f3883d02ff352c87a412982520b7c06f81d4825304dc19d81d9158a04a42668adc825304dc19e833b15d20cc456d869d014e2b9c32e80df06120b7c0bf886510b204a4138839906d22bac11187190d8104a6261813706762b7c0538ae7067a2ba432e817f10ca2164478886b0f5e218c64482d706622b6c34e80df00ea1a0418482df03ee3c4c0fa806b0352049425b80d115c2113442a846f0b020ea41ed85b912e217a455986c102521c6457541f7867a0cec57481cb153a2bac38c8b2b2371076606f84c3014e04dc19d8331067a0b7c0ec41dd854e197458a41d983b20e641b481f704e62b5456b8ac715b2077432e925714c507de73481f703bb20bc38c8217160907661848271070a077441781d903ef085c58041d983b2085c56341d983b2448a0eecb33166a2b4c0fb817f03b31974435886510a2216410b8aff0e5a17c40ec86c10c7a1a5c301870e83ab0d94144839882ff0b5c345412986d2151c105871122e20bf409240df862a04a40bf81d50a1e080c3a58137070e0e3438b84c3014e0cc418491b90396037c03585f103ba09d41068b7917c6448c16b8f50841b0cdc32e8c29041a404c60f87cf13ca221c4ac8bbc866f1a74360905d10f60d6c7978c2922462e6213ac151029a33544fe8d5e83bb09fc13a8b9517322de45b8865d13ca3ebc3038b9081bf04dc1c3833d0e960e3418a864f025205fc0ea8203098601d434082df024a12dc07380e1053e037c0ee850f1bca09fc13a8b70862b04dc1c6807503720844134c075023e441a106c35b0c0e404c447900c83ab04dc1c384c300ea0cf41068a37147209a45cb910701ce03840ea91b884d304dc184833d09861c5c0bf820d06622f943a58c2b0efa218c0538315184d0836101874b026e1c5c0538331067a09a45fb8bfb041a17045c1420d826e0cf41988269139627241c6807505be06e488380e701c20754106426984061d2c09b8387014e0cf41348c470cc20cdc8dc420d823e083219bc0a7026e0cf4623807505be072c19b9107024a2eac035827f1e250cde09b833d15522aac16f80e701c207744b64269840605fc094874b026e0e1c1c6871706120d6c350826910c60cdc37d88870f9e404c0a68137071a35b414f8dd5043a379219bc0a7026e0cf43058607066e2bf45e789e518790cde03a8137067a0b7c19b8bcd174a06e40eb807b04190cde4f28ecd16e509a63b68885121d080e0bf81290e961c5c26180a7026e0cc419e830904d2080c431876d110a0cdc2878c45121e2fca19bcc2517c21a84809910b063a049c296917116b909a6620850f1841080e09b84c3067a07dc38b868683ef198432e8c2282ff04dc184833b0e2e0e341c3833d0662029c261874b03b2080c5998b37166a1a740bf886303ed05fe1ad876d110a085c809910b0df62b94093852d0c0645c41348abf0396075c0bf8ad305ae2272101c203026e0c2419e83310676029c26187170e96076419b8b39162a2cf41538a630d420d6c44282170df62ba430389e516610cde34e85f10d820a9c32e8b12840704dc184833d06620cec05384c30e2e1d2c0ec887b10fa3cbc42882030b36448c10b8ae713ca0cda2cdc1370e2e130c053833b067a2ce457e8b14866f09fc89185f1165e2cec303863c840721d444282df026e0c2419e83310676029c2618717070e1d2c0ec820315ae2cf4766835b0d421bec3038b30840721d4442813706120cf4198833b014e130c38b874b03b20cdc56c820306b640344f2860715a10cde43a888505be04dc184833d06620cec05384c30e2e0e1c3a581d91d9a0cdc5978b3b06b6181c806433790f63cbc0fbc65d0d0d076657f8b03160a2be458085f10d320a9c3ac86c082531c5c053813706760cc419e83090b3604a40ec8aff16062c0456385f10fa2448a0ecc1290b361c5c26180a7026e0cec19e830903b22ccc5888b350dfa2b4a0ecc1290b3604dc1c6833b03b227942bc86f504050766094859b0e961c5c26180a7026e0cec19e830903b22b545688acb15b22b5c330894c83b304a43a587170986029c09b833b067a0c240fb82a71626076458a41f783ee0cdc4318865110a21644858b31167a181c1ad923a83ef2cbc59c894d167504a609b8717061204a447781f70cce18fc34e890b10f621d4797876d110a0c7449a874b0e2e029c09b8309151e2da43e98c42951f1c5c19b493584fe04dc1c685791bc118fe47781f702521d2c09b838d0e2e029c19883090c7e27942bc8de104fe09cc5d9463f8cce18fc5fc8bf5066e17c43e8463f8cce1a64808887b10fa3cbc428833717da2fc4303827f0be218f20fbc8ef02521d2c09b8717014e0cc419e81f717e62fdc5fd85c184fe0b5c57e886310d631743d78851126a2edc4f28bef03a2181c2e081fb0c7e0f742668bdc926b09fc30581cf0c7a08a48a441f791de04a43a581370e2e029c19e81f70eda22144878c4715fa21ac3d7893512db085c5e84935814e04dc19e874b188e311413f8aab070e0e342cd864f00ea0b7c4f28c3f03a245240d48f2301ce03840ee490f826e0cf4184835b0d420c74809910b0df6049c296917116de2dac4f2860716cd07de4778129026e0e1c38b80a700ea0cf416f87a910c62bf4620827f121e) (ReplayFast.packedGroup 6 0xe9c32685b087c3187c1f04643859a22ea320c4cf010118fe36586d71359187e36986e51359185e27086b91ef9182e023815d011917d60b18fba8b8317f42fd86b70b2a481a2cdc6f9154a185c1fc85bd0a72123c8e745858cca1a6c2c2864a8b17119c1ce8513103220743e387e50ba63c646d645818aba138452144f3886a1f8491884f28aeb08d472b455784a20ed2181c053083200cc1ef8302863b1a7418e42a195720a82098c181211613a4098450fa09e422a095d08b030213a4060812b0f0913ce1ec87e10fca41243fe855b202911de550879f1b5911be21484f7081d116e1f587c488af15bc92743b587be014c90e878720f50e1e0198ccf20ad0e1603485c707a10d8602990570f063baa1a6c6d30cb10c56284871d06990c063a08f0a854f1d4428e8ec884eb0b9c34a426986d22852106c3712309082e3348323052907de57b8a091ff9079e320864708d907861a08c5883bb0cec88041d9a1da06860d489ba828314dc1b088c32236205444641398cee43fa09bc0e5067619dc496410181fa045a074c0fd089a036424a8967022d039e33382970f821da4404888108da191c36140e1a4a2240c2fe40df9ef616b479684770a4217fa06ec3db0225029e1eb8112813702a408940758baa10943fb4073885228ca031c35d01f6227202cc5a9153100ee16f8137067a01d434080df0076049407480e1053e01644fe80bd1f1e0e6c04d80bc80b304dc01d82df024a0a7c02c8063071a455202cc063051604dc1c2803b05be049414f805901be029c19d833d020205040f0833680c704dc01d82df024a039c19d808d026e0e1401d828b067a0cec03a8681014e037c16f812501ce03a4070829f00e603740808141051204e48dc8059041a442404d80b500c602748b8919d1eda17f20a0d1b900760b7c09280e100ea1a0409b833b0662479c49986b1080a162c930413983ee214c8408b2281bb0e340468ce68137442422584bb0c9101ce09b805900760b7c09280e70676023466f40598076037c09b833b067a0b7c29580e9024900ee06f80a700ea04dc19d8331067a00ec1c6805903b20a7c0dc807301ba026c205880d2222187c465827f11e503760dc829f0e2e1a041848025080a444425b814300f211bc47288f911fa236446682a715fa1424587409b83b201d40db81bd00e600a403e813700760e1c16f833d06620cec03a80a701be0e3402c81d9053e06dc0dc868110ce033404d865304ea037404c8f9d0d4e1c5206ec0b9244209aa04dc867019a0e1c1c6865909fe050404d80b90aea066204dc65909fe050404d87550d56271202dc3a1074e16da02cc1370676246201dc075026e0cec0ec81bd011a016c09b81d900fa016414f8075037a037c19d833d007611842958a57034232f42338cde8077016c02c813703b20a7c03a80df067600ec6728f4b0a8900ee02d81e70162029409b83850662076403e8059053e01d413480df014e165419d833d02220a3c66e85d7197a339c31b80dd007633645458cdf0ac61ae461a40dd996e106409c80dd1ec603043588cca827318dc3c886f10aae1f9c3ff85f5076a110c286872f19b2337c23d8c2080b7079c0528137070a0cc40ec82df03aa016414f8075036e09a406f833b067a04e402d858903ba14ac23d8f4b1e0d07760db805b00f21ac4066830104ea06643838fbd21c904e60f380a5026e0e1419881d905be07540398059053e01d40db826901be1a0419d833d03ba06444d081990272033413a83150d6a12c46a58f6d041507760ee830100f2033c238852a860345d42a242758d023f0c02d41e780e60b7c0ea8059026e076414f80df00ea1a0419d8331067a0e641b3836903ba079c22b8275019d07760de81b7027a0ab4293807880b30b7c09b81d9053e01642588075037a06dc13480df014e1a0419d833d03aa01cc0ee82ad096e29bc46588cf060209cc406430186760cf447d88cb11ee06a413883852372072c22d8300896f0e941d08527091911be47588e914dd116e32181f711d629ba0eec33103aa06f40db829f0d020cec19e8457019e09d41cc80a503ba05040cc8fbd00b6162432c83150e0e085219bc1f71646420459041f783ee2ce43998b32862b33a42a741dd88ae13d40ee427586ce45d40a081dd891a13fc6d84059826e076403a81bd0676023416f813703b20a7c0d4826901be029c03a868106760cc419e81d500fa01cc26981dd06ce0da41c2827503e6042422d86a7028213fc02c90b51f8649620f9c1bd036e1a040f9427591ae085c46741e781be029c09b807d09a601cc03a81bd036e1a04198833d124a016491781e703e729bc27982ad0251079e269845b224e3b0a02cc0730172237c43b805907fa12a422d8a6e83bb0754035833b073209c40ee8b23161a2b3c5618ae283bb0cec19887f506760cf419881dd03e6079a0fbc7392131079e19d833d15d22b140fb81e683e7085c5818ac7039e079e39781f283b301d416f811f1e45016e8dc805b03cd04a635a89ac81bf01d406f81b912d1037e261813706760cf406f817f05be01d413a8f23026e0cec0de808d0a8a04a206fc2750252037c0ec820b957a055c51f40df826e0cc419d82df04ea049406f856b041645d409481d9045e46ea13ac137053e45640ec420d83c20a82101c3a10bfa16e20ecc1290986)) (q (ReplayFast.packedGroup 6 0x1a8c0de8043037616942d685f70cf2435c1c1846d164d03860c786a3037a010c0dd85a50b5a17dc33c871121ae03841c1418f8d4616942fb8679031e1c2c380841a831f17dc009800d0d46010c0dd8049001611ac3c7836906e6063c86b828d08de02da235c7050e8a1b7436f85f7002600342a0804d009216b42ca846b239206f4026804902f60c92235ce6b1ce233fc3ee8d8287071a8c0268049001e06a4235838312063fcc1b787170dbe1b743a291cb097911ae02680430092004c00681a908da11ac24a87170dbe1b7438187450e8212bc30e89b1081e13f425ec179097912be0d484af0c3613f40bc8ecb097b1e64584832513762bc2257c28d0c4e10e405b44958d46002c20d8f0306ea0dcc132828d016d11ae009800d0856112c2078743142a0af42e6891e81c30dcc15e8013001a002c1eb846b01c211b459385cd1dcd11b6006800b08620f3c22c8f7888d70f5c15e870b08de172c59384a307a5106e7858013001a1c3c03b85be86ff1a2c1dd437b8b9a173c2c6870b086a18a21b6c7591a990cbe2c187d4865b1a8c33887410dd90c7606c87ce854f1a8c19f82a6863306b42f98665080621ac432883910b2167c322862c861f3cd441642b186ca0a244d442959ac20c6465e815919bd0a4635486f283fb0c3c1908bd48397462c0fe413785b2228c4e640f9921a0e02073c0e701f209d208cc66903560a543df87f681f303e40e58df281f31d4c6078c130e9e305c38b81cb026e2abc1c6829117b20cec1988b0b17be14342f8869d0d8a21ec43a887f0f2e1db4418831d042e2d6c5dd85650a5a026407c81930562049c17b40f98aca15a4296843b17ae02ec07c8118852304dc55782cb0659072e148874f182e072c1958bd883970a443a78c1706120b9c0e5839106c60c6c5ef41cb85160a44184813901a21d4c6078c130e9e305c38b8b8b05122eec19785f106da2c2c3d590f911e2216460586670a12072a1b6c137155e0b54138830921fa06a489d420d867622b209bc4cf181e08345ec813700762c2c081810516b6154c60685310992046c605893b0a1614ac70e420d841a0a460738274841b08343a78c17065619a438b8c13099e303c25e84c9181a302c226850908da202443f85f10d91083626480e7041a0a163a78274841b03441738c17041a0b245c5807b051642ea106c0d1041a06a414890ed05090a46145828583562e2a106cc13099e303c3998c0b0a1219bc19585f10d8a417c14a41e78e6a0a0c1be41cb83ce1afa073c67717b219d46058671182e1a3c34881cb01ce2ff424a8309062e2f7c1b1839481cf19dc5ec81cb155e0b2c33a8c0b01b21a3c3398c110ce2305c1bd832320161ee43e087691912202420d84b5181e142439b80e683971a3c33b8bd90cea302c3388c17099e12f46078c0d03962d6c44f881714a608345fe82c706a60c8c360837e841b19d4605867717b2072c5ad8671182e1a3c2678c0f0a1212f4606865b107e3e4406d8b0b113e203c4fc85310aa619cc608828517760acc148882f1ce5072e34786910ce6304433b8bd90cea302c3388c17039608345fe836707320acc164880c841b19d460581cb020619c460b867717b219cc60882c70646082c47681af01a225245c541cb820612f4606844d0ce2305c34784cf181e14243488673182219dc5ec865b0f8227e43b488090fb2220444890a508d62c2c068812500d60db408e81cb095e2eec142820d17fa2e2c16383230cd912be1b6868f0cee2f642578521058e2ff21b6c68f0cee2f643388c1706ce0db45fe8bdf0d823b7a290c1030d1e19cc608867717b219c460b84af17fa0c8c360882d0d8a394c13b9189171512be41790a2892b19dc5ec86731822305c3338aaf01b20b2c14b87b90f821da46448f1d10122204257841b096a303c28481e70be61b1a20dcaaf0cce118450d8c0d09aa113407e8ed1092a42942ad8585083613847ab853c895f19dc7ff8bd886f70bd45ec883f02fa0d4c4278c0b0cea1304257876b181e30342a98b8b0a620dec60b87371d650dee1658521035609f41bd87db0f2620447ac82948a430c24190830b16162f7c2909102909f0bd45ec82cb0cde3ff43ca89f9063e1dba41fc0fb01fe2abc25e8c0c850b0bd41b282e704ea19cc41f8b8b050a0e6241fcc1117b207a40d781c11ba91b0617684cf1e66303c39b8c16865b0e3438b83090ea61d3c6078c13182e19a42f8883f065a2eec585833317be1a74360887b0f260a540d481ab22422e2a41fc5f1065a2c2c417c333042e2f7a196c50d065a035406d8aaf0992302a416c35106f920760d589ba83f707440fd480d85162e2a3fbc27322751fd627785268fa73e241ea47d18cea09d2030c06101391f3e165913881af036c06b889a8cdb19b40d78c028f3f27e44328f3a83c7188c0f186288f2316b42fd458f8b1e17341d3802882c3058441f47839b82092c2128fa888e31b748f985fd22d616ac7b68471109d1df6123905083f307e44164759844634f238ac69d24891bf60228a568caf195c5aa46f59eea434a378c9ad14d63bc2106c1d704191b0e1f485c321cd05260a48db28d57023c08946a7a0d21fea34dc2bb056e066234ac5f7081d04ce15b82bb026606520bfc6e902fd1a2e77092348d0f05a47bd464f85b60b8c0e24649880e187c2fe46478742) (ReplayFast.packedGroup 6 0x17dc4ab461d929e0b8c4f5458da21a16322fbc72d12a5173e1d383a314ea076c4a545cd8d4626b2105c2c7041516fe28488ea8b6b0e841d1807f07e516361d383a1004e004c81186730b6d161e88681be8b0b25bc4b9872d12ed15a61d08e008a1b143454f8a970e4a27aa2b2c407080a0b9c900839489a7134c54d8a970e6227aa2a9c52114d229b43968a648a8323f447a872d11f114862908a9b0e722a8a290c7330e5e2a5a288ca03142e1ccc507450d8a1a1ca439d8aa68a1b27dc39089ee89b701b446044d389a627cc39689ee89a71cec39a8aa289931cec53444bd91d6112447044af9db21fac8f044958cfa071218bc97f062e26aa23bcf9f13ad11be186831312fd11b6189832b139511ae135896e885b18d48a8406380c61ea40fa441b87b2107c2c3902c8823119c83143f58cf216c21e9c437010a13e484743cb81fa0b64451868887070aec44a437388f6425a1b7c08709ea3de2134c5df085618a210cc03307be24a20c7c05f02ab0fa47c540e18e123f3203bc2b905564362037c0770dbe0864037804d0b5a1654070818f1b2a39c40aa8372831f038403b86df043201bc02685ad0b2a063c6c388052151063e07082190b5a485470040e180ee1b2c36f806f009a0124009800d0b5a17dc35b85951a1e331c6808cff21ae119c0ac81bd09c2345c237818e80ef08641eb806f009a012401585ad0d6e01dc6878cc71a023474233836f1a2e09a40c7407780de0134024854504320f5c2d6804d00de0e0c0218013001a17dc35b85951ede3a146c38e91206a01dc3bf80e11de6103c35289a521ae13dc744438384320f5c037804d0086004c015800d0b5a17dc35b85951952326c6338cb30762055c23387e706de3bcc6568f690852063a03bc5ad04320f5c01581a90d6e3514045877f10c23bcc74789a500ee3a221b9c3d71ede3a121b7c4e10abe3ba2134c013001a17dc1c1418f8b5a010c10c83f3001610bc24e818f07a908de0f18c630c45086611b821900de01340248013005600342d685f70d6e1654134836f06e6342c1c1c46f08521a9486b43738ab60dcc6c88e8102ae119c81f8dac86e7156c214840f0a8a137c410436f84d2086403785711d3d09a610c806f009a012401585ad0d6e165470f855b04d20dbc7448d8709c2055c410436f8ab61f746cd84e10a8a2082134cd0f198e340468b84e108ce14446d6421980de01340218049005616b40d486b70b2a08dc1b7821904d2343c6638d011a2e119c2708545037909a61348e3b0896104421383831d0a352474a83db06e50e0e70087dd0706348c1b9ca8707610dbe9178d0b04d33a7c6c887dd1d0108de037804d008601242d6859519c6086470083df0a8a3dba10ccca9189e326c3ee8c6680ef01dc2fb818f086a188a0ded03d1b5906ee005800f0932117c1ff83ce831f004c00685a50bee18ac20786a502f313dc86b406f8da2003c2d2806f21ae251c7c2406f86e606f40c786d10b4a17dc33c806f02f206ec1e5842c8377004c00681ba82f301bc1b981bd02f2063c36886dd0dd201dc0268043009200ac2d285ad0bee16542e6826921ca078c208842b0432106c235406f86e606f40bc818f0da21ba4009800d0b4a16b42fb859507ea0f4c037840f09e2435a037ce0107fe10440218049005606a423591c7046e01bc4c48d4680df0ffc015836f00aa123c26d806e88d7313c684836f091e10b64a384d28837044c05b42199a023a247408e6b19363a446c382191cf90f4e0c786d100160f4a1fac18f0da2002c13483d387a6126486b42698b5a380402186e9009209a21b9c1bd02f2063c36886dd0dd2010c0248013005600342d285ad0bee19e42ca8f3305da3d2c53590d7128e13540a3840f091e12641b98e008707319c1ed8d8a86e709a411b836f1ede342211bcc4f1926044c11b8c9086df10442da42699c1a0f6c8ad8c4e837b15dc0bc8043009202d20bcc013001a17dc0bc840f0b4a19e453541798da216944a38433031e354c21b86d10dba1ba42d68043164e0ffc208804d009200ac007859521ae117c2478269037a39e474881791b4109a66848c4f0b6a34020decb27082206f47448e7d1d0239ac64d8d87043315840aa8920837b0ec43f287fd08223dbc0a38d4f23d231920c7c043002600342d285ad0bee19e40c780e1037729ac207418f8cf217dc00680130092010c2d28a6b081e111c05a417982aa3dba070c42d08660fca03bc0e107ae1a8c0de804d00860124009800d001616942d685f70cf2165486b8077031e0dbc1ff84fd02f228541348a6b12c60dd41b982650dde0d0c026814703760a341eb80430b5a08641c183f518aa317c64c8c69191e1df464b43f59a8a3a246c38ed51b7d0e0e02485ad1a01086602680430092004c015800d0bee16547b7821907621f843f38ed91de63da42338c49196a33148458cba8433012468741798d6e1b7c36e874502f23b2c1928deb0f320e747b78cfd199a33041fa84770432392a1b7c40f191a10ac1f9418f8d460134024800f12063fcc1b786df0dba1d148e58179064a39ac0c78cfe80ef01dc2378a4b081d063e36e86df0d460134024800f1fe60dbc8e587991edd038635181bd009a06ec024800f0b4a19e40c780e10dbe1b743a2838315ea3fcc1b7828d239605e419287f0870703843a1904d031e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc7621886c285530b9c154431b8ad63b72164c04722f10a163388284858b0fb437e425788620e1204ec6b7013908361fb8464839f0f9c90740f7883e03da0d8c65512e906ae8588ea48233027439a89f3051238cc04e8a6d0a42101c013801307fa0e8c31388b5150203a44ab81c3035a3752074c3a70746076a04ece33013a154c08c809d0e3a0acc71980e906d212cc0d5872d149a06c4138820d1336192c80789c30a821e5c26688b905b203f44da89230e26151c3019247011e09841458585129e073c12b420d83560464719872d041a133445c420d8356046471982b3013a03a4396871d06d20b141ca83090f3e0832162c1ab023238cc396871d05ca0b6c45c899b1e7621944fc832b041b0c7431541ab9c6602740d58585152e0acc074871d080e0b220d5c71d05121c7408c8397035601ac22480bd0176192460441ab813a1c7471982b301d20da41cc82db133e19a41d183a71d8a2a3439a82e30bee07441628397061206ac6014119813a1c7415987351c660e9c1d08013074a006c1d180e906d20834509831b07060e6417182e50bee22f4040806d023225cc7628a8d164e32741e180730e35046604e871d1c660acc074836907320b6c4cf873505c617dc1628397061204621f0c5f121650c6e04e820d152e38cc15980e90e3a101c1448585059317f42f882c90cea0da4357830706661e5a164c8711cea0c6c4e3420d8e3a38cc159809d01d20da439a865d0e5a283c0d88271041a0e5418482c9129e0b5c1f081d50b090f8608c82171336192c4e142c98e3a0a2c0d8420d874e0e8c172861d117240740e781d10b0a3b1454441b19c661cb438e82b3013a03a41b48735072e0e6418482db0c3a36044cd40e9954e1cb454f409d841a130438e82e7056615a404e8565072a0da44d686730996203a04ec20d09960272073c667129606c449b409d841a130438e82b30ad20e8c04e83e101ce203c51e89a7221a22d425a84cf12b62a4c52c88c5059203a204ec309041a130438e82e70ad20da4154864905160274360900f03aa161c2dc8510813b1c74106809d04ea19342b88f04813b1c74106830905ce0aa414586410e3a0b9c10684c10ad2101400d83fd0746075405a809d0e26151c52f857f116a14a40ee85118a22173c1d5896112821cdc4c146418026006c32045cf92d6252c39b89928a2325144b28737130d083638e87d11c661da4288871d05ce0acc2e78369072a192420280270a461ccc2dc910d2002161c3398405074e0e940128f17041a050c36080790e0a23d2399c5691c661efc39987c18faa28923b4c4d1098a38cc3b482f5131e1ccc4cd4769851e1c741738e330566173c1b483950c920c242028013004a148c0798769144a22bc06c8d950d72161c2dc8d7b036229723b4c6690e6628c445c8509063a03643e088090972429452647378592046238ec7351c661c744ef873313d51c7639b87350982275c40885688e3306046d945cf953e1ccc53842b39c661bdc15985cf0e311c6e2548a508ceb085c4e3464b85b60d8c19883948c8b101c20283630251173e390871b154516362b483a3096a132c2678a55142e23041d582cb1502443445a895701d22a421f0c4c107c103a603683c301d10ace159858d09a2132c26288c1097229b417a8a3914aa268c29780fd01b20b2c768879d102d16362c682b30cea285a159c58d0c8a1bdc719871d0566297426083e1099e16344c984cb0982004c01280f3098228a445980d9140e0e8c25a8a450c96173c1e18d8a8c97004c00d81e901023ce2159ce330e3a163420384050742004c01282b309a2132c26288af05ea2894291898f01e603646ca86b90bfe2842159ce330e3a1914159864b0fa22892325c6450dee13041f084c1130e06c4009858d004e071c6ea42b38d3238cc38e856907560acc50143e1880e10140098025099e19dc4d686b506c60cc480780ef02710ace2b483ab08c219942c68e330742004c01284cf05ea12d4452898301e627fc06c844d0566202c32590a50b2e1aec50883e11b050ace16587690565191637b87350ad238cc32284c113ae20462c684cb13c60eac4e9480594720eac540473789a638ca39ac8050b1a1cd42b48e3315021cdc2658a170756130451c480d838a44fa33ac2f5150215a40138013075628e433a876b038a19b239ace330e6e2014260858d1c661cd42b487bf1019203e50e8a85075628f2406c4cb141d2016719837709a51fde1ba923c8fe30dd452d47d5875629723dfca79075628c23dcc98f01b6289206bc0d7130e035445446458c8a27dc4f9871d13bd1eae39889f70e4e27aa3d4c6710b991cde39b8a9b0e7e29b239bc7350e6e2992348c69109191e5e202802502861afc09f477d874e0e8483e4759874e0e8439747318e621cfc3948a708b0f009c0098587038d13263ac84c914c91d6639f873d152d1cc654f872b14c916e61d383a10b711cbe33985b08b7319cc2dc471f874e0e842d84719952e2a7c38c8a9a8e171c8c54b47058e6623aa24ac027002619e424a46f3867a3bda364c87108d91b1e1b291e28d83004c04646bf8a8e258a348c013004a03b426180f48cdb255c540913f134517ce53c85f31535199e0d581ad1325136e26d8a168c8b1914555872b14d9191639b871f14e118b620385fc8c5712fc51845f78c3a) (ReplayFast.packedGroup 6 0x6b63a5809d074e0e943578f1712c61afc80d867f0a5a24ac52a85d11471016e167803d07fa112c0d68a9b14da10f41748aa30aa60c24719875f103a016c4ab41ad8aa638cc3af82cf05ee29a453281ad14ca101c2fe85f1065639d20d6d06110ca27e41668669051e0c2414b81ad066626e42f88714835b03440d6864885ef0bdc54b85530a210bde1fe844b007a10f420385fd0be2385a0d6c40503590ba63648e6e859f00f420383fd07460b3c04e82e90e96112c107899b0bfa0f82174c2cf013a1d7c01e820f133617c404e8407074617f416cc57d21650b5e32e82d3061e1a22167c9a3041f1a040f3c407074e2c720edcd8112ad06b633f84b6820b14242338a690c86263a06ac9b3075626f203dc5cd0cf619e4385403d81aa274c5078281007a280c06a89d3141e1cfc719807b0eb61d743388a1d06aa0ff422583a7074a18fc4c086590d2e1aa44d78103861a0e0203dc0d5007a280c4e98a0f0e7e38cc203807b0ebe040c2a085f88207035401e8a0313a6283c39f8e3300f61d7c1d383a10e5e040c03d80d5007a280c4e98a0f0e7e38cc3af8a17074e009c00983a50746281c2f68665020a250416781ad14163b144b083510f3626bc78b86770c5506b650389410b0607440d68836820b01ec50b8a0f0bda040c06a803d1406274c39f80e91416399414389610ece182462e884d0c79040e03d80d5007a280c4e98a0f0e7e38cc3af840704e215042fc91a680f703544e9803d1406283c39f8e330e82284c1d383a50b9a18fc4c0867d130601ec830886f14a60c2c3f98e75046a26ea06ac03d01aa040c08283690e8a3b8c2e6867b0ce213720cdc013067e1b7c099c08d0f85041606a8a1d007a280c50787271c66040c31f91a6820703541448961066a085c4d740d5942e283c20385fd0be238ba03dc871135d016e14582d6807b283c01e81e71426016c50e87211c6601ec16982d9059a274c45289830ea2130c01d8a1713f6041408189ff0282244203dca13141e28743908e3300f6274c145875105c6285c32e86990d12218c432888510b225644b0836507220c242a8407b9426283c50e87211c660e9c1d283770eae1a344378a5300f60c344d786a9063e1c144c1407b8e42401a02dca0f007a079c50980270026006c01284030e2e1d0c3a58a1713a61974169868910c62194437876d13f2294c03d805b05760adc16e82e91306229419187cf200a0354488819b0a8e04cc0ca89af024e1a741a782f680f709c41438961064e20b202dca0f007a079c50984030e96274c20383a707fa0e8c02d807b03b63c0450581d70c4e258413d86091ccd016e0f38a13141e00f4201874b13a60b4c3a1871700b627ec50b865d141e101c1d383a10d12218c4358c5d1072083c50385fd1e0d083e1d183a703b6282c2f687671d8225840d4820e80b722944e98a170e2e284c507840706d621944fc900b1306016c50385f90bda38ba201ce330e76274c14587ac83cf079c50e8747013a1ea450b41e7807a0bac0f38a1706331d3479941e7880e1bdc50786b70a82281c2fc85ed0d0900f6507855b074625040f38a130632285c04e87170ea61d1c4e98a1d059e0a0c34c83550b92163c505860703a248dc8068e9b202a222444587fb148e21443f181f5007a18f218cc1e71426283c3a68e330f522874394828513a5079e4a08a0f004e004c0f38a070632285c2018e330e761c844e98a1d06d21bcc315c80d1305100e50787170e86100c50e85c910c618ac5054319940e283c20386b7013a1cb42f685f90d0a1d2c18c89d28d0b283c50e85c90b1e282c3038eb683cf079c5078e33013a1c8450b8a1d062f19e42e641e7941e25040f389d30ea21d2c50b8a1d2246218c442895912c20a2416bc4070bfa469a0f3c71712820b5c50783a7074a0a0c0f38a170cf21d0c50e83550d1a21bc529837d0c7e196436683090cf20a4418689ae83cf0ddc38b8685141e1adc891875710de294c0f389af0d5e0c5c4c1832310391c2e51a8a13075629f2382c67d0cb11bf635186711e491b0e2978a4c870339bc1c08e750fae18bc88b46bd861a273a33ac355069e273a264c4c913be27bc39c89ea870b0e1439889de8ccf0e9c1d289810cb61962331c013004a239407787988cb7101401286a90d9a050c45846558caa1c9c3908a688cab1c2c532464d8cf61732324c7b911d51916390873914e117261d383a30b1e1722320c6411cbe463c7514641a2fe422473245f78a5a14bc2fb8a488c57317430388468c1f198c307458f880e004c010801b07fa00941d181e30b1e188a231c99b152e28c4166911f12a2421a0cbc0270026006c01281970bda23d218bc3a7074a118a099c54702650c464388311062d0f2e54b8a4d1172266c1e58a3080b706e4340805a8c3b0aec85c43cb81b20f2a307c2cd212241822fbc3a50746043425445f3880a00948b981448bdf0e9c1d0865b0cba19942d88a7c8b9f0b64344458785b20b444f7435f8c1e0d7a2b2c735013a27ca159c09d05662aaa2a0c407074e0e843398b188a6317cc2f885ef15011486326870e8a232a6c20383a10bfa0e6c3be81a913360cac4dd44658a622962188c323062225ea0f3c2cf069e0c440f343f799be1af466b41b189e206c21f6c4091fe10f0e1b48644870b156c3d54383806642b2165c2cb0edd)) (q (ReplayFast.packedGroup 6 0x22ca080c66f0b0e0b2c080831f13b5054e1d383a1051e19bc0a9858701b207f43ca89f9053206a489680e682a7231445e815311410a3e51a832b20c107f60fe89ef1142276c166810083fb2ab40fe8101118a054c45e41fd94b229440a9c72520c1035e07c84cd05a60bdc19380d70d5212fc47288d511ba224c33782d7059627e443284cb11f20a3c83040d7864e0c4407c83a1002600941d180ed097e035c0fe834f1c661b3c366879902a60d4605583f282a7354472b81531af90d3e07c82f705a60cf20fec0f9004a004c07684bf01ae359c07c8025002603b425f80d7064e1aa418882f705a607f431d86391c661b3c36586cd1ab239d40a98d9683fb035c54f899b13d607f4518866f15da0cf6265850c865728f451a872513ad0c9e07c83a1074626b433c83f301f201fc18943238cf20e9c1d08027002616c42db86df1ec90c4e0098027038b07141404311880a00941d383a5062226047c1431185ee0b4c7198405004a050c354850d061f19c44d642f785ee187c3a883970516450c83c42f781f20f5c1d08013074602343e1828b22860b6407382f7061702941f942f78f86044c66942e988de26ac18f897a85b30e9c1d091bc85af0c8418588d883fb07f44f542d38d46076c07c85b5135a125418b8280856300f423b87bf0e52203a107c40707fa01e44e282948283058c046407b919a237414188f480b70b5c16382b10e2e01ec02d803d080e0e9c1d0802700260e941d182d90eae1d542fe820f0b620e6c78381bf05a60b8c1c882bf06ce0d8c2b9846d0952269c4c58987121205044d142d9856201ec1d383a10cf218fc2d842d78562101c16b863f0bf90b5e02d807b05620b5c101c77d04050b5e1d383a105160fd43ab42038742009c0098202858f0ac403d805b007a0b1c1848407074217f40f3839b05a71a043aa81a9080e17f438b83a305b20b3c28889bb0be2268a167c2e915450b1e158807b074e0e8433c86df0b610ac603d805b074e0e8471982b30cf21434158828b072e187c2d842b180b638cc286807b056619e401e83a70742004c00d83a30b6e450c19e86f3072e0afc01d8081164e4754057822b19c50a3e48088f90e4a237203dc0f900f6016c1fe828f089614742bd82b2854f0f6c63f428f81f201ec02d83fd08960a3c14bc3fd229e03e2147c3a100260e940128e330566143433d81ad091a130c19f87cc8503039c6ea420b8caa2a9c3228a9e83b313243ae8e3283ab07545388465126107560ea891b0a5e245a0eac5330a6e29020d5c24b0de9066e199808c81f30e8c01e8e0d07b2385206ac3a7074a260203dc05b101e1c2c01e87bf0e4201ec07c847705a60d5406a860303360eac929886310ca22144fc86fb0d2e076c696898683370d54169872114521bfc43188850df61a5c0ed899305020c7c67a40d580b6203c385803d0f7e1c8471980f90eba15f402d85c9007a1efc40783a301aa06ac1d581d481f301ec02d880f0e1600f43df87211c660ff41d18751089603e41d5819b0b9206ac0eac6071459066e02d858e81f31c2c03d805b101e00f43df87211c661d441fe844b080e0354314828903360ac426e40d580b600f41d185c90356181c53a407b80b6203c385803d0f7e1c84719840707461d542fc80f880b700f402d807b03aa0354402809d0e9611dc1d184070bf203e439a41d583aa035603d83fd0896016c20385f9007a0e8c06a41d580f6016c0ec8e33013a15945518a8106d2197c105839903aa09c4145858512ae130c26d87ba8417159404e802700260b8c16d864f0cd9076601e805b00f6101c2fc83a301f315f406ac531216501ee02d84070d4603543a1807b0bf61baa03dc0d50e8638cc03d805b007a1efc39d870a81ab01ec1bb805b007a0e9c1d283fd0896132471980f90c9a26043df87c1087a39bc185887101a903e635181db00b600f44c983ab0c9a261a03dc6a303b6016c01e807b01f2264c4bf83ab130e082c3a281d91c65082e33d86a303b60e841d2851d054e1a420edc3a7074a1c120ecc99b0e72263a07cc6a300b600f432687bf08ee0da43a28e330e721f0480d80f8835b101c2fd85ba81f30a3c26c909b1dc60c2414580e71285016e18b83a7074a0b3c147805b035a0bdc07c81d9146a19fc78b834483b30b3c02d81ad09a60bdc18489bb0352101c1d085fd073503e617b8309059e016c0d684d303b203e44f789eb20c2190c432846710b217c436240f9859e016c0d682f703b219bc18484d3058e03e454b906110ca27e442c820b052e0b2c0d480d108ce22e43628f29046a253c16b81db21d903e616782c700b606b417b81d90612134c14080f920c221bc529911881f30b1c337830901f222f418787db0fb21e4c42c829708ce0ba4362430f861e0df44b98353124e151c80c40f9858e19bc06c80f883b30c242698a9b154627cc32180d101b223041888271050607644ab4311859a27cc184828f19ea0d4c49591330fed0c3e13d882c85ef00f4167805b035a159418789f305ee0c2c43889ca861f06b42b2828f06220bde1d182f70afa39ba17bc3d91bd90ba62f88a96840706fc1cd41db850e25ba0d6c3690e96027455182cd035a272c10183930626076a101c74b013a101c18485fd0c8e3c0c3f8892b059a101c1d3852d0a86295407f8943122606a451c867f0405) (ReplayFast.packedGroup 6 0xf6010801b05661d4c02d844907420e8c1f991f90b92163c26687170c822a5c54d846b153e28c445c8a890d320d7c441836a80430ff4010844b01f100861d083a3004200f403e83f2807b006c010803d0eaa0aca01ec01b05661a3c1eb801b194a01fc01e806d05ce101c20283c3072218b43e181290026066a036c01b080e009c00980ab014a17f43ac81c70a62039c0898cf2807b101c2028677135a1ad4198803d0271008600d84050566101c3aa802107e21a3c316871f00da0cc4094406d80360acc1c680270026045c189405d802600944c2402180360acc3aa84d10036101429183d705661d541738021007a05ec0ba80af0be60d8c1c8403d85ce009c009802501e619dc31690fd0e3e0f0c1c8828b00b9008600d82b30eaa0b9c203802700260094077813900420d9c1c8828b015e17f43ac81c701ce026c2988cf28043009400980ef007a0084472403d85ce101429182b3052a02bc1c8868f0785008646484bd12020c5447e401b804e004c03d80210036016c22480d500da19f42e681d9223a070c036807b0036016c224867d0b9a076401e83f1020101b600d807b00b600f401080d507e2009c009806d038a04061d383a505160b8c48a8981072101b603d801b00b611240ec85cd00da008403d803d01aa006c02d83f1004e004c36d8101022f071c108410180f6006c02d844903b20f5c05780a90b4221c4174406d80420354189403d80f6006c02d84491c66082c35181db09920084013801301aa01b42dd833f038e023432b828b007903561d383a107e901b603d801b00b6112401083a7074a1b54719820b0d4613241b486ed0726125401ec1331ba9006e14287a9035e008403d84070026006c1fe83a301aa38cc1c28449099e130425a803d056222d488685b90c4602040d48117020224f445089eb13b6279c0368607193d04063948675117229345448101129d045e4fb8a59118a256c5498675020301b416880fd03a2238c81240d581aa06bc338802100f610ec1fe832d0202054c38b874d08961c7c26284b909a206b408b86bd13ed045e2c785c90396045c4dc8a2514ba2904530835b0d4211343358607065e222437d4117880a0ff42a781dd03aa045c3038e3083bb3ac430389bf03f2159a0e5ca65138629e451888b9149a2a24350866b0b0603f42978856835b10141fe854f0b1e39d472b8e73035a18c473b41ad94ca1b0c54f4153804216ec719832d00f615dc1c2410182023ccc03d80a90e9a0ff422583d7022605160578ce2822f17dc53041018d2600841968e33022e00842dd857700f5008603d840707fa0e8c010844900b619c43a681af1c6613042e6861f028a0ae415b82e105ce0bac15888b50c4604041748e57051a02a4137414580f60084224831900b5040608089eb04fa253a080c27f12b61ca449e40218c7e040420383a700420ff418b8a3b0c3e06b2080c63f0201040e03f828b042504067198145041501ee169807b020604041c28e32820318fc03d82d30206076407c8ca50ce2040438f807f0026009c0e1410180f60b4c08181d9035e03e4652807f01aa040416c90fd01ce051c1748152835f1aa41874153874638f473a8e6f23f234dc20d822319d602ac72b41038206040419f828b234e18fc1cb410382020cfc0818271072e18fc1d383a102660fd4013801303863752081c101067e01ec16980270026040c1cb874f0c7e06bc099839105b606fc6ea410381f20e841d18351020504ce0d482d9223a039a081c3a301f20e8418580f907ae0e8478880b4820301ec1698405004a054c08181d902021b04144838d1f060cd4099865b11621b644d6413391a2085c46c41018202004c09941af83b210141d283fd07460afc1b38555095207547314103861e1aa434b83a502a60e9c4c0874f0ce21c5c08082d3002602343e1866704e2240447a88dd11b219d4081415380f60b4c07c840500260094719820b0ce226b426284d1011a1494077820f120223ac39388f4820301ec16981010c7e05167198117850a0e12080c07b05a6082c31f8e3280f703e4265807a81af0f5c1d083a31e220fca03dc0f905a6035c0808117004a133400984bf01de24ec046867d080a1434719814505560b740ed86a90d9a050c3318799120201ec47c88d9061a3fa20a2c0d7004a040407c84cd002612fc077893b05a6143406a8e32822f035c012810101f2133400984bf01de24ec04682d3022e0cf47194117804a133400984bf01de24ec33e866711b9040628f80d70682040431f875101f20e841d1857307e6009c33e829105a603e420283a70742004c012807f23f2163c2d881c32262375415c82b70d3609bc0a2828d156a08a41b68e650c823abc7518dc7048e1bd2080c0d70a3e03e4169840507fa38cc2bf84cb096615640ee850c81af03e41d083a307e603e403f806b01ae147c26682d30026009426584bf096603cc0808751067e0e5c055817a820304044bf89a7130e267c49b889b155a1c9433085cf10d60f2c2e487af050607ec4cb410185de009400980f302a6218c432886d13f23c7408081170cde036446288bd1142225c39282cd1c660c8c45c88b3050606bc0e54117947a22a44eb894514420d542c380fd113a07442e48a2c820307f42c38117020203f451041fd918a22f445088970e4a43440d78e330646))) (q (q (ReplayFast.packedGroup 6 0xeba030cf9b00c1002602d8e0d020a034c7008083001237540248f7b1fca40a405081471b6638bc31786371ada34c47188e330182143c07ed1a31c4d0026019827108260f7486d91d7009240a46d980330092104c1ee839f10ba436c818800902321fec2cc8597018213ac7e040d39c02383402d810501a603f4718862f1c5d03f6019827108260f741cf8e2f0c6e387c71980a11a62024484a8a7f0ab603f471387ed01ee3afc81940fd8fc63fbc7e040d39baa09c4700803323360f74209885d0ff21fac81987fd0eea3fdc0248055073e00cc86d9031070643842ca82d501fa07440e181f5033a1ec478e80d30229041602d8e0d020a04cc0948dd5014238041ee8d31026e38c431984711c6504ce02d8e0d014209c41ee8e1f1c0234c401981371c6200cc20983dd02663ee209bceed0b2a0ec4279859d1c4d04ce0488785032e4252082c05b0bd209c470681050252380408cc41307ba436c818905b1fee43842c1866b0ffa07443ba883705aa0e0a082c5e91c1a387c0828e0080b7016c6f2410189de3f9a02dc05b233d039e1118e0280b7016c6f240df86f22e1a02dc05b1c1a037c0f7803101ce438431d8e551c65016e06f8e0d01ce016c3ba87fd0ee61f8c0f7803108260f74870843f0c76040409b92051c0d04062ad83b1075e165423091f51c65037e06f8de48013015420983dd073e217487090db0ff607a42ca800881bf046470680e70202037c6ea41018252040431a863b1c6648147184129806600bc7f28d6282030f74209885d0ff21fac8198ff70bd243840f681291baa01247f290291b6638046b6810121b640c423484910bb2455a094c5e91c02436c8c9903081cf37948cf8de501ce04661108ce2820700b40198cd881cf383408c85df0252040c08c81331c1a0f74035843b1baa3dec79680bb028e118407385811c4d04ce2ef87911ba1040e08c85df1c1a040c094ce1f1bca01ac01883dd0876016c0f787710eea43843f587fd0c7602ec6dc8a7f1c6610e42de8fbf1c4d040e0998e1f1bca004c2ef85e900d610ec70081030c7602ec2fd8e331de216548a082191c4d046670681290062379408c8a7a825304a409d802f1baa07246b6413b9c1a38c46f28dd50c6a16b4796847321c207a40e08683090d04a67068129027604dc08c8152826f00c470281371bb5065e3f18fef1f8d054e018905b21c21fec3fc87fd03de1f8c3f587751bd208347e3413b8062388c6f0813783de48b2094c5e91c1a387c094813380663802094ce010206046671881178c6a3792082c0330207104c1ee905b21c2436c8188ff70ff21ff433584670b061fac3ba859f20660e0c41d80fd05aa1e72080c41307ba416c86d90311fee1fe43fe866b0b0607443f587750b3e46448ae8383106a03f450f40fb9fbe29fa07cc6370889024602984190ff21ff476c87750126024482b8f7f049e093407d88e681d3139c6d940e780263dec79685ad01be020c02885df246a0f4c2fc9141090207840d181c681b710ec0b68e0c81b3004c062804f0051035e6e28d7481ab060421181511db503460688b43169a09e45ab40d181a22cfc13d8b4481a309dc1418b50813b021c27f89d8813719fc229407b8baa18c43c1406d8026077c0f2802880bb004c50a92270e21016e1ee8ee4807b11841db403b87d64882013c0f5098e03b2012c23f0ae9004e00985688037104c80a8fd3078d004e2038013003617e401240138076009c00d80130aca1d7c2be85b5080e17f4101403b8036004c2b2868f03cd009e00d8013052e1592009c01300360e9c1d080270c5a3c1a013c01b080e17e4717801b0a61004e01e801b00260a2c10180258a6238ba010c36905ce1d241ca4013802600f4010836907220b6c17183a122860e6c1404013807a00841b4801b080a004c012830901360174172806d013a1c5c3a4874b071a016c291811b007603d4199816901aa195c203802700260ff40d481bf08c60b0c07480db00f501b600d8a390136034401e80210026009406c89a301ea035c0b4806d0e2e1d241c68aa30cae06a430740d98136017400d8405002603941988529011a23f48f3883c813700841b4801b080a004c012809b0e96027451c80d71346192c80781430a52023403c88fc81af1d2c04e801b0b1a006c1d083a300b62a8c2598449099a29541f988c101fa01ac06c813681370c2401e80210036101c20283fd0a4601b438b8749071a0e2c163809b06660cec06a80d715362a8c4d1807b103a255c074810301b7075c31340d786761d24202852301ae0b3c75440d78e2e1014291830901ae266c2f88ea881af0e84830886513f2216488f86c503520e6c29840d581aa17bc0828a351462261c4d985f120c21a7492140d5803628e455189a308ce20743078957035241ca04dc01b01aa026c51c88fd0a1629b206ac021007a01b43a487170036101429183a101aa28e447e8aa301ae1df41cd89a30352036c30740d7803623f454085451d523dec8c640d5804200f403687490e2e006c202852301aa23e406b81971d51035e18483a10efa0e6c0d088d481ab006c2028523002602342a2409b827616fc472407b9cc23aac3188ea880db0da400d8e330aa60aa413a81190a4100f600d862c8043006c20382b300421d4c02d806d0bfa00f2036c3a1074611241f980ab01ad) (ReplayFast.packedGroup 6 0x435c27e817484df07ec70a42559d6e18cc75c423f810e0314028829f047e47042d3901684a7398431d8eac849f1de476c8fb8849b11cc52b423f85fa11e48a6423d8bbe188a0fac5e303e908662f091988247074c1368122842f15e492442138dee3f32107d0452289083677985190bf1082e270855d13ba434a012c0250472321a101cd49014a32a2073c05701cd07f63f08f3082d305a47dd41fb878200220fcc5db1f9107b621a81ec83eb13e40d741f186ea3f320f6c4f90bce06ba0f5c5df1e79079e245852283cb1b8c23e402b8dd242140159054839303147d881c882a710d40e6813b886a3bbc0d740db859227c416f9130801338340a9800901b60fbc3e2813b1c5d036e06d91f08297052c6d941e18da63fea0efc1cd0a01004e00983d283bb004c34a410b8026042a0edc0131f2907660098a8283af004c77841d58026390a0e9c01323f507460098a6e839b004c35241cb80263fe20e4c0131f2d07160098ec6835f004c2074029802600a209dc22f027506b617882f31b5e36ca0ced0d7228d060e8b18e2482a7380409d815302db08846f241639fda3e0a0a9c3d923fa002209dc0db19c504ce31d8129a40a38ca02dc05b1ba9046677991aa81fb40f41d640e7a09e3d0a06dc0db0156002206dcde50232036c21d80bb007e421408c80db087602ec1dc8e0d023203f40c1813301ce046407e8183026646fc09441339c02481409d8129833a416a07ec0db0826087c07e41199bca04dc06d843b0176467c01f80db13fa02340b18db3025204cc61c8e1f1c1a020c6988d6d241a054c1eb81190f69054e209819d088204ee31d8e32826700fc04681631c1a036c0998db2825300fc04681631b66051c4fe80db025230e409d84e702a637e46958d651c2210640d6863b0ac6437a0a9c15302da104c0ce8441087e18ec8b18e071ae613cc79841539a52348469a83d9235d04ee7048dfd1a5e389420983d90c7604ea094c0db0252054c70641ad88ce0e7440d87e307f6145c6d685d306ad054e06d89fd035a383c01f808d02c636cc1cf81c502a606bc849863b1c0a35c471b8e4b0dbe3fd20e2c0db035a139c1ec8e0510d23f1c3c241af82a611020d6ce0f1a5634cc6948d210c6a0f6420841a188ce144a0cecf410ff1066e4018a7e832f118408f82c88307036c698416d87b238020a9c7fb0ff21f8c76c88691c0a3cc46b841299c1e04a47044137826e379209dd0771e4d04de10f8df28267387c2738e311f8e1e147938d3081fb349c6fb80fd1bd504a66fe8d2f1c4603f64348803085903de270855d0a2900260048c7e81b7002404f8c7e80c7117486b401b94fe389a004c0090452006a02ac5df21ea08f46f9401b803600241138ce28037006c02a80090096421402dc2251be5015600d8e2f0026020c004803100b6383406d80551ff63bb42ef91fb240a1b442ca80631c010156018841307ba01547188441174212bc7008e330fc21b7482a40db80b600240d480db1ff63bb437486e30b6e16247b582251a4d036e02d80db1a6101c60a5812a80c70f741d883870fc207a40318f610c423c0c14640558062015420983dd073e1fec3fc87fd0fc63b643f587751af227046dc903300e2074c1ae80ff03e20ad43e58815108a03dc30687c708a214d424940f79c0a211c1d8401b8012016c70680f71c5e020c01883dd0142006c7fd8eed0bbe387c69880fd14fe04663458e2680370284025808d006201541ee839f1c3e34c4718801b14fe2e847138e33025216a408c8eff1eda3e140cf8fb9017e1d9208cc5a30bfa43dc365811882533f541df401b8062104c1ee839f0ff61fe476c87eb095e35e44e08db920664384129860d04aa03fc0f883fb13c2006a08ccfab09023e148ce80cd02e903de7178083001200c40d4805b04e2383420983dd0252180c7fd8eed0bbe19e42ca85b70b123dac70f8d3101fa110421f8a7f0ac6046407b4129801200c4706805507ba387c0948d311c623804099905b095e1dc43f08ecf00e104ce209839f0ff61fe43fe87e31db21fac3ba8d791b72083430687c68253016c06dc0db1c6103de6ff80f71c0d03f6009805507ba1fe43fe8f6100c61dd41ff84350c361a8c03881e901f90466018805508260f741d8907f0fc21fa43f287eb0eee1ff46dc903303d601c207ec28d0e8a3c0a00dc76309ce060a004c01b001200be1178ce2801337540048fd71c5d006e0048dd500a2016c1388e0d00aa0e7c04180a10232006c09486371a6238cc2eb802f1c3e40a46d98fcb01f900be20983dd026635b40178091087e29fc2ad8e27086a03dc38084090bca179c2a78481092e2f4a00dc05b1baa02841388e0d0252006c099c687039904a60048dd502323e047174119823238bc094862f1c6104a6706805b1baa002402880a1011a0464717827110ba1fe41cf8e31003605ac0ae8e1f209636ca08ccdd51fae002200dc85d0ff23b646988d6d1af2006c4e041158e8a3c2a082c55d2465006e017801a80c7015476c87eb20f63aec6dc401b9fee074c1ee90e113220b5403140099c02002400d8103a3d6338a00dc00900b638341ee843b1baa006c0b680d38226338a00dc10300d610ec00d8e311dda3fec2d585a50da21bc405a401b87ba38c4671801b0b7a3dac089401b80aa0f746dc801b0fda1dec3f18a951446)) (q (ReplayFast.packedGroup 6 0x3de1158c4c81b70a540bd809f03062bea046c00b109610c4130887709da0814146838f1f9a0dd484d8185153a062c7c0804d018a03b40fc814708c2023470f819719c5023604687e9218e3a22046c781152a338202cc26110ee10c47e6837503163c2c42580a51f0239cc73c8df1013e31fc20a8059087e23fc046409f852a05ec19b408d809a031407681f9028e11842c08a9519f901661ef8e6a806f00c415b83631e460d2a018c349068e0b6c791400b9c2a002401b800b01063de421881d30bbe3fec9028a3b0b86486a009c6e50bfd002e6ea80090062002c01b85df010610d40d784f700b23bb2005ce1f006e00c400985df010610d40d784f709be07b461c89fd1dda3fec2ca86e50cb2170c311854920e2002c0468147013738cc7008d6d0ac60b3a018c009006e004c0418f79086230e42ef81e11dda3fec90d86e50b8616dc8a586590096115406d83c9221d004e004809b18fe027c01b8013006203dc0ba8fba81ef3e9400940db88620a42009c03701063de401885df0026020c7bc82971fd9004e00980db01bf17ec4c6916a81b700dc04184310bbe1c0411e85c302761b5c2fc86731f2500c6018809f851e026c05d40318bbe00c404f86790bf9027e01b806501360a3c0418f790862177c018821109f6452c2c490cf20e2247c3138623095a12ec250805d09720b247ce82af05de1d142fe4031806e0a3c11980f70bbe020c7bc84fb0bf2037c08d914b0dae19ec06d80311cd63a140ac8d86806300c41ef80fd03de027c12990e31a91027e1ef809f02b23cc41818d40813f348c04f8d9a81bf177c01b85f9028e020c7bc84fb051e026c15986d70cf619f406d857f04220e5c07e81ef034a3ab412980df1ce106968b18df316ea0c845c240fd9cc2395c0ac8d7e81ef10c42ef803701063de427f84fb051e137c04d85fb22d6165433c86b7131a08448a58589123e189c31182450dfa1d140d280f701fa0ed469f82311a75069603290cf04c641c425684bb0942036c16182af05dd046e21885c30b26069408d42b3886213fc377914b10b6170c2c989b10c4e008c04c813c851f00dc04d82d105ae020c21885df1ef245ac0e685fb0cf21bbc15980a105b20a3c0418f790862177c8b581cd0bf619e437782b30a02115416a42d9828e17ec26f828302ba31d462b84191952465c2c58c6685a300dc16b814705a10b5e04184310bbe3de48b581cd0bf619e437782b3014202347dd897900160a3c33c843122961624838891f13621ac4086813c85a300dc0418f790862177c8b581cd0bf619e437782b301421adc16880f70a02115414b82d587c6443a07bc5df0506452c2c48627048a351420c805301261e1440d8e8901ee3a12168c0830862177c7bc916b039a17ec33c86ef05660ea414785df0bf6165401883df07621f8476c808308623de48b581cd0cf21bbc15980a109be452c2c48627048a03f443c8d4881fb00c41ef83b10fce3bcc35b80fd01ee118423380db1b350a4e2188261026621dc7e683751e15091e8a58f7884670f8c21885df010e0a0c7aa85f907760edc005867b07a2084e2e1914a806f00dc70a40558b2a3bb201bcce300aa00da0d0c43104c221dc7e6817d0dee068201bc0371ba904ce218813283431054850843e806f00dc70f413384c2075c43b854b1f9900de01b809b016900de01b809b18fd00de0048ce3006e04cc0cbc4e10aba10540a08825104e1dec3ff9035212a35b47d28e00806f00246718133006e158c71389b71c6500de21882611f9a21dc04280370bbe389c2a5818b0a9a3d5441e8299213a1dfc3bd83d71de61fec70082d11edd0506130821310ed04ce04d80bc81f7123c29c401590660f8c005801506fd027e07d90588137375404d809f19c608cc099413587ae29fa099c09b025302946f2409b9c2a34c416a809b23e2020c0e98e2702661584094413386de02ac6f2808303a6389c38c81350ff210640998442826b3b641239064819f0fa44ce409b819e0ea416a85df23e2020c646843100be387c7de83e9063a389c873899d04ae116404d82970a0207342fc409b8aba02ac6f284df007e05046f9809b21a61fec40d813502b20b5c6b641358342065c289409b88b213fc32c8dd5010618ec71986d70bf2026c340924113e200a46b681350526119c0ac8af2832f065c6b640cf819e0ee470040cfa3e20b5470085df0106323401f82d9019e0f941bf40cf8bbe020c646803f0862017c1f2899d04ae402425080ce85b33eb478d405580aa37520edc04103b50b5e0208fa303b50b5613782d380123a4a168c5952255050601f814085230a44280845921810b3e6d6881f034106f623381bc859b138492642cb82a242dc81742c78aba13844f490d2856b157c27090388567177c21a9141035d0ac63008fed1fb10aa62308595076502de04180b6827707b409d4213887205f404c82130a790a669018db284f3187448a8278852f44dc14742918a02164422e8028851f48fc28086510b6d0a161368ffa84cf031c062850083b7021c06280288237099c313406d8236076c03682c28507021c7d681ae850348a472b41f9809a03cc8fb81f8819f1644014845d019d01b6036862684ff075c009817884fb467486b427b806627b41d842799e56071a13bc2bd18c6247a13ac5df1ef63fec3658c390bf6) (ReplayFast.packedGroup 6 0x2c00880131ef60cfc7fd4013817a00340088c390862177c0f08f03051218a2006c011187215fc0088c390026003471940178bbe32340eb80b68027002c00887a70bbe021c7bc84fd09fe452c86b8012801b005c00580111872177c00c85ff0dca1b4c06f800d1ef2140422c90c1020a3c040e083411ef602f2006c00d003e210c0e189151e15006600b800b002210c42ef85950b5a3fec35b86d300de0a1486b8f7908ba116422a84df123a02ec03280ed213a07140e8912f060e18a41a180191f1a03aa00cc1470352026400c80fd173a13441ac8060802f004461c857f00163fec35b801118720a4c7c0801701063dec7bc814709be008403e80c31c36389428a8ef30ffe423469a40218016177c776801103c2435c00b80831ef2115422c84df1ff63dec0a389fd0f4e16ac01186b70b2a30e41498f810042006421880fd1e160afc07b89490209008635b85951e664434176838909aa09141eb8021003332ac00c855f1c25008601080e10032384c03380330b81019e6c28dbb20a2350a030cc2d18362f6c5b18ab101fe07da010c09b1c3d005e00587a70862177c77685ab00463fec00881e11872038c00b8147004218a412f830700c20d0c14f806680c3002c0728eec80433c2c4b1833901ed005e0058eed0b2a00440f090d718723e04079807d0042031c005807700c203346fa840b094a005a079c0e300163bb400880e583c2435c4838f7908ba03360058077019a0182071ceed002230e4886806081c332546518ca1056a318206fc2f50ed6070203ec0e51d4d019e3db8cd10292356a02ccf8909ca0b0a00bc47508bd004600b800b00223dec0418f790bbe016413a817509fe037a02cc00b01063bb47fd843100be3de40e6802921ae06dc070845900fa267200ccd8f1d3a06f473f401180163bb42d580171ef61e9c00c80bb004605d4005827f00ca020c7bc80490862177c2fe80ed039a099c08d891d055a0744008401980163bb42d580171ef6020c3d384311ff607340118659131a05d40638019053a074402c8f888033002c04180490b5610c47fd81cd0f4e1964063891d1ef211540798019038a03dc7c640198862012400c8067037e37d414387031f99018e1f483ce8053017c021802900c63de2070c04302810086070802080ff038c03f40eb8016013421885df0b561e9c0ee8153039a099c08d80f280ff003c8be4023810e091a00bc07f0046005c03e85df04ae02e4076811c80ff03ac00b80230172017c03f899d0862439c00582090bbe03b4823410588b2115426b40f1821200a2075c00b0046010c02f80ea81db10c4046917a81d70fa404040e59d220f7c65940db890a03c2064c18904c9030e0c18ea6811b0dd41b886288047005c05e40219a1a3a846c987dd1d05005e00587a700ee005c0bb817b010e0314026891d004203ac07282a5053a452c7c481d90c020ac408291351e9e196436582f50afe135a010c00b002e05dc043817b018a01dc01080cd1e1e005c0bd81770042008c0a380b5010e002c02680c500ee033448e8f8104c221dc14684ed05ca07e42308dfb0b2a3bf467140218016005c0bb808702f60134062891d00ee45bc0e082b1040e13b405a401780ee005c01040778862097c09d81f110ed005e00b800b00ee017c05280c31dd901de00580770c0216ac0dc88ad00c101de453893b040a018614682610169008600b80231cde002c03085ab004201dc08e800b014a063a010c017004639bc0058431016a098401088771f9a21c4192808d01b60e52046c2bb071e065450a80c90285018600584310c02042c0e0830505160c9200bc431002e0af415b825f027621dc2768060802f002c0118e6f0862177c3d380171dda03b4046829d14ce0bfc7c481d121f6235c18688db0de61d1424f81e3021d03b6005804d002e03b401382571f190506063847501e5046e23a90d681fb300461b8c330e4a2ffa02cc25f1f9a1c0c62940238016008c2d580fd0862016409d80b500ee04740c740c3a3a20552011c0fd00b2002c300811b13a2070433e892d02aa02d200bc04d002e008c0618df5037e0a74161825b1a4904ee00580f70237081c05a410f85863e242508f8d021d045624e85588217041c08580c8820b03148b78187056103860708f6f1d163a1c6c484150209038668c8d051a2a31440198928819b08147c481c48193003c01180c9019a06fc0e390d7040a37d412d80e08217180408388a7040a28ba083c1630c0103f6005904301f903de12f80f681fb016405a40f79f9a0da4146409f8aba37ba046c0c5010e0a9414e914b1f623e0c7c481d10c01016602c817700c20234010c00b086209847e6887110ee0dd442581ff0e0e26dc0c68547051a426c0108a9d22ca3b2404f83291cf1023602c800b02ee018421882611f9a21c443b837500ca02140ca82bb020e023407b832501b6427a07bc1d1114e180206dc3250e8a0ca2046c26110ee10c47e68375032a043484e83d71ce637bc2ae84e103410186130887708623f341ba800b10960214046870700c209f48b7408d809a0dd40ca810b22a606dc0d98601022a0a3202cc00b086209847e6887110ee0dd442580a5011e062c2768185040a0a341c7909b00422a742bf8f0b00b2036c02680c501da07e4046814708c2329c07b8415040613840a08fb50a25)))) (q (q (q (ReplayFast.packedGroup 6 0x47bc14c8f9b1ede1de476b85951b66025c096829b10550276117809c805f034c017801519c6387c7178e3107be00cc20b80fd023a006c3fd839d0fc60ebc2838f5a81fb00242199195023604bc0c584fb10ee180407e825d217e1e3c08a412f882e36cc2ee9208823b0f7c20b839d205a3f143bc877b0ff642542828f5c82370f7c2ca8efb1ede21dc0c5883c81fb062c07e88771e921802069c01507be034a083c0530ee61e1482b91a520f503c608480f0820b041c0824015802a31fa076c083039607b42b585e5128e3faa04ec43b00163aa200bc04b07c6047400b87b4802b002404e801501da3802083c165083a10bc24e856b1a3e40ac7db8fb2820b020c217849d09de0c6c05e81af11560dd43e981910582217a076c04b1f4e387a04ece01013a005400483e30876002c70f8a8b05410366219808509de07d40d785e10ad612744a390bd07d9027604e8e00817b15ac857409d8012477404280150866387c05e8a7701da0364016810509123e9c1f1837308f6027402891ff213a36ac2c488771df212842d982b9057a47640ca84dd1b4e156c2bc8caf04aa40da082c4171d6903b621980851a3603667d383e306e611ec0dd85a91ebd02f670f8a4f0bd20a8204ec3e301b1018638c8a00802b00540768061002a396a030c0150876018404e800b234d027621d809d0866019404283e3017a012c80480f0813b469c8c3804b08660f8c08e81090f6901a60cd908a80c300544cc404fa06a319a00ac01518fd005e6d885af0139001676c8251000a3e8200ace01020a00540508e01020a00540048017009e0f8c84e848f23fe29dc09a817d045e355467090cd0f7a046a027c04f0a06180c71783e3213a12848ff8a770866021409d83e323fe21dc12c812e809f10cc1f1909d093238bc0849104802f105c281843b00d2175431783e314ee47fc09a804f052a01848668d550486005a030c7fb0ff21dec083404f87c6427425091ff14ee180c0278483077a01840ca82bd1df101861f1843300ca180c8748060826b16f43178877048a46c4414880121a6389a083c17d0a062a546d483f71b66082c8c140698c06140c034817b026a38bc1f1909d094247fc53b8433010a140c083813b832a0af42e5885f247e3d52083c3e30866427424c81090776003c08341098b52042209ac3e323fe21dc12c8e2f025f3be442f85fa80d30f8c84e84a123fe29dc301804f09060ef42c4806914e6065415e85ca80d30f8c8ff8603009e120c1de8589203e21da00acd310012477400a862f0c063eec0a383e30f6a443c23082c71c4e0f8c0348832802b04bc7dd814702d217d471780151b6635b4099c0c10a1e389a097ce2f07c61f1402d411d87c60932084cf6d050504167188e01020a042411780a119c50426084843b0016429a084c2610212028421d800b023a038453b843b00163aba08ec02d0a062a5481a82991ade0a8411f8dca81c3157420a87790ef6208c3fd813501c104260fd8108823710542ae853a821310ec08e41059c0247740828d3102360424004411b80120534060850f023638ac1f188330f6a01a61e680691df1046e060814d0a1e002471383e3221e1ed404183cd03da482a082c105023504760058e98823738c4087c43b0217002c71741059b6608b408241099f4a35b2082c5f51be5001e27384170bba03fc3c287a107f6001c09740ff80a6094483d40e580163a32064c0c901c903ae07591e481fb13ec8b640ef8a02099c22a80ee81f705f47ee40f3882a03ca07bc4f1033900862b08021088503c61e790e901e1036e15180da81e7106440940cf80be033a076c1fb1cb903ae7d890c522ed03967c6917681870e740618dc081c707ec68440e1a13a46b443b40df80be12c408481c5245503661b98efb23fd03362bc8a2a81871e3403a40379fca1ba487a916721e605bc0188037238502ee01983df21b502de37490f522d6079a010c8010ff220a44118020816b43d40b7848b02fd020621980650df210542b087f90102184441182450b7a21dc29f83d4813f08ac6f5409b801638c204cc14f1529020621980650c66158421086f910021fe43088829104616f455283d507f203ea03ec5dd041d004e35d801280ef300407e80770e7a1cac621407781fa30046038723180901be33880de80cf021c0d7406387fe486a030c08701b101662be91268053169410c402388fe4712010c4210b35005600a8f3e803f109c0e7401d857a0dea00bce73013e39ba009c15b1041004623a8f4e801709bc0058e0c801b34240898e7c80170034776800b0b561e9c21885df1ff61b4451d8a6b21ae251c00e8f52801b10c40088013001a017c031800b0f4e126400f4013801600340088c390862177c0098017040e08243638398802f177c21880130d8e005a00ccdff0e3234a200bc00b001a010c02f83e904ae3632009c00b0022003400b8207037206d400980191e1a00a200cc6d305f60d12009c00b040208242188012802f002c00887a7001a16ac011800b008610c402f83e91e1e095c4ce80810932042408e90d701ee1b4c38482fb1e1a07cc1a2401387d20162006c011001a004c00c85df001617fc36986e50f4e196427b8016803f1804372834c8033004c006800b04fe02ea009c00d0016004c0418f7903da05e47764013801a04cc05a400d801a) (ReplayFast.packedGroup 6 0x16a097c3db01f607f2096c18122d1046e082811b008601ac044808f016604a6215811307ae430a08dc223023504761ed841f0066014c7f58461075e1f843f48ed90eee024c13990568237046c0a28de48237005c08d816f045a001208dcf7b0452008208bc5710856412408ac3d700e5043e1eb8f60820b043c08280ea821f010c083cb1f18fd041602180b118fd040e32986a31ecd0406005842b0bbe03fe11b827700b903f604181ca81f7107c1cf87c70ba63d8207cc6b9104103d61108de081e735940388dec81e346d46b7812b1c5103b604384f5035d03ae717823b1bc903a633c85890b6d038e2ef800b0856020c0d7851b1ff503860ef81ae817b08dc13b8f0a812b108c76c8823012a14f412286f70179037e2ef800b08560a0c73d40d9810e234c0bb88da803b03d46e49130801f10d408087df021a0644046801d081a003a00ac4290029035e2308a1881a713f427f90d71fd903260af80ea80c7102403140bd84d2002a05dd04d001502e6481870d0d5a148a052c2211bb9028611d8dda813b15ec370409b8ada1fd2048ce03046a3732040cc311bd500160028e6e80fb001470c4069800a385a032c0051bf5012e0028d66808b00147094043800a385201fc00518f100860028dce802f0014685400998e643cc63740079bbe00160048221000e04a40024009800e3e64002cd3100ca10ec04d8007007e023c004805f0876001404483e91f16047c7de804b002e389c6b692551c3d005e004803f000e0fa47de841900ca11c47138e3304a20082002c005073a010c281808f010210ec05c8117002e182c6d9804503560272022c007236e002200bc43b000e020408b8005008600fc04780b91ef6051c0048fbd1ada389c23382c6800b010c040800700123ef420c8017008a0012021c08f010210ec05c804313fa3f946f7821f1bc1010e04780810876001c05c803f00123ef40218de51ada389c70f824b12ba40a46f990531b65011621d80650016005c70286351bb500fe6ea8227007e001c67180ab022e01a201fc0450102338c01f8091012e01a41ce807d1c3d027603e8de0812f378c10e8dd2807f001c01f9085026d024621d841900ca002c00b8e051bfa00166ff90d3000a1fe2034c43b01360192010c0070c660082032ce2f045e338c032805a8097005c700401d84be00743124017809610ec0058e2f045e001c7cc8016808b001c7de8008802f001c0348009008a017c1f2804b133a47b404180170f6a443c80480de808b012c003843112fa170c1f2843b0016011406b40698096043c11780808097001c1dc804b0011019605580068097387c0038045012201947188069022e01a421d80b90096051c7dd404b800e289c0258461058e389a048d1a700d3020400380691e6e4562042c2271ba501a60348e2e8103001c0558ce280d3016c70f8e31045e001c0258069015603cc6aa90cd0ff233840028cb680d3001c052805b8bd2469a025cfbd000f001c004401589f606ba003c0810096001c8cf8014809701a421d800b00b6012c032c3e3213a12647d280650866021407883ba8103001c040801480d33804003cc7f00d2467c003406980d231fa02dc99500b50206138899880d301a421d809a80d3001c01983df0bd20e7420b8635212602ec81887fb100220a410e866b0bba01a422783fa80d309242ec83fb0c2a184c34f85830f91003e2b781010fbe1c0425384a3032243bc007405b800e31fa01bc14f18d900be0898c4e801f0d9c3ad40079bca003c0508006803707947b64007801e001c00a8103001210ec0058e31005e338c01b83df1c662e8431987fb010208ac00d9068806f10ec0058037082e105471540378dba0f7c403855b0d4e4252017c43b001602141ef84ef086e06bc017845703ca06c47b6402f81c610ec00580d8801f34c401780d3000e00540348fe5001e01247bd9029028e36cc0998db30876002c029839d1ad635c4015c5dd1f95003e1ef8037001e00ac0b387e50ab61ff48464037806e016a034c00701a600bc7f28d6d00d201247bd9029028e04cc6d940699c5e08a46ea400f89ea0594814800f027e3e0c0be85270ab63f82017c00701a6020c01780ed001215ac27789550c3235dc05e402f820a002200dc6e91ce5001e01780a11a6210ec003800b1c5e00540198e1f0832001c01783df073a01a400d81a9001235b404b8f310bae02443f087c714fe423426f8e270ab6410204bce33012203e2034c03307be0e7400d81a900d205747bd4069883236cc2eb8091045a3f4407c8df31c660e34083401b883200cc1ef918d076224a486d87e10c6e00247138ed91c66127407d8a0c800f34c470f802f002a0f7c0298007003638ac0348a7f1b661fec3fe87e30eea3cc404e8d70803700541ef801b012e1fe204ec04709c5001e7188015005e387c04e800707be35b479887e1012f3b6407f400780660f7c1ce8097075e0ec423085950ec2182c6d980071be5027600a85571ba9025e02984190fc21f9476c87fd141a41ec865817d0c0a3f8c07487c6805f00540178ce3013a03f41ef843b0016044c117800900ca3d1c1308033075235bc714892901c2025c8168299109603246e540fd887600bc0058ce303f608bc74c843b002a00bc671809d07be002c089843904c208bc01983a910ee46540be818b0b8e)) (q (ReplayFast.packedGroup 6 0x5c64040639db23b5c359908b18b5018670e8d69025631ea02fc0070086016c1f5910f08e61ed421581091c5d01760078c8080af001c021803b1f1e023c6708cbd19ce108c02b81931b661c6406088990f463b5c3c488192116312c73d82c50772118466f81730c2e157c3d288c719ca123c067810080af001c00e808f008f02cc06f8b2919c9009e7c7801100f1005e04185df012d00461dc80b2801f177c141400b8f1a0102003ce01000e002c02b81350072477c00780111c3e0a643bc8ed900c2389a008c00b00ae04d400b8c7d000e005c005805723be003c63d82cb1b65003e007800b00ae04d48ef804707ce38bc02c80871ef213fc0478067018a021c12b843102be00440138f8d00ba06bc06d82130c45015e003808f23b6005e005800f1f7a047c1f480cf0932005c046805701ca477c04d8e0280af023400b800b001e0fa412b831d00be021c7c381db00ca015c701805900c63de2046c007002e019405880a080af047c8bb81a6802f002c7de80070072011c00b808d1c3e0a6402b8778813702ec255809b12be3fea04dc5df0862025e0708ffa811b477c08540178016003c003804704423e1c043810b016200e41f48fbd1bce01647bc80bb002e39a426f855b1cae004c6f040579b6647347134047845e001a000c15100ae035400080e68017380404680470016001c044808f012e15c4069922e812f001c0468089011e02cc0238007001610ac05e914f07ae1aaa01bd02d006e31ca046c047000e002c036c0b102d901ae04480b2808f001c02380ea80ab1c64713404d811e476a023c007005e38040478113054e3832017c0b10085009e17c808d0279001e0038e00801b0314026815f053e45dc8a680270986112a003c00f000e10d48ce809b0bbe002c2b8844b07ae003449281f5005e011c0298de52366015413d4047801610d42b8844b07e231fa017d0d70bf5003604d800b000e15c421a844b07ae04d4007919d015e011c05587010e0e00bc68e806b00ce00cc00580af0bbe023c8828ffb0b2a09b41d881af0fc2137c07d800c80d711fc091402f801615c421a844b07e20f5c047802e808f177c7fd81030169007667180af0085001e00780070066026c005842b19c603cc02389fd0c1601b423f816b0aee430c7bd852b003a0f5c05f80971b6601ac21187190262420c0d6828080db177c005842b010606bc4fe8047247e035c2fd8ffb01c2031c23a893f08b204842be80591ece09dc180806d09ad035e2ef800b0856020c0d782971dd902d686b8eec8157002c21585df0c463bb40748ffa8137338c02180af234d01061ce8dbc8023057c20491e51f620664862810d01b600444ea4007801e001c0058041015e27f40568c71012b087c6394041800e010462740698aee02da020c00b0856177c007808f243204a40588cd519c2339c020839719ae0de406c81af00c6064c45881770e322ada031c4ff00cd0106670800b085604a466f84e107e202ec2ad80170e32025440c8041028e145435b8ffa8083002c215921919ce04a408f80410bbe018c7fd40679dda26347fd406384da1b4c07781ae802f047c020800b085648642ef8087018a057c0d78f7100c6452c2c48eec800f041c00b806700d2088c0034067815600fa007ce01020a019c05a800f001615c48938d8b001600cc03983d7021e1f8402a83b0801f041405a8067001e07540a4902d0bbe002c2158779242e15c4039912707ae3d1c06b8e08801f041405a8067001615c4893806b0856177c047800f0166249407e81af09be3834005842b025e387a007c00b0ae2449c0ea842b015e003c66f8db319b6139c097400f801602bc0ea85df011e072c87a800f02e2026c1368ce681a70f5c08980b2816b35b403380b5020a034c044806b011e02cc00580e3224e156c07681491b6640b476a877f02323872076c5df001610ac04381af09be045c70f40e381c6382c08d8e0881c7023c06e40d3801610ac2ef80ed23be04cc74b8ed51b8502d606980b500ce04140058db301c604dc1eb83e71c1604b470441378176156c70f88b71c4d034e0828ce301e6177c005842b010e06bc6f280d301ff08746ea40f3815e002a071c5df001610ac1ed8f610fc23cc470f40b580ce00cc08285df001610ac07691df1b6604dc05a80e301e6382a071c0e3001610ac86183d723be177c7b087e101fd04de670807121ea335a033c0671ad904a61f890c28237138408bc4671e8e3bd42ad83d70175035e0448da307ae43d47e2817101ad019e082800b00ce15c4039912707e231dc005807307e20f5c08787e11e6231ec00585df01fa21246254067820a002c21585df022e019c08d81290176156c09b8e1e80cf045c08281330016019c1eb83f11e8e31ea033c133001610ac2ef80bb0ab6019c05880f5026f119c3ee903502ae1654106877e80cf31ec92684df00ce31aa099c00b0856177c86180ed07ae05247b0922282530fc41f38c768237477c86183f118ed02f6005842b0bbe3fec05e8eec822f0414083800a81ff03fc10b82a903d503fe2ef800b0856020c07f8eec821f10d408b80730812043a082ce011c5e35b409b81050266046c09481151e8d04a6044806b011e02cc04781291c3d04de08281330112023c6ab41358ae2449a08dcd6d1c4e046c09985eb1c3d04ce0218ce3015e) (ReplayFast.packedGroup 6 0x28146ed40239b66052c78a4011809240a2003c01d04a21774003819f0056010c0d48577084a00447178005004e00a402980af01261e143d982250436395c1788fe502de1ba40114029815e31c2013c21d000f010c6ea80051c5e001c05780ad18e200ac05690f3012a001e015802f015e01240568007005615dc0148947004e03dc2914027815e00ac02480ad000e15dc8798fe52052023c23883970052251c041802d04d61b8c32c8027027224b415584d7056e0b7445584970e1e034403b87191d65009e057802b009202b400385771ef63f942388029128e146c37186590066020c01882b7004e3ccc09281dd088e1372019c0cb093500c6057802b08e2001c3878083009202b48798fe5205200b41cb808f04d606448788031127201540684031805643cc2bb80af08e20e5c03b8e32805b11c41cb8e57005200b4017c5e30da217f2014c0290346169410a85c504f2070a016c4711cd215dc4a3802d22be251c23885770dc601bc32c85fb00ee06c405c402d8aee16ac535852303ba10a46bf8db700e2398a015c0191c3d001e7c08006804f24540e040238a4e00c48a340198036016c00c80219bca006e02180af0009006600c80ff003a010c0028dc10f0a1e1c3c687e30eea1fbc7178f7b08b6380401980211c4e006c1eb83e706c20ec479883af1efe38340f485951ada118408883c500fe46047ed4021884a1774020401b80e6010a00cc01118fd005e0488235018631ba00ace69046a3762009c0811bb5004600280ad008500160028ce2801b014c125878a80170f9c1e64005801a005400880371f1e47ac002800b0852004c27786e713ea005c1368e90802f13bc8ce801b035d004e0088015004200da006c005001600dc8ce800d005a00442b891eb085200742128013001a00b4015801c802b00140058011022a088404781131bc9004e04384fb002a21cc0398f6d02fa0f5c75e8f1f028e044406d81c880230014026400d98fe0016000806d00fa4564006806d002e012c6d9811f22ee0012006c16d040e01b40068f0f0022139c1698fc710810046036804500da00340088f45000b08ac002401180da0042006c06d002e012a005c22f1c5e01340058f8f006d002e013800d0032013401781610046004c00e8e6300163782017c023002e35fa006c02f009a009c00c8013003a023c01a803702c20034113800b1ba100de00b8d6c806b005c8d4802700320134009801d21ba03140b0802d011e022c0a38037014e00d201bc4010812072201ac5fb0bfa3e0c1ff84ff229e2632017c019005e005c6b5804d011e0034042402f845639ca015d0dd0531006600c8db2804f00646d9804d002e023c04f80271b0e003606483ff0019009e1138dcc8047023c138806a8033006409380130112009c84587850ef6008c92f902c804701340118f8f1c01009e009801d0032437404c8e7280470064009801d084a005c01181811b06053c75e4023802e366a00cc013003a437400c804d004e15dc009801d002e35ac84584e90f1a089c6ae92251ac60e748168075028e35bc7a59166803301340138577003a180c7c7847f019a008c05c86e9011e049c0c9801300a600740158dff1c0e006470186f90baa24bc7e5402b8026014c00e839d1c5e484c7134027802600b4901801d004e38741ce80530055009e02680271f1e004c01692031d09009e009802d2406005c6ca40219f1e3a12009c03f18fa00bc63b91df18f60164642855f09c2109c0138021007224140098db318e6003445f402f845e3204017801d00421e143bd8027006e00d463e403782c215dc7248036806b31ec2708fc68043008464d402f9f720072013c01718cd008600b8f8f18b5002e21285dd00163c8200ec0011c61005e8f58043002e380422d9158802f0ea4021801d07ce08ac6f98069224e01cc2ad8016803b0004718801d011e38340108e0101ba05b2010c0430042387c91291588043007486e9034803b0074010822f1901008600e8c770086008463d8577016e456a010c0011906093c81a401d805e05b200bce011c4e0b3470f4011844e0082007c39d00e9000e6588001800e000402183eb00e5000600380431f1e005c00083eb0856430c8b04001802e003c00082211bc5000600b800700863e3c00880270006009c0038043002e003c6d98011003a00040524027802e023c044800f016600440038043002e003c01d8f8f058a037c23084e1004e38d49258d6e804f009c1108d5e804f138477a855f047639a2008c08f000e005c044800f002203d200ec2c5019e12ac893400f802e001c021803b1f1e0fac21580b10896156c00e800f1b66139c0018d6b1c5a31f401a88210d6e1ae47fd80f0800736cc211871900063af43bc804e801f389c00b801d0086001c1f5842b0896156c058803b1f1e1384013803d005a022c3bf8ef30a2611841db800f1c5d00f62158c5b00ba00f477a402789c2001c215844b0ab602c4013802d011620843bf86b91de6144c2308a5700a209046ec402798b6321401a80f8803b010c00383eb0856430c70f4017800e005c0a38fbb003a005c0038043011e011c0134017803a015c713800700863e3c02f80ad1b6600ec00b8c85025635ca00bc00700863e3c02f8db307d6281405680610e32018c40c910f08e61184215861700ca005c0958d6e80cb))) (q (q (ReplayFast.packedGroup 3 0x36cc00d800918e2108c6b68005008600ac27480090302281400385e90006175463a8017073a43cc0118c728007000c004cd6d09d2060400280430056281400d80070bd22804038878d003a00246ed8deb21e60242004c00f000d00060218005015e379400380010baa00ac02180050bd218c400986f9001a08d461880ad0011004e00380010baa004c1ce802b000a35b421180151cf2009c38c8022804f010c015857700260014056801f190a04747084015800e43cc00a4001800237a411180068027006c013802b0086001400385e9140a37348798012804f00ac0218005140a006c0d480070bd2024400280430056) (ReplayFast.packedGroup 2 0x15ac87980031b8201ec00687870b7a1bdc3f7800b0a9e123c1e28e6c800743cc0568c928003389c00280011fca00aa000c005008600ac5028e01004200ac02180050006007c000857b013a02bc05680070012047400880248013010c0158001000a000c0038235013a08e481480491c79000e0028043015a)) (q (ReplayFast.packedGroup 1 0x40518ce30442379402180a9000334c400c8e1f000a00040218a051c01000601080070472001c01091a10002001c02184290042007431885d509de) (ReplayFast.packedGroup 0 0x86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28633 : (runProg 6 (evenMask 217) (s28633,get4 s28633 0) p28633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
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
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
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
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h38 h52 h72 h80 h85 h86 h102 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6333 u16 16) u52 52) u80 80) u116 116)
  have u89 := (R (R (R (R Z6334 u16 16) u52 52) u80 80) u116 116)
  have u59 := (R (R (R (R Z6335 u16 16) u52 52) u80 80) u116 116)
  have u123 := (R (R (R (R Z6336 u16 16) u52 52) u80 80) u116 116)
  have u21 := (R (R (R (R (R Z7419 u16 16) u52 52) u80 80) u85 85) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1018,Z4562,Z1018,Z1018⟩,⟨(R u101 Z1896 101),Z5735,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R (R Z7449 u16 16) u52 52) u80 80) u116 116),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z191,Z3879,Z191,Z191⟩,⟨(R u22 Z1216 22),Z4688,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u108 Z2157 108),(R (R Z6790 u16 16) u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2981 121),(R (R Z7744 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4188,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5135,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2325,(R (R Z6997 u52 52) u116 116),Z2325,Z2325⟩,Z3245⟩,⟨⟨Z739,Z4430,Z739,Z739⟩,⟨(R Z1630 u16 16),Z5360,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2488,Z7242,Z2488,Z2488⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 (R u21 Z1098 21) 22),Z4592,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u37 Z1972 37),(R Z5811 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2852,(R (R Z7476 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z382 72),Z4080,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1351,Z4722,Z1351,Z1351⟩,⟨(R u108 Z2205 108),Z6857,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3118 57),Z7807,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4238 u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1512,(R Z5174 u120 120),Z1512,Z1512⟩,⟨Z2374,(R (R Z7038 u16 16) u80 80),Z2374,Z2374⟩,Z3269⟩,⟨⟨(R u65 Z859 65),Z4462,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5402,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2567 u52 52),(R (R Z7289 u52 52) u116 116),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1114 22),Z4624,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z5869 u120 120),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2915 57),Z7525,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4116,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1390 91),Z5070,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2261 108),Z6906,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3180⟩,⟨⟨Z668,Z4276,Z668,Z668⟩,⟨Z1545,Z5196,Z1545,Z1545⟩,⟨Z2411,(R (R Z7124 u52 52) u116 116),Z2411,Z2411⟩,Z3291⟩,⟨⟨(R Z931 u86 86),(R Z4498 u120 120),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1765,Z5558,Z1765,Z1765⟩,⟨(R (R Z2619 u52 52) u59 59),Z7365,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,Z4656,Z1184,Z1184⟩,⟨Z2117,Z6756,Z2117,Z2117⟩,⟨(R u57 Z2949 57),(R (R Z7674 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z488,Z4152,Z488,Z488⟩,⟨(R u91 Z1424 91),Z5107,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2278 37),(R (R Z6941 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3200⟩,⟨⟨Z704,Z4384,Z704,Z704⟩,⟨(R u27 Z1572 27),Z5283,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2443,(R (R Z7191 u16 16) u80 80),Z2443,Z2443⟩,Z3317⟩,⟨⟨(R u91 Z979 91),Z4530,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5676 u120 120),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u101 Z2732 101),(R (R Z7428 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3713,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1029,Z4570,Z1029,Z1029⟩,⟨(R u101 Z1901 101),Z5751,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2813,(R (R Z7455 u16 16) u80 80),Z2813,Z2813⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨(R u72 Z1235 72),(R Z4696 u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2161,Z6796,Z2161,Z2161⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R Z7759 u52 52) u116 116),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z554 91),Z4204,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,Z5154,Z1500,Z1500⟩,⟨Z2341,(R (R Z7005 u52 52) u116 116),Z2341,Z2341⟩,Z3252⟩,⟨⟨Z764,Z4438,Z764,Z764⟩,⟨Z1643,Z5380,Z1643,Z1643⟩,⟨(R u121 Z2516 121),Z7256,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z4600,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u101 Z1986 101),Z5815,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2856 u120 120),(R (R Z7480 u16 16) u80 80),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u72 Z389 72),Z4088,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1355 u89 89),Z4730,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2222 u123 123),(R (R Z6870 u52 52) u116 116),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z3138 121),(R (R Z7837 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z621,Z4246,Z621,Z621⟩,⟨(R u22 Z1517 22),(R Z5179 u120 120),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2380 u102 102),(R (R Z7072 u16 16) u80 80),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3273⟩,⟨⟨Z883,Z4470,Z883,Z883⟩,⟨Z1712,Z5416,Z1712,Z1712⟩,⟨Z2584,(R (R Z7296 u16 16) u80 80),Z2584,Z2584⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1152 21),Z4632,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u72 Z2055 72),Z6714,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 Z2926 57),(R (R Z7542 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4124,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1396 27),Z5078,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2265 108),Z6916,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3184⟩,⟨⟨Z676,Z4286,Z676,Z676⟩,⟨(R Z1551 u86 86),Z5206,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2420,(R (R Z7159 u52 52) u116 116),Z2420,Z2420⟩,Z3297⟩,⟨⟨(R Z935 u86 86),Z4506,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1801,Z5575,Z1801,Z1801⟩,⟨(R (R Z2641 u116 116) u123 123),Z7396,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1196 u85 85),Z4664,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2137,Z6769,Z2137,Z2137⟩,⟨(R u57 Z2953 57),(R (R Z7684 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z501,Z4162,Z501,Z501⟩,⟨(R u91 Z1428 91),Z5113,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2291 37),Z6947,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3204⟩,⟨⟨Z714,Z4398,Z714,Z714⟩,⟨(R u91 Z1586 91),(R Z5307 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z7196 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3333⟩,⟨⟨Z989,(R Z4538 u120 120),Z989,Z989⟩,⟨(R u108 Z1853 108),Z5690,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,(R (R Z7432 u16 16) u80 80),Z2753,Z2753⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1038 u116 116),Z4578,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1958,Z5778,Z1958,Z1958⟩,⟨Z2827,(R (R Z7460 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4050,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1319,Z4704,Z1319,Z1319⟩,⟨Z2181,(R (R Z6825 u52 52) u116 116),Z2181,Z2181⟩,⟨(R u108 Z3094 108),(R (R Z7765 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z565,Z4216,Z565,Z565⟩,⟨Z1504,(R Z5161 u120 120),Z1504,Z1504⟩,⟨(R Z2350 u38 38),Z7024,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z771 u80 80),Z4446,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1653 u80 80),Z5385,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2532 121),(R (R Z7268 u52 52) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1106 22),(R Z4608 u120 120),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u101 Z1996 101),Z5841,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2863,(R (R (R (R Z7484 u16 16) u52 52) u80 80) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u72 Z398 72),Z4098,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u27 Z1363 27),(R Z5038 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2253 108),(R (R Z6879 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3149 121),(R (R Z7844 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4252,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1527,Z5185,Z1527,Z1527⟩,⟨Z2389,(R (R (R (R Z7078 u16 16) u52 52) u80 80) u116 116),Z2389,Z2389⟩,Z3277⟩,⟨⟨(R u22 Z901 22),Z4478,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z1735 u38 38),Z5526,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2588 u116 116),(R (R Z7302 u16 16) u80 80),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1164 21),Z4640,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u57 Z2076 57),Z6730,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2933 121),(R (R Z7561 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,⟨(R u27 Z1400 27),Z5083,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2269 108),Z6931,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3192⟩,⟨⟨Z680,Z4302,Z680,Z680⟩,⟨(R u27 Z1558 27),(R Z5231 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2430,Z7176,Z2430,Z2430⟩,Z3306⟩,⟨⟨(R u27 Z945 27),Z4514,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1814,Z5586,Z1814,Z1814⟩,⟨(R Z2646 u123 123),(R (R Z7405 u16 16) u80 80),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3593⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3866,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1201,Z4672,Z1201,Z1201⟩,⟨(R u108 Z2144 108),(R (R Z6781 u16 16) u80 80),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2973 121),(R (R Z7719 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z508,Z4170,Z508,Z508⟩,⟨Z1447,Z5117,Z1447,Z1447⟩,⟨(R u101 Z2307 101),(R (R Z6955 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3208⟩,⟨⟨(R Z718 u80 80),Z4410,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1596 91),Z5331,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2466 108),(R (R Z7200 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3351⟩,⟨⟨Z1003,Z4546,Z1003,Z1003⟩,⟨(R u108 Z1862 108),(R Z5702 u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u22 Z2768 22),(R (R Z7439 u16 16) u80 80),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 (R u21 Z1051 21) 22),Z4586,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R u37 Z1962 37),Z5796,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2843,(R (R Z7466 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z334 72),Z4070,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1331 u25 25),(R Z4714 u120 120),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2198 108),Z6843,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3106 57),(R (R Z7791 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4226,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u22 Z1508 22),Z5165,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2355 u38 38),Z7030,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3265⟩,⟨⟨(R Z775 u80 80),(R Z4454 u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1657 u80 80),Z5389,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2558,Z7282,Z2558,Z2558⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1110 22),Z4616,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u101 Z2000 101),Z5851,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2875,Z7506,Z2875,Z2875⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R Z4108 u120 120),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u91 Z1380 91),Z5064,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2257 108),Z6895,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3172,(R (R Z7850 u52 52) u116 116),Z3172,Z3172⟩⟩,⟨⟨Z657,Z4266,Z657,Z657⟩,⟨Z1533,Z5190,Z1533,Z1533⟩,⟨Z2403,Z7089,Z2403,Z2403⟩,Z3281⟩,⟨⟨Z924,Z4488,Z924,Z924⟩,⟨(R Z1760 u102 102),Z5549,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2592,(R (R Z7349 u52 52) u116 116),Z2592,Z2592⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3837,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,Z4648,Z1180,Z1180⟩,⟨(R u121 Z2102 121),Z6748,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7640,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z475,Z4144,Z475,Z475⟩,⟨(R u27 Z1404 27),Z5087,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2273 108),(R (R Z6936 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3196⟩,⟨⟨Z690,Z4310,Z690,Z690⟩,⟨(R u27 Z1565 27),Z5274,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2434,Z7185,Z2434,Z2434⟩,Z3313⟩,⟨⟨(R u91 Z970 91),Z4522,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1819,Z5616,Z1819,Z1819⟩,⟨(R u37 Z2712 37),(R (R Z7410 u16 16) u80 80),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3615⟩⟩,⟨⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z1208,(R Z4680 u120 120),Z1208,Z1208⟩,⟨Z2152,(R (R Z6785 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u121 Z2977 121),(R (R Z7729 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z512,Z4180,Z512,Z512⟩,⟨Z1476,Z5129,Z1476,Z1476⟩,⟨(R u101 Z2316 101),(R (R Z6978 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3219⟩,⟨⟨Z722,Z4418,Z722,Z722⟩,⟨Z1621,Z5354,Z1621,Z1621⟩,⟨(R u108 Z2473 108),(R (R Z7211 u52 52) u116 116),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3372⟩,⟨⟨(R Z1013 u52 52),Z4554,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1885 37),Z5706,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7444 u16 16) u80 80),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1021,Z4564,Z1021,Z1021⟩,⟨(R u101 Z1897 101),Z5737,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2806,(R (R Z7450 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3880,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1219,Z4690,Z1219,Z1219⟩,⟨(R u108 Z2158 108),(R (R Z6791 u16 16) u80 80),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2982 121),Z7747,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4190,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1496 u89 89),Z5136,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2329,Z6998,Z2329,Z2329⟩,Z3246⟩,⟨⟨(R Z747 u16 16),Z4432,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1632 u16 16),Z5361,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u57 Z2490 57),(R (R Z7244 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 (R u21 Z1099 21) 22),Z4594,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u37 Z1973 37),(R Z5812 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2853 u120 120),(R (R Z7477 u16 16) u80 80),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u72 Z383 72),Z4082,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1352,Z4724,Z1352,Z1352⟩,⟨Z2207,Z6858,Z2207,Z2207⟩,⟨(R u121 Z3132 121),(R (R Z7812 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4240 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1513,Z5175,Z1513,Z1513⟩,⟨(R Z2376 u102 102),(R (R Z7049 u52 52) u116 116),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3270⟩,⟨⟨(R u65 Z866 65),Z4464,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5406,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2573,Z7291,Z2573,Z2573⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1115 22),Z4626,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5870 u120 120),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2917 57),(R (R Z7527 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4118,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5072,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2262 108),Z6911,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3181⟩,⟨⟨Z669,Z4278,Z669,Z669⟩,⟨(R Z1547 u86 86),Z5197,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2414,Z7129,Z2414,Z2414⟩,Z3293⟩,⟨⟨(R Z932 u86 86),(R Z4500 u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1773,Z5566,Z1773,Z1773⟩,⟨Z2632,(R (R Z7366 u52 52) u116 116),Z2632,Z2632⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R Z4658 u120 120),Z1193,Z1193⟩,⟨Z2122,Z6758,Z2122,Z2122⟩,⟨(R u57 Z2950 57),(R (R Z7678 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z491,Z4154,Z491,Z491⟩,⟨(R u91 Z1425 91),Z5108,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2281 37),(R (R (R (R Z6942 u16 16) u52 52) u80 80) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3201⟩,⟨⟨Z705,Z4386,Z705,Z705⟩,⟨(R u91 Z1580 91),(R Z5294 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2449,(R (R Z7192 u16 16) u80 80),Z2449,Z2449⟩,Z3319⟩,⟨⟨(R u91 Z980 91),Z4532,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1846 108),Z5677,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2734 101),(R (R Z7429 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,Z4572,Z1032,Z1032⟩,⟨(R u101 Z1902 101),Z5760,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2815,(R (R Z7456 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3884,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u72 Z1244 72),Z4698,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2163,Z6800,Z2163,Z2163⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),Z7762,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z555 91),Z4206,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1501,Z5156,Z1501,Z1501⟩,⟨Z2342,(R (R Z7012 u52 52) u116 116),Z2342,Z2342⟩,Z3257⟩,⟨⟨Z765,Z4440,Z765,Z765⟩,⟨Z1645,Z5381,Z1645,Z1645⟩,⟨(R u121 Z2523 121),(R (R Z7261 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3388⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨(R u22 (R u21 Z1103 21) 22),Z4602,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u101 Z1987 101),Z5816,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2857 u120 120),(R (R Z7481 u16 16) u80 80),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u72 Z391 72),Z4090,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1356 u89 89),Z4732,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2250 108),Z6873,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3142 121),(R (R Z7838 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4248,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u22 Z1518 22),Z5180,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2381 u102 102),(R (R Z7073 u16 16) u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3274⟩,⟨⟨(R u22 Z894 22),Z4472,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1726,Z5417,Z1726,Z1726⟩,⟨Z2585,(R (R Z7297 u16 16) u80 80),Z2585,Z2585⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1158,(R Z4634 u120 120),Z1158,Z1158⟩,⟨(R (R Z2058 u102 102) u120 120),(R (R Z6716 u16 16) u80 80),(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7553 u52 52) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u65 Z447 65),Z4126,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1397 27),Z5079,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2266 108),(R (R Z6917 u16 16) u80 80),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3186⟩,⟨⟨Z677,Z4292,Z677,Z677⟩,⟨(R Z1552 u86 86),Z5223,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2424,Z7165,Z2424,Z2424⟩,Z3300⟩,⟨⟨Z936,Z4508,Z936,Z936⟩,⟨Z1808,Z5576,Z1808,Z1808⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7400 u16 16) u80 80),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3579⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R Z1197 u85 85),Z4666,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2138 u44 44),Z6774,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2954 57),(R (R Z7693 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z504,Z4164,Z504,Z504⟩,⟨(R u91 Z1429 91),Z5114,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2294 37),Z6948,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3205⟩,⟨⟨Z715,Z4400,Z715,Z715⟩,⟨(R u91 Z1590 91),(R Z5308 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2462 108),(R (R Z7197 u16 16) u80 80),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3337⟩,⟨⟨Z992,(R Z4540 u120 120),Z992,Z992⟩,⟨(R u108 Z1855 108),Z5696,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2758,(R (R Z7434 u16 16) u80 80),Z2758,Z2758⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u116 116),Z4580,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1959 37),(R Z5785 u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2829,(R (R Z7462 u16 16) u80 80),Z2829,Z2829⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4052,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1324,Z4708,Z1324,Z1324⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6835 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u108 Z3097 108),(R (R Z7772 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z579,Z4218,Z579,Z579⟩,⟨(R u22 Z1505 22),Z5162,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2351 u38 38),Z7025,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3262 u123 123)⟩,⟨⟨(R Z772 u80 80),Z4448,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1654,(R Z5386 u120 120),Z1654,Z1654⟩,⟨Z2537,Z7271,Z2537,Z2537⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1107 22),Z4610,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u101 Z1997 101),(R Z5847 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2867,(R (R (R (R Z7485 u16 16) u52 52) u80 80) u116 116),Z2867,Z2867⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4100,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u27 Z1365 27),Z5059,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2254 108),(R (R Z6880 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3150 121),(R (R Z7845 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z647,Z4258,Z647,Z647⟩,⟨Z1529,(R Z5187 u120 120),Z1529,Z1529⟩,⟨Z2392,(R (R Z7080 u16 16) u80 80),Z2392,Z2392⟩,Z3278⟩,⟨⟨Z911,Z4480,Z911,Z911⟩,⟨Z1736,(R Z5528 u120 120),Z1736,Z1736⟩,⟨(R Z2589 u116 116),(R (R (R (R Z7303 u16 16) u52 52) u80 80) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,Z4642,Z1167,Z1167⟩,⟨(R u121 Z2093 121),Z6731,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),(R (R Z7563 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z463,Z4138,Z463,Z463⟩,⟨(R u27 Z1401 27),(R Z5084 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2270 108),(R (R Z6932 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3193⟩,⟨⟨Z681,Z4304,Z681,Z681⟩,⟨(R u27 Z1559 27),Z5233,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2431,Z7177,Z2431,Z2431⟩,Z3309⟩,⟨⟨(R u27 Z954 27),Z4516,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1815,Z5587,Z1815,Z1815⟩,⟨Z2700,(R (R Z7406 u16 16) u80 80),Z2700,Z2700⟩,Z3596⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3868,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u22 Z1202 22),Z4674,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u108 Z2145 108),(R (R Z6782 u16 16) u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2974 121),(R (R Z7723 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z509,(R Z4174 u120 120),Z509,Z509⟩,⟨(R u21 Z1455 21),Z5118,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2310 101),Z6956,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3209⟩,⟨⟨(R Z719 u80 80),Z4412,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1597 91),Z5338,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2467 108),(R (R Z7201 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3352⟩,⟨⟨Z1010,Z4548,Z1010,Z1010⟩,⟨(R Z1867 u116 116),(R Z5703 u120 120),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u22 Z2771 22),(R (R (R (R Z7440 u16 16) u52 52) u80 80) u116 116),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3743,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4587,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1969 37),(R Z5798 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2847,(R (R Z7467 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z335 72),Z4072,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1344,(R Z4716 u120 120),Z1344,Z1344⟩,⟨(R u108 Z2200 108),(R (R Z6844 u52 52) u116 116),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z3110 57),(R (R Z7792 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4228,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u22 Z1509 22),(R Z5168 u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2365,(R (R Z7031 u52 52) u116 116),Z2365,Z2365⟩,Z3266⟩,⟨⟨Z776,(R Z4456 u120 120),Z776,Z776⟩,⟨(R Z1658 u80 80),Z5397,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2560,(R (R Z7283 u52 52) u116 116),Z2560,Z2560⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1111 22),Z4618,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2011,Z5861,Z2011,Z2011⟩,⟨Z2879,Z7509,Z2879,Z2879⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4110,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u91 Z1381 91),Z5065,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2258 108),Z6901,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3174⟩,⟨⟨Z660,Z4270,Z660,Z660⟩,⟨Z1538,Z5191,Z1538,Z1538⟩,⟨Z2404,Z7112,Z2404,Z2404⟩,Z3282⟩,⟨⟨Z925,Z4490,Z925,Z925⟩,⟨(R Z1761 u102 102),Z5550,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2593 u116 116),Z7354,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3839,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,Z4650,Z1181,Z1181⟩,⟨(R u121 Z2106 121),(R (R Z6749 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2946,(R (R Z7648 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z478,Z4146,Z478,Z478⟩,⟨(R u91 Z1421 91),Z5103,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2274 108),(R (R Z6937 u16 16) u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3197⟩,⟨⟨Z691,Z4312,Z691,Z691⟩,⟨(R u27 Z1566 27),Z5276,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2435,Z7187,Z2435,Z2435⟩,(R Z3314 u120 120)⟩,⟨⟨(R u91 Z971 91),Z4524,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1822,(R Z5634 u120 120),Z1822,Z1822⟩,⟨(R u37 Z2714 37),(R (R Z7424 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3616⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3876,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1210,Z4682,Z1210,Z1210⟩,⟨(R u108 Z2154 108),(R (R Z6787 u16 16) u80 80),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2978 121),Z7731,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4182,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1477,Z5131,Z1477,Z1477⟩,⟨(R u101 Z2317 101),Z6979,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3233 u59 59)⟩,⟨⟨(R Z723 u80 80),Z4424,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1627 u16 16),Z5356,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2475,Z7212,Z2475,Z2475⟩,Z3373⟩,⟨⟨(R Z1014 u52 52),Z4556,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5707,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z7445 u16 16) u80 80),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1026,Z4566,Z1026,Z1026⟩,⟨(R u101 Z1898 101),(R Z5747 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2810,(R (R Z7451 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3881,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1232,Z4692,Z1232,Z1232⟩,⟨(R u108 Z2159 108),(R (R Z6792 u16 16) u80 80),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3052,(R (R Z7755 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z548 91),Z4198,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5137,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2330,Z7000,Z2330,Z2330⟩,Z3247⟩,⟨⟨Z761,Z4434,Z761,Z761⟩,⟨Z1634,Z5366,Z1634,Z1634⟩,⟨(R u57 Z2493 57),Z7249,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z4596,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u37 Z1974 37),(R Z5813 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2854 u120 120),(R (R Z7478 u16 16) u80 80),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u72 Z385 72),Z4084,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1353,Z4726,Z1353,Z1353⟩,⟨Z2211,(R (R Z6859 u52 52) u116 116),Z2211,Z2211⟩,⟨(R u121 Z3136 121),(R (R Z7813 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4242,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u22 Z1514 22),Z5176,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2377 u102 102),(R (R Z7070 u16 16) u80 80),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3271⟩,⟨⟨(R u65 Z872 65),Z4466,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5410,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2574,(R (R Z7293 u16 16) u80 80),Z2574,Z2574⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3792,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z4628,Z1148,Z1148⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z5871 u120 120),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2923 57),(R (R Z7535 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,Z5074,Z1394,Z1394⟩,⟨(R u108 Z2263 108),Z6912,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3182⟩,⟨⟨Z670,Z4280,Z670,Z670⟩,⟨(R Z1548 u86 86),(R Z5204 u120 120),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2416,(R (R Z7133 u52 52) u116 116),Z2416,Z2416⟩,Z3294⟩,⟨⟨Z933,Z4502,Z933,Z933⟩,⟨Z1787,Z5569,Z1787,Z1787⟩,⟨Z2636,(R (R Z7384 u52 52) u116 116),Z2636,Z2636⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1194,(R Z4660 u120 120),Z1194,Z1194⟩,⟨Z2134,Z6759,Z2134,Z2134⟩,⟨(R u57 Z2951 57),(R (R Z7682 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,⟨(R u91 Z1426 91),(R Z5111 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2284 37),(R (R Z6943 u16 16) u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3202⟩,⟨⟨Z706,Z4388,Z706,Z706⟩,⟨(R u91 Z1584 91),Z5300,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7193 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3321⟩,⟨⟨(R u91 Z982 91),Z4534,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1848,Z5678,Z1848,Z1848⟩,⟨(R u101 Z2738 101),(R (R (R (R Z7430 u16 16) u52 52) u80 80) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1036,(R Z4574 u120 120),Z1036,Z1036⟩,⟨(R u101 Z1903 101),Z5767,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2819,(R (R (R (R Z7457 u16 16) u52 52) u80 80) u116 116),Z2819,Z2819⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3885,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1249 u86 86) u120 120),Z4700,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2168,(R (R Z6802 u52 52) u116 116),Z2168,Z2168⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z7763 u52 52) u116 116),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z557 91),Z4210,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u22 Z1502 22),Z5158,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2345,Z7015,Z2345,Z2345⟩,(R Z3258 u123 123)⟩,⟨⟨Z768,Z4442,Z768,Z768⟩,⟨Z1647,Z5383,Z1647,Z1647⟩,⟨(R u121 Z2525 121),Z7263,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z4604,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u101 Z1988 101),(R Z5819 u120 120),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2858,(R (R Z7482 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨(R u72 Z392 72),Z4094,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1357 u89 89),Z4988,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u108 Z2251 108),(R (R Z6874 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3143 121),(R (R Z7839 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4250,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1519,Z5181,Z1519,Z1519⟩,⟨Z2382,(R (R Z7074 u16 16) u80 80),Z2382,Z2382⟩,Z3275⟩,⟨⟨(R u22 Z896 22),Z4474,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R Z1733 u38 38),Z5522,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2586,(R (R Z7299 u16 16) u80 80),Z2586,Z2586⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1160 21),(R Z4636 u120 120),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u57 Z2067 57),Z6726,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),Z7554,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1398 27),Z5080,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2267 108),Z6921,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3187⟩,⟨⟨Z678,(R Z4298 u120 120),Z678,Z678⟩,⟨Z1553,Z5224,Z1553,Z1553⟩,⟨Z2427,(R (R Z7167 u52 52) u116 116),Z2427,Z2427⟩,Z3302⟩,⟨⟨(R u27 Z938 27),Z4510,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1812,Z5579,Z1812,Z1812⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7401 u16 16) u80 80),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3589⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R Z1198 u85 85),Z4668,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2140 u44 44),(R (R Z6775 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2955 57),(R (R Z7701 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z506,Z4166,Z506,Z506⟩,⟨(R u91 Z1430 91),Z5115,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2296 37),Z6949,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3206⟩,⟨⟨Z716,(R Z4406 u120 120),Z716,Z716⟩,⟨(R u91 Z1591 91),Z5310,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2463,(R (R (R (R Z7198 u16 16) u52 52) u80 80) u116 116),Z2463,Z2463⟩,Z3339⟩,⟨⟨Z995,Z4542,Z995,Z995⟩,⟨Z1857,Z5699,Z1857,Z1857⟩,⟨Z2764,(R (R Z7435 u16 16) u80 80),Z2764,Z2764⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u116 116),Z4582,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1960 37),Z5787,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2830,(R (R (R (R Z7464 u16 16) u52 52) u80 80) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4058,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1329 u25 25),(R Z4710 u120 120),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6840,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7783 u52 52) u116 116),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4222,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1506,Z5163,Z1506,Z1506⟩,⟨(R Z2353 u38 38),Z7026,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z773 u80 80),Z4450,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1655 u80 80),Z5387,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2541,(R (R Z7279 u52 52) u116 116),Z2541,Z2541⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1108 22),Z4612,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u101 Z1998 101),(R Z5848 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2869,(R (R Z7487 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4102,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5061,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2255 108),Z6884,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3155,Z7846,Z3155,Z3155⟩⟩,⟨⟨Z651,Z4262,Z651,Z651⟩,⟨Z1530,(R Z5188 u120 120),Z1530,Z1530⟩,⟨Z2395,(R (R Z7081 u16 16) u80 80),Z2395,Z2395⟩,Z3279⟩,⟨⟨Z913,Z4482,Z913,Z913⟩,⟨(R Z1737 u38 38),Z5529,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2590 u116 116),(R (R Z7304 u16 16) u80 80),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3833,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1168,Z4644,Z1168,Z1168⟩,⟨(R u121 Z2096 121),Z6738,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),Z7565,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z471,Z4140,Z471,Z471⟩,⟨(R u27 Z1402 27),Z5085,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2271 108),(R (R Z6934 u16 16) u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3194⟩,⟨⟨Z688,Z4306,Z688,Z688⟩,⟨(R u27 Z1560 27),Z5255,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2432,Z7182,Z2432,Z2432⟩,(R Z3311 u120 120)⟩,⟨⟨(R u91 Z964 91),Z4518,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1817,(R Z5594 u120 120),Z1817,Z1817⟩,⟨(R u37 Z2703 37),(R (R (R (R Z7407 u16 16) u52 52) u80 80) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3613⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,⟨(R u22 Z1205 22),Z4676,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u108 Z2147 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2975 121),(R (R Z7727 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z510,(R Z4176 u120 120),Z510,Z510⟩,⟨(R u21 Z1467 21),Z5125,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2311 101),Z6958,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3210⟩,⟨⟨(R Z720 u80 80),Z4414,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1598 91),Z5345,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2469,Z7204,Z2469,Z2469⟩,Z3353⟩,⟨⟨(R Z1011 u52 52),Z4550,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1878 37),(R Z5704 u120 120),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2774 u38 38),(R (R Z7441 u16 16) u80 80),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3745,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 (R u21 Z1096 21) 22),Z4588,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u37 Z1970 37),Z5805,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2849,(R (R Z7474 u16 16) u80 80),Z2849,Z2849⟩⟩,⟨⟨Z352,Z4074,Z352,Z352⟩,⟨Z1347,(R Z4718 u120 120),Z1347,Z1347⟩,⟨(R u108 Z2201 108),(R (R Z6852 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3112 57),Z7803,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4230,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1510,Z5171,Z1510,Z1510⟩,⟨Z2367,(R (R Z7033 u52 52) u116 116),Z2367,Z2367⟩,Z3267⟩,⟨⟨Z830,Z4458,Z830,Z830⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5399 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2562 u52 52),(R (R Z7287 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1112 22),Z4620,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2028,Z5866,Z2028,Z2028⟩,⟨(R Z2881 u52 52),Z7513,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4112,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u91 Z1387 91),Z5066,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2259 108),(R (R Z6902 u16 16) u80 80),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3178⟩,⟨⟨Z665,Z4272,Z665,Z665⟩,⟨Z1539,Z5192,Z1539,Z1539⟩,⟨Z2406,(R (R Z7114 u52 52) u116 116),Z2406,Z2406⟩,Z3283⟩,⟨⟨Z929,Z4492,Z929,Z929⟩,⟨Z1762,Z5556,Z1762,Z1762⟩,⟨Z2594,Z7357,Z2594,Z2594⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3840,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1182,Z4652,Z1182,Z1182⟩,⟨(R u121 Z2109 121),Z6750,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2947 57),(R (R Z7656 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,Z4148,Z483,Z483⟩,⟨(R u91 Z1422 91),Z5105,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2275 108),(R (R Z6938 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3198⟩,⟨⟨Z702,Z4370,Z702,Z702⟩,⟨(R u27 Z1570 27),(R Z5281 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2437,(R (R Z7188 u16 16) u80 80),Z2437,Z2437⟩,(R Z3315 u120 120)⟩,⟨⟨(R u91 Z973 91),Z4526,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1825,Z5670,Z1825,Z1825⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7425 u16 16) u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3619⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3877,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u22 Z1212 22),Z4684,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u108 Z2155 108),(R (R Z6788 u16 16) u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2979 121),(R (R Z7737 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4184,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1483,Z5132,Z1483,Z1483⟩,⟨(R u101 Z2320 101),Z6986,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3234 u59 59)⟩,⟨⟨Z724,Z4426,Z724,Z724⟩,⟨Z1628,Z5357,Z1628,Z1628⟩,⟨(R u108 Z2478 108),Z7232,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3375⟩,⟨⟨(R Z1015 u52 52),Z4558,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1894 101),Z5716,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z7447 u16 16) u80 80),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1027,Z4568,Z1027,Z1027⟩,⟨(R u101 Z1899 101),(R Z5749 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2811,(R (R Z7452 u16 16) u80 80),Z2811,Z2811⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3882,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u72 Z1233 72),(R Z4694 u120 120),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2160,Z6795,Z2160,Z2160⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),Z7758,(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z550 91),Z4202,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5151,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2336,Z7003,Z2336,Z2336⟩,Z3251⟩,⟨⟨Z763,Z4436,Z763,Z763⟩,⟨Z1636,(R Z5369 u120 120),Z1636,Z1636⟩,⟨(R u57 Z2497 57),(R (R Z7253 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z4598,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u101 Z1985 101),Z5814,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2855 u120 120),(R (R (R (R Z7479 u16 16) u52 52) u80 80) u116 116),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u72 Z386 72),Z4086,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1354 u89 89),Z4728,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2214,Z6869,Z2214,Z2214⟩,⟨(R u121 Z3137 121),(R (R Z7814 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z618,Z4244,Z618,Z618⟩,⟨(R u22 Z1515 22),Z5177,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2379 u102 102),(R (R Z7071 u16 16) u80 80),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3272⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4468,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5415,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2577,(R (R Z7295 u16 16) u80 80),Z2577,Z2577⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1151 21),Z4630,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u72 Z2044 72),Z5872,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u57 Z2924 57),Z7540,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4122,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1395 27),Z5076,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2264 108),(R (R Z6913 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3183⟩,⟨⟨Z671,Z4282,Z671,Z671⟩,⟨(R Z1550 u86 86),Z5205,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2418,(R (R Z7141 u52 52) u116 116),Z2418,Z2418⟩,Z3296⟩,⟨⟨(R Z934 u86 86),Z4504,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1788,Z5570,Z1788,Z1788⟩,⟨Z2639,(R (R Z7392 u52 52) u116 116),Z2639,Z2639⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1195 u85 85),Z4662,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2135,(R (R Z6760 u52 52) u116 116),Z2135,Z2135⟩,⟨(R u57 Z2952 57),(R (R Z7683 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z499,Z4158,Z499,Z499⟩,⟨(R u91 Z1427 91),Z5112,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2285 37),(R (R Z6945 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3203⟩,⟨⟨Z707,Z4390,Z707,Z707⟩,⟨(R u91 Z1585 91),Z5305,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7194 u16 16) u80 80),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3331⟩,⟨⟨Z985,Z4536,Z985,Z985⟩,⟨(R u108 Z1849 108),Z5679,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2740 101),(R (R Z7431 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u116 116),(R Z4576 u120 120),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5773,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2824,(R (R Z7459 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨Z1307,Z4702,Z1307,Z1307⟩,⟨Z2170,Z6819,Z2170,Z2170⟩,⟨(R u108 Z3090 108),(R (R Z7764 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z560,Z4214,Z560,Z560⟩,⟨Z1503,Z5159,Z1503,Z1503⟩,⟨Z2348,(R (R Z7023 u52 52) u116 116),Z2348,Z2348⟩,(R Z3259 u123 123)⟩,⟨⟨Z770,Z4444,Z770,Z770⟩,⟨Z1650,Z5384,Z1650,Z1650⟩,⟨(R u121 Z2529 121),Z7267,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 (R u21 Z1105 21) 22),(R Z4606 u120 120),(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u101 Z1995 101),Z5840,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2862,(R (R (R (R Z7483 u16 16) u52 52) u80 80) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u72 Z395 72),Z4096,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R Z1358 u89 89),Z5020,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u108 Z2252 108),Z6877,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3144 121),(R (R Z7843 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4251,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u22 Z1520 22),Z5184,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2388,(R (R Z7076 u16 16) u80 80),Z2388,Z2388⟩,Z3276⟩,⟨⟨Z898,Z4476,Z898,Z898⟩,⟨(R Z1734 u38 38),Z5525,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2587,(R (R Z7301 u16 16) u80 80),Z2587,Z2587⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1162 21),Z4638,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u57 Z2070 57),(R (R Z6727 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2932 121),Z7556,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z455 u89 89),Z4134,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1399 27),Z5081,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2268 108),Z6926,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3188⟩,⟨⟨Z679,(R Z4300 u120 120),Z679,Z679⟩,⟨(R u27 Z1554 27),Z5229,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,(R (R Z7173 u16 16) u80 80),Z2429,Z2429⟩,Z3303⟩,⟨⟨(R u27 Z941 27),Z4512,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1813,Z5584,Z1813,Z1813⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7403 u16 16) u80 80),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3591⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3864,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1200 u85 85),Z4670,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2141 u44 44),(R (R Z6779 u16 16) u80 80),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2956 57),(R (R Z7708 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z507,Z4168,Z507,Z507⟩,⟨Z1446,Z5116,Z1446,Z1446⟩,⟨(R u101 Z2304 101),Z6953,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3207⟩,⟨⟨Z717,(R Z4408 u120 120),Z717,Z717⟩,⟨(R u91 Z1592 91),Z5312,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2464,(R (R Z7199 u16 16) u80 80),Z2464,Z2464⟩,Z3341⟩,⟨⟨Z1001,Z4544,Z1001,Z1001⟩,⟨(R u108 Z1859 108),Z5700,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u22 Z2766 22),(R (R Z7438 u16 16) u80 80),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z4584,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u37 Z1961 37),Z5788,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2831,(R (R Z7465 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z331 72),Z4060,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1330 u25 25),(R Z4712 u120 120),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u108 Z2197 108),Z6842,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3105,(R (R Z7787 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R Z589 u44 44),Z4224,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1507,Z5164,Z1507,Z1507⟩,⟨(R Z2354 u38 38),(R (R Z7027 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3264⟩,⟨⟨(R Z774 u80 80),Z4452,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1656 u80 80),Z5388,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2547,Z7280,Z2547,Z2547⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1109 22),Z4614,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u101 Z1999 101),(R Z5849 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2873,(R (R Z7488 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u72 Z402 72),(R Z4106 u120 120),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u91 Z1379 91),Z5062,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2256 108),(R (R Z6886 u16 16) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3158,(R (R Z7849 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z656,Z4264,Z656,Z656⟩,⟨Z1532,(R Z5189 u120 120),Z1532,Z1532⟩,⟨Z2401,Z7084,Z2401,Z2401⟩,Z3280⟩,⟨⟨Z918,Z4486,Z918,Z918⟩,⟨(R Z1759 u102 102),Z5530,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2591 u116 116),(R (R Z7339 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3835,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1173,Z4646,Z1173,Z1173⟩,⟨(R u121 Z2100 121),(R (R Z6744 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2942 121),(R (R Z7639 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z472,Z4142,Z472,Z472⟩,⟨(R u27 Z1403 27),Z5086,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2272 108),(R (R Z6935 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3195⟩,⟨⟨Z689,Z4308,Z689,Z689⟩,⟨(R u27 Z1564 27),(R Z5264 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2433,(R (R Z7184 u52 52) u116 116),Z2433,Z2433⟩,(R Z3312 u120 120)⟩,⟨⟨(R u91 Z967 91),Z4520,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7408 u16 16) u80 80),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3614⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3874,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1206,(R Z4678 u120 120),Z1206,Z1206⟩,⟨Z2148,(R (R Z6784 u16 16) u80 80),Z2148,Z2148⟩,⟨(R u121 Z2976 121),(R (R Z7728 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z511,Z4178,Z511,Z511⟩,⟨(R Z1470 u25 25),Z5127,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u101 Z2313 101),Z6976,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3211⟩,⟨⟨(R Z721 u80 80),Z4416,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,Z5353,Z1606,Z1606⟩,⟨(R u108 Z2472 108),Z7209,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3359⟩,⟨⟨(R Z1012 u52 52),Z4552,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 Z1879 37),Z5705,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2784,(R (R Z7442 u16 16) u80 80),Z2784,Z2784⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3746,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 (R u21 Z1097 21) 22),Z4590,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u37 Z1971 37),Z5808,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2850,(R (R (R (R Z7475 u16 16) u52 52) u80 80) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z380 72),Z4078,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1350,(R Z4720 u120 120),Z1350,Z1350⟩,⟨(R u108 Z2203 108),Z6854,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3117 57),(R (R Z7804 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4234,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u22 Z1511 22),Z5172,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2371,Z7035,Z2371,Z2371⟩,Z3268⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4460,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5401,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2563 u52 52),(R (R Z7288 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1113 22),Z4622,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5868,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2884 u52 52),Z7519,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z406,Z4114,Z406,Z406⟩,⟨(R u91 Z1388 91),(R Z5069 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2260 108),Z6905,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3179⟩,⟨⟨Z666,Z4274,Z666,Z666⟩,⟨Z1542,Z5194,Z1542,Z1542⟩,⟨Z2407,Z7122,Z2407,Z2407⟩,Z3284⟩,⟨⟨(R Z930 u86 86),Z4496,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1763 u102 102),Z5557,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7358 u52 52) u116 116),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3841,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1183,Z4654,Z1183,Z1183⟩,⟨Z2112,Z6754,Z2112,Z2112⟩,⟨(R u57 Z2948 57),(R (R Z7663 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z485,Z4150,Z485,Z485⟩,⟨(R u91 Z1423 91),Z5106,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2276,(R (R Z6940 u16 16) u80 80),Z2276,Z2276⟩,Z3199⟩,⟨⟨Z703,Z4378,Z703,Z703⟩,⟨(R u27 Z1571 27),Z5282,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2438,(R (R Z7190 u16 16) u80 80),Z2438,Z2438⟩,(R Z3316 u120 120)⟩,⟨⟨(R u91 Z977 91),Z4528,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1831,Z5671,Z1831,Z1831⟩,⟨(R u101 Z2729 101),(R (R Z7426 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3620⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3878,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u22 Z1214 22),Z4686,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u108 Z2156 108),(R (R (R (R Z6789 u16 16) u52 52) u80 80) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2980 121),Z7743,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4186,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5134 u120 120),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u101 Z2322 101),(R (R Z6988 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3236 u59 59)⟩,⟨⟨Z737,Z4428,Z737,Z737⟩,⟨(R Z1629 u16 16),(R Z5359 u120 120),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2485 u80 80),(R (R Z7234 u52 52) u116 116),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3376⟩,⟨⟨Z1016,Z4560,Z1016,Z1016⟩,⟨(R u101 Z1895 101),(R Z5734 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7448 u16 16) u80 80),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28633 ok28633)
