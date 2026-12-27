import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s40073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 16040452263) (lf 138550545711156) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 882803942651101196) (lf 1744981) (lf 1744981)) (node (lf 13503584176538181550126) (lf 9445525676248111906828) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 94568470126724) (lf 3441023) (lf 94568470126724) (lf 94568470126724)) (node (lf 8120639513) (lf 864785696924631068) (lf 8120639513) (lf 8120639513)) (node (lf 105181121531399715726983196) (lf 891816092325429308) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 991351) (lf 882790194729222170) (lf 991351) (lf 991351))) (node (node (lf 837756402579759250) (lf 1116985074618228776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114341567) (lf 9371810772940340330536) (lf 17114341567) (lf 17114341567)) (node (lf 15369789603) (lf 129749620490291) (lf 15369789603) (lf 15369789603)) (node (lf 2089087) (lf 9445732861622180626480) (lf 2089087) (lf 2089087))) (node (node (lf 160535408967720) (lf 963886881576763476) (lf 160535408967720) (lf 160535408967720)) (node (lf 8486466154191170060422) (lf 1144039663100477540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 9445525674049088651272) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178765) (lf 8781713136357328388164) (lf 3178765) (lf 3178765)))) (node (node (node (lf 873787397950718084) (lf 3277149) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106114751766697) (lf 16913072252) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641470535) (lf 1044912087350706188) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419363565) (lf 8781532961585907662860) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295441555) (lf 1638595) (lf 14295441555) (lf 14295441555)) (node (lf 105016045559963) (lf 1008916278163537948) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265136760400524181660) (lf 1153057306910392380) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315186360) (lf 1153006175592775706) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361549) (lf 136352529481848) (lf 10537361549) (lf 10537361549)) (node (lf 11806492703664705601584) (lf 131953073684526) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7315693637) (lf 1044956071842349148) (lf 7315693637) (lf 7315693637)) (node (lf 9408965512754617893054) (lf 8707755018878469062716) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503515783) (lf 1135030264486920288) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 1117024663345496150) (lf 876635) (lf 876635)) (node (lf 136904835670185) (lf 8781532959386884407304) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178789) (lf 8781650087062056714310) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 1466515) (lf 17047617662) (lf 1466515) (lf 1466515)) (node (lf 8120885273) (lf 135800021450778) (lf 8120885273) (lf 8120885273)) (node (lf 2056437) (lf 8560280119092047478796) (lf 2056437) (lf 2056437))) (node (node (lf 2080563219) (lf 1008913529116033048) (lf 2080563219) (lf 2080563219)) (node (lf 68723570810909) (lf 810742502201393192) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 1112518863486812228) (lf 140202833862871) (lf 140202833862871)) (node (lf 9372081034554964132026) (lf 8560136023695180660784) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10551960982613777399830) (lf 1144021519816441908) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 16107765932) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 5682227753418909384712) (lf 1892455) (lf 1892455)) (node (lf 141304359002337) (lf 8781650081564498575420) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 128104984289417) (lf 1135043458626453624) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906611405) (lf 129754385539180) (lf 15906611405) (lf 15906611405)) (node (lf 16846266603) (lf 8560280116893024223240) (lf 16846266603) (lf 16846266603)) (node (lf 3375413) (lf 1062977062656868432) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188972293469052934) (lf 3539315) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1466519) (lf 1080981568514342936) (lf 1466519) (lf 1466519)) (node (lf 16846135515) (lf 1112497971423395888) (lf 16846135515) (lf 16846135515)) (node (lf 8121131061) (lf 7305703371390492999706) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253513) (lf 1144021518340046878) (lf 1253513) (lf 1253513)) (node (lf 9298023808194401697948) (lf 6862999535715749363752) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510338129) (lf 1112518863621029958) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719085) (lf 8781541988576371720240) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12953313433) (lf 131954483134528) (lf 12953313433) (lf 12953313433)) (node (lf 8412670172896167502018) (lf 8265006138411358617658) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266394310) (lf 693629114774667272) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9482770506747171569856) (lf 999906875724660804) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 130304812884109) (lf 139648446742556) (lf 130304812884109) (lf 130304812884109)) (node (lf 1958095) (lf 1112497968739041288) (lf 1958095) (lf 1958095)) (node (lf 132507057823917) (lf 693631313797922828) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408193) (lf 8781713150650979549278) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3293515) (lf 548871) (lf 548871)) (node (lf 35737416622121) (lf 16107651130) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852433477) (lf 891789700019830796) (lf 7852433477) (lf 7852433477)) (node (lf 140203907735727) (lf 8117414146134136815628) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918828892453707908) (lf 13087506460) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622837) (lf 7084360458003596869660) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218715) (lf 103362079621180) (lf 139103322218715) (lf 139103322218715)) (node (lf 2040055) (lf 8707745992987516633114) (lf 2040055) (lf 2040055))) (node (node (lf 981886983952621714) (lf 1144021519011135528) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226783) (lf 131954818482216) (lf 12819226783) (lf 12819226783)) (node (lf 8634112179769926238370) (lf 130849266335795) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 115457138711701987074490430) (lf 9445795912016963928112) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1368103) (lf 1135023667417153620) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 139654084493438) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 8117414143935113560072) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293453) (lf 999907975236288582) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 864788446912544936) (lf 126458199326806) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 118211661586583) (lf 1062926485860220940) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363505) (lf 8191246158425383026700) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295441541) (lf 15033983072) (lf 14295441541) (lf 14295441541)) (node (lf 1126003273486450842) (lf 9150593952646429409308) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976408625308) (lf 135802840023108) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389615707) (lf 8781641055673546145818) (lf 8389615707) (lf 8389615707))) (node (node (lf 1548445) (lf 1008913530592428078) (lf 1548445) (lf 1548445)) (node (lf 12953575601) (lf 963869287847215156) (lf 12953575601) (lf 12953575601)) (node (lf 128108474425541) (lf 1071977669606621276) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023841345) (lf 999902477678149692) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 26940786663433) (lf 1117018065000661092) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794253) (lf 1117024664016584800) (lf 1794253) (lf 1794253)) (node (lf 9150666052579047833768) (lf 8191246156226359771144) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326245) (lf 8781713137456840015942) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 16443220149) (lf 774711505085333528) (lf 16443220149) (lf 16443220149)) (node (lf 8120967193) (lf 1112511164086730778) (lf 8120967193) (lf 8120967193)) (node (lf 2056439) (lf 8560289126291302236172) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 878294296783290396) (lf 10671546515) (lf 10671546515)) (node (lf 139100906021037) (lf 1008900885806055464) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699612319) (lf 1153029268759904324) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889492573) (lf 882802289357127728) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12819095707) (lf 131953878130746) (lf 12819095707) (lf 12819095707)) (node (lf 1614019) (lf 1008923975818674262) (lf 1614019) (lf 1614019)) (node (lf 61029808136231) (lf 7305541231908302716936) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358772929) (lf 9445777904215524180028) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1044931881915957384) (lf 92369446043676) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1695823) (lf 1112466082901360648) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 8560289124092278980616) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 1153051255569743952) (lf 3359031) (lf 3359031)))) (node (node (node (lf 756688309476966532) (lf 3424633) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1368215) (lf 1080990364607496216) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 990888683031461936) (lf 14967070875) (lf 14967070875)) (node (lf 7852564533) (lf 8560081968405024210970) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 837761894164414504) (lf 1269787) (lf 1269787)) (node (lf 4362592315) (lf 9297969753449839362088) (lf 4362592315) (lf 4362592315)) (node (lf 8657838173) (lf 1112519963132674118) (lf 8657838173) (lf 8657838173)) (node (lf 141304224653501) (lf 1044931877553176624) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15100780697) (lf 116561655914580) (lf 15100780697) (lf 15100780697)) (node (lf 8412670172895966150788) (lf 1135039059975962682) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 8707556831907562078216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162371) (lf 1153029265336959044) (lf 3162371) (lf 3162371))) (node (node (lf 1062952877965025420) (lf 123156577386536) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 184724396580942) (lf 999897532694511624) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007368016167116) (lf 8707556834106585333772) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 167130062790702) (lf 16107700288) (lf 167130062790702) (lf 167130062790702)) (node (lf 134705007206597) (lf 76973800554508) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203773255855) (lf 8781496932788888633356) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 13825851550) (lf 1597612) (lf 13825851550) (lf 13825851550)) (node (lf 12416524441) (lf 7822257242551085383708) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928845) (lf 999902483382517820) (lf 123709890928845) (lf 123709890928845)) (node (lf 2039929) (lf 8191246166121964421146) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569883) (lf 107215270019136) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738356260913) (lf 9298167911833444024360) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693667) (lf 140746078945331) (lf 7315693667) (lf 7315693667)) (node (lf 141304358887615) (lf 8191237177614407335996) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11342766243) (lf 1117010368419266646) (lf 11342766243) (lf 11342766243)) (node (lf 1044945627757707400) (lf 1080987070099095636) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 8781496930589865377800) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195163) (lf 1153030364848586822) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 1080969475564863656) (lf 16107962464) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1108003719927611542) (lf 1153019920293822476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419314353) (lf 9445624755439914237964) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 954862087519273106) (lf 1966275) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 35738222026781) (lf 9372062967922403770396) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 1112510067393658948) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599019) (lf 8781650062872800903194) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832607389) (lf 1144021519413788718) (lf 14832607389) (lf 14832607389)) (node (lf 12953559217) (lf 1008908582655885370) (lf 12953559217) (lf 12953559217)) (node (lf 134705812644037) (lf 1112518865231642718) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889590881) (lf 1153024867290447932) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 7046766601) (lf 131956831969382) (lf 7046766601) (lf 7046766601)) (node (lf 1925327) (lf 1080990369707769956) (lf 1925327) (lf 1925327)) (node (lf 8255283307) (lf 9445624753240890982408) (lf 8255283307) (lf 8255283307)) (node (lf 3260715) (lf 1044956066809086032) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3260783) (lf 1630343) (lf 1630343)) (node (lf 93696104730989123072213014) (lf 954857689203769368) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376104027) (lf 1071955127940530202) (lf 6376104027) (lf 6376104027)) (node (lf 2056403) (lf 8707908114877520871436) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 1008892084880957468) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472877) (lf 1116987276863143976) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161194654) (lf 135802974240838) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 68726792364093) (lf 8707746005082144538672) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826975) (lf 1144021520219095098) (lf 1826975) (lf 1826975)) (node (lf 1613893) (lf 1117018063457157220) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 8559919828922833928200) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304224686273) (lf 891820483728162884) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 7181131823) (lf 102265050841116) (lf 7181131823) (lf 7181131823)) (node (lf 6375989319) (lf 1112485874110955528) (lf 6375989319) (lf 6375989319)) (node (lf 1639378441399517284) (lf 8781695088973470040072) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506487) (lf 8781650099156684619868) (lf 3506487) (lf 3506487)))) (node (node (node (lf 900812294652502150) (lf 3375485) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362543157) (lf 6641584557038233780252) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1062947930162167856) (lf 1810525) (lf 1810525)) (node (lf 16712114357) (lf 7231970438291049119770) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738724379) (lf 109964250382376) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 9150422822457658785832) (lf 4228341807) (lf 4228341807)) (node (lf 15101321437) (lf 135804450734160) (lf 15101321437) (lf 15101321437)) (node (lf 139104664395965) (lf 8191345257408394657840) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123155906789528) (lf 125357748936804) (lf 123155906789528) (lf 123155906789528)) (node (lf 12027664488512300269574) (lf 9298167925027583557696) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500754985) (lf 7231916385199915925512) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326211) (lf 8781641078763290329156) (lf 3326211) (lf 3326211))) (node (node (lf 4228259887) (lf 1638572) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1071955126732570632) (lf 6107619411) (lf 6107619411)) (node (lf 9298226494919463764140) (lf 7231916387398939181068) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 1597575) (lf 1597575)) (node (lf 132503030849709) (lf 14362935382) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653364932) (lf 999897532962947084) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372026984762365821102) (lf 8117450174931155845132) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269907) (lf 13087752250) (lf 1269907) (lf 1269907)) (node (lf 4094124059) (lf 8265006121918684200988) (lf 4094124059) (lf 4094124059)) (node (lf 139103322218653) (lf 1112518862949941308) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284712) (lf 999883785980477466) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1286299) (lf 126455380754499) (lf 1286299) (lf 1286299)) (node (lf 70922862534705) (lf 1117024660258488360) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315726437) (lf 999920069864292403) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099734106334) (lf 9445615774628938547260) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11745419427) (lf 1035951072684589152) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 1080987070233313366) (lf 745551) (lf 745551)) (node (lf 128108474212521) (lf 8117450172732132589576) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490077) (lf 8781641079862801956934) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (node (lf 417811) (lf 16108011622) (lf 417811) (lf 417811)) (node (lf 8120885333) (lf 882803943590625306) (lf 8120885333) (lf 8120885333)) (node (lf 1153054011731804336) (lf 1062926485121794060) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1237015) (lf 878294296514854936) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 1135017067864358942) (lf 68723570860061) (lf 68723570860061)) (node (lf 105784551419033653416149022) (lf 1112516664463523908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816731) (lf 7305757426680649449520) (lf 17114816731) (lf 17114816731))) (node (node (lf 121508719730829) (lf 1008913530995081268) (lf 121508719730829) (lf 121508719730829)) (node (lf 17248559289) (lf 1135012670757371968) (lf 17248559289) (lf 17248559289)) (node (lf 1062977070778040516) (lf 1071986465699643500) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 14167680482238421270592) (lf 8781641074365243818044) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 128104984289447) (lf 136355549569144) (lf 128104984289447) (lf 128104984289447)) (node (lf 1053962173398220994) (lf 1144050660901109880) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 876643) (lf 1062924286098538504) (lf 876643) (lf 876643)) (node (lf 3178801) (lf 1044957166320730192) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061028098481635332) (lf 3482023) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1515671) (lf 8265096191712208519192) (lf 1515671) (lf 1515671)) (node (lf 6376087635) (lf 1112492473865175088) (lf 6376087635) (lf 6376087635)) (node (lf 1728691) (lf 9445795892225754628108) (lf 1728691) (lf 1728691))) (node (node (lf 1261038683667218440) (lf 878294296917508126) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139100905971869) (lf 8486285992607378423848) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843297) (lf 1112511167039520838) (lf 1843297) (lf 1843297)) (node (lf 141304224768189) (lf 8117459201921619902512) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 14966841503) (lf 1008913531800387648) (lf 14966841503) (lf 14966841503)) (node (lf 11953940565910645915652) (lf 1026930677881012270) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777063) (lf 6493947543058389352456) (lf 131407277777063) (lf 131407277777063)) (node (lf 141303956119745) (lf 8707755023276515573828) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 19999309882) (lf 123155772080156) (lf 19999309882) (lf 19999309882)) (node (lf 16040714439) (lf 1112496869227397128) (lf 16040714439) (lf 16040714439)) (node (lf 139104127639781) (lf 6493947545257412608012) (lf 139104127639781) (lf 139104127639781)) (node (lf 3506491) (lf 8781713149551467921500) (lf 3506491) (lf 3506491)))) (node (node (node (lf 17985282052) (lf 3473789) (lf 17985282052) (lf 17985282052)) (node (lf 4362543129) (lf 9150341751067296202780) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057693) (lf 1153019922709741616) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547861) (lf 8707709964190497603610) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404369013426501156891) (lf 1026927928699289640) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341855) (lf 7822284270745919422504) (lf 8523341855) (lf 8523341855)) (node (lf 6913040483) (lf 135804584968272) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513900345000124) (lf 9445723854422925869104) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123158188490904) (lf 136352865214584) (lf 123158188490904) (lf 123158188490904)) (node (lf 127008023044231) (lf 9372081002112122585152) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621361843598311464) (lf 8191147077034557440008) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3211529) (lf 8781650085962545086532) (lf 3211529) (lf 3211529))) (node (node (lf 11879702695) (lf 16912842876) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1112473779751305228) (lf 14698602707) (lf 14698602707)) (node (lf 69826438291503) (lf 8191147079233580695564) (lf 69826438291503) (lf 69826438291503)) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (node (lf 5704933445) (lf 1112496869495832588) (lf 5704933445) (lf 5704933445)) (node (lf 132507192090799) (lf 7231970430594467725324) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112160656171140) (lf 3309953) (lf 112160656171140) (lf 112160656171140)) (node (lf 12953526453) (lf 131952939335708) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861148) (lf 1112497972228702268) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1040503) (lf 8117450182627737239578) (lf 1040503) (lf 1040503))) (node (node (lf 981871590655615122) (lf 1116999921246863400) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 963880282695057448) (lf 12819325103) (lf 12819325103)) (node (lf 15772475619) (lf 129754385449040) (lf 15772475619) (lf 15772475619)) (node (lf 70927023726687) (lf 8707908134668730171440) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 160535408869380) (lf 1008922877850550356) (lf 160535408869380) (lf 160535408869380)) (node (lf 8486466157489704943750) (lf 131956832010342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608659625) (lf 7231970428395444469768) (lf 128108608659625) (lf 128108608659625)) (node (lf 3195149) (lf 9445795923012080205892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (node (lf 132503030833321) (lf 17047289982) (lf 132503030833321) (lf 132503030833321)) (node (lf 47834326425623) (lf 1112516660705427468) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107185) (lf 9445615748240659480588) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295474323) (lf 14228676692) (lf 14295474323) (lf 14295474323)) (node (lf 855787295844221082) (lf 8265105201110486532124) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976811344028) (lf 891820490371940420) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056315) (lf 8191345245313766752282) (lf 2056315) (lf 2056315))) (node (node (lf 12684861595) (lf 138551552737404) (lf 12684861595) (lf 12684861595)) (node (lf 11806492703664705568816) (lf 837768498280611892) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852564549) (lf 1112516666074136668) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 8781541995173441486908) (lf 2105473) (lf 2105473))) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 1486246157188972610) (lf 1135039061855010902) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9150666052579048063144) (lf 9445615746041636225032) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195173) (lf 9445732873716808532038) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 138555109113976) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 990890334647713818) (lf 8120967253) (lf 8120967253)) (node (lf 2007267) (lf 8707854071681992327180) (lf 2007267) (lf 2007267))) (node (node (lf 5838725143) (lf 131954482806808) (lf 5838725143) (lf 5838725143)) (node (lf 106115557187765) (lf 837764099965665320) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025162911) (lf 1071964475467087940) (lf 123710025162911) (lf 123710025162911)) (node (lf 2072701) (lf 8707709976285125509168) (lf 2072701) (lf 2072701))) (node (node (lf 1288081174635470870) (lf 878307492936286266) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 581699) (lf 136352865026168) (lf 581699) (lf 581699)) (node (lf 61029942616135) (lf 6493884492663606050824) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969585) (lf 9445732868219250393148) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 128105521160329) (lf 1144050657881211000) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832738445) (lf 630578718045208584) (lf 14832738445) (lf 14832738445)) (node (lf 16040943843) (lf 8707854069482969071624) (lf 16040943843) (lf 16040943843)) (node (lf 3391797) (lf 1071984262045827152) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188972293469052932) (lf 3252619) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1564839) (lf 9150548914451132366872) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 98418102501424) (lf 14832853147) (lf 14832853147)) (node (lf 8389566565) (lf 792718202181648410) (lf 8389566565) (lf 8389566565))) (node (node (lf 1515673) (lf 107213927809064) (lf 1515673) (lf 1515673)) (node (lf 9298023808194401632412) (lf 7084360464600666636328) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838175) (lf 1071965570347876403) (lf 8657838175) (lf 8657838175)) (node (lf 141304224719069) (lf 9445624775231123537968) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15100797081) (lf 1116999922857476160) (lf 15100797081) (lf 15100797081)) (node (lf 7822338331541218279556) (lf 131954818629690) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394278) (lf 8117261021547782684680) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770506746634698944) (lf 1044942872669454404) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 103365905588364) (lf 11544100904) (lf 103365905588364) (lf 103365905588364)) (node (lf 184724396580942) (lf 98415418146824) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091597) (lf 8117261023746805940236) (lf 139104396091597) (lf 139104396091597)) (node (lf 3440961) (lf 9445804944504986124382) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (node (lf 1369129474381430824) (lf 138550948364346) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 121510330785989) (lf 1112497969007476748) (lf 121510330785989) (lf 121510330785989)) (node (lf 131407411994799) (lf 8191201122429109239820) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11678236806) (lf 13087522846) (lf 11678236806) (lf 11678236806)) (node (lf 12953526441) (lf 9297969746852769595420) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766869) (lf 135802303152188) (lf 139103053766869) (lf 139103053766869)) (node (lf 2089207) (lf 8781532969282489057306) (lf 2089207) (lf 2089207))) (node (node (lf 1286173) (lf 95669054890030) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 1117002670025932840) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 130853897093200) (lf 1876069) (lf 1876069)) (node (lf 141304358985951) (lf 7305793462074738245692) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 3154452519) (lf 1008923977362178134) (lf 3154452519) (lf 3154452519)) (node (lf 128106595131529) (lf 8265105231896812109908) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 8191201120230085984264) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326221) (lf 1044943972181082182) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3318163) (lf 106501) (lf 106501)) (node (lf 1080961229026328744) (lf 16107880534) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122609976533143) (lf 1112518859728715788) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347177) (lf 8560181039900245147660) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295670937) (lf 15302418532) (lf 14295670937) (lf 14295670937)) (node (lf 1126004372998078618) (lf 9371954881531346681884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 990899676335603763) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 9445723842328297963546) (lf 8389615675) (lf 8389615675))) (node (node (lf 1810589) (lf 131954482987054) (lf 1810589) (lf 1810589)) (node (lf 17248559295) (lf 1135006073687605300) (lf 17248559295) (lf 17248559295)) (node (lf 130307497681093) (lf 1044957171353976926) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023808609) (lf 1044938474622943292) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 3288670217) (lf 1135032463510175844) (lf 3288670217) (lf 3288670217)) (node (lf 1925325) (lf 1135039062526099552) (lf 1925325) (lf 1925325)) (node (lf 9150666052578913616040) (lf 8560181037701221892104) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162411) (lf 9445795924111591833670) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675520925874) (lf 6641584554839210524696) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549304248956272724) (lf 1044933530176258074) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2023651) (lf 8707863078881247084556) (lf 2023651) (lf 2023651))) (node (node (lf 14429642899) (lf 94568469520412) (lf 14429642899) (lf 14429642899)) (node (lf 106115557138605) (lf 1026915284315570216) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 108857020432435) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889492541) (lf 8117450194722365145136) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14966579355) (lf 131954483085370) (lf 14966579355) (lf 14966579355)) (node (lf 1630403) (lf 1117010366875762774) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798886) (lf 630578719991365640) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751857) (lf 8781713131959281877052) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1044936279962468488) (lf 11544002588) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436465223) (lf 806229004821676040) (lf 5436465223) (lf 5436465223)) (node (lf 1639378441399517284) (lf 8707863076682223829000) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3408183) (lf 1153052355081388112) (lf 3408183) (lf 3408183)))) (node (node (node (lf 900803497552822404) (lf 3449251) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 2023591) (lf 1135039057694261272) (lf 2023591) (lf 2023591)) (node (lf 14698569883) (lf 1112510066051481648) (lf 14698569883) (lf 14698569883)) (node (lf 16980582645) (lf 8707655920994969059354) (lf 16980582645) (lf 16980582645))) (node (node (lf 17044376608787) (lf 878304193193394216) (lf 17044376608787) (lf 17044376608787)) (node (lf 4362592303) (lf 9371756729744811786280) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313297) (lf 1153030368271532102) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224522429) (lf 1062946276331094064) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15101075613) (lf 117661167542358) (lf 15101075613) (lf 15101075613)) (node (lf 1630279) (lf 131954818678848) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8781343808202534502408) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 8191345268403510935620) (lf 3195139) (lf 3195139))) (node (node (lf 129754989961356) (lf 16107503656) (lf 129754989961356) (lf 129754989961356)) (node (lf 184724396580942) (lf 1044933528968298504) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007368016167084) (lf 8781343810401557757964) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (node (lf 167130062790696) (lf 136352327729216) (lf 167130062790696) (lf 167130062790696)) (node (lf 14832804037) (lf 135799081926668) (lf 14832804037) (lf 14832804037)) (node (lf 9372026984762366017742) (lf 9445579719443640451084) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113261375897734) (lf 13087653934) (lf 113261375897734) (lf 113261375897734)) (node (lf 16711622825) (lf 8264979100320919928860) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 1112511166368432188) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034793) (lf 8707755000186771390490) (lf 8658034793) (lf 8658034793))) (node (node (lf 51131384569869) (lf 13423370412) (lf 51131384569869) (lf 51131384569869)) (node (lf 70922862583857) (lf 9371954888128416448552) (lf 70922862583857) (lf 70922862583857)) (node (lf 6778806341) (lf 140749501890640) (lf 6778806341) (lf 6778806341)) (node (lf 141304358756543) (lf 8560172059089269456956) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11745435815) (lf 1135024766928781398) (lf 11745435815) (lf 11745435815)) (node (lf 127556839325832) (lf 9150593983432754987092) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789388457) (lf 9445579717244617195528) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277083) (lf 8191345269503022563398) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122437) (lf 3539301) (lf 1122437) (lf 1122437)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 1153057303689166860) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153054011731837160) (lf 990868890010124300) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 954862087250788484) (lf 16644595832) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 68723839311931) (lf 774711505487986718) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 999906881429028932) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599003) (lf 8707908122574102265882) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861581) (lf 878304193998700596) (lf 12684861581) (lf 12684861581)) (node (lf 141300197728433) (lf 1135009372222488634) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081079493) (lf 1071978769118249054) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926889590849) (lf 8191345264005464424508) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 31339370061833) (lf 1117019164512288870) (lf 31339370061833) (lf 31339370061833)) (node (lf 1794243) (lf 1117024664285020260) (lf 1794243) (lf 1794243)) (node (lf 893035) (lf 990866690986868744) (lf 893035) (lf 893035)) (node (lf 3309867) (lf 1062970465587003472) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 1515699) (lf 963864888458526744) (lf 1515699) (lf 1515699)) (node (lf 6241869907) (lf 1112519960179884058) (lf 6241869907) (lf 6241869907)) (node (lf 2056371) (lf 8781695091172493295628) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 131951864864796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472861) (lf 1144008874627416104) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161129118) (lf 990900781685899334) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658288700) (lf 8781532981377116962864) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14966841503) (lf 109964048228416) (lf 14966841503) (lf 14966841503)) (node (lf 1459221260487139394) (lf 136355549380728) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407277777123) (lf 8707493781512778776584) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224555201) (lf 8117459212916736180292) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 19998916654) (lf 105563585773596) (lf 19998916654) (lf 19998916654)) (node (lf 7449731143) (lf 846775145363636232) (lf 7449731143) (lf 7449731143)) (node (lf 200119438647396) (lf 8781713103371979554824) (lf 200119438647396) (lf 200119438647396)) (node (lf 3522871) (lf 9445732885811436437596) (lf 3522871) (lf 3522871)))) (node (node (node (lf 900812294652502148) (lf 3391869) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825639449) (lf 6862945485923151052828) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057755) (lf 1112518862144634928) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549861) (lf 7305757414586021543962) (lf 16980549861) (lf 16980549861))) (node (node (lf 32437673615379) (lf 954870334661230632) (lf 32437673615379) (lf 32437673615379)) (node (lf 4228341791) (lf 9297996775047603634216) (lf 4228341791) (lf 4228341791)) (node (lf 17248821471) (lf 122052099571763) (lf 17248821471) (lf 17248821471)) (node (lf 139104127525053) (lf 8560280138883256778800) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1008911880251736216) (lf 126457260564582) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12027736546106338197510) (lf 1117024661869101120) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738601) (lf 7305703361494888349704) (lf 66527500738601) (lf 66527500738601)) (node (lf 3547567) (lf 9445723865418042146884) (lf 3547567) (lf 3547567))) (node (node (lf 7449485359) (lf 15302230116) (lf 7449485359) (lf 7449485359)) (node (lf 102157552558725185994768402) (lf 1112519958971924488) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298240007367613317292) (lf 7305703363693911605260) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3227993) (lf 1335443) (lf 1335443)) (node (lf 106114751783081) (lf 15034024032) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 1112511163147206668) (lf 1761367) (lf 1761367)) (node (lf 9372026984762097385646) (lf 8191237151226128269324) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1728659) (lf 12885450816) (lf 1728659) (lf 1728659)) (node (lf 4228341787) (lf 1080969474154692636) (lf 4228341787) (lf 4228341787)) (node (lf 139103053717661) (lf 1071960077420576828) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445854497302812360888) (lf 1044919782925271066) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361549) (lf 126456924831846) (lf 10537361549) (lf 10537361549)) (node (lf 11806208975238779568176) (lf 9298275998224501112872) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 999920075568562268) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099734106302) (lf 891816085681651772) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15503515811) (lf 131956428505155) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 9150593984532266614870) (lf 876623) (lf 876623)) (node (lf 136905372803273) (lf 8191237149027105013768) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359007) (lf 9445723866517553774662) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1613957) (lf 3539303) (lf 1613957) (lf 1613957)) (node (lf 1482931) (lf 138553901154406) (lf 1482931) (lf 1482931)) (node (lf 5839167513) (lf 891811142845382682) (lf 5839167513) (lf 5839167513)) (node (lf 1153054011597586608) (lf 1071933684510752780) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 2080579607) (lf 2080579607)) (node (lf 35738221977629) (lf 1080981568916996126) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 1062957271447273523) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816699) (lf 846773492338098224) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 131954483036212) (lf 1302559) (lf 1302559)) (node (lf 17248559281) (lf 117661167353942) (lf 17248559281) (lf 17248559281)) (node (lf 1099005867797004484) (lf 1112519965682810988) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 14167680482238152835136) (lf 9445723861019995635772) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 128104447402121) (lf 138554572824700) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832738501) (lf 1144052859924365436) (lf 14832738501) (lf 14832738501)) (node (lf 1007723) (lf 1071931485487497224) (lf 1007723) (lf 1007723)) (node (lf 3211569) (lf 1062971565098647632) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188963496369373188) (lf 3359091) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2023609) (lf 1080980469002698776) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 882803945067020336) (lf 6376087579) (lf 6376087579)) (node (lf 9224480056518695862450) (lf 9445804899425009385484) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253527) (lf 878307491057238046) (lf 1253527) (lf 1253527)) (node (lf 139100905906333) (lf 9150368779262130241576) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510338141) (lf 1044943977214443590) (lf 6510338141) (lf 6510338141)) (node (lf 139105067180253) (lf 8191246178216592326704) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10671595673) (lf 1026927930309902400) (lf 10671595673) (lf 10671595673)) (node (lf 117111747322053) (lf 8264979113515059462196) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608413863) (lf 6936669400828223897608) (lf 128108608413863) (lf 128108608413863)) (node (lf 141303419248833) (lf 8781541999571487998020) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 103915728511117) (lf 126454307012636) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695943) (lf 891787497708085256) (lf 1695943) (lf 1695943)) (node (lf 130307900350637) (lf 6936669403027247153164) (lf 130307900350637) (lf 130307900350637)) (node (lf 3522875) (lf 8707908159957497610334) (lf 3522875) (lf 3522875)))) (node (node (node (lf 17985404941) (lf 3539325) (lf 17985404941) (lf 17985404941)) (node (lf 8120705081) (lf 9297915703657241051164) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 1153057306105086000) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547829) (lf 8781496940485470027802) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426366930962) (lf 1035935127954047016) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953575611) (lf 8265006128515753967656) (lf 12953575611) (lf 12953575611)) (node (lf 7181475939) (lf 127550328799283) (lf 7181475939) (lf 7181475939)) (node (lf 9445872513899808129212) (lf 8560289146082511536176) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 124256760676515) (lf 138551887888451) (lf 124256760676515) (lf 124256760676515)) (node (lf 8486466157489772093634) (lf 1008923977697722454) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621361843598295080) (lf 8560081958509419560968) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3227913) (lf 9445732872617296904260) (lf 3227913) (lf 3227913))) (node (node (lf 12819243183) (lf 17047060606) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 806241099718197260) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538450182222) (lf 8560081960708442816524) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3260743))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 548869) (lf 548869)) (node (lf 1071961176731410598) (lf 13423296570) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241820741) (lf 891789696731340812) (lf 6241820741) (lf 6241820741)) (node (lf 140203907735783) (lf 7305757406889440149516) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112161729912964) (lf 13087473688) (lf 112161729912964) (lf 112161729912964)) (node (lf 12416622761) (lf 1135001674567352348) (lf 12416622761) (lf 12416622761)) (node (lf 12839492372788973043740) (lf 103359462211635) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974951) (lf 8191237158922709663770) (lf 974951) (lf 974951))) (node (node (lf 981886983952629915) (lf 1134999473396146216) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 1008916278968844328) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 129750358917200) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711704186634747966) (lf 8781695110963702595632) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 160535408967684) (lf 131955624009812) (lf 160535408967684) (lf 160535408967684)) (node (lf 128106595147973) (lf 136355549610104) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 7305757404690416893960) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244301) (lf 9445804930211334963268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3162463) (lf 872488965) (lf 872488965)) (node (lf 132504104607917) (lf 16107864148) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 1062926485121556492) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419363561) (lf 891789697402585100) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147990681) (lf 14362894422) (lf 12147990681) (lf 12147990681)) (node (lf 1126004373065261234) (lf 1080981568782778396) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811278492) (lf 1112497972765573188) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523849851) (lf 8560280126788628873242) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832345243) (lf 139651064365182) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664571351088) (lf 864790096044884020) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 107598678076773038304280644) (lf 1062970470351863900) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023841401) (lf 9445624781828193304636) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 3288670247) (lf 131956696973379) (lf 3288670247) (lf 3288670247)) (node (lf 1695949) (lf 1144046261109768278) (lf 1695949) (lf 1695949)) (node (lf 8855486620552901755048) (lf 891787498379329544) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227941) (lf 8707908146763358076998) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122439) (lf 3244397) (lf 1122439) (lf 1122439)) (node (lf 11363716799950966136882) (lf 139654620758136) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510256153) (lf 1112510064575086618) (lf 6510256153) (lf 6510256153)) (node (lf 2007251) (lf 8781641047976964751372) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 1116999920173121560) (lf 10671562903) (lf 10671562903)) (node (lf 106115557187757) (lf 864785697729937448) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862815) (lf 1071964471440556100) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889607277) (lf 8781496952580097933360) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10671579287) (lf 109964250529850) (lf 10671579287) (lf 10671579287)) (node (lf 680003) (lf 963886880033259604) (lf 680003) (lf 680003)) (node (lf 61029942616103) (lf 6936606350433440595976) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304358904033) (lf 8707908141265799938108) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 828759099802173576) (lf 1144052856904466556) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15906480269) (lf 806221308240166920) (lf 15906480269) (lf 15906480269)) (node (lf 16846282987) (lf 8781641045777941495816) (lf 16846282987) (lf 16846282987)) (node (lf 3424565) (lf 1153049056546455632) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110512261111941) (lf 3375481) (lf 110512261111941) (lf 110512261111941)) (node (lf 1564823) (lf 8486511163792654336024) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 135801497845808) (lf 14967070931) (lf 14967070931)) (node (lf 8389566549) (lf 8117360110635189665818) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393353) (lf 810740296400142376) (lf 12416393353) (lf 12416393353)) (node (lf 9298010295745849426076) (lf 8264952085320225423400) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329681) (lf 1071965574978715718) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719037) (lf 990888681219424304) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15101075615) (lf 1135014321366990912) (lf 15101075615) (lf 15101075615)) (node (lf 8412634141899923931268) (lf 1135017069743407162) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 8191047997842755108872) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770504547611443392) (lf 1062957271447371844) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 129754989985965) (lf 102265856147496) (lf 129754989985965) (lf 129754989985965)) (node (lf 184724396580942) (lf 135798813491208) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091565) (lf 8191048000041778364428) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 9445804952201567518828) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1161964988953313284) (lf 3178833) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 1369129474381430824) (lf 117660629778496) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14832804051) (lf 76971183071244) (lf 14832804051) (lf 14832804051)) (node (lf 140203773485231) (lf 8560136003903971360780) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13825720454) (lf 13087604776) (lf 13825720454) (lf 13825720454)) (node (lf 12953526425) (lf 7084387479601361141788) (lf 12953526425) (lf 12953526425)) (node (lf 121510733455517) (lf 990895284127760444) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023655) (lf 891797393983979546) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 107214062059566) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 8265096200508301541416) (lf 17114325151) (lf 17114325151)) (node (lf 59930430972003) (lf 130849870561360) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304358985919) (lf 882808886426894396) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 6912548903) (lf 131955757334595) (lf 6912548903) (lf 6912548903)) (node (lf 127556839325892) (lf 1080981572540874836) (lf 127556839325892) (lf 127556839325892)) (node (lf 128108608430249) (lf 8560136001704948105224) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375385) (lf 1062958370958999622) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 1080969475564880044) (lf 136353804124246) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108007568553951430) (lf 1071955127001006092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507057856689) (lf 8707754992490189996044) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 810733705035399300) (lf 15436636262) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1548349) (lf 1117024659453181980) (lf 1548349) (lf 1548349)) (node (lf 53332690034775) (lf 990899682174271556) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523833403) (lf 8560289133987883630618) (lf 8523833403) (lf 8523833403))) (node (node (lf 12684861581) (lf 1116999921649516590) (lf 12684861581) (lf 12684861581)) (node (lf 106115557171377) (lf 864793394579767354) (lf 106115557171377) (lf 106115557171377)) (node (lf 134706081112293) (lf 1112516666208354398) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023808577) (lf 1062952873400860732) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 7046832169) (lf 1144039662764933220) (lf 7046832169) (lf 7046832169)) (node (lf 1695939) (lf 1144046261780856928) (lf 1695939) (lf 1695939)) (node (lf 1925227) (lf 8707754990291166740488) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 9445804931310846591046) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3162479) (lf 1237127) (lf 1237127)) (node (lf 516153) (lf 6862945483724127797272) (lf 516153) (lf 516153)) (node (lf 1549304248956256280) (lf 1112516661644951578) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2023603) (lf 8781650055176219508748) (lf 2023603) (lf 2023603))) (node (node (lf 10671546503) (lf 864776894858919964) (lf 10671546503) (lf 10671546503)) (node (lf 139101174472885) (lf 1035922483570327592) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194702) (lf 108863664291910) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889361469) (lf 8191237171017337569328) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1302679) (lf 1116999922454822970) (lf 1302679) (lf 1302679)) (node (lf 1728707) (lf 131956429127776) (lf 1728707) (lf 1728707)) (node (lf 108203214755541699262988326) (lf 8117197971152999383048) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224751809) (lf 9445795918614033694780) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8560118009301034123400) (lf 95667980976156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6376005711) (lf 1112473779482869768) (lf 6376005711) (lf 6376005711)) (node (lf 200118431989860) (lf 8781650052977196253192) (lf 200118431989860) (lf 200118431989860)) (node (lf 3424567) (lf 8560289170271767347292) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900812293645844612) (lf 3187075) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653869361316282518) (lf 900806797361922076) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 999897535378866224) (lf 16846119067) (lf 16846119067)) (node (lf 16712114405) (lf 8781442897289941483546) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673631771) (lf 864783491928686632) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592287) (lf 7084387486198430908456) (lf 4362592287) (lf 4362592287)) (node (lf 8657838161) (lf 1153030364848906310) (lf 8657838161) (lf 8657838161)) (node (lf 139104664527069) (lf 1071953475720052784) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15101075609) (lf 123158724870211) (lf 15101075609) (lf 15101075609)) (node (lf 56630687948871) (lf 1080981571198697536) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 9445426594857286320136) (lf 66527500755045) (lf 66527500755045)) (node (lf 3252619) (lf 8560280149878373056580) (lf 3252619) (lf 3252619))) (node (node (lf 1062952877965025420) (lf 12081004596) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 22549364817) (lf 1112516660436992008) (lf 22549364817) (lf 22549364817)) (node (lf 8855504637150434525356) (lf 9445426597056309575692) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 97318524526761) (lf 138551351017536) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443482325) (lf 990890333708189708) (lf 16443482325) (lf 16443482325)) (node (lf 9372026984762366017710) (lf 7305793435686459179020) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (node (lf 16711622809) (lf 9150422815860589019164) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 1044938479656304700) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643749955258445950943288) (lf 8781541976481743814682) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1279072875734867994) (lf 123158389948512) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 35738222010417) (lf 1080989266169593896) (lf 35738222010417) (lf 35738222010417)) (node (lf 64328745951333) (lf 140746079264848) (lf 64328745951333) (lf 64328745951333)) (node (lf 140204578824415) (lf 8707746011679214305340) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11342766215) (lf 1144031966183538774) (lf 11342766215) (lf 11342766215)) (node (lf 127556839309448) (lf 1080990368634028116) (lf 127556839309448) (lf 127556839309448)) (node (lf 136904835899593) (lf 7305793433487435923464) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293467) (lf 8560280150977884684358) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (node (lf 434227) (lf 139653010145376) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 806241100657721370) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367919587504) (lf 999876089399083020) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 954862087519223940) (lf 16913031292) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 33539064504349) (lf 9297915704756752678942) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232909938719) (lf 1112511166905303108) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980598971) (lf 8781713113267584204826) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345229) (lf 878307492533633076) (lf 14832345229) (lf 14832345229)) (node (lf 17248559293) (lf 963875884916981824) (lf 17248559293) (lf 17248559293)) (node (lf 9003074085041039229124) (lf 1112519964743286878) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70926889394241) (lf 8560280145480326545468) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 57727649128457) (lf 1135033563021803622) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925315) (lf 1117024664419237990) (lf 1925315) (lf 1925315)) (node (lf 8255299691) (lf 999873890375827464) (lf 8255299691) (lf 8255299691)) (node (lf 3326251) (lf 1071977664975962192) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (node (lf 1564857) (lf 1116987275789402136) (lf 1564857) (lf 1564857)) (node (lf 8255152219) (lf 1153019921233346586) (lf 8255152219) (lf 8255152219)) (node (lf 1859795) (lf 9445777877827245113356) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 1253401) (lf 1253401)) (node (lf 103915996946589) (lf 6641611585233067819048) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918370892693662) (lf 1112510067527876678) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852565098911132447113276) (lf 9445615768031868780592) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14966579355) (lf 109964250579008) (lf 14966579355) (lf 14966579355)) (node (lf 1459212463387459588) (lf 138554572636284) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608643271) (lf 8781280757807751200776) (lf 128108608643271) (lf 128108608643271)) (node (lf 141303956250849) (lf 8191246189211708604484) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 19999309870) (lf 13423050780) (lf 19999309870) (lf 19999309870)) (node (lf 7449862223) (lf 1112492471180820488) (lf 7449862223) (lf 7449862223)) (node (lf 132507057873125) (lf 9445795890026731372552) (lf 132507057873125) (lf 132507057873125)) (node (lf 3359035) (lf 8707908158857985982556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 8120639541) (lf 7084306414808068325404) (lf 8120639541) (lf 8120639541)) (node (lf 53332555816989) (lf 1071955129416925232) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549845) (lf 846761397710192666) (lf 16980549845) (lf 16980549845))) (node (node (lf 50031738707987) (lf 963877533915988008) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341883) (lf 9371783751342576058408) (lf 8523341883) (lf 8523341883)) (node (lf 17248821469) (lf 122057803939920) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131228) (lf 8707854091473201627184) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123158188507292) (lf 16107765827) (lf 123158188507292) (lf 123158188507292)) (node (lf 12027736550504384708614) (lf 1135039060378615872) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361843598311524) (lf 792708306576998408) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3383707) (lf 8560289157077627813956) (lf 3383707) (lf 3383707))) (node (node (lf 7449600047) (lf 1966252) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 1153019920025387016) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 792710505600253964) (lf 1957999) (lf 1957999)) (lf 3162439)))) (node (node (node (node (lf 1597587) (lf 3178845) (lf 1597587) (lf 1597587)) (node (lf 132503030849705) (lf 15302459492) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376054867) (lf 1044912086343639052) (lf 6376054867) (lf 6376054867)) (node (lf 9372022478413690945710) (lf 8560172032700990390284) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (node (lf 8254873627) (lf 9298023790048298139676) (lf 8254873627) (lf 8254873627)) (node (lf 139103053652125) (lf 1112519962461585468) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153058410315284664) (lf 1062934181703188506) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684861595) (lf 16107536451) (lf 12684861595) (lf 12684861595)) (node (lf 96718788228421268288241712) (lf 9372062974519473537064) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258181) (lf 999920071542030428) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099733975230) (lf 8117459208518689669180) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745419399) (lf 131956429316192) (lf 11745419399) (lf 11745419399)) (node (lf 745539) (lf 1080989269256601686) (lf 745539) (lf 745539)) (node (lf 136905372803241) (lf 8560172030501967134728) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440927) (lf 8560289158177139441734) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 1532083) (lf 16644964472) (lf 1532083) (lf 1532083)) (node (lf 8120967255) (lf 1112497969947000858) (lf 8120967255) (lf 8120967255)) (node (lf 111830139851395718072385586) (lf 1152998479011381260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910023) (lf 109964250251288) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311925) (lf 1144046257351671838) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424395685918) (lf 1062957276212330564) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16846250171) (lf 8117414165925346115632) (lf 16846250171) (lf 16846250171))) (node (node (lf 52228882915351) (lf 1116999922052169780) (lf 52228882915351) (lf 52228882915351)) (node (lf 9445602264933595545776) (lf 125357748748388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099008066820260036) (lf 1153051258992459884) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304359002361) (lf 8560289152679581302844) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 101716705222793) (lf 139654083887171) (lf 101716705222793) (lf 101716705222793)) (node (lf 15906480325) (lf 98415686901772) (lf 15906480325) (lf 15906480325)) (node (lf 16040960235) (lf 1152996279988125704) (lf 16040960235) (lf 16040960235)) (node (lf 3244337) (lf 1071978764487606352) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188972292462395396) (lf 3391859) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1564851) (lf 9150539907251877609496) (lf 1564851) (lf 1564851)) (node (lf 14967087323) (lf 1112496871911751728) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 6936768489915630878746) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893321) (lf 1116999920575774750) (lf 10268893321) (lf 10268893321)) (node (lf 7084401006900703232156) (lf 9297942731852075089960) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051153) (lf 1112516664597741638) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067180221) (lf 8560181059691454447664) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12953313437) (lf 1035935129564659776) (lf 12953313437) (lf 12953313437)) (node (lf 125908377215173) (lf 8265006135112823734324) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526599) (lf 7231817306008113594376) (lf 131407143526599) (lf 131407143526599)) (node (lf 9482770506747171700960) (lf 9445624786226239815748) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 130304812916909) (lf 16107405340) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040845519) (lf 891811141637423112) (lf 16040845519) (lf 16040845519)) (node (lf 139104127639725) (lf 7231817308207136849932) (lf 139104127639725) (lf 139104127639725)) (node (lf 3350935) (lf 8781695136252470034526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 147336437276676) (lf 3359103) (lf 147336437276676) (lf 147336437276676)) (node (lf 3825541145) (lf 810742501396086812) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861204) (lf 882808893070671932) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443416757) (lf 9445579727140221845530) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426501148690) (lf 131952670171176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953575599) (lf 9150449844055423057960) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 127555362160720) (lf 15504023779) (lf 15504023779)) (node (lf 9335178535360133824700) (lf 8707863098672456384560) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6778429481) (lf 138551888470140) (lf 6778429481) (lf 6778429481)) (node (lf 7896134315035445444742) (lf 131956429357152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404901) (lf 8707655911099364409352) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293449) (lf 8707908145663846449220) (lf 3293449) (lf 3293449))) (node (node (lf 131404458762415) (lf 102266661453876) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 1112485874379390988) (lf 14698569875) (lf 14698569875)) (node (lf 13503516619794991923246) (lf 8707655913298387664908) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3260747) (lf 155655) (lf 155655)) (node (lf 1450033) (lf 125356808634426) (lf 1450033) (lf 1450033)) (node (lf 7852499029) (lf 891811141905858572) (lf 7852499029) (lf 7852499029)) (node (lf 132507192058031) (lf 846753701128798220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112161730035853) (lf 10469531676) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416622745) (lf 6862999529118679597084) (lf 12416622745) (lf 12416622745)) (node (lf 123709890978005) (lf 103366106153020) (lf 123709890978005) (lf 123709890978005)) (node (lf 974935) (lf 8560172040397571784730) (lf 974935) (lf 974935))) (node (node (lf 981886983818403986) (lf 1135014319756378152) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325179) (lf 1026930677478359080) (lf 17114325179) (lf 17114325179)) (node (lf 15772442787) (lf 135805524607056) (lf 15772442787) (lf 15772442787)) (node (lf 115457138711704186634616894) (lf 8781713125362212110384) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1315106070263562244) (lf 1117009268907638868) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 110514274869385) (lf 138554572865660) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 846751502105542664) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260685) (lf 990900775847329862) (lf 3260685) (lf 3260685)))) (node (node (node (lf 73733) (lf 3211615) (lf 73733) (lf 73733)) (node (lf 132504104607913) (lf 123159664394326) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976631495) (lf 1062947927746248716) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192074417) (lf 8117459182130410602508) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147957893) (lf 15033172035) (lf 12147957893) (lf 12147957893)) (node (lf 9224227824150620029082) (lf 1080987066340999196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298154428528259072156) (lf 107764152664132) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389615723) (lf 8707854079378573721626) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286285) (lf 878307492130979886) (lf 1286285) (lf 1286285)) (node (lf 12953575613) (lf 109963243782196) (lf 12953575613) (lf 12953575613)) (node (lf 130307766132963) (lf 1112518865097424988) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841377) (lf 990895278289190972) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 2751782921) (lf 131956697751652) (lf 2751782921) (lf 2751782921)) (node (lf 1679555) (lf 1080989269927690336) (lf 1679555) (lf 1679555)) (node (lf 9150634525732254580904) (lf 8117459179931387346952) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309861) (lf 8781695123058330501190) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3260781) (lf 10134560903) (lf 10134560903)) (node (lf 12685090997) (lf 139654889193596) (lf 12685090997) (lf 12685090997)) (node (lf 8120868889) (lf 999897533902471194) (lf 8120868889) (lf 8120868889)) (node (lf 2007219) (lf 9445723834631716569100) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 1135014318682636312) (lf 14429659287) (lf 14429659287)) (node (lf 139100906021045) (lf 109962706878504) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245099679) (lf 1112519962998456388) (lf 122610245099679) (lf 122610245099679)) (node (lf 68727732019293) (lf 7305793455477668479024) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1302683) (lf 1008913531397734458) (lf 1302683) (lf 1302683)) (node (lf 811075) (lf 1117009267364134996) (lf 811075) (lf 811075)) (node (lf 57731273252903) (lf 7231754255613330292744) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304358904001) (lf 8781695117560772362300) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1044936280432255142) (lf 123155503644696) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1062970472097415308) (lf 630578722608611336) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1126030764565946594) (lf 9445723832432693313544) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3522869) (lf 1071986461069115472) (lf 3522869) (lf 3522869)))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (node (lf 2023615) (lf 9150593950447406153752) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 990890336124108848) (lf 16846151899) (lf 16846151899)) (node (lf 8389566517) (lf 8191147086930162090010) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393353) (lf 878300894658461736) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808193998979228) (lf 9150395800859894513704) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321745) (lf 1071965570952183878) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653533) (lf 999895880608383024) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12953297049) (lf 1144021520621748288) (lf 12953297049) (lf 12953297049)) (node (lf 8412670170696942895236) (lf 9298167921729048674362) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 8559982879317617229832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482761497348356702400) (lf 1071964470836330564) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 129754184654988) (lf 13423149096) (lf 129754184654988) (lf 129754184654988)) (node (lf 22549241934) (lf 990890333439754248) (lf 22549241934) (lf 22549241934)) (node (lf 139104127590573) (lf 8559982881516640485388) (lf 139104127590573) (lf 139104127590573)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 167129056133160) (lf 123158187999296) (lf 167129056133160) (lf 167129056133160)) (node (lf 14295916741) (lf 98415686582284) (lf 14295916741) (lf 14295916741)) (node (lf 140203773452463) (lf 8707709956493916209164) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13825851526) (lf 1409091) (lf 13825851526) (lf 13825851526)) (node (lf 16711688377) (lf 900822190524940316) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 1112510066856788028) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023639) (lf 8117459189826991996954) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069837) (lf 107214464712756) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581121) (lf 9150593959243499175976) (lf 1581121) (lf 1581121)) (node (lf 7047258211) (lf 135805658841168) (lf 7047258211) (lf 7047258211)) (node (lf 141304358887647) (lf 8117450201319434911804) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6912598055) (lf 131955758227542) (lf 6912598055) (lf 6912598055)) (node (lf 110514207752328) (lf 9150548947436481200212) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905372803301) (lf 8707709954294892953608) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162395) (lf 1071965570347958342) (lf 3162395) (lf 3162395)))) (node (node (node (lf 565253) (lf 3375461) (lf 565253) (lf 565253)) (node (lf 1080969475564880040) (lf 139652339056726) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1108007568553951382) (lf 1112519959240359948) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419347121) (lf 8781541968785162420236) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 954848893111255172) (lf 1966147) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 35738222026805) (lf 1135039057962696732) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701915) (lf 990899678147739716) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114833147) (lf 8707863086577828479002) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832345229) (lf 1135014320159031342) (lf 14832345229) (lf 14832345229)) (node (lf 12953559225) (lf 963872586382098490) (lf 12953559225) (lf 12953559225)) (node (lf 130307766132933) (lf 1062971569863491678) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023611969) (lf 1071960072789819452) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 3825541129) (lf 131956831207491) (lf 3825541129) (lf 3825541129)) (node (lf 1794255) (lf 9372063005305799114848) (lf 1794255) (lf 1794255)) (node (lf 7449976939) (lf 8781541966586139164680) (lf 7449976939) (lf 7449976939)) (node (lf 3244331) (lf 999920069864292432) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3211631) (lf 1368199) (lf 1368199)) (node (lf 466983) (lf 109962706747416) (lf 466983) (lf 466983)) (node (lf 1794139) (lf 1062947928685772826) (lf 1794139) (lf 1794139)) (node (lf 2056419) (lf 9445732841830971326476) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 878307490923020316) (lf 14429708439) (lf 14429708439)) (node (lf 106115557073053) (lf 131952939434024) (lf 106115557073053) (lf 106115557073053)) (node (lf 8265145767599913156766) (lf 108859637760070) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68727329366109) (lf 8560172052492199690288) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564831) (lf 1135014320964337722) (lf 1564831) (lf 1564831)) (node (lf 1859779) (lf 1035953270164340836) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118569510) (lf 8190984947447971807240) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304224686305) (lf 9445804925813288452156) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1044936280432255112) (lf 98966515908636) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7449747535) (lf 806241099449761800) (lf 7449747535) (lf 7449747535)) (node (lf 200119438647402) (lf 8707908112678497615880) (lf 200119438647402) (lf 200119438647402)) (node (lf 3473719) (lf 8707863122861712195676) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515577) (lf 774711505353768988) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1044933531652653104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114389) (lf 9445525683944693301274) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437539397651) (lf 878307491728326696) (lf 32437539397651) (lf 32437539397651)) (node (lf 8523358271) (lf 8264979106917989695528) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490653) (lf 120958292295760) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664527037) (lf 1153018270220681264) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105563720745112) (lf 123158725681248) (lf 105563720745112) (lf 105563720745112)) (node (lf 12027736550504854511682) (lf 1080987068756918336) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731273498665) (lf 6936768480020026228744) (lf 57731273498665) (lf 57731273498665)) (node (lf 3318163) (lf 8707854102468317904964) (lf 3318163) (lf 3318163))) (node (node (lf 1433647) (lf 12483657786) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1062947927477813256) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 6936768482219049484300) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3260741)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 106114751783085) (lf 139650862661696) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416773) (lf 1112510063635562508) (lf 16443416773) (lf 16443416773)) (node (lf 8855513644349823500462) (lf 882782498147827724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237139) (lf 13087703092) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 1062952878165819452) (lf 139103322218701) (lf 139103322218701)) (node (lf 141303956185273) (lf 990876586591518746) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1279072875734867980) (lf 125357413204068) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 70922862567473) (lf 1080990365681238056) (lf 70922862567473) (lf 70922862567473)) (node (lf 59930430971973) (lf 140754065293392) (lf 59930430971973) (lf 59930430971973)) (node (lf 140203773386943) (lf 8781532987974186729532) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15503532199) (lf 1026943873429831776) (lf 15503532199) (lf 15503532199)) (node (lf 647235) (lf 1135039061720793172) (lf 647235) (lf 647235)) (node (lf 136904835899561) (lf 882780299124572168) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375389) (lf 8707854103567829532742) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1155205) (lf 3408231) (lf 1155205) (lf 1155205)) (node (lf 483379) (lf 16107995236) (lf 483379) (lf 483379)) (node (lf 6510272597) (lf 846775146571595802) (lf 6510272597) (lf 6510272597)) (node (lf 1153054011731837104) (lf 1044912086343876620) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 954862087519273092) (lf 17047249022) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 68723570860085) (lf 131954818400286) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 1044942877702815812) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816747) (lf 7231970450385677025328) (lf 17114816747) (lf 17114816747))) (node (node (lf 14832607389) (lf 109964250480692) (lf 14832607389) (lf 14832607389)) (node (lf 12953526449) (lf 131954281644096) (lf 12953526449) (lf 12953526449)) (node (lf 1099008067021611234) (lf 1071984266676387944) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926620958785) (lf 8707854098070271393852) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 97318121824393) (lf 1144040762276560998) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925339) (lf 1135043461646352504) (lf 1925339) (lf 1925339)) (node (lf 909419) (lf 1044909887320621064) (lf 909419) (lf 909419)) (node (lf 3440943) (lf 1153042459476590672) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 1515687) (lf 7896161310237346398232) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 846775148047990832) (lf 6241869851) (lf 6241869851)) (node (lf 1859763) (lf 8781713105571002810380) (lf 1859763) (lf 1859763))) (node (node (lf 3825410057) (lf 1135014318951071772) (lf 3825410057) (lf 3825410057)) (node (lf 139100905971885) (lf 8412499016312405999656) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371950412022486253726) (lf 999907980940656710) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768237) (lf 891809488611885104) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14966579351) (lf 963877535526600768) (lf 14966579351) (lf 14966579351)) (node (lf 1459221259480481796) (lf 139654084264062) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407277777095) (lf 9445363544462503018504) (lf 131407277777095) (lf 131407277777095)) (node (lf 141303956250817) (lf 8560181070686570725444) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 163834346553390) (lf 117658213859356) (lf 163834346553390) (lf 163834346553390)) (node (lf 14966972615) (lf 882803942382665736) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091627) (lf 9445804897225986129928) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440955) (lf 8781695135152958406748) (lf 3440955) (lf 3440955)))) (node (node (node (lf 147336437276676) (lf 3441021) (lf 147336437276676) (lf 147336437276676)) (node (lf 4362543145) (lf 900812294920142876) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605853) (lf 1112519961656279088) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549813) (lf 8191201130125690634266) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404368998033204142098) (lf 1008913530189774888) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523341871) (lf 900825489865179176) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668572) (lf 122053777408080) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345131196) (lf 8781641067768174051376) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123158188507288) (lf 16107765955) (lf 123158188507288) (lf 123158188507288)) (node (lf 98531217821735768159698950) (lf 1144046259633373248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621353597059760168) (lf 8117360100739585015816) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3178761) (lf 8707863109667572662340) (lf 3178761) (lf 3178761))) (node (node (lf 11142328850567662002214) (lf 16644407416) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698586323) (lf 806229005090111500) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324327) (lf 8117360102938608271372) (lf 69826438324327) (lf 69826438324327)) (lf 3211591)))) (node (node (node (node (lf 1597603) (lf 3195229) (lf 1597603) (lf 1597603)) (node (lf 132504104607919) (lf 1966280) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376054855) (lf 1044933529236733964) (lf 6376054855) (lf 6376054855)) (node (lf 132507192107241) (lf 8707745985290935238668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147957907) (lf 1638467) (lf 12147957907) (lf 12147957907)) (node (lf 94905178124558541550665754) (lf 963880281889751068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344076) (lf 1153024870713393212) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1121531563521933496) (lf 1071941381092147226) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14832345243) (lf 16107724972) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664705601592) (lf 9372080988917983051816) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 1112511168515915868) (lf 7852630117) (lf 7852630117)) (node (lf 9445881518900173848766) (lf 8191246184813662093372) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15503581351) (lf 1117015865977405536) (lf 15503581351) (lf 15503581351)) (node (lf 876611) (lf 1080990368768245846) (lf 876611) (lf 876611)) (node (lf 132506789159081) (lf 8707745983091911983112) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490079) (lf 8707863110767084290118) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (node (lf 1466531) (lf 16913399932) (lf 1466531) (lf 1466531)) (node (lf 6510272537) (lf 98416626106394) (lf 6510272537) (lf 6510272537)) (node (lf 2023669) (lf 8191345237617185357836) (lf 2023669) (lf 2023669))) (node (node (lf 5838675991) (lf 954870333587488792) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311901) (lf 783720904437121064) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025195735) (lf 1062957272185798724) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846119099) (lf 8191201142220318539824) (lf 16846119099) (lf 16846119099))) (node (node (lf 52231030431771) (lf 1135014320561684532) (lf 52231030431771) (lf 52231030431771)) (node (lf 1597507) (lf 126457260376166) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611204) (lf 1153052358504087662) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 141304359002353) (lf 8707863105269526151228) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 128105521225897) (lf 139654084452478) (lf 128105521225897) (lf 128105521225897)) (node (lf 13758931085) (lf 108863664611398) (lf 13758931085) (lf 13758931085)) (node (lf 15906726115) (lf 8191345235418162102280) (lf 15906726115) (lf 15906726115)) (node (lf 3309873) (lf 1153043558988234832) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061028098481635332) (lf 3424627) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466535) (lf 8265105198911463276568) (lf 1466535) (lf 1466535)) (node (lf 14832853203) (lf 891811144321777712) (lf 14832853203) (lf 14832853203)) (node (lf 8121131109) (lf 7231916395095520575514) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893321) (lf 1135014319085289502) (lf 10268893321) (lf 10268893321)) (node (lf 9298023808194401697964) (lf 9371729708147047514152) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329693) (lf 1062958375723958342) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067049149) (lf 8707755012281399296048) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15100797085) (lf 131954280783936) (lf 15100797085) (lf 15100797085)) (node (lf 125907571875973) (lf 9298167918430513791028) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 7305604282303086018568) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482770506747171700928) (lf 990899676335702084) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 130304007577741) (lf 136349911810076) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827023) (lf 891787500996575240) (lf 1827023) (lf 1827023)) (node (lf 139104396091621) (lf 7305604284502109274124) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375425) (lf 9445777922907221852254) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639529) (lf 837764099160358940) (lf 8120639529) (lf 8120639529)) (node (lf 12839366271999406669852) (lf 1112496872717058108) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9298276040562678857908) (lf 7305793443383040573466) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008792731) (lf 131954482937896) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 9298023796645367906344) (lf 12953575583) (lf 12953575583)) (node (lf 15772459235) (lf 135805256138832) (lf 15772459235) (lf 15772459235)) (node (lf 9445872510601273245884) (lf 8781650074967428808752) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 160532187643908) (lf 139651400097918) (lf 160532187643908) (lf 160532187643908)) (node (lf 8486430125394151096454) (lf 1035953272043389028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 8781442887394336833544) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326217) (lf 8781695121958818873412) (lf 3326217) (lf 3326217))) (node (node (lf 16040468655) (lf 105565196386356) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 846775145632071692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584176538449985582) (lf 8781442889593360089100) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p40073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c601280790f1244be41587bf225b06ac10750cb90822124436882b0f1e1e24865512ba23e01e2151d10d017a0a8a894c6d10226449e2e7900100f54496195833904d9448e1d39121848208fc010511fa002173a845d0ff1fe902f61e683bf077614341d291252246014488e911f011e02340ff8201224201441e684e7017a347c68d8dbf21fe00d41c3883f81ce01aa286c4e71c7d02f601281b507960f341e7839b09ce3f3c68c8d1d00f241143c48783105621bc42487bf107e1de42e6821300ba018c28682eb017a010406b844904a215e43e9908b0aa144961e583cd09ce3e4a891c3cd079e139c7e8512189ce3bc2822c0252089447e2738fcca23b155c1c2837e85470f2c1e683a51eaa0144151808ca23701e488cc789222f20ac3d981d485470f341e58f5500a20e94151808ea21f1b0c2e742a3879a443c1e183cf1ef2443426c81ff04020c246598cb5028e43fc19c82a30dd604c40bc82950ece18243b042a39d0a32cc0f48f1105460a644f7510da21a0f041de84e7222313b47b9510d87820ef41e69111221941160da9044a22b20ac3df511187820ef426c83a9074a4444889c70f02a2134a888c3cf09ce3dc2887c3cd221b139c7b5510b82a2133a884c81710460f941cc847e9fa7441c88484e109ce3f4a884d1071f6e136c7df510789c613b42748faea20b0f14044510383860394037510180760eec2098362a1ff05340a7826ca1fb06342a550fba002173287cc82b109113561df808889a313541d784d0a1ef032c21750918d160c1c848471d8d161c723cbc23d0f2d43d64368776a1e713c425250f180f243be3c587dd102e0f9a876c40106a943ae3c585b30fba202e40583a2a1d30d0401683e506aa439e864880ea1cb00b4871c07921c30f9486fc78b0fba205a3eac28901591e5e18282a28d3b1a2434e41158faa21fc3cb8114a09f1a2482750dd80f21e1402e90db90c61dea350c689051e166c35050a78d121a8243ed0a710f943664378842a02b1a2480a5093a126091286bc2952029433e2ce90ce853f08dc076829ea1ab08dc14f50d38fbe434643f887ca19f1a24149869aa19b42e403c50cb80ee000c07b50c990de1faa863c7f51081431682f8356a1870d0485dc02d217601da827c5a1209d430606790bf87ea10c285ec34100f242ee1aa90b98f161f743f950b7904a21b440647e58fca1f9c43d47c590d61f12859c87f0fa916262c490b2a16b19dc05a50b3832e1592858c5270cb51f0e3e18244a11f1a24149908ea15f1a2484750ad8d120a4c335859d0d3542ae1858616a0ab0a2c180822706791f1e12890550f391dce3b987c6848b08d412250a98d161abc38c50a790fe2192852c23d0d760aaa851c7e310d321ac4345099847a4262850c6af0ded1f0e3e18866a13f193c37a509d8cee1be284dc7730fc9426617d82a2a12f1a24336909504ae1a6a42dc6890ce20a2434d47758eea216c31e509589fa1592849c7e10f8721d43e150918d761c723e4c7750f92094241ac87f1069159e0cf86070acd423e335869aa11b194c136508b8ee620ea7fbc23d1fed422611e868b0d76196a125c23b0495421e09886f69fef1aec7fb50858b66173a841c6af0e35420609581788dff118c08146fb8dfe190437d4a7594ea2b8c15a8aeca0ff08f435a82a8a0fb1a3c06383f5085d41ee344866d14b941e63278536a0ef08f415150738d1241ca83ac2eb06470c8c804c25120121f7a52fc68914bd14fe346819b0a0a158a29cc5390c8614fa839c2930cde1a7a838cb73176e1ca45dc506f8256104c250506d8132040a835c12f20d300e404147498e920c0438e5067824e419601b8082a0c71fc42bb876f8ede20fa830d0392076417e422905d90c61fb282dc263067941661e1803720af04d40414ff3851e1a823dbc0391fe507de0fb82510f6e415643587cc86ff0d2c1bf50538d12413a828c039077e0212827c2930d41298e53182650e3d299e32086510831298e345842f0ca21c620e7c1970acd07260e48257039d2976149869e94b3296452e8a63086e299a826c2950d41297e14a869e94b3295c52f843914b1295e21e844314ad412e0cf84fd0ac541263368698a08f00ac822c0792087083c820c78310de1eea148c08d011e01b403580cf06120a447fc503f90da1eaa81ec3410f021fa41aa840100fa042c253503b8682145c01483568edb01e43c2876d0fda0d5a81cc5170b9940de3c3903590a62082819c3410a4200bc1ab50318362060a817c5bd02f6066c0cc8616a05b009c0d8805ca0571dbc3d950298b7a0ee2813c0e101590616017834106ae0614812c7f10f4f20ac3d3502388ca196a810c86f0f59407e23483b89fff00ac7ff8078a03b00bc80dc1ab2033010c02e50178b6e07cc0ea50158cd61a72809c02f035a404628e8182a01f0704036500d90ea21723fac86d0fe9402e2d985cca01321fc3e450078f5621b43c04b3f8a862cfa7fdc30d0d5e3fea802c39b03a9037e06f826ca00721b43c75001909220ac3c44fff83061e143d2c8630f493ff628c85cc9ff71a2c26287410e393fe6346819704d93fde18382aa854f0c1c35d82a69feb0f840494ff3877e0d927f8c68b0c1e3fbe0cf85689fdb2ed42b78b189fd7065c2b14fe9818e10ba7f3c1bf037209b218ec271055e0c722a5c4f90a95) (ReplayFast.packedGroup 6 0x12923e3c88107520eac1dd8ce3239244dc7c68e251ea21b2c7c884f50ab31b2c7c8802d199a334436183c9073601e43c4882b10921efc3d990391f1618943e386190c2e1c442ac914b04b20134845514ba24a09b434b87668f8f0e6c0f787c6a26f220436183cd1c523e7c7aa86cb005a01e47d1878b0fba1fcc27a839706aa339e200812b0945338e4408ce31f1a38943658f9107763d440168ccd09e244dc25583c902a245ac04680911b4a013c02681ef00f244943c4878102ea20ac436810b0f7e1e3c6678ccb08e20e64108820f062a0acc18881a901823a3408f919899c713c41d4820707920f3c6718fa902a2024426986092345338e44086cb079e13c489b83a9079205448b5808d0122134c2678ce7009e01341858ce30216467c0b84ce79c6245047174ce387920f3c25588810d9605448bc807b0f1220ac3df9181073601ec3c4882b109217343c1886f0ef21e04436878f0f161f7440b83c902a2220436584ab07761b0c18a82b30622339c049803d19c645d42908f5c99c7009467181a900b9339e03d878910561ecc1cd81ef03ad338e1e783a90732338c67380c11d2a0fb408f914aa39b00b4290876ca39714842e651c9a38e3e3c1ea8f88a38f0f3c1e68fa0a38b20ac3df81f30421470e22e91752142134a8e0c1b500b9450627991408e2f1c5c26951bf8c86193c37e51bd9f3e44a47c951bb873638c47d591291f3546e61cd8d491b5a44a46d351b78e1e18628dac48f077146ce27891b1877641ba8d7c6b5054946b61a7865aa31f046c8c78082a35745f48c585cea3532bcc1578ae8a1eb43d43d5518d89be120a8bec39b22f9462e81f88409103462c4408f1aa317463444083c9231646a40a38e8d022241647c351a9821646240468f87002a003c08880831d1a463e1d48102a31722048c5813b028e0e6c1cc8f8d22863a328c5c881231a0f248c4839b07323e348c78f870b9e0c3c42388531042120c26c918aa31b22048c68f1aa34b0384035518d910246948c64e919c52043474851a5879238948d2810d22d6051c74651a783de0c3c10851a59f1a38948a78da4a34707a44fa51a187363ea471791291f31467e071826d0cb210c28cec1e5010d463e8c7839b23063e328cdc1ef03a9466674691711f0d465e2008484a31f0f248b58da4a31b22047128881073601ec3c4882b1092173c7c6515d8fba1e2a865c10d00f52206440813b079a0e640a881471e3e4574748884110da1e3c8c690cb1c5146361cc829901f2044482c8f92a287450c2e7516790561efc8c0515b8f5621b43dc5143a2862102865c10d2195207e437881e9f5b142c1b44881879e459c1e683c911023c7c7928c8322be13cc7d64881879e459c1e683c922d622046d48daf17c236c4279870f1f5b134c676c4d108ca023451dc04d086122061e783cd07920e6c440915b1f3e3e848ae914f1082210c714886d10de1eac3dd809103de084410781b503ae3e7415882990c4a3a4408d89dc91030f3c1e69167231a081c1e4839b1f5a3eac67686fb0b9e210c0488a3f10de07bc31d86070c121eec2b58a3b148e0844107818d0a9e0bbc384883910d622028adc3cf079a459c8c683c909e6456c046804f009a463c8cac70f09a6134423291938d1e10c28c7cce919ca44948c5c12702e9456e1e783c922b6462c437870f0ef2134c26883b307520edc234868f231e38b4749802500f21e2441587b3232345fc0498619007a189402e81b51f49463e1e4839b0732173c8a78841108a211c7138ddf10da218c42981110f561fb44108485080245fc04986190c3a003c02786251c56425481d83691c2946361e49189231646348ba8f9f229e38a28c6cfab229e38c28c5cfa9229e38ba8c4d057230f003c0465151908621bc8a85185908e40d424151838b9e210c43787bb230306ac109517f873607bc8bec29903ad45ee22e84d2a2f336a46d78db122eb11743879174a2ef11748bac4ef09a545ce27583eca2e3026437f51678736459c2e7884310de45be407916ca29f00948a7516787923c8418b916f011a003c82b8f9709d6459a8b7c3c922b621bc3dd8211042607bc0498045035636b28b6c4ed07d9456e1e4915b22d7011404651679e420f347cf9167021604447499169813211a408151678732120c8b2c82110a6204c1f6516380f645863c587dd102e0fb28afcf250e1e3c8a8aec39b0b9e3e7a82bc3c320ad456e3c188430736173c6d68e2d22b3009403c5157835645561f6821322a7445440a5151901e0fb28a7c39b22554536347868b09ad452e1cb84d9094a128c05e8401217544de1d483a50d1e1a2c266513584be195c2b1510d805214740d89063a0c60d5a151c0770f021e0c436886f0f1e1de407b800700b902f605e9135226d02f6151910d01790a8e27682a2a28f04c40bc42a3a26e0a8c1e68f7b226b014489a513789ce0a8c1e5913709da3d7289bc2a307960eec2768f9aa227009402e42a3854644dc8899146a2930254057511389ce0eec1e583cf09b20ea41d291131f31451e89b82a307960f3c26c83a9074a444c7ad479390a61e4a3e3c2110566075a060c0f901f603043e38142a28b01ec3c0914390da1e3c14c80f8a2831c3c269513f8db21b9432d513d80960e1c1bf513b835a411a89cd0d3063d44de02882a3226b0e94899c1510119)) (q (ReplayFast.packedGroup 6 0x10c2348c08d009a13cc8ca4315a0ee07bc103839b062a1a442e74431811a01346838fc909e61c3c89b84d108ca10c2348c317061e2104421886d10de1eac3dd820f036a45f461f8c411d423a6c13684f30e1e189434b8764862b0acc0f289ee862321ac41c41a9879202340078015231e02440f7918907363f1c7da8e9f01831b448d540598ab20f441e58059027605440a38e991c6a04341cc914480b315648ea83d107960f248b58059021606a40608d4b021a45c46b041a983523ebc0898e348353042c0d48e33022245a46f041a98216043408991e88183030408581a91c6a04348b88e9883530c541e49175062206a218ac10b1c7204348b88e9c86230e6c36591828353042c71e810d23c103061e4916b062e03046a58db51b7a044c8ba8db281830afc18b83c903520304188914f02263eca188ce331c7a044489b84691bc106a671a914f1f7503061e491751c7a453c7e44059879245ac2ac83cb23aa0f441cd80591a9636d46dc80c1225236ca060c3c922d60e6c8ba8dbd0d96449a02cc0590ab20f2c1e880c103523ebc71a8fbb0da2453a0d4c55900b20f2c0d4855900b203048ea839b23060f2c1e4839b0d961b447198fb700f644dc3c48469105647943d940c1879647541e883c9018238d467a8cf91f76453c03d86c30d961e247df882b09ea1efc108821303de06d40498fb9009e013431291250ec61c448a540c1879647541e484f108ba45d48a680c1035338e403d91670f1103061cd918307960f2436186cb1c7a344c03d90c10f063da44378779203901661e4916b0ab20f2c8ea839b00b203046a58db3225236e2060c55923aa0f2c1e4916b00b20f441cd91e30ab247541e583c922d601641888315062e0c3c1e8839919ee1a446808d051c723f24012913700f611a43c087831d3a21b443782990f1e1de406081a920311a462ac83cb07920e6c1cc85cf10862114423886f10c6214c3bc883d0fda20848a78e33090a100471e84f30e1e44dc1d983a908ce1a4437e86730cd61d943128e37036a40ec80c8e1700460da2348c7630ec218943488e37036a40ec80c857b1c2e008c7d64cf787961b0c68886d11c723f2401284f30e1e01ec3b187830c4a21bc67b8fc09a230f2c7198fb7004a13cc387807b0ec61e0c312886f1f6233de3bc91f080b30c5c1e883cb079201646da91751b7901661888315062e0c3c1e883cb1a2238d47dd8fbf229e009427a807b05661e043c1886d10de1e3c3bc80591d3233ce08f917080b30f2c1e88cf719e6010c1cc80589a23010c1888315062e0f441e583c907320e5c278845d22ea45347e48e3d1a2a3444689914f004a01ec36182b30f161e043c190c10fba21b44378f690fe61e3c3bc835500ba10040d484a30182047c75051d587a60f441e5839b1f8e38ec7de815122523ed48fd810b021a47528fdc39b07960f4c7e38e3b07920f447de815122d636ec01280790f1220ac3c1886f0ef21e04436878f0f7e453c8948fb523f646028fec3f50cb547ee1e883d307963ef427880431a1234341cc830f062a0acc18891fb00b303040d4805901aa04ac0b951fb9d3e047c8ea51d3a3a63c328fcc1e520a147d631291f4a3ef142c2bd5185a30a173a8fac6970ebd47ce3128f2aa3e306d480c47ad841e1eec43787ad03a947be3ca91ed90561ece3d981d890bb217431e51eb873607bc10887bb2042075a8f4d1691d2d479e14c8ea0a3cb0a6474b51e39f5e38d48948fba8f3f20b43cf51e1a2e23a828ead1711d3d320e1a4838b2201220628585cc8ab3156479088811e360f3478f91d51e3a1b2479284f31905457e23f8ced903e203a641c5591e360f3c1e68f1f1e4222048ea8f1d0d92457c7928f2319060f240a88ced226d477e0aa9168a3bb210c437880ea34f1d8c8d38618a3ab081c8cc91d4a3b700b48ecd16100f147562ac8f1b1c0a0f3478f83cf1e460f248ea8f2502a245ac6c291d7804a01e43c587dd102e45b2860c3bb2181475622e83c9226d474e1cd90390ef7210443687ab03a9018e431877b00c3018c0008060a3a300f402e51cf83de41128e0c0d502ed46f608991bb880a430a862d0390a2e4312860c3492182127a8dcc411081645e28d0c349233b00ec1b450c18822102c8c84e918d1e4302671c86d0fd133860c9820494774534267808d07ea28ea152c23d0549156644082070ab233848cc8ce299c322041e483cf079a46748d08e910d860544048808d009e01348dd86d119c2337c7d491b91f5546ee0a88cd319aa3e647cd91b9a24a080c279870f0ec205dc14a826ca3433e4c3688f9ea33f0114047519d8ab2081c8ccc3c3025e4672879c45d21e546468bc83b8a17f1a3c85f51798b8a170c32d47c7807a016a2acc88107920e6c2ac87c719c60f3c1e691a11d2246ec8bc81510e1e44dc8b583b708d246e401280790f121e0c415886f0f661de48cc912923223a4a8ccc3c91d1e45fc0498619007a18948e08f94a2f30e6c8de513782a24502748c6cb0d9a3e5a671cf8d0da23e1a3e3ce2d0da2389a2acc8810f8e338c8e48e911f1a15647124849a2fa0a643d8879301f115663658f9109ea1b0c42483b70ab23d44095908b882612a2748c6c3072e0f347148f9f0d963e8c27a884908c63a4409584a90802104c85d8f5490931b0c4244ce38d86117427888498256) (q (ReplayFast.packedGroup 6 0x20b43cc483190b220c2415c87510b9209643a88728f3721fc3cd481b9056220a40cc86310351fe643187f887e721b41f947cf90da1f3a3b4c86d0ed12026436884c900f21b4412463d90c218f2402c85f0c790fce40c83f28747201c1d14803900a0e8a400c80307451f4640483a28f9f20041d142518fa209423e6c7cf04a11f2e3e682508ed71f2c128400d8ed600323b8c77100191da63b4800ca1ef00d41b250d78d12435a350c7570d4116263468588a12f0fec87b50838d16420a2b3c68d0acd15fe2bf9096a12b1a3484a50558e8e41523a4c68b0e914136344904ca0931a248244ff38d123fca52ec68914b9412e346904a839f1a340e7438386960e0a1bdc34b06f51c663458718855708f415542a9847a0aa2390c68b0e411c6e345871a87ff0d341ff469f8d121a7a34dc6890d351a66344869886c70d241b1471f8d161c7a2b2c68d0ac93fbe3468fee8ad31a342b445618d1a15827f5c68d1fd5158e346856287030d2c1c0437d86960df2284c34f0a110d861a4836086d30d241b4436786920d9a1b2c34906c905ee11f817a9fd31a3c7f4442d8d1e10b221ac68f086910be347842e88671a3c219513587c245c2326c64d226942b63a590aca0f7165c83d47b786921eda429c401094116062c08f1b1d763cb46458c8700a20f6c047808d03de07e40ff813b028e054487f8f2f1cea3ca419b85b308b604ac42980e302f1214e26c84f51e621c0c428c5ff09762144414c8531051473686487788f071e0c3bc514b86824732885c3d90771210e230914a8fdb1a4c51e45819d7616046458c8702561fae070878f037a06dc87f920302dd160679691d51c0e361c02180250b023c343f6810b19c60d0c73a85b30fd613c4794845b083e0e8c1b8880310de1fda3f5c34322160dc43fb886f10861fac40185cf06aa0e8c361844f0802128a885c41b083e3ca41ef845d22152a861d283af09411fb66c3804323aa381c0128f0d02560d0c1b591e910c61fb43fc835506e20e3c20f84371e5213c4550519d828e1bfc0ba8015013a0ca419b808b220307e4136485590562152837c5290a62196a3c5c34907260d922c0c3bb0692361c0218f2d06860dac3c5810b20de0dc43fb886f108647ec8808413233a0eec28585810b22174c2e686c30b5a16bc2538f2f075e4812906c7030bfd47ee1a491fa8f173cb48ea8e071b0e0094021834300fa1e2c3ee87ff06e2482e20d841f1e5248261ef845d09e2442a903c3e1240b07fc30b5203a1fe0ca410d826d009a022a8eac34320d6415c8ea8f0ca40304ac0708178a3ff13c479451e181c247828f8c04723e11e0e437878300f147ee1c99100a0df0eec20f906f1e5147ce2a085a4a3ab008c8ea51f1809209b28f0d1e1015d47ae2d785fea3d31e1403e45758a8615d28f2c02b00ed41be22e84f120dd478e437878300f5478600a8068a3ab14842d991c986ae46ae82f85cca34f00c404151998876016a039c02d00e546560128072a30b0d24880477f8fba1dfa835c3bb20d501ce877807680e301c40078072a3071b44241517d8086444a806c2510c7a40343e54849873221228b8c04f0402023a8b4c2850159459e1fb846ea297117c32d476d805a1db28a2d1c907a20f4c7de5143838609b2893d02b0f291f4e12887e70fa51e4643787908b5716ac2d484fd0ad12cc614c8b30a1db06d403050418ef23eb64378782991f3234647826c9d470d341dc4d15804a47c2688cf0f0d923c62153c23d054d34164ac89670e56258a410c82110a61fba680c445090933de00a808c99cf339c71f81111bc9339e08681131d45338e0a3917095731ae438e4a0f8da2173a41cc025036a01e482082128547009415147bf96362c443958b1e8f57338c3d547b3861608123c7c0450d2300cc03445598e22080c30c439791c62444104890c862b0e6c1cc86d1230906a650b8a0f0e56284a02cc55907a60f441e58207079201647948f2d1e5e05448b581a902160e5c7039199011a024418a8f27002a003c1018f310df6463c04190770d9239d41df838f157203b45b2439782160f2c1e483d11e5205448b58d87004a453c03c86c30f161f743f983971e4e10c608791691ce90e5e1e583c907a23ca41e98f2f1916321c1cb84f108ba430425190ed1e1906a62ac83cb00b20f241e88f2907a63cbc796820707360e640d48e0723323c9c18a8f310d92173c4238853104213a4241431582a21a420d4c3cb07920f44794815122d6361c02183d31e5e00948a7807b0d861e243c1882b10de1efc3bc81a91e4e1b2479884f30e1e44dc02e83b7036a47cc8d341a98d860f2c1e483d11e520f4c7978c8b190e0e5c278845d21823c3467390ba818303840b840598ab20f441e5820700b206a40608151028e3a648cc81111f5d06a602c855907a20f2c103839b0732030409d8151028e3eec74c91991f5e1b448a140c180b215641e983d107960f241cd918922d602340488015001e07bc8c781a9018210c418a8db923563582060c39b1f763ebc0608e98862b15641e5805907a606a418a87b288631e3c7d986cd08611ece2ac83cb00b20f24046800f002a463c04881ef23120e6c10887bb10de210c3d9878f0b9d1ece8f582991d391e3e36586d10d223eda18ac059079202340078015231e02441018559079601340278317062a) (ReplayFast.packedGroup 6 0x1c3c26641b3a49e3c9c79680c11c0e48dc8348f0d068248540a88f29028e39d422d85b31006417401785210365493e06090591c0d48f636185d0a42b3cb491e924f24c20d0493183a5012207bc2d99214a4df068c107526d8d92174a90ad21503a949ae2798f28a42b40fc81588410fa2495490a5269802a01aa933c30f02e549962ab837aa4c703048338e06a4c303047038f0d24bf0efc833525d89b611fa80fc3dd203d496e33c8536a4b310041b45257876e21aa92ac6c90b9d494e1b1806b20fa0df2928c50b0305493e91e80c11c0e491c793524d8b661dc4405524ba39a0d5a924c2870495491e1f09188a4830e94041523d9e5a3cbc2d792411e4e0304703902f1e360d0c91b90691e1a490c91e52458f9e2102921c45708a239d48ef8f28a48303047038f2d1e5e16bc82b906b00463c348e4c3410a42472291fd23b03a948f63e78841239548ee3da880aa0d30efc8345239824e020291bc0c1024e381a91ac3d502a23ca2919d21f1e1948c61db8612a45f043c03d522d89ee05c2915c82b106d489e08c906ca28b19448c941b3880a0d62060c0c11e4e06cc1cd83c9228a05440a38f291cea0f440878f1b00a201ec3c4902b2336023a8a2d145036548960f791308367030479381b30276051c73a810f244a1e0403d522581823c9c0878f2d0b6648120d9c0c11e4e3cb49138ebb036645646c3916b008a00cc07083df07c20f6c045806b00d23ca47978f1b03de068c22885af0686338c3e888410f7221542e7820d0bfe17f436186c9061e1c042a18f311e56167c2d0875e83673cb40608f27244e3aec3c4878121f206cc79783e122d6361c91285b30b9e1f3c3649215a42a3cc2912c34106863c3478d80511fea20140f790451e5506ce3c490f90f02489c75d85af0b9e173436486c70d9e338c8b58d870f02338c3c48855222a45746428c89244a02340f780510bfe17f410782111e3613e40d982ef06860c7c3e787e308a61f72671c3df07b63ca478d845119c5489e25a8f2f244e00ac03e810b021e39d404c906d02020ebc35f8091245307ec15252278b5e1e248ae902b23364896045809100a20f7c78d8f2906861144405522383aa0f6c02881ef01254886016921f880a0d5290ec40f0cb5486e19d8629045d450608c9140a43311a44355009a0120c7a84dd09b0c79485e3878762a42b113c228886b1e5148168018457240a03da909c67d04954846200847ea41f400c22b80fb240b002c3e752038a860dca8f4c37323ab17f442a87fca3a7113c22b906d1ce945d601280768d23038434840c181820f241cd8f2d22ea054479483d11e3601448ea91591b0e0384019808f00d607bc1c4838723a63caa8eac78921f2173428591c70a423c328e3c3bb0076104c1b451c383fe023a8bac0c1228b0f2452b916b1d76361c02c915900a21e240499115211707bc8964b21805a0d5255ec7e502f1298e2d987ce92930e148c2491d8aae185a3f2c0db01c609b22c0c3d906f912d60ff83e1012103060958075190e322c2c08207018212d48ac8d8701c21e3c3f290ff03860a2c1498f2b03da05e427a8f3111a718ec8a247e5840e44d40c981bb1e5e07b431a81f3164112d679680c1028e39d40a88f2908b604ec2c08207025601d43c0915d100e12d426c84f5097612e4798841b083e1c0c78d8f2f07b601441c1808f0c0e07a448e9174896b3cb42d9878921f21e043e785cf06821b0c78683bb211503062c0820702563cb464580c109ea13c47988f29096a45646c3916b008a0ebc1f083db01163cbc31b8f1b03de16bc3818343241617fc427880108b639d437f8105212e42445d244b5818213c427a84d90b02081c0958f2d0f121e0481587f5096a1f948d78ff48fcb00f40288f1b24160dc225ac7811e523cc47968c8b1e5e18dc2d787030fca39d437f8463020a425c84889bd157a2e9425a87ce8fcb1e04403915d08b6202c25d88d3137a03b48488948818304ac3f291590182361a3f2c58102563cb43c4878122ba40ac3f28f2f14c61bfc2318105002a0a5c7fa81ef0b66075a531c7f51e5a298c8d7c1ef232b16cc0ea4a639cea0f847968ff5007a014478d834314c63ca422d91758b66202a531c45d14c51f963c490f908e216bc2e785cd0cc607cc42a91150422083c2ff82ef04ee1ca4352831f0fca1b4a8b8c3db00a2024a8a2c69316a5450604c80aea26f00ac03c511d8d760c1c15251038aae0dfa87ec0511009418e0db81bd04d940be1ed80510119338e1a187ce94c7133c20d837094af0f24048808d03fe014479783d31e3528ee1d7902e91070f7c51d487f8682418a43ac3dd23850a46022829090e70f2c8ca486f87960f9a2acc3e10ab121b6019910290d70f748a0486387c244da38bc3dd0e2d218634290fc90bf1a2c53147078892295a2a5c6850a951536342854c8a9f1a142a745518d0a15421aac34106a90d661a0835886a70d041a9435786820d5a34ac6810d291a0e34187068e131a0c38447058d061c121bbc34306ed0dbe1a1836e86eb0d0c1ba437386860dca1b8c34306e10c76174831c90bb04646714859847a46ba426d145105b0f2c8e3480587b244723f3c3dd22e91f6e3f387da8fbb21ac40247cb90d61f2a3b8c7dd0ee11ed63ee87b48f531f743d4480190de2002006c86f00191e8e43787a28f33)))) (q (q (ReplayFast.packedGroup 6 0xf046438c8b256e0d3c1dc844f23a54a0e06083c119c60ebc1ef84a11e52136427a845b096e1c0c7984ff5990a381c7fa8f2725063c346c392cf804a4b3a941cd8722b21e243d380c1077a009494192d2a5bf142c1ab52dd9002209a96dc349077a0ee2964c3d30a860dcc3fb91d38b6e20027facf2b190a361c70380c10782474c75d92db1e360d2c1ed805106fa4b2479785bd0772117c22e9045085e07bc0a68ff4a5b7381c6c38c8523a63aec91b8f2aa3a7474c1ed8051205e023c1bf837d238605440a681f92533158c32a842ea3a7361c795802501823c6c02191d31e1a49d43f487f524e63cbc2de83e1253149ce1e99272a5b3425430b51d39e36361c79580c103624b648e98f2f0b7a0f840ff91350c2e42548e352d99b0e3c6c79580c10c46474c79752d78346017296ac3bd0a5e4b4e01d8364923b16f41ec861f12394b46144869ca567026c1ff527f835649fc8be4c859c0e361c67192b3190a0e14786834125964b3475d52cf880a0d543f9915d22b14b3601281ab22b21e243c287a721b64174030835501aa100405bc17f048602c605b801101614b2e02883db238640bc0478f2f02a2051c0f792350b6e3ca473a92c788b648fa960c1ab208345648209112a19b43341ab4c85990a0e52644c025036249d48e69112990b3cac959834b1c0e361c0128ce3190a32241ed805125823aec0da92c71e4e45643c487850f0e44543d390db206a0174030803f0082035406b817f0306090c3348245007602dc05687c1080202643e492cb1cea024c22b810f03de0a8c176820aa59705440a38f291cea043c92e52c983e64112963c0c119c6321c64592c3238d4b160a38092a5870ef4295853306ba210c25385d907714b0602883db01820ef401291c3205e023c7978151028e07bc2db8f291cea07543d787b10f4a40d494191c700763c9c1b4810f257f100492e52bd88d6196a95dcfad22b14ace70392b3071d4ae625a81ff226a053c0a690ff1fce0cdc11752b7878217a4751c6ed0db6210c751865aa56b051c91352b39b0e3c6c02180250182321c6458349077a0e4c29784311e5e16f41f0861f0bd20ee435992b31d7606ac86e52b387c212d40ff814f02a2053430c8fe724361c72218c0c10a5e0f4c8e384311e4d4ac667180c10c5a490c3c0807d021e39d40a38099244e04041d783b7012217a442cc30310b1490e6719243255f16dc3e7443181820ef401280790862496601d9258a46f49fc68a51d380860f4c2a192368863010c0128ce30f021e143c387f521b640d41b8805b083e10fc79481510862474c23f5293a03a49fe820915899c7049c671526b87c245aa532c7890f021dbc3fa857906de1a4c220843d083e3cc49358a649e5b107c50c4ce39c0e338c085927f205e056c94980351e5949fe67180451c0e042c6438c8b1e3649fc786802d00fa1e248ae87a720564abc79783e1226a45ac8e190ff02b63aec3c781c320263caa957c3430b6e0f4c405919b19c60114047808b07be051c794845b1ce949fe78d8ce3008a321c645803524fe0f8489a916b238643fc0af815b02a205340348f290526078c219841f14a62d242248b4aa4ff381c79785b7255e00ac93f52af9e5e338c01a80c1077a3c6c0228ebb255e43dc036852f039e3cac0f18b3ea55f07cc1e985b707163cac2a185fd109e4ab68109016a4ff338c01a80c1077a01146438c8b255645ac04583b103de07e40fd81d501be1ebc03487a50346085410e927f03054aae022815b029e0534954d06300d14a9e1e092a58dce17a2951c02b254301f494fd007202d4a7601a80e11e594a6e3b4928a99c7049c671528983be4142671cd871c0e042c671928925274a4c786528987b6014404781ef1c0e009408592891e5e470c4028ebb1e5606d4821807ca513381c01285b707b6014404781ef02164a22945c78100f9338e6718f2f1e364a2c6c38e07004a042c03e81e30f021fd406083e10b7a010c94cc623096a07fc0a886171e5215041e8837299c7042c6c38e071e360f4c2db80430686009403e87890f02338c81587690f9e07640ea80f503de39d40a3809099c71e243c0902b0ed2076467187cf1e4e03d408f8e74a52f1d9c3b292958d5e1c82183c3070d761c82945d28b252a3c32858c52d21614a56703810b252746ec0958f26a5230e941d885eca51f07bc107528b81820ef46c38e07004a042c9458ebb035601f43c487a720564a0c80b8f2f0b7a17b430f928d8392278a945ce0701820ef46c38025021604ac01d81191e4e39d422b807d0f121e1c3d3903525060da4200848508fe1b0c27485f30c5e3cc2944d11900f94a1e87f808d012201340fd826ca50b0234026826ca507142c297818303623caa940c3f5085d49fe28585ec8ee30d0402187710fe60d5293ec5bd0c3e17b293dc45701f5037e07380dea4bb114492e5279a2ba01da93bc37124ee0d52939c51d24e549de3fa87e8a4eb14741ab527386ae150c3f492718fea0dca931c4b910521fea930c3bd0a6617c433a8368a49f19d437c5237a2260dcc918c7f50eed295e1de862d0a5e17b20d9c02920ba487a060c1b307920304703923714ae48d40a88f2f1e520f4478d8051238600dc0f28080a42b00dc05a4a5794ae06ca796c387009601aa52bca57205e016475d486b8c4a21ac3879230899b) (q (ReplayFast.packedGroup 6 0x4ae28cec11f23394d9e22e9366a73f0edc2f6539d876e1282044c037026a022290ec41724394e669b883e49c1304bc0434ddba0ce376a266c3dd0999376e06093531bb635146c18e09272f0f949cac80f1f5a44da9c9d0211f5a16cc400807b01e20762704c4d909ce13846c493951b15376e06093531bb63814785802521c6136427384e11e3a4e5478f4ddb808603049a983932726380c9cb83e500760d0c40687f506e2107c7058ddb0f9e38242d984011c1e14bc1b44ddb889e4e646ed939b8232052c8364e09901e207c40683430f9e474c2d685b31c22383c30f852f0bd2471c361847d1c114e662278457236638229cbc4d909ce13847048e0b272b11748d8539381824d4c012938100f14e4634485a2a3ff17cc2f686b123fd4e3e01e9132a4fb14bc93e513387be44ca9c6c15102e94e2e37384f5094a0edc2f453898caa171a9c3c1ef01214e067d69381270b203c1f253838b8216fc208840b0cb54e0602187810f0a1fd486d805b087e0dc29bfd0f90b994df63e7880ca6f716cc28c93798b9a060c3d4c7a910954dde40683e2a6eb009c965937390de4dc63bf8816a6df1c3c268536d83623ffa9b5c6e7093d4da63fc8810a5b316f431181ff07c244d496c85eca6cf0f7c26753658b664d8e2e69361a3ba21ba9afc5b321b217329aec5cd200201e29adc02526b321bc9abd0df00f14d5622b8800a6a70f2c1e683cf1e463ae478f935182a212d29a7c34b0a0213f4010838106fe0f5c84b532386964c8a9a6c55b04d94d2e1eb837ea18b0d0486253498052487a9a3c5bd0c314d1633d824aa6871e940c15341a04a0d5a99fc5c903c94cf620f84b89c0f00bc703533b8b6648fa812d025030507de17881f6a3a70f4c8e95339a202055e0ab808ca66f13f432d533583620182999c46708ca4c52993c5b3264d4cc60cc817a86b300bc2908358a65f299c152532d8ff2200a995c5b31001321e1c58c86a6531c3c30953278f9e21042e65325a2d60c248cf532387b24642148c3db00960dfc148837ca64309d434a531f84d2081298ec13b01ed4c6e3d58356860b0c140835253808a0e1c1ed9252a633077c042531788da11ac98ac52b0a66196a989c43706e114160cd850502f54c4629092e4a61f0e1c8c2530d808a440483180e50f1d4c2e0678432a28706ec8a153098ce614da81cc5b320714c1e22d930587aa1f3a880c08d2202023a981c46d06060a92980c201040609b297fc40d24254406184910087f70fec8c952fd83de023a092c12525f7026408352f98772041c35e82a487ff026c21383fe8f9b20c43e652f7a1aa1f6c31e52f588b603da979c5b703a94bc61f0808ca5df0134027826ca4070f4c90152eda4260ee2975d11d09ad3aee1a18eba88630d2c21852e9880202d2973c05504d94b962d785cca5c70f043768415094d4b8601680770f0a417493a52d38b7a407a968d2b30cb54b2e0d89018a56348cc03b523d8a1648f2881c3d92205061e26f847c8183061c79380c0a02700dc0444f2b85360a748064f27878a419a703d0130f4e1fc493a44318b7a442a043c3c503be021a0c3c43101c210c40c380451c0d338e121817e991719c49684c87877a14bc87b4187886203842188045030e338c0608c8719164ac479381c30376167c2cc90ff22d6022c0b78171074a0ec417e92e106793c9e3c784309e1b107c9414e07806601aa532c28b038d061e21880e11c0e29940c34ebb880a42ea73ac0ad0cfa02ba532c43101c2381c0608a6508620ef487b85330a1600d47958ce31cea01c403581bd002a092c0564e759d7606b47ff4a65886203847038a65030f3c3401692d31e4e10c47958ce300661e3c0d1851d06ae1fc43f987a722ba061c03e8243021e02b404c8e7494cb10c40708a649e5f05441ef916a9e370f8489a90ff22d5299621883871e3600d470392d31e4e4ac40228f2b19c603046438c8b00d2068c01592cb06ba103c20b921325c63cbc0e783d30a86299403e810f1cea051c83683af22d54b8e1de83e122d64b6c0a8814708de078c35985f0a5970ef49658368a5c31d4c2f452d39c0e4b4c786802d246a3caa969c43101c24b4a96ac4f509494b4e2188035008a338c0608069238e104c965c53301620a1412552b18862338c6438c8b0fd5470e1f091c2a5070f4c2a1836ea48700b491ac51d219948ce85c8356a42717048ffc5bf0cb53fd60569213015d361e20f8370990b1a4c2718b9a8863381c0608d87190a3fd42188f2725aa4b3c7864f298b6e45648ae880a886310c475d80c1190e322c79483db00a20dfc2aa91ff1e1a338c966520b9086196c2e083b8a3ff0f04297836108161044421865b0b824b6a794c4311d763c6c79492931e193ca60608abd8a5e471a218cce308623c9c55e8f1b205e4b2c0a38e75021e221a55ec4311e4e322c64380c10c5a4ae4797802506860f4c92187e92466322c64380c10c5a4ae479783d306860ef429792b08863322c64380c10c5a4ae47978ce308620f6c028902f011e0df409d814f02a205340a3923503de07e420d85b704da3ca473a81d5066e116c3d888290972136455e443181820f046458c870c5a4ae4797802519c63c6c1a1804307a610c4786920b06e21fdc3fd87f9219220a41ab83550a16100442e8e7525064b4c2d683b71006128422d91fea5a7) (ReplayFast.packedGroup 6 0x18c444f90591edd227e44f8f8314423c54a58800f226616dca0d8f76944311c415686cd0df62882a62cf65298a387c26c94cfa72a0fb2a66c4930169532e29c8a1ca98b53146cf81b70062011403640eb81d60032a64c099244e11ac37f94c79cea106405754c5836e06c44f354c3802e14fc1bf52cb804e4b2aa60c72f0bfd52fe1e9947aa3ab0f4c8ea947a975f1c0c5d748578f6a215a843c49f094219143289086a97b13f42b041b7836e3d92113d23100bd06de6608cbd043a089c0db8d9ea977139c7b74227844e08740d18cbd19824f4c7ac83430796010ca5d83e7101e203440887f5100e436ca3d8541297a1364a5f816f027605440a68147029e3ddc7448fe708b63df440084bb240616b43808f8107c21872a5fc0d500c152f60d1817901aa009c02f54bb843a4f4c7ac810b10e6049c70f54b9a6e2017280cc043203248c490141b7808a06f40db90ff0115410e821807aa96f0cd4a5ac12902f1451e1989146a96732f466087eaa3df0e74005839f295a0a648f754b1825a52be0ed8080a95b0a6408880fa813b02740a28102a95704b404054a980a2440aa53ce891eee529609191dea94704a419a82e6a943025c06e80b2a93f40dc03d54658b6e5192428c08d011e04ec0f78850a93b0f7c046460187b620544068855100e12ec25b813b0836024c1c181ef0a821802a4dc15f205d4c8626e9320817b0f9c05e83eca9330cd41988638a92f0f3c1e68f78a73f0ea49cf5495806a0d9aa49c6d10b5e447a2a6c18d0a991c2617c87088a9b13e42a6549185a21beaa47c3e100a215741bf548d879e0fa2a45c5bd07824efc55c83b8a91316cc14c87d1290f40ac9fb52638086107c9318370a70f400c81f80f903a604ec9c354858b66520e1f491dd0b9952060148354a8ff0e2c87b53a3a746152aa3ec3c1076e175c253547b80860dcaa3cc1ab00b951de29585331086127a410c355104211f2a3ac08d02ee01340279124a8e70fd4a38c0cf085d51be2419279a4f2208aa12d42500f9444e0da9112a8db0544817546b8dd217aa9b5c45d09de4daa973d42500f507de0fb81d880a7014c9735469877e0d8aa33c1550211519638185faa8c713b41f5546180720da2a2fc0410f9143868708076a2170d2c885545d89f24032a2dc05107b60df2932c3d924c951660639192a8af436c40883eca7334e6402d545583560182a29d03f03a551461dd8368a89f4da41f3544d8776512e01a836880c7018c3c2544987860222a23c6f30de214d29a5c13701612cce24986750de92cae262830d0e3d2c968c9934b085d0a06340828101761f2a540c0670b3e0e4a53fc42f0e0d29f653f8b2514fa0abc5404b2594fe0ac415a8b24950b08ec5998a8516560ae453e4b2d8aae0144591c42f070529fe53f8b2305762cb2542cb33056e0ad45424b33847a08ec5998b23058229faa1dc23d047650ea59cd44716722cac1578b32a88f511c59682b71649511e15982bd1645492e014924b288151160958413007602d2a21d0e707c95106014805aa87f00b403c52158476090490a543d82621bac251543b82620cd437582e0a87306b458a45178a2e41d2a1bc621278550d62938842a56300b495854338aba0e0a886c341221903260648020a0eb148472846e38dc619e4251418b8412062c83a54318a322c1aa17c4e126430f341f550bda1ce0f9a5cdc66126412e4e01690bc971f0edc1d78b8b8d1a1a2c3094a5980a60dfa383ca590e0e2e2c21f843b17252e2e5c7844517351c1e223870708822e2aa16c5af079e1f3aa15c5af225112f609d841b097950a69be83e8a84f04a419a817281ef043c22b80f6a84b40dc23f5423901e0f9aa10c3cd283f506ca0ec80f282d506e22883cd100112a63c28fad20ba203c1aa83e508021364251c4a3075212a2a0cc3090409505e27383e4a82b40848ca541380624c623cac795282340ac0eb540f900e1fa288fd11f00f95036198822ca817047c37f5253806a494aa04c8210909501e14c880b0f6a075aa02c0e3066e05e2a01c4bb0b6e4b72a00c40527ff0d54410847ea5531c0c55551f1866205ba194c0e100660ca419883371fea47c404b92a8a7fb0f1483253fb81ca4fe612380aca1d3138487453f78b6607629fac04306e14fce273840507ca4fc68738354a7df00b403b5241806249048cf53ed99da0fa298cc3c526314fae1f0919e8be71c7c38c82550c821a722f5c5eb075617ca9f4c60727cf067c2b147498d5e13043a44705804244840cc826c8d631ac435983b885ef0bdc38253e58ada152a9f1c203029e02429f0c1f303ad4f7e1c4804b22054f761a483bb07714f6e1e1812f09414f663b287630cd629729aec02b0a324d723b6c3410ed94f5e35690d4a7ab199423d86d2a7a701441ed808ea7a31cfc185860921054f3e177831ea79b190432284c1085e099438e53cb8c0a1c7a9e4c2ed063d4f1e1e683e3216e12da9e2c39b10220f9a9e1c5bd0bdd4f06357871ca31b11448c653bf88ba0f741dc53bd800201da9ddc62307c2185a9dcc3e7073617329dbc3cf07cd4ed628c8ffea767150c2bb53b180864ebe9d692028aef15dc3b787fca75b4da44374ddb9bb60d441c753ab861a1c829d4c4eb07c54e9e25084a9089e1b0c9d2c7cf1082173a9d1c18f03a90c16182906ca74305440bb52b98c4e))) (q (ReplayFast.packedGroup 6 0xc41f2905709ce3ceaaa2cf2f09ed3c961eb83b88f8f040c1d7808c8113551470980891e4e3d32044d5451c26022478c80c10f8e3ceca6a8f431cfb0f3485e90328f8f022478c84051cfa022478c80c1005252043f9905d0efe204479293211e86054489987c702e13c96aa281271c2539f6aa784d901123c6406080291cfa40bc79283cb07ca203c406881121921fd486d94812aab46641b84e7d89b2022478c80c1068205440a38f431cfa0f3422d955387ca5546995880eaa9f1364060803d00863c941ed808f28da07bc7a183cd2a9b54841f2554b880a4972aa2d5451e61552604f8020aa8f12241dc5545aa8a4aec407554581123c6401483e707360f241e683cb1e863c940a88051012607bc88d554388022e4a9b6c51d26d946b61a691acaa5b00a49f951df8242477a7a4c50b290902260448f4d018254b47a487b70a16550c9b28f24aa8754b47a487b70a1602247a6953d8b661734420903f2a653d260448f4d2a7a0e147a4937b804e4deaa9ed52d20a202241df80572a7a0792aa0c0272a7f06aca5c553d840e376a4e3c9c70882289aa9dc66f0d3146461a4840b090e4642a9cc1f3208d54dea178f42aa5b02247a68e13004a54b479280790f1240aca9ac5b32a670754a98c1ef27a554be7d6880f017954b6060935b1c2534563c18d14aa570d0c22883d10f9d48a623680912452544aa94c6170c2a0c342e29527898a1c72a92c3851bb54dee0d8937aa59300ec3c5408981824b2479d80891e4a0f2c02183bd09ce0f94407880d1f5a1fd46c38f4320ce384c8ba810f1cfa4e6e234939aa83b0ef48d052c9a592022479291c70a5e4b2c7a452c981123c9406083cb00861ddc3fa93f508364b2479d8d8724123d0a964c0891e4a03041e59161a1b62044a0b4f4f8e02184a650c0431b0d327e02183432591176e8e987f68bb31fd46c340898112384c1de90668113022479d80c109ce03048b0915887d7043c8ba8fad283902268e38089077a0d246508c9f0a6614ac909884307b60ee2044cf310816117c1de834907b610c41dc8f4f079e471c2ed85d9094e127c08584d907d6203c7d691750112384aa91c035070e0d8aa90d415101d547e04c8108aa3b0fd4216551b88a24c12a8cc0452385545e0c195158a16471a30dc2c910b1185630d83b10c29544e04c81009b0f0f446c346118e3e424418082e28c1b183430883b88da71aac36955058cd20912259c2f5096521de369950510ed54463338244a0a71674829550f8506543633b824aaa171d341479014aa1304c4a7c55078cd61a62a82c7c50489540e35590d4aa030c2c38f54ff8e521a0e3528682a9fb0c0c15554fb8da6209443354f98dd61292a7bc6ad0d0512ce35684b30d050a2633882890d3d53d61448671049553ce31786e90bdd53c68ee85cea9df1bcc2f754ed89b20fa2a6fc34b069a5162a69c8a90041463e0a3811b231e020c00a83a501194dce3378a5e93b31c4c0a984d2836f3d949b989d9036e416470f41b7a9a6367c02294df07c206dc7688cbd19823c6c04780e703de1e3c0d19046a6e7534c6cf83cb26e527667b28f6f13b2387ca5bc4e7272d27667b794df29a6367c0db8cbd198200c4a7689d90c76011478d80e729c927667b29417101a139c09388071d12115ca698d9f234e53bc07094f109e62764a5b81111e2953c609d94d31b3e3ddc25c841f26e74dcc7ac54ef874a534c8b58d9ea9db534c6cf94df29d7051c935533d88a24cf2a55c031295553a610782770421537e7b294df1f01539e089807aa9cb01ac2cf8068a9bf537c81081b7202e3b42a71c02529c301e47d694df901e4eda378c6f10cb5517e01f945ea9bb014401047c781aa1f1a832c12120c94e1e22b8299270d536e1da861ca7c316dc9f054b9808652e2a6cc3db00a240bc1be813b083612e2a69c027036e3b440d594d31eca13847bb946d22663d6401e94b9a97221baa6ac3df29a9535e3a88178a9ab05448c454d3804e06dc76881ab1eca0fb440890db00ba010c7ac94c5a7a607bc0d594aea6e74f4c0f7937307123df47b281b71da206b4a5754b382f60082a57c20f0f764454810881503aa0e6c1f35373997a00cc14849e18b6e17f442b81d48c03014440a860110aa0e842fd49df853207624edc41b070506dea628e1f024e06da4e6c3cf09d61b349d4889f99da120a0dbd4af113e06dc4e489cb044a08644e989cd2966367c0d88f7d0c4e18c42cd85871f023e0c4ef89db0bf21cdc4f089d916564dcaa68c1db026600dc04054afa98a387ca57810b006e02040ed90591e2a3dbc08881471d1152be085803729a252bc78a54d1806e042c833905707523dbc83681111d1153167b2939507ce21bc1e794bb9eb23e04a53c1ff27a54dce817838e94474e541f3489f913e06dc5118e1f13ce286c7b294a71b3e4dcc7bb815107be4624a5d53739eca13947c1863103623df2511c89f1eca286ca538d9f26e6288c0a893a107be087c0485373804a3d9406a94c51eee44cca36803d1eb24dcc02d54c589c23d92a53cf2f144713847bb4a218b6e17fa44fd4c51efa18c47c186271f02227c70f94d11ede288478a812913aa043c74494a723be051c04c81010e06424451154d19f063e042788f770e06288c595885f205e286420f8f58913f13647b283ed101e53147be86271f02) (q (ReplayFast.packedGroup 6 0x54f60f382e68a2f145c1a8853903da2cf4a9e838caccb3064b2f8c14acc7064c0e356619c823924b2fd575206559768ee85d2acb70bf419e55fda6223932671cf2f1c960f3401795fd005e596c40787a321920d54200812b2b76038405881a319c5596e797942f1c95596636885b30ba1417e1ab905f0ba1595e3fa8ca0acab1b0c251565387ea3fa40565651a60a3f1ab27c41b09b2133ab26c5af07a61f3ab25c5af07a62002b24c3010e3d591e20d93f48bb3010c81985d90fd14e1e0889386ac8b1af4154564385322912b20c37d0706155c1ca563f880a139cacd563d90de58ee40790c92902204486d880d0fea0f2c9fa843b28814c4e9899480ac7358d440790c9269158de1ca8b06abf70f34afd563589ce0fb2429c45d10a558ce2ab8382ac631b44b17c5af0b9d58b609092faac574edc6ff4861905620dc430562983de52bab0bc5af2c2d589e22b942cac4b56bc406942eac471064059531f84ca4c7ab10c7f121f2174ab0fd4432065587622b923eac3716ccb0b56198736585e01791c8ac2b0f2c1e68edaac27090411d80b2ac23116ca44560f83de40e2b06c3cf07963ea2b05c02f27e504e601883c3234e021409c81e4ac130f9c8a9d153041d037601980dd012e02bab03d3b72c0b4ab4407560390de5806873956eabc7150caf155ff8fce3962afed3f31c8557ee2d795aeabf356c440650bda0660f2c85e40d381ba025c06955f7a0564652afac1ef0ef54f169af880ea35740cc017852120ba4f148d555f388ae522281cd039269b462c8ca435388020d4a436c38910da4d341bf55f18802112a181c3030409578e2db95e2abdf05641019170aba30f6cae855ed8d96173aaf5c029035614840c155e9948e0082af3c5b303061ea42e853a58b5e4e923bdc5b30ef5472ea16880c8ef71dec8e5531183e64c42af2d0f90ba104162318104a6234bcc8c59310aa3f11a4a8f5419a05e50649e955e383e617f2ac1c5bd2b0504962318124abc307ec04882ff0459577e93c95dc82af01340ab55dd88ae043c24155dba5e63ed2aecc68b0d1e054426b55d786960e4445055d586620b9a943d28704d244060279100aba70144817814d22015746346868f00a20e0a73dce7b021a044c7544e7b9cf6043c79c55cf878217aca3e85f0ab9b0f3ca3155cb8b6e408440080f1148942e603e90b906a95726016810d053247b68f6807cab8f07ec0a7808aab8b115c2288d64ab870f3c1e68fd0ab830f3c1e58daeab7f0cdc0df8230ab7b053c7f355bb81c21e3aabec3cb079a36a2066c1ff27764f8c2de83e10c461864066822d0ca60cec38e4ff98a3a55ca032c06527a607ec0fc902f07b60d2c02280332afa1e3c89080e5261a562c064c68d070501969e981fb205e0f6ca8c8045038206f4064806506fe0df432680cf1ff103260de81c127a607ec0fc902f07b60d2ca8c804522420a44ac583830d1a14fc06455b9871a01b2adbc1dd29dd482e1e0920aab6b0f042f483b7093d56ce1e993f4ab630f34ad7c45b0f9d4c1622885b7260956b60219202ab570f3c1e58f98ab53115c2288e98a6730f7c0229338ab4f08ec11e82e4ab4b090411e8106ab4700b487855a1880a2e4a67bc147011a0ebc95a46ff823e051c67b86feab3f1e1c81a954aa57b11b495e559d808a3d32ac7cfad2b1d566e1aa9599a1ce0fb2acbc3cd27e556561d483b70be1564e9ab9320ab230e6c0ec558f901e4c8240bc7b5102d56361ca837ea7770f7c0a88090a3ab150c8ea5285a1fe4a12066c1ff07c216f49dd91c30c3208ac1168091019a0c341458ff8ab171a3c067826ca7231a349c8558983de074aac3c1290fca05baac2c5990461560e2ab93ba80e70f3c039558187821bcc09890f290132024406520d87aa4832064c04520c60194064557f8ce614ea196c32d046155f606e878e93f71c0c4fd557b89ee05d2abcd52b101955de1ab9575a1ce4c82ab0c51d2ac110a60658428aae700bc9a054c9823253220c5c27703154d3e325934ea53700ac94d477180521dc2441d02f110518468548610a4c70f44931546587aa51929c5c3c1271555c61e793a8a4e700bc939486b87ba21aaa56c4572959276627989d8a7f700cc9fd53bb83fe4eeaab7c02f24e955b6013927487e70d141f954a180665282a7fc2ef29fd53de17a94f68a9b15bc2a6543387b250caa1ec4f528794f5e17a93d6a7c70f849f1521982964862430c56f10c146ae8d58356aad70f7c0ac830b0125543e166950ea8d300e4a345461877e518284bc0c7217d291e3479096948b16dc0ec4a17948a285c3998a46aad3559c1f354ef878253baab3d0e706ad47b63c485b723d9559627283e8aac7118c08f84a4aac30d5caafd0e7276d557622884b8a98f42dc25d42c9a73e0b242f44429818e10a4a63555b8e3a1862aacc7e9244142ae8558612aaaf13f42c18feaaa9f1174250c4f10941135601c84d4a1ef0e1c87b553788c24c52a20c043288147861e5947aa34b047415081490201403e0a58469023a040a7a6c03323493cc60448f309e870a5434e4e13829e450a43fc54310fd364e01a838b201d0226709880f0112364c02291332a6d3c6601991e09c273eb478c91371c253cee01693f29e333cc40448d931e320f347978f429e333cec40790c924be3c6483383c520663d3279dc0891b26) (ReplayFast.packedGroup 6 0x373a957d39510dd463e141826ca29b4edc1f38d27879a3f825c7cb8f229929b602883db06fe1dc69e9819f283104fe12380b081d304fc07487712cea1f1c74e8e6326223a7a3b8c0e9027e1dc43e3961b1d391f1e3e3918e8ee30f84074813f1c7237d46f0814722d6352c42e8e3326921fc43d395ea81d359d401b80e881e7101407940e9ac3603a2079d409269103a6b3a9057027e0d047d9840508ae03a481796391f1a00bc1aa87e901e63f1c1e992ae81e700bc1aa87f1205607bc8178f8d06a249ac6dc838f0ee2074c07980ef024e29b2074d0571f66115c2028d071a0603a41a8834102a23eec26d9067024e0e9401783550fd21fbc81a954b08fa044436180c11a4e5942b3ac13f2c3638e2b39c09b083159b614c93e0acc31b0c170565f824e02b2b1cc091074a419a761c3df02a2024a614c6090c1e168a201c5af0bf904fe09f8c292356100a639c3f5015d100e201803718e231cc1a88341231e415c7358ef509ce115c9a484050fd21fbc81a847f08fa042c08886c320ce3b0c1d28d271e0e0f3c9574d27a7c644d494287e5048e0cbc0588d1b85c2299c1554403806e58e41e684031a361374990966d101a014440396609a3712ac82b918f0682346a201d639079a00a49f9913527c60f84b1c83cd0956415c02b83511a4e349427083e5101e597c8648f9729020144b208401148e049c2015671879e4fcab36c0292c1a4fcab1cd0572c723f3ca36937d1f2d59a609d902ea63b4c7481747c7801e00440a3811b0f8d59861ed902f27a6506409d819f13b65572affd0330a4257fa69ed43b1a79597eb308810ac33023400a80ad050605baab5c41b2ab94df6014953e985330a409f5377a326135a614d61b18513abe27396271a630f3c9bb4c2998523abc6e99669006e0d048c790571ad2370c22b8d309d5f00c48c790591e5e0d0468d8eaf09ba0f34b384eaf9d5e3f8422b83cf1a63139c68fc5b72851346e7e78fd91d4e570c22d8c458b6e4df4a174c2987c230a4622800f1a353116622834120ae34c401e80512c32347cab584512aa35544990556b9b4e40e6a1793691b0d347e8c79039068255acae28d1eaad74eec0f785b32ad6113c22b88631ada57f627392552beb47741f1556b8b660d0491f540b88ae50a281cd0571b7e57d49dd4d3187c2346eafa808e988b44d49f18341008a00c482c926b29d6053468d83cd2cbe40e46228d312816310a622c3cd2816311281ccd1b20b24fac0f794eb2072116c1e6834109c2554a68dd61927c644d40228f2f006241649f581ef24d6053468d94eb068255acafe8d31188e115c99d55fda43e3122ab5d3e3226a0114797803120b24fac0f7926b029a346ca7583412bfa487e22b8d1f89ce554a68dcd1f1a3655ac698c0df228601a2614c0371852487c6e59057285e34c4407521fa0ae370c273946d1b5a0f2c9c28d31a43e370a614c04500624164935814d185234c41e6966d09ba59c61f1880f243f4324017921eacdf01141c68f4c9a630114797913527c634c406f826d00d2068c0e18ff91fb559b6022913527c6349c06f826d00d2068c0e18ff91fa959ae29c8a36acd30f3c1e695c128da3732abcd57926415956347868b09a157fe3689620a07340e475255fda0723ab2ab5d0391f99513e0f992678b6e48fa845c543136130a68919066984b4abc3f44a2187b60dfc817855b029e0534404d14301be01c2400c45b0a2f2004427413f827e37f428b8d43005220241e783cb079a37fc6f98df9144258fc6fb4a2182a245c40f787391c0254848b64809827e145c6a18dfd101237e4510813f1bfa145c6a188091bf213841f28dfd101237e41a0880f10ba57fc6ec4809805220245ced3f31bed20260a883df241213c422e841b09a61c045ce8dff289e4fd46f9917103de20225cec7391c0213b4b0f4517827e37f47978df90a2e2886b2f8df68ed73c6c0e195ba8e7305443f345b5ac7e391209fcb9d027e0f3c1e583cd235600a472b8e2d1c960544af791710b6a58fc72145b582a200a427887e71cb213b48b6959b102a100440d812b2caa1ce2204c6c92109100e3f280ae827f46ac5ce802906a20d046148c2527e6390c5108e4b09c20f944078815101a2044b1d90c9222a201c86d8e2d29020d5c204840310ba37a4ad7845b09f6422c72b85b5105606ac02e8061007e010406b843b0ed604fc25c508b88b60f6c02884e100ae590420d84b90276422c8b84a2180524fcc72183df02a213c422e84d30e0257f440788152c76432442a881b1c5a52040289171080255ac0f7812b09461b0c39c8a211cad1ce6095815107be13c422e84d30e02309c61587e7040239643f284ed24ce1ce2afed3b728c657f2b32c6d10222120ab30d0db2039583e1978172abff116c99555fdabfe395a5cecb9d2356354aa05d42f08b65542404c5af276e20242ff4ce3828e502a5cec0451e5e338c28b96652b763d345ce960f03863c6c73e95fcac1f0d44b30838d2c1e4f4ab33c811285d145e6718f2f008a04acadd8f4d01c200cc5ce8517048208ec0564b9d86a21a3c12d826b0c7e192cae88c0b1836071c29e841f0a42167c5ce451781c201147a695bb0256338c7978517038606ec1c490ff011605bc17e914301a6547406e451782560d4428b838d27a640bc0c990ff048e0a2c05881790926))))) (q (q (q (ReplayFast.packedGroup 6 0x5ba401195d1008a01946c98f2f196a546442684e106860f8c2db880f101a4084a0d95af148a348c6268297024932d6346868f19a233fcb768cf88c7f00d40228d930692008c325863f04d6504c834853702f65184051802080cb008cb698f2f196a32a4ae88ca52d265ba465c4023ada60114a8c802300ca418c661519f805644e69ab942e82430484834511b89c24e5a836c5b30a32520a011d6d3008a0194831906d19460d2c9e9912103de008c018911b180141b6b69804520c60d0c1e980332242448c1d6919f03de16dc8368c0120b2020c65681212c3a30e2836c1ef0056446a831c349006a44823f5c3af021106f622b91ef29110196836803300ca0114ae395bb0fd6418c0de92ab22714a0e21c92828747116c270841f0b6e200c1d1923f0ff220a4b7156ed8a86107c51456bb8c5e5aeab75c6e909ed13fe27f85c70c8214dab74d6671e195b9e81f880703aa17e425d511b8b6e446ab33c7f92ccd4dfe285937e969f14645a7490f921e05f448b40c7818e10cab72c1ef25e50cb60ee832cadc70dbc2fc84b6adc34774972415787be055ab6fc02f2ac1557eaaf903297f32fe45fb826caaff0d3c1d383b50bde55fc2f6487f8a3a21fa98dc02f26364bca5a8c3cf079a39325a7cb4f159615c45a856d3ab7601941a896d32b3934ee69c8d3b04d95a8e0a396a2964719643268b22adbb205cae656db867613d40bc56d987f210baae7c02d1f5a432403b835706aa042cae756d78b821c6a199c1dd06655b5642a85faada707041c656d18212040c08e82a4866718bc19947ab8f5655ba846c07d0de3401c97946df8dbe1bc22d3c6890d1a18fc32585a68c93192484656cf881a026c05756cd970a2e0c2b88b08ad9719e420c86550a755b2607c83a103b139e673c810d02263a9a73cce79021e3cda8a4c2d5016503de23f80f708024522ae7c50b0802573ab63c17d13d91c16382819d04d95b1637384f52b695b0e086807ca673077499c52d1a1ae542c0bc46db87824b8c25386db25a15b062859572a3ff07742f586ef23fd128622e812b094149e6016811324f25af2b5fc129066205e2b5ec6cd23195aee37384f50ec54e061e59380ad7307bc85c546b83ba51aab5bc5e92d6b0edc25351f38a1647cab59c099023202b2b58c09501ed5666acc83568daf1b5c32d56afa06a5772b56c62d25214ce637995cea61b5a748ee95cca0db4ce41ef825904aa4c32091c12320d916a634686890b510cce1998230ad570f7c0aa808c84573f9c115518f8476463ab54c789205646bab53c29927ed06a638081a90e5a1cbc51956a5828e0422b51c11d02dd5a86089810d1d2d4f6694b93d914ba1904390569f88de0ee23d5c7ab25e55a76365962ead372154b4cc815276d45be8b79348a0bf148482f569799423e3ab4ad1af27755a4e0e095baad2358ec9db51cb88b6472ab47c55724ca296430990ab085e194438e568d8d9258bab45c13105c1169e29e85a697db2fb45f5826cad13014c2158382abd713c4af556878d161852b42c45108f95a0e123826ca397472c9db44038a82100ab10c3a108f958362288d8aaaab1484b109032a9d30f2c1f154a182f2542c2515493821a447a866c50b21995156344868b0ec9514e05595d4818b03140bc53f1852e0402988d2050f01031606281749e9b16bc830471187123d320fec63107b2155c3888a5903fa3f9a388c6310e21488e2009199a7e20f9a8bbd5a11b65440e08994928e230f642ab91030b52296402a869704da07f60fe87110c2945beb2b87e8a1730a64086945325153f6e028837c99ab00b424f84a50802042c85c43c98086555217cd5d119a903a61e48fdb05f23bac074802d00f25a045c987891f5a3bf4202902b101e054477a87e71e12518c1cd83cb24463b7a873d56f21ce52321e4c2f91fb60f247754c7398e610ba17cc0e9005a0be48b78fdb1b7206ac0319137172603543c48401080a1e9c7d9812b016d45be17c80e91fb645bc9218fc0a2df0be47ed8d071a0645bc3b58fc6a2df3f6c17c8f2f1f760f546838d0306a20d0401995bb01c2070c0dd90ff29923a748a6c45b289d44e60698fe5885a19141fa80dd294204a412540638356018c89b4fdba29603a27d5d5b30086466275ac1a3251d2ab69e9838e85f346ac17c83c981d200b4b1f8b932d0243c48ed8401079e1364276844307910be68d582f890d7054443542f981d20be4016963f00f22e4cb4090f126b2476c3c48785073613b4222902b21b62ab47cf93df28aa372a556c15124463eaa1e4c3c91fc23f64b068fe502a24e6c09584a3287a45dc8b88eb51e964f4439e810d15593eae7cb87391f552e2614c9452956f13b48ed42f9a3560be431a80e906a22adc0e48395262206ac5844ab785f203a40168f2f0e134d5c8a642f9a35603a417c83510a7200b403a81e721e227cc1e6851d1fb5183e407942e85f303a41a88f2f072a054425583e10bea45bc028948f22e20dfc0f7860f27d22adc5c482f9005a01d403c91db16821e2427681e9222a1c2415694e9227208428b7c02d2c7e58e47cb80790fce3eb48b78faaad030f34b3fc4e121c9041608f8104acfb0cd408e8172acf704ac2515679aa1e02c2b3bc3d12b5d59d60da90188ce719cc29e4403879e100ab28c3cf2b4558e61e595a2abd704c42515311a486) (q (ReplayFast.packedGroup 6 0x4d6403c839b079e0f343c4902b03aa07bc6978d2518e234aa697ccd721ba2f74761803d2081349648e8d3318e305448b84c4f978a2fec60f8c4f035652bc0f781f322e230b40a88c7099bf15ac32b86470a76097c129856b039a1474b1b81b1035a2f3a638c3d9165b19641308b2c989f2f145fd953f180d08fe11f8241069653724e9c03313a5309e08f95a497df16f41e093be97830384b0949d3935e191c32c823b048203840569613025610624e4c9af197a27245f789cf804603a24e4c9af197a03a44e483cf079a34e49a88d2e939331c461389af197a03a44e4810b27de3eb440783e5139e05442708d2e939f31c461389af197a03a44e4810b27de1e1486d87810fea0d0485d802904be09741298261096a40bc69d8fab19bd272611e824113925c5c62749c9935e32f46388c27040e00a45e0823b048201e45c987851f5a100486d905d101e0d5c4e48c970662273c0878d25016a34f400795cd238634e24e7c233047a08ec4e789d113a605f414d827100ba0c6ca2f87de939308ec08689cf2dc6272c0be8221139131c611e970118e21f1c62781272e12325c14c89d120b204446925709847a08ec0ed9722ae0326bcb848cbc93db08ec1209444935f26bc4f64cd3877a5c924f6c03b13da334c1a4823f04820084028803d20c65c04820935b21b95c0683192af17b94426b8f9710a1bb5c0462f4cd3a0c60ef41a4823f048200840289067178a301caa08bfa93db00ec1a4823f0482008401e906317de31c401381ab00ba1de47d6913713d926be01d8349047e09040108051135e337c0118bef004e34b44f6d25f184d26be1a4823f04820084028803d004626bc01580790f0a3eb486d880f13da21bc88449ed99a608ec0118349047e09040108051135e27b4015803d0a5e27cc0be92af21ba2f724d7ccd3019a4a241a4823f04820084028803d135e14bc316972699a70ef49448349047e09040108051007a194c32c8cd3135e14bc31683692e4e16f41f081ff096a5c4496d93bb028e122c2375727980e0f2c0118bc5004e195c323825f04a608ec1208c2d0ad216dcb93805d00b6068c06a85a3288a1a7460a833b1232306427993a0ae4f1de43bb90210fea4bcc6c381ef277630624d7cc0700462f1432b825f183e15944d796f31859334e1a4823f04820084028803d004600ac03c878521b6334c957910997ba40b466d4cd3805601e43c290db22ba07741de8349047e09040108051007a008c129823b0a5e0da420092af17ba016c06a94451fea334c08584e722115c96297838506c95c8e19882dcae4308f41208147023a0402b8fc6e903c55c7680b81f32e37456c1075719835645f2b8bc14702015c56407902125e55c4e9ac8cd2895300b49588079021612a2b88c3bd0a5e17a2b87c39927fd5c3649d970b855e252ab84c20701d10aee15d8ae0ae0f04cc26a5705836a52e24ffc9ff14060adc50a570383562fc2b80c1ab17b948562099214adff0d2401c9120adfb009487856fb8076104cb0955a7826e569a95dd2bb0fed5be61a4823f04825bde01d8020993b0ef41c28c9cab4f1bccad34431878210c2b7ac5412de707fc1f085bd0c46185ab78c3cd2ddf00948715215826a4852b6ac34b00965b52b76c3c5234d424e8318c5a953b09c418ec2af21260c72546ca9d056e2a32831c04520c51b4e33386d2adcf436484256e3847a08ec4e889cf055e274a882c1e12209569623195a4adab00cc8905693a00652b2a59c0af050e02d27edc05107b60d2c7ed837f148e156ca59560d8a5a482a800d00125c913fe8e3845d09fe4f72a61c05107b60d2ca6155e9ac1a3622a61cfdb298657a2b33c00928594dfe3c4937f238d43ee015851921f601f2b0ec841103a173423f850b08020d9aae5d1af22e155c601d953780a20f6c1a583851fb60dfc523855b0aaa52ca389c7670ec61a5c389826caa3f1b0c8955519a7ba52fe21786512711522694084a6a907140c2b154658a16376c3db5435a1f2505640a9416a6c34d84b175413a72a4eda9c0c7cf2ab10d4e2858352a6af14b4a1a532dadaa1ff2955c02323f547fe1de803b0a5e18b41b4840f23fd480e1de8349026e1bcc8c28413238e4b0c1d784a6a3e30ef496451dd902a4c8280cd57123ba5a326c9c45f2a6d34d6b338ca09a5b4e0403c4d238dce17aa65ac6310a5e51aa64ec52f06c1314e42a9464989b0f4c20f8ca10e061fec41484b698930f140ef8037010930f60aa951e935f009c0d8901892330d0c228883da65a32822edc343194211442ed45778a8606c428c8577297d089e02181b1044e480a325d415109d18fe0008d8680cb17e40ea4023ada60114a8c80232ba201946638ce9069200d431f8d0f185e3cbc69a84e1083e0f2c325826b02f60084070809918a650bc22d802b101e20347d6880700fa432c25c810b193a04ec8f840658046574402280651b2618fc7978cb5107a302c61196e9183520f601195d1008a01946c98f2f196a20f466c942f101e408440684e12a32213434685b725e607bc045813b028e30f422d93072b765b9c4d78223123120f601195d1008a01946c98f2f196a54644268c4d1a5a150c797802b068601144f081ef0116051c62495bb0346348c3fb880f107a0dbca46843d0af1348e7d695cb00f9313603280232ba201146c98f2f196a) (ReplayFast.packedGroup 6 0x4fb423f4e0b87d210048af483f808a20fc78d4c9199223cf478880c11c163eb440780bd1e3d382e79991371c153c7e43792531e3d3cf679e8f332486382a79ecf331c1643747a08c9101823cf49ef96391e3d43767998e0b0056030479994e11c153cfe0d6971c9e673c9c6488f331e22008c8fc4f339e4e273c6484ebfac020f9a73bc02f0a3a56626c5c02728f1324e293960c83fb0e140fe4c919b163afc64883c1078a0ef47998e0b2b423c42648cf3f1922382c8a580c1004a54bc03c4c919e7e39dc7a083bf1e223244074422ba38601340ff86272bc208aa648c5b30052324c64890c525723cf273bce771e7e5c4c70583bf1e22557c0604e7781820f3c1d483c1078a0ef47998e0b1e224ad473b85b721b9473e8e1805125b13afe8e78d8b298a382c75f80c1004a01e47d6880f26b24edc7a053598182470c02893591e3d53168e78ebf1892030479f97051e824edc4078fad21b25c147a085af239e3afca628f11226e1734705850b0a321edca928f3cae0b362c8e78ebf298a3c449bd8f3d0c4e549450f54c58182557c8198f4120ba204443794a71e3d473e6c591cf1e22531478f937d018153166c594c50181473e0608d8b20ce382c01297171e7a5c148e757179c16030401280791f5a203c4378f1f070a5c4ca548f40ae27538c0605701900a003c669539987964e62922c5af248a4b92b69c6550a6d598e01d8cd2acbf0ec42f447e78b5e1f9ab20d0492a7646828e7cf1f239e4f4a52cca592501130e2619280a4d31b447984011802249a2b1bcbc10165584e11d828521fd57de070812902dd574e64580acaac357dc3c4555b8e0212da2fec5430b5e0f4c2fe553f8d262d0aa6ec60906161c6aa64c309040952be10e8ce0a8bf2eec838540fa0e2503c5ddc72d1775503e3928b7497771ccc5dd53ad84c21964217421b84360a2cb2d50758a3a41d29c9c21d2cc54dae01994c8a69f1e1482e92208c17182c0cf9482a66f107c26d9221281e557296ad0f7070e012c9a78d32a46b210c36d521b8dce4b5290bc50b28c11356a3084d50bce129a8dcc1ff243546dea8a900a9e4b11a41a58f24a36711748d9501383c2404a86ec02d068242ee22b87cf0f0201da813c15509a53f9652f87609d2313cc90b4d3d88ca119c1db83dd0e1e1884a1b85ed0c261b8499b488f911e1f3a69dc34b06920e344504d39a372312a699d0f724b6548a692c10f22e934861e79416992b07bc5c44c8d87824daa62acfe508651d66147866d0eb21a7251ac58f2091218634284f910c128563928a14835306a451a47e78d9244aa266c45d099a3a443f34c4b86920eec9df4309811e0c240464c4387821b9ca1b4bf987b6574a03bc10f00ed2f06337869c940f1ed40ec4a05a75a4782501cfad00f200149c949d380564d741cd90f0939301441ed837e935f00dc82c81270ed9022611e8241028e0464080405d811227244d7805d1e4e300202ec089139226bc02e476d8c8e196411d8241083202d202ec05d0eda316a02ec02b00f23eb4407878521b61e0480186470cb208ec9db8cc313a632b49908cb313ca30e40878a0317ae06ac031805d01aa001c93d8419053202c40948c7c9407191c32c803308322f024e9c23b048204ac4e989f38066409a4e9c3c1005619641308bd7035601748be803d19460f841a58d25085e59023b6c23d0eda32b46138a07025630e463e810d053227423b6c02b00f23eb440793211966008ca368bd702374d6c65140899392274c08d95a11392274c3b689f3023600b41a0823d0482280c316808900f21e045028bf91a520f3c2db95c90f9e310c22796a497f3560cb894a05805a01e43c2905d06aa10046138a052d8a2fe462596b918a1312e9e98a05184e00b403c8bf9255e33925fcc7891f5a40ac40795cd2c863152502c65304ba16f41f081ff26a24a9caad4089805a194c12e8c8d00f22e4c7d68401101e5b1404495cd193616f41f081ff26a2556a501ca031392274c4f9811b17f228149b68c94940b280c4d789c913a6046c5fc8a0526da3482502c11b005a08f4613924318960a6485c8a0503de34ae9e9839097f300b412f825d04a6098491a8bec94075b4c4e949f3825216323b6c50b1392274c3b6811a8b1b08f411d8a02823708f411d858d13e6046c501c33103ba0b7208dc11b18922fdc4f98a02940f0774ad34a038a1608f45ff8299030a27bc4e885e70582282a4f9cc4913e604ac60a49f3823631245fb8129047a08ec5ff829913de27f42f38a0b057a1b34501833b1861046e503811b010d163612f825d04a609844f981df0b1a2fe4503c9e518320f3469c49e588d234ca2c6cd2b03be07745ff823d04760a644fe8a0702fa14744f28c1f140a1634b794d39805e309c9f98c149a6708f412094669a57077c6998c2d00462f1469c81ef25e61ebc815905d102a57346958c309a7330b41e7834127a64eec6038c191a72474ca114d3984be09741298261047a114422d8c15024a2fe2697c3dd236d27ce697823b13e534ce01786230c5a34cc61649f393c65b1c4f94d2f989234bc0668c2c9a5f34bc6248bc5038200bc699d561183d34be12f825300ae072c31689f49a57520420096c526923052692c5bd277d313e11d8241006e597a4e9c9d3139226bc6274cdf807a07bc7614c4f99be00bc7938c4f21e2))) (q (ReplayFast.packedGroup 6 0x1b343658f6e965f1c94589446d88da3fb45d946ad8872229221bc04f03f2022a1f5c437114906562c38634814f029caa44191832a064217bc6ad21a207cc17b431d965e3adc92f80c107d6324418e8d6f27da37ba59ad3e707052cbe1f58c91063a35bc0148b2f1d7a565c0604b2faa5e0c741f58c9101824be41e68eb921d203a2594d14b14fd0fae18e83eb1d6e4be4a368eb887d703041f5946d26a50fae18e8d6f273639748d98ebd24be0fac6f7431d9e5e0c74add46d7ac0250ba18ec31d1d6e567436b8def0056068c5948eb907123b0428e90252add2ca61b5831d1d6e03a4ace86d718b2315c1c681c30376167c2cc90ff22d6078c948431dab3a1b5c0608c9118b2315c1c3838b1d723b0420f96e91d8a4f8c1f08f1b22d64b541458293050a078c83b930b16962ca459a8b2f0d260c7236bc6d724be3ada36bc1270dad01c6070936a802301c400891691fe955fe1a0932aaa5f41646f755258b8a0ee2680c4571a025772a65c4e90d925772a62d6e1276d51e6990881121b640b2a16c46108be4e7698a91c6a1d3316462b939d192243a499b8f30a1d313d4373967b080243a29cec3c102560f6c1a5845d24124b8c1dc842724254d3e27090e2a66f139487252f9818221bc6b7963b018148ce014923322b14bb634c90490cd617a20c8c191004114062808020a4371adc38c5127880a5c3c9f9505f86824c12293c62b0a4d40a61f09028910341e42d980c120be486c6c283432c36449c6c1888103aa07bc83593bb2bd122063d7903f20ba2104440521b81824f4c0f7921b0ef6360a90dc051238636449e981ef20be16cc0ea903f13c221042a085cd139214641c28d8ca24f1f3c3f48841224e22066248a7f040e40cc6c183bf1bb622043db51278fa240aca995079989229fa82fc3cf07963644a538d84a06313d437384a2a003400403d501387564e7236bd6ed01d1034681780d10119149e29392130dc214b42f545278bda17bc29685270dad3c267848ef303563702784c1ad036235da780c5210a323db277cd12727ed3bbe7898ee385323a1a5b8c64120f12d7e5af82af16e1193e32a864f08dd2ec601390308ba316cc73785d0962b00bc82f49198b6615ce1e889188a0f007c0bd86550c9e141cb4f45718caa190c20c446d88da2c542b68b1688db15cc2b88bb0863b09ec330831c86f3291c010837901a3034421941338266404a152d077054a026423692f89dab098c12a81c49cdf281c4254d81804e1ea60c187a9201531ee1a4933325d931e60d88ff8881b4cdc700840d1cde3be2206c40d078238046c08f091da9103690d8f010942486c780845d1c02360476a802d0802103420a835520ba20447778d811daa486c7808c7918f603a41ef921307720d2c4378ee29cdf360476a934f1c0239bc6c093ef1da939be90d8f01021e4e6c7374d81a85a3be47008eef24363c049cd8e6f28f2360478f8d24a8f3486c7978f00a8d716f41ee92daa85b486c8d98f00a6b3563c89b521ba4364d629cac3bd2a454b560a3916aa4374e5496a921b1df1503e8ae80769e13452c78452d59dde4b54771940f1b024c3c76a93372d023802a07d3371c024fb601291389a6350b469853db9e42203a9ccc3af1a554b5696a93599c024cde0938f2701d241a476a52d9825634ac8e352d59dde4b0e1e8911aa52b5b84a46525380864e6290dd3211ddd404e1e29012a3c7449c0e951d3850a5432191c68504ee0634191519184760a14136432586164a52190c325049a0c823e1c6610f862e6a851d0a3173541c62558fd297773d2c8388bbb16ed457e01a92d4a037009c80d50dd806a0e1c025806e9e971c04a074f458782486a369c2b70da53cde1a4957e9e570d0cb3b4bf9aba22fe2790c34323a50a4611f82909e2b13c486e4e79825a5c22182c09906090ffe23283fe9b1f18bca354b8f87ba2e3a069c04701a5130e1ef95d887f7033c26140cb81960fea681c05d1a0521461ea8850892312448c84d2d846e3caa695c349258518061ea860098a756b42a18c530ff9326635b83b8992f0f4499b4227804e089a53fc0c1192e3c5464c8a7f1b1e00946958f371a5a564c6484e0f828e40ba53fca7f192e4a7478a4d2da8da29fa695cc971e2a34ac8d98c909a570f3427083e5101e3eb46958e0f192e3c5453f83bb0956494c8ac8d8e9a57325c8358f1494ff325c78a8a7f1933497c7074a7f94fe3c8464c88731b1d326653f91e31e420f2c40783e509c23cbc6484a7f992e3c5464c8d8f006a042c7908d2b1cf20eec8c280e108260e2cb6780b1094202bc06e8f45051229fc64880152dd213d47a58f3123861a4c31d8a3c9a5732646c78cf7808a33da64ccf21079632646958f37282e4e6c4069657192134ae64b8f1519e7118c01d841319e646c40b191409933325c78a8e790776104c2508d351921325e4e78d8f01d234ac7078c99192e34b47a592b923863d1401e8c889a5b273c6c78d2b1c1e00a48af8c9128da34b4790515f879e34acb3f8e0e9a5734ac1e7915ea1bb11749ed4d2b939e03a41a88c99192e3d2c95c8d2b21ba532a8afc3e7101e43248af4d2ba57207fc695515f939e363c9a490591e6d12c62588c90a1bb14742908f449feb00447fa4f4187c244d49f1928490db012c4364f3d86865932799c07b1e3f3eb440796349e23) (q (ReplayFast.packedGroup 6 0x326c58e90d105ee4354341820d260e1ee223bc7230eae1d0c3aa8b0115f61b4c23b88708f8b15ac39187d70fb621a443d8b9b0da611d657e875108e91b4e39187570eaa12cc57d84e70da511d63918afd14f22c6c3ad86d308f22c3a18fc23b15c60cd418f427b823608f411d830f08ea2b8413d82e1063f326c12f825d047607cc1028ad484f70ba4391874f0e7e1d2c5728aeb15ce09ec18f87df08ef434427094f688eb0c3c2b5805d0e4609c423b82e9063e1f8c3ef87e10f8a21a485990d1104a2e6c23a86c30e7e1d2c2e78901163a21049eb95b129ed11d602e87230236097c12e825304c208f411d82e119360f3c23a8c8f0da656944828a7b186e03c49d24475aa22241453d8b1b274a1d5423a8b1088ef0c3c2b5811b04be09741298261047a08ec5618a7311ca2bcc17088e91936323c1e7847691d30c3c11e856b11ca2bcc138805d0b921c8c27a8aef11d21d0c57a84e129fe434c9e748e989ea08f411d82e10ca609743b0872121e60f0c0f64477847a23a423c84772851239613887230e7e1d2c56f444395ba1c8c08d823d0476342c56b8d030c6a16bc2b58443061e293455a82bb018250ec1708cef0e7e1d2c2e7884111ca09c456c8adf95ea2bc485193ce95b309c4174831f0fc61f7c43490d11736240458e951b29ed239611e823b11ca2b845738aeb2a3609ec9e790d329ed0aee11e823b15b20ac415d4ad9847a08ec53882af14e52ad632986470252030456d812b0df92936221830f047a08ec3618ad90182292e09482e08887046c56b863515ba110c525859b0eae2bda525c56b01821c8c11d833515c62bf413ac2750f85110e56e8a4b088612ce3ab874b15fd110e56e8ad7023618d452582ad0ad6194c323823d04760ad453a8aff15fa1d3c37e8afb0936110c57c42b58e4608f411d87470ea21d6c58f8af315d22c6c58882b5173629ec432815d21a212cc55a4a4b95be1d5c3ad823d047629345708ae515ce0ae4538844902ce292a526c2b705822bbc5788a7302ce11245264adf847a08ec57182b715d92b5e08d8d0b15ba18ac56b8cfc95b708f411d91a915b308f411d82b3057a2b8256bc11b0c561934323825f04ba094c0f98205157e2b642f08ad70ada1a7c56d4add8236194c12e871b0c6e172402e8d0b18c6344c08d825f04ba07cc80b8205157e2b7c81f85e50f722b74394820c98df148465b4bcf90de14649e2411ba246046a596ca032845056e12f825d04a6098428c8bec8237056c596906902b62cb4681811b212649ac5e7937b18dd49ae1f0811b0cae194c12f825d0c5207fc9a884b527a61c740a385650c3a16b49358c07183249bc5fb526ba4d62f745f48bcb24df0d0cafc886ea4d700949ad913919ad424e0ad8b2d1a06046c67e8c0f1a2b16cc9ae4b2d8b92188c02e8c6282b70f8408d815b0b92017467e8c0f21262cb4012926b00a23454666526b8b92017460796f90b9201749b68ca6a127172402e804520c6329c01680790f12445466dc1ad19674bf4107415b840e0f8408d8d0301d2056c02290632c02424c96a8f2f011e30e465981ef079a280c3dd8beba4de56ea0adc6570c8e14dc5f5825304be081c0e6815b03ce14645654beb840e03a45f58c1f19fa32dc8ac8fad101e21bc66d803b047d475e81f9194a0d3008c8345123a4be26ba849c9cf20c6329a834c9cf21252cb602e8be2941704b4834415b8356097c12e825304c206b45f6411b8c4e187c312815b02362cb45054ceb804e06ac3d44bbd879a13941f490b709712cb630f8d030c4a189c07483e10f8e2ef492f8b2d186931b69d68382986b328c6648c3919660d0c1e585b309ca116ca144bbd87c21964130946d02a24eec304919309ae0ea48334a0b8c4e187c312815b0236340c11d82411a2603a465385b32dfe00e40288ccd242a33bc36492551082211ca95903519ea282c274847d0906100408580b4941708f4120844f08ae519c61f411b9a0617d4074811b29520e145eb8c01194e475c664411b8236282c6078d1317c600948ac85b322561e2436490f9236e33ba505c56b0466282c6038bbd178a0d0c1e583f18086281443785b3101e20349b190d920424cac3fa93a309f242143548371106e198c1f8882a9417282c5ee8bf5079616cc4f695fd17cd282e8ac8fad101e21bc8b68cea82372f5c600811b194d056eb268031008a49ac89194e502b6469a4f2c3430b9e2104a9587cf18da115c4f28c34940328041578a0aac9b187c313803303ce01144489120ac1b13b42065601939e418c60040cf89960c34067871d0ca210d2af4c805001e0e1493283ab0b8a0d8c1b283f520dd5766810932b001a03d49fb4c7b8a6631eaaccc6c91755552636091acaa5f315ca7754db87be3fd2700ce010d9237f29b5ce430a4238629a9c2ff05fa3af297cc0e91da144061359100a5e3350c0d88dfaa31f00b4b1f516989d2136c72750e9874e0ed42f85025877a0da27fac04f01193fb61c78a1e9d8b110c459429f85e60a7a760c3ad29b53af6022808a90fb21f4a7b4eb99ac635340868d889cbb0c7408981111bb137be1d283a909a535be6738c909a233cc464884e501812a5697882049527009485c419d85fa06748c74a9195222a542218a9298b3379c70681111c81315e1d596b48ebb1a24345875c97672ecc6888a7e9767) (ReplayFast.packedGroup 6 0x1448e1913327a630b434f8b5103de0e1410e89c8845300ec1a49121007a497c4f68c15045202245fb422980462f1401383cb0686017411d824108ae16cc926880b0f9e48fc3da881d03de4fdc9dd829901de30645ff84dd02524ba423f41cb98c601742e481cb17f6497c0748c5a8397318c02e85c9039601d40f3421f9e96517c5bc41cb823627d20e2c1650119056e02883db2b19046e0ad805d038a340c3178d130c5a094c323869b04ba194c08d871b19fa193411480c103ba008c5f1844304be072c0d88acd15a62b442fc872d157e087c562447783de4eea114c11b0cae097c23b8569045207140ad805d00462f8c221825f04a6340c316862f19fa072c68981b118a6150c67a8acd04324eea23bc2ad02b607143298647047a08ec1a583db27a6087c10c8b3914fa340c31785d70bc646d437c422982b60174666421d8a8227820adc229038a110c0ad863108ee087423cd25f181d08760e2802302b6110c318822908ee2f8c013823b04820874060910305bf5114677421d838a008c0ad84430c6208a410e847717c6009c66683d3068616bc2e483312e4230fc16f8219277633d4ad788410f0211e216fc6530c8e08f411d82df05ba04c437a421d845207140ad823b070a4f4c4e4821d043215f45638b2702fa2cf223bc02308ee2fd4a71925f186111de011901913da2f9ca71925f18290d7e1ef84f102a245ea114c1c502b618c4011844306be585c6538cc9045240643e38cad29aa30d21afc1c502b618c42e4811b0cae194c323823d04760d2c1ed93d303de087c10c85c706be0b7c16e86f5093a46d21afc5c90ca6191c11e823b0dee2ce43bd8c7c849b516c2c38382845315dc653415b838a08a410c93d302b633f43418ccc82b709342e4811b038a08a410c93d30c9a008c221835f0da61bf42e486470cae14dc0ad84770a862dfa369c25f04ba094c13086d28dfb0714011822904324f4c1c944778e7e301a0adc15b29c6146460f435f8cae191c1df80390a6e1e2a126c5c902360714114821927a6193401184430cae194c323825d0a6a0e449dd8721049a2e045bf85f916b108a62e481c50046110c08d86530c8e097c129823d047618cc1af84770e8639e4a24833b0396093437e8229167207bc98d8c7c8e8716bc2bb914b178a418460f45779802538c5eb4477838a008c23b8ca686bf071482880230886097c12e825304c20d7c2bb86d397da538c60f457782360d7c34f81c520a2008c22186d3178a15dc60346d3823619340e2802308861b4c59f873fa9c62f72369c1c500460e4a34fc26100a20f6ca368b2286bf071408d864d0c8e094c67e8683199a08fc9e989c9043a0d7c34f8b4e8d0707140118be30aee110a259d3b32b5911e603a823d0476172403e908503d6042cb304477888607143178be319fa3d346814443823611dc2218bf088ef046c685805d08ee30b48ac87891f5a40ac407886f2a6a339223bc11b1a1601740e28e7919361f1c2d98c5126f60a6469b93f70c6240fc69f88412bd9110e08d8d0b00ba17240e2820720d10c7e10293ba85ef0094b3a424d8a3231ba0e2c24d038a097c129859f038d0716126959d04be094c0e2427b862e0842126c27b049a0bdc0d595bb17c50bde13d824d023601742e4863705ee04ac08d805d0b9218dc126827b05ee50ec18f9449267e017218fc475023601742e4863704f6093411e823b03da11dc53e875115090bde12f825d04a6098417b831f0886042c0948c8f1e662ffa221c31f05ee11d4221970288eb08ec12089f28887017423b84750d8658bc425915d088644dc60a447783562f4a23ac23d04760cd41704443a1f22054690431f824e00dc92f876c85ef0bdc18f8c4f01c25c0a18fc05d1a5230b42d9912885ef01742e482ad04760bdc18f8c150886042c80081ed2d8d110e3298647055a1bf40f68a84863f313c07081ab17cd0bde02e85af141e0ad687c969884f7046c63a8c6300ba17242d7863704f60bdc87c881505690bde2e785cd0da2142c63391c70a42316a15ad3b718c509ee18e943b066a319c0948c7518c601741e7823d04760b843618c750b5e097c12e82f6849b046c12f825d047a08ec56e824d18ea318c1e7805d0b5e09ec18e943b066a319c15a82e10d860bde10289e527a6317a15ac129063909ee08d824d18c601742e486350ad62b743298647055a09ec17b831f18ce1bf436882b4863f318c02e85c9057704bc0f4424d95ba046c221805d0b9218d42b5824d05760ab417b812703d90ad656d84b3056a2bfa17bc23d04762b0c56082af056e2b1425982b485770aec09481f319350aee02e85c904be097415d812d040a079c55f42bba08e049c5ff424d8ad6017413d85b3049909ee11e823b057629d43ab82b504f60adc15c8a7084f708f411d8ae1058229ca126c56b0e4608f411d827b049a2bb45708a730e8e1d5c3a8875b15ea2bc45798aef0d4a19845cd847929f5093613d856b00ba1c8c08d831f0f8a11d423b82f7049a0bd43e18afd0e8e2c7223ac7230d861d4439f874b0b9e23b45808afd10824f5c5cd95b110f90bde13d811b063e1f142b5805d0b921c8c11e823b08ee11d45cd886505ee2b1417081e485ef1c8c08d83350e8e326c17b81e515a50bde17b901722b6083223ac72302362bf4480847516360cd43a388710d56)))) (q (q (ReplayFast.packedGroup 6 0x2cfa59ecb3d169f0d241a58b3f871e228259ecb3d1a76038445083491ed2004c00c8069110a1684459844717252cf669d88a1167a22cc2cd88b0967b34ec59e8b3f069a0d2ca2c88a508722e4a59fc013003253944584b3d9a7622841a4801300320d2c7ae83cb01c201a444285a1116600ac22490e2964f0d2c1a4838c930311142238b0e917f260c4c3834d0696112421e88bf28b22602591cec529a52c7e46789430572259258ec3df08ce549254bc3bd18f5036605d80d8951b2a3415782bd152d2c6e2318430962b417440894e8960302c4b3980ac95ff10bc792919295fb56b47144a7b88a229ea56acad5212a184a57cc68d0d125b3257bc74d08f12bd65a98b570e562d32280c34f0a012196059886529e92bce1c2926490170d044054af187a647a239ec6af0cd61cf437b46a58e4a1a949ea492f925e1ccc4964aef88d20f7c8134aed81760bb43e44aeb82563b92574c44517251eb62d987ac95cf0b5c8e9401180660042572d0ef00f52b8e08a950295c3014c1c1414181da050256fd2ef0125050e255814295bb0a3c34e4adb805e466256cc28305960cf256bc59107192b56309819f0c312b4e1de8362958316f430f8612957f3c047b74ab58c56348a558c02f0b664312556c02f20212aae13481c69553212c8144a85894e315c472c3b311c9214e4298d6094f7137c2028820910705444414a758de629d22afc55f18ad29e623086b1094d29d6a77855f2a5d214e42985871ac529ce01690cc82e705440b94a718a3245448054853821629c46b3885313a635a2429c3c110a635748d9919f1ac9214e8ed9681172613644298d6494e32f345e5810b14e2240455e8d6d156e3572538cd69229635744a491b32afa446c6b24a6b879a5592526cba917561ccc5b749f389ea18c43b349e589ea53e2480cf450c5624023b0c6050ec127861e684e521c526be824953b28a1241619a8e90894b0eec01a838b28fe0d8c29485310816210c36f84a492034d5c9c548ed829a384a474c84f2419239642585e890ff06b443f489b8a864cb4ad6437b8d1e1a341bd48959b26565243ed31f085d21ee1dd845f08c241bc1b08411075e0edc42185550a12005c1bf48718de654ba432d149015d212e22f83af19252026999946a899b117427784cd093d078636e81e121d11f862c9806c8fbb00a4ab447db8cea106236ec6dd0dde46b20c3c4510d92061a3ecc02926811e7e131825503991a9e01686f3219a17a2263c4c728e1050617990d502821e7c3ec463d99c6051c00a808a89f7198c35384fb0c791f1622e95088f874e0c953478b828e046495a93032a251e0e95a814702320ebc914477b8d560a7a3abc75715621cbc55447578e5a1cdc555455f876e4b8c97f405580aa157c1bf47478a861d0e0f989e0891b0f84246473f8796107c27084b88dfb142c95346f5ae36405a369d29f22b11a7e2d98a0e891b1254246849b218108ae1f0822a8d070f3ca9646598b7a188cadb461580561e0c965449188221242281c6150c32140c2b24657a1d601e2329c02d021e193622b93fe8c8f0ef401d902507fe31ea2f1c6d128dd175e1ca945a8b1b139cb77458789ce533a2bbc02509ce4762256d4432075125e24b954688f30a3c34d42f18cde3d0a07fc0ff0f2d08f690d90a90bdd08ce20092168453107c1d0839b09c208a441484b70bee50bc9b4836e8453204ca174047845201240238808845301ac03681bb01bd087e2718c4c81130404119812517ae072c11e823b05e232f46538089025608a46008025043e31f419882e10d86453c878421f839604940808233011208a4600812b184e30e408696e31396275410b8aac8113072c0928101194e32b427382f1197a08cc5eb823d047602244d78c391802115c087802528de1b0c368821f18fa0cec525421f824a04046538cad09ce1964323841905e232f408d825319921a743648b97176e2eac223843909ee29ac5d1816d0982087a221c5af0ae50c6e361946e85e3049408085c905bf0174653424189261062092c24100ba340c0e581251892303a092c24100ba340c0e581250182077416f91bb2b4e33ba16fc10b0b190496120805d024a04340448c3e824b090402e823317c600a411e807d0f121e043c2902b0fea436c82e9349164233bc0928c3f21720a640f7959127a6090402e823317c600a41e48ccc853b16dc1e9880a848308a48a585b304662f1401491c8830b14842d99033162a06143f882b7290d08ce01181ca845326bc080c1cb0046072c11482df00560174080847900f21e2481582412a6a08ca120c05d04521e2481596950f1240ac3c083cb068601742d993f72b621f3c5f480f501e2010c94d42338396017408d823304762efc03c85b30f121e04815919527ee07bc1788299053a4eec6408cd7066256c4117889b068e0d1444a81a304e20c6c7ff87e30a3e1f72080c23d0482110c0a383af0202024408581ef2ac201f223cc05d179601e43c4878120561fd42d9919503de4eec9e98c4718760f341a187cf27ea12b487142df84522f8c012823b04820b7c0448c3f021e046c03e87890f0240ac23c80c1066215dc68581ff26a24f4c1168cf5199a077479585b31a0515de97985b703de4f4c9dd8ccd1e5633d223cd38705320f845228d0a888708f412096a4845311e492f8229180e) (q (ReplayFast.packedGroup 6 0xed41d3834f06920d341a582df10f24f447f8830b0bda168c9e0861b15ce091439b899d0982263c21c8241130909164d489b3129a24f427c8271055e19a41224879967a086c16082df10f22324481859f12f1233e12c950c91931cb4484859f12fd21e61da83a70bda164c4dc42df8582165c59e85df1746165c10d85c906920d3434586af05be42c2160c2c1043623bc4b086c18b3e2552120c6750481165e160821b167a1b042cb45f993861ca44e045978582086c59e856f11fe166c47845898582086c59e8019075a16244778597120e300439a88ff11ee187c59580928b2f162447f85891219164e399872d138a17944df45898582086c59e85930b12249c2fc8597122517e659e85f912621a2c36e811b125517e6396892b0b3a24b22c4c5930582086c10b8b3d076a0d241d6887911921624344859d0dba186462d81f3198516261a78349069622e44b089670236187c2c486dd12ba17e466348c98b920d2434582df0db922e645c872d1372179449048b9937e179449248798582086c59e8019075a21e42cb80930ee620c44e087370e5a268459589c490632cf433387330e522cac4e14773967a25944b187250e62259c59589588b270b0410d8b3d0b261b062cb8bbf0b3e2f4a2cbc3b5074e16742cb85e88b272cf410b821b0582164c1d38013010a179445842c580320b122c9c019075a078c3b985931222248439b872d122a2494169cffb01250b0610d8217167a0ed41d983a7069a0b0414582d310620cf4133825d06020bec36090b10bd2167c2ce89b090f30ed41d383ad0c3e185c2c185e89063086c16082d3042e2cf41da83a700320eb419388310c3e17a42cb8583176e185c0b28193152920c61938ce11861164e1da83a70bde164c87442d385820a2c10d82170692004c61a833d05a60b44882891f0236187c36e8c5d198e54e46014773876a0e9c2ce85970bd91b560b580ac858b0eb404942c18582243447f42c18436085c59e890711fe187c16089030e4a1cc448488f706021c6c38f8b2b0d461aec25584c111b223ac47a80c3058a0a3422088b8858b0c0419e816b055a050446442c18436085c47f890716b217241da83a70b0a163c14788fb0be223e427c86630a4a20c443c82c1186a0cf2160c28f055a0b3c16288c911d61aac36a847b178223ca10dc21b0582233c473830f0ee5239e59e8bbf17da23fa467c2c104362d6410b83491d9e32dc65c8b3d0dba3c4c18b877391fe0a2c4b042c196b2085c1a48ecf196e32e459e891b05821b742f28f13062e2442160c91b058243a429d8b3d116a24442b2c73311650b0648d821b04de15945ac821706923b3c2e48b3d0bc21dcc1498285136a0b044e08965135624fc330831709f20912160c21b123617843b98293167a0b04333896311771cc44ac46678e661cd44cf42c1967a246c10d85e10ee60a4c1428b59042e0d2476782c10ccd19fe462873311750b061a78349069a0c5c3668963126a3db439282c1056e259c4678943092a19fc8444667967a246c2b2821b0bc21dcc14989b5050a2d642e488e712b613e449a826f0cce0912473c217167a00641d687330e52270c04788338c1218e23b9c21b04de15945ac821706923b3c2e48b3d11f615bc477890711f2216c18b84f90cc6239c122c52510661dcc122491b84360a2c446490d8bca238a10dc56516b2085c1a48ecf196e32e459e892f0dba3c4c18b894b0bca238c488891b1796086c82a8f7f121a17e4492494b967a2d6410b83491d9e32dc65c86dd1e260c5c4b08b5906923c4c10b83b3003a0cf417f82fb02123b8c4a5492f967a0ed41d3892f17e217bc5db8bbf186a085c009801d15b205ac5fa492f925e30dc3048c30986f2234497856527263b0261ac019075a0bf417f80928acb0d3c1a58565033e30c600c83ad011d30b630285609833095c82d4c01920e1ca44844bff857a2fee4d5817d120d2fde260842c97eb05b40564bed85262fc25f3c68b0d5e46b25e6c9630ada256a5e5c21b20aa3b025acc56b1a7526c64bc897d0e4a25fa497c2170c71244e49789268adf2fa4483453b869e0d24336853a842f085c5e683490696008c5ac83911225085e1038bcd17ce2fb4044834f076a0e9c1d68bf5042e17b495b85e913622f2c4d3856d0ade26e484788fe97972fd4103808906922f2c78949b1979a2fb41a7834b0ac226c210bcb3d179a085c79b4bf586960d3c2b08349194a32e48458cc6842f0d3c1a4853b0bce19b410b4bf1876a0e9c857869b0cda17a25f6cbcd0c460d241a5838d12ed2f9e5e68bec936b2f9c4da4bed83ba0d241a5838d12252fa6477873312052f9e4d9873312b92f4e4aa89790e6625f25e6c62d11612f2e59e89a7179625845e689b90e5a26fc357911d213a5c325e6d4f50cd624ec8d686b52e152f2e110950f11fe2f160be893a842f085c5dfc9bb13721ccc4b0421780320eb410b808e976f26744dd873113712e8e4df872d13712e6e4df872913752e5e2ca897697034084b534b7f85325b225bcc34d069622cc224843d110a51644524b5980320eb410c808e96af029444b4b53874e004c04282cf01052cfe36f84a6967b0e9c8338b3d167e2d4c69d8013069a00641a58d5701c253945ab8e4f085a107c4c74b57967a2cfc7978d5696a70e9c1a590671c612cfe1a4834b00ae) (ReplayFast.packedGroup 6 0x4240f082bb892602d459e80b9044a258c08484930216004c00e82bb015d0b1e33b86b5058e1bda15dc2870cee088c12541e186920d343ed80b30df602e40f0822385ae24820f0c10b0026007405a41098216004c00e8593133e1a2c3578589023646b433a90b4817302e444481e1021204dca7a410983c2042405c888901662cf44598733116a2cf424c82d90cee42842c941e18172222411280b3167a078416d82bb177e186c49e8921026e05f4111856e8c370aec59e81090b2f1ccc45a42bb85b6042405c8889167a126415d899d0b131cdc4dc42bb967a042416d8889017212642c9868b09360784059834f069a046c36f85970e6e24f40be85891242088e11182ba8b2f260c4cf844708722304a6f898a8b27164c4d1872d133d164e39b872f1385162647b873712050b6e0f082db178a159616988a085b7186c82982d311e1078608480b9111202cc59e81e1069e0d2424c82db0ce6265c39b89a885b70d3c1a686890b26265c39789a70b1226b20f0c109167a07844d58733134e26a416ac97105a70d241a5859b0719078659e8349016614e411281e08213089444e40b9911202e4112810912ca02cc37d82db1221042611280b3167a0d24084853912b62afc36481b712c104261a48b3d01662ecc11281090b26256c16a82d311dd0b562d0895482130d2459e80b317661b0c1128bbf0d82089459e86c317d20b4c084895a85a705f448882d5126902e64448349167a02cc05c8bb305a60b542cb85651679165e05985930b2e199e4d3893b02fa186e47f904f12ed179e1a6834b17ed165e0598593167a0d240db86c920a6165c55f859b126e05f4478459791f2165c2cd89708b2f0d2400980191eda41340d880691b310b4e59e80b306920b4c2c98597123e06dc2ce86c91e02245a2cbc0b30b26238c645890e85a72cf439989208173222405c88b501661bec16d8b3d00320eb449087370e5a245449282d3123d0bf610c82fc817302e42cb85e7052a429c4be859b1375179e1a4834d0bce17be33784188bcf004c00e88648b270d3c1a485928b2f02e449145938cda14f205cc88901661bec16c82db0cd6164c48f90ad0171164e1a783490a790b4e9e882d28b13046c36f873c8b0b2cf41d983a70026007446b84a70e66235417895d28a9b10ec4c74225844a22c2296cb3301690e5e17880b485fb182431b42cb8cea02d2112c891044a02cc0f280b3044a2d4c0f3421b898a424210bc34f069630b2104c1e9112102e648788e2816702cc10d81a30692004c00c834b2b72575a059c209059602cc30f80b9167a085c0e282fd072e268c39289a0872f1cac39889c485fb27044e18727133d071600c83ad0389085e00c8216841302cc05c821b0bca177c10442dfa38a2052165c0b3051b166c4504217a2665922059c0b9076a0e9c05985e90a5a2b741da83a7016617a429680b9051a2cf45db82cb049605b410b42cb876a0e9c2f782cf05962cf45db8013003a2fd2146c0b9051a0a0c10bcb3d176e004c00e86d48167247c05c950b042e02e41688c190436068c2f3834f075a0d2c2d180b30ad24d1c17e8ad9127605f44d340b38436068c2f3939101720b4410b83b5074e0d3c00983ad003a0c043578ad9067a094c1468ea3249e02ca157c34f0696181c7f7426b81820a6474040b981722272122c0ed1ce10826a87890e821325541358595177d02e65ac8217167a0d24187824501723b3c08481e184d60822084c3490172085c59e824521d20ed41d385e916b23b3c30f8ed31d92078475b821b03460ecc00e8bff055e0b7ca7a8397138226842c98b2b223a253c08482991cbd0e5e59e8733056617e488e894c85bf2cf449f87290566250488e8932855f1cd415794f5127d07861a4834b1d8e0f4c62e8c5b03c237c49cb84eb09ca3b2cac08ecc84d716442c78bd2817309ac1228b3d01722e6c16f85f90b360e5a211c423138a1cbc4d044238e6a1ca44d1439792fa1ca44bf40b984d609141878b3d076a0e9c05c85e904132e5c5df40b984d6086c59e8245072e163c05c8735135605f4645893e8173091445a826b043609141cb858f0b0a2cf4189820904ee2d642e4834d069616244948999132e5374342818d0cc613e435186bb0a4a251c4178237106a1f243ba854d0172108c8c9898a8b1309ac30f8b2b00320eb40464397967a159445a42af8e6a1cdc4e0426b967a086c1048245061e085c13582af122620cc5df42c18cce270439b89a0855f413442d953b00260074059426b967a0914009801d05be17e442d953b209a02ca122cb59042e2cf41a48245197232dc76786dd062e3c4a122c21b042e2cf41a48245055e08ec33b826b058246b435788b885bf1cb42c989248583317418b8c7e84d708ec18781a306920eb416b86dd0d1a099c135868b18ba2b041028396855f086c10b82af0582068c2cb42c186920b7c36e8c5d03562f62157c21b0346085c59e8349055e1624160859781c2004c00c80688b13091410b8b3d076a0e9c1a78349075a0c5c62e8ea306923b2c1a684e90fb6004c1a6801d069602cc05a945902d2267c45f843913150b7e62d81ab17ad0b0675b81ab1b050abe62d831718f9086e2cb821b048b19ac34483b5074e0d3c1a48013069a0eb400e90151916435c1298ea32c45086e16085970b12086c5ac85c9167a))) (q (ReplayFast.packedGroup 6 0x26ec393899c81db041c16a80c30d42030c7f9859d11e2322c0be89368187024c4b082d312a9024e59e80930e021ca42fc8b9b05a625f2049c093138a2cf406182c1061e270407689ab17a6179c4c98bbf06920d2c2208439071a231c4c4859f015615bc0be893e81db2cf418780c317a6030c59e830f177e0d241a58ad68187024c061897d0b2a2c9a061c093018626ea067c013003a0bc45e080cf0fa9030e04980c30b3625f2061c09310b625f48278bfb127d02e62cd953a81272cf439a80c3012602e4076842301e2537432090cf028503b605c80c3012604540b480ed05a60abc4bf85e729ba190435186bb1e86433c478896912e222f44b5894512e609dc0c68665017e1a1c1f7823705d25172076c16901da269a0b4cb3d0cda3d0c0838b9b130a230c2f3854c8173030c0498b3d058a05a408a818901722e6c169897e81730ed41d6834b0bce086c59580b90d46085c0f0857f020e185a10bc3ad164e0b4c2c5952883c317d44bb88f112d225c44b589450c0a19941f7823710c225ca0c4d04f12fe02e432090cf12ed05a659e87350311050e0b48142831303c482981890287050c083899683132cf407881698b3625ba0a1c8f710b6045e0be8938822b0d241a6866f019e161420c41078b1e14ea076c977209e23fc6458bc4819f0d241a684950bdd024e59e8733061e00641d688d5177e17e406780ed129a1aeca6e809281db2cf418780ed0cfe2cf40b482c081db08dc1878b3d0e660b042fc8107019e23741768bbf04f202ec07687cb022a181430489b5031e244a08ac189167a2efc1a7834b0ad226d40c7818d122615bc18594ae820f2cf45df834f06961a1434389b5132218142b484c104c61c7a076cb3d0e66033c46e80bb05da17e41878bbf0f3a0b1430481432a01033e59e815f0581030e59e8733061e004c00e810b057e045c5df82c10bf2041c06180ad1cea02bc30d894d05d203b446e830d098a4f2c06740ed86920d340768ae308e21062061c10b167a045c16085f9020e0afc399834b02c623740f082ed0156425c49e8115132209c4a88894d01861f04848879b0285078615f810b0026007405a89870c3611ec4a682e901da2b8a08bc10b0026007408b82f1191602d208bc10b00260074ae940cf936a033c3428b3d058217e41878bbf08020afc39980b3069e0d3423884152112253411b82e9022a02ac462827915c603b446e883107f618244c88913017e063c12887991726045a08ac2bf0216004c00e893d015a09c4a8887c121661dec0b188dc819f1a1459e85f905820c3c5df873306920d3420c8a670cfa4f34a6e893d1322244c11a82712a220bac0c787c10f92030c46e80b9861a549a059c0cf016602e40858013003a042605a82f1015903c64dd87351339033e64580b391660a1c0598597167902ce0f080b902160424078822501662cf41a783490696258c4a18681046e088c5df8965163e06dc10b865d0d8a1b2439889b512b2045446d8773061a033c26285f50c12255c38e89130c82063c29a895b179a13e42a58f571eea20dc210882a84470894143896283c3089459e822312c6259c39289650476162411282230476258c59e89670e4a25940f080b90216004c00e94cc84772cf4112822312c6259c392823b12c9088e59e80b9021203c41a485f904461cb44a889bf0562046c15d82c70d263c4a163c34f06920d3436f94470d1a32e44d6856d136d0aee11d858884472cf42fc822503c202e416382bb04460b6a15dc0b90216004c00e82ba858f02e408580b30026007415d86fa821302e4085822501662cf4009801d0212078416582c70bf10b2e59e82250212078405c810b0166004c00e896312ce1c944b282c78d6a0b1c29641e18b263412084c225167a0d3c1a69089021207841608963117625920f0c0b9021602cc009801d058e0b2a084c0b90216041c7fb40f18172042c1128b3d021207844b189650e4a1cc44b38959020e3fdc05c810b044a078459e810912ca258c39889590e4a259c08380b306922efc0db86c90d8a1b2c1a58943022a236c3b980cf0c0a255c4ae80f105fa0b8a078c349067e0d2c7388f0b018203c41b6955285fb02e4112810903c2259459e80b306922efc0db86cb0d8a1b2408a88db0ee602e408580b3074e004c0418676822b250c0768115053d078605c810b03c20e9c009808283c302e40858b3d02120b042fc81071fee0bf408480b90216089417081e085fb02e40858b3d02120b042fc8107044a2efc059861b03c20b8c33b8b2b05fa0b1233bc62703cd078605c810b167a042416085f9020e08945df8019075a07845958609011d07861a486770e6625340f088dc8cef0d244a781e111bd186e1a7834d054e0924844410787660074083821b020517e62fc87330e5a2712084c109050f186c11dc0b30172089459e823b0df60b5c360872d122108ee11d867717ce00740858013050e259c3958959092602bc92482d712210a1e11d867717ce007408580130e5a164c24980af050e092c360c23b0cee2f9c16b89248c3702e40858225167a004c00e834b016a02b433a90970b12124c30d87370b262674339c68b0d5e046c8d6461b92ae10f44ac458981720b6e0858013003a02d433a82d986920d3420c4245a01e42420f0c2b10489042605c810b044a2cf4009801d12c6) (q (ReplayFast.packedGroup 6 0x43641e58343290a42142d9932b2746144428f86a924550dce40890db008600a496b880f101a43243fa835723e60dca2c2c3dd092a15fa042c3c503be02148e74565ac0a0fb2072c565101d037606e826d01ca04fa2c1c2cb030515fe1ee8b8b20460ee22b7cdd90acb115c79044fb8fa613ea2a6cdf7203a35322a5c6f30bd114eea6082108a6b0d743e1452d8b663ff228bc49508dd004e0098b1c89f3004c53c44978026125a277c0130e0906460098190814f004c05344d5802640a21bcc01306f10a9600982a489a7004c96944c780262fba262c01319251306009920a8963004c30644a98026522a24dc0132241125600986b088f7004c9df44738026407a1dcc01307710086009802088474a7c89b44218b6646548c58ffc88330f2c1a19017289e40ac81f881510820fa4239962e8807132410443eba51e185a1dac1e30bd90bee009861f078240a442582fa8767150493843ad90de1464b2e433d87960cf21cfc39f26f10e9e9f881d2872f0f2c0179568859f14640d682ce86db4c54964434f8d7e0aa21a6c45109ba120a1a5c02f10fd0d2620284e727fd0cfe40b83e6867b58141f34329a0565a62188c62b254d0c362858bb0860316dc22b8299140e088a17fc6cb29e221ba17ec1db2e0d08ae3469686810b470c00783e10c4e08ac04283ab17150b562de862d07c25bcc5c5855305a90bee0f1939e85e30c5c10940eda30a104c09a91c7273203b20fbc5b303ee4652176d16120350b9eab791cd25950b961658ffe85b74dc499042d98226460a16ac0130b7a0f841e08aa9256d0b4e36885cf062a57d2168c631115d0b3e2e98181057a084a165c50b25910b1e1f3880f21b21a7a162c1f303561bd2160c3bb023e129a15fc01301325bda15dcca10ffe1dfc6c542af8232544a14ec5b703e6145c906423984721da20cbc1970b064252147c6e707823354254828d876e1bf2143c5bf25b615c213fc67923f909d6676847c84c303a4766424f9f0e136c7c440b390d20c44059824f27c9094e394872d1485094624a849305cd068614293448337004c0cd81a100410906009830b0e0908260098ab919321c720e2c1ad1ba106363b0876682fb01449e983db03de100c1c14117835606c477d4093866a1d9a041d3211d9901b622883cd2aa1007606a944080331144a2740139162159400c801311410066120801c802722c41a4834b071a004c00c838f29ca537c041401d9162007459e806d0e960942041c8b30d5a228a00ec01d0126227404188a8812701b43358093115102ce32f856d0d29024e00e889d00da1cbc4588673116d020e39b88b2803f03a470b401d831a01b404988a30cea05f405983a70026020c1da834f003e00641d6801d05b2124ca698117038a099c12e8ea3041107160c6806d0126228c33a80b3167a0cf4129828f17ce22cc39588b6831b01b41688890822f045c03640b380da02cc08bc751116102ce103806d016604940c6867517ce22dc08b81c5115109060368349069a09020c6c093114505f6036809306920d34451867509361062049c01f0026006400e809302fa534c458806d0d5e1a2c1a7834d0236196c3358b7882fb01b40498749114a22c42b284391165024e45b88b10126045c45485651166111c0b68884822f2cf4036872b116622c4146818c812701b400f8013003200743a9874d164501b60498261002600645a7806900da22c4a6f817d0eaa0a1c2cd828904ea0fac47b8117132d09d6130801300322d3c034806d116205f42cd9373114505f6459817d04c22d3c00f801d00260064a69806929be10f4452417d84c2004c00c8b4f00d2537c049806d11620d241a5875b15ae0e342b5829d113a024c45a827f04c2004c00c8b4f00d222c445288ab04ea05f45ab888884eb0afc391865d0d2a219c4128745116e1a9422088a3110a09d40558896853f3ba476b85431dd90a76130888c850f19b4009801900da01a42ca8a5e85071a24345875e850303a47b2426184c222c213bc25904d20732130c2611a75094600f80130032007412842618b3e2282128cb7929a5091623a832882130984084423b8262279211ac1dd29e5089627787c484470d0c14e421b8046220210bc02d06ad07861de927c831b19ac57b418987f2131a02ac3d900a905a6a2a871282cf0f64b47414381c658620a0c02d207904561d48d3c82130964b4440f18b5216aa076c3bb09a9033e1a1964a8187309c8ce4093812622d205dc5c901d1024e05d8093113902ee05d80c302d6033c00e801302da02ba061c0bb01860ecc1a683ad069603c4132825d06020bfc17d80ed064e268c4a888e109a619c421a8941132a0adc25840f1822a02ec147833d0026007407882cf15b20422078c129018602ec0788c8b05c903c600e8925048a03c208ac33101760a3c009801d29ea58dc05d833129ea05840b380bb002600741cb81708177024c44e8b3d11661cc4061801f0026006400e94d3167a1cc408a810b076600740b2816d0206222c45b8885017603c444c40bb81760c0445882370d560ae4179829f02821f5c25582812c924f2c30488ad031e224a08ac11502d6222208ac01f0026006400e94d2820f0bec14182c3067903c618090a481872cf406188b50e4a22ca076c3b50766099c17d95488187322c59e80ed01e2030c3ac866681e3) (ReplayFast.packedGroup 6 0x189443588630cbe2e3c2a983a9076e119c232805d0c1a15fc83786e10bd10bb600883cb1c7e0bb46a742db8956161427b90710cbe0b6c30f83bd0a5e199a339c41f0cb9199e255836b083e49645cc951d172119961c5959c8b0b1894008865f0b0a0b6a32fc01107960d0c2c7d5411a9a2f1c5e1858e8cbb0f2c80d923127e9196e20d955a8c7f16b41dc460d802255046a942db8022390c6a982db2035163e1f382c70b1d165e08996bc8b27495c69745858b7a44240f04569802255046f8453d88a2137444f932087e31c2c83743c5add23bc219fcd391e2907460e8820e85ff04ec39f427d941647e2008d0590021020e373875d120101269c38776802309f40118049010609f4008833f006e0dac17f83bf2592142c98c83c485ff0124041827d00220cfc01b836b0722366498c94d11ede3c3c2d993b105fe287c7b886291ee50cfe011925f18920dac1c894d1067e4dd410d433f87960b1c0db8a1e802309f40418049006e0dac19f812720ce52c400883bf07223c4c4ea87c702223a1a1e2d365078a370a13ed25f04f90f16021902d060b1de43d18bb084fb0c140418ecb1e4e18fc4378815222a0fc413e433f8106012492f8f6c860b0f1404180491e4e497c1e58539060a14f42cb8519146e0cfc31a453d90de12ee40a911507e3049c32d4305860a0dac1c881c9035a279a1e2c08300923c9c1e2925f07960d0c3e3921f1d0d0f1692f8f7c87670b1c7384305a6ea35c2122c5392861004692f812701c200dc1b594b10021070640492c8810709140414011871a0042041cf2700920d441b583910382020c793804906d6162c7ea40839e4e01241a8836b0722020c0e0c5390a3a2872041c1271e4e01241a8836b0722020ca68858b13aa29fc08887c71d65020e79380e88093070483383c524be020c02e8049060a33043b543058382091683383c5139d08de990880d0fea0f2c30641c1810601740e080490c4e419c1d583a50569070609381c127fa03a20e0c08300ba0124093803707960f843e3925f1e4e18fc9f191351d12419c0db8cc11b3e4a1422b83ab028604ec0a88f7709ba4c8440687f5100e478425d85411e9d02ee1ee80130b0a1be42a993288107012409380370796172405d925f20ce03841d283ab0106189ca6881c117161a4478c8245002a00f42b881791cea02b429e84d929ea0f942d183b31019020e85e83050176497c093847500920f2c1a1808307ce203c1638236860b02ec92f812708ea172402480e919621daa05dc0490176419c1d283ab040e022431382b597164ae205dc0bb006e049c92f876d0b92012415a830501d235c2182c3cb068654b4041c127006e31741f087c71e8216cc72f814326aa05444078082856b02ec92f83cb06860f9c40795410b9216cca0f935501d20fc205dc04924be15ac05d427da35655046cc41a78da2588450740e588ce0ee2024c27d0092039492f9067078a164a072c04904fa069c7938dd2809309f40d3836b024e00dc1e580e5010e534492f8a7f056a03840e086911e32005402484010ae239d405685690a7a53d42d18adb036d0ad66e183010f8e35a2072d06724be09f41e287c701c909f615a925f29a209f42e481a707960d0c3338305139e06146c84305806e049c83383a924be53446d0867101c24504b168305265d0ad613e85c9034e049c01b925f0eda03a48338da1198e0e94add9325038606ec942427d834e09f4a68865d056a16bc2e786d10435197613e94d1034e497c011821b030a366213ec1a704fa497c2e4812706864edc7578815222a1f1c0748d5d1cbe196eadd8eb5248109f60d3925f0b5e17241e58343276e20343e380e90cb63664ad78f2f1ed5069e1e5834300863c9c32e925f0cbe081ca6886650cce1f1c33880290a4240cc92587d90fe21fa413e81a720561fd49fa8687017e07da338cf172be63a2a333cf71030a3ce2332c36b00ae4d843328667203249a2333d3612abe2ecc7b946658c623fb232fcf270cba497c32f83cb0cca5504a968ed28ccb58f47b8465f86861f1c074865f1d5e550472f465faa823b2a32ecf27024e497c32e87c720ce0394a688a7f00ae0dac1c789d500860f2c013865f1ede3a9cb21963b0f5e53a482e87f92625197e08893f31d11039631f80e91d12039405e465d9e4e497c1e58f812a5a3f620aad4a5187a11a40aa92ea87e3366c8ef8d5c817717d41e58343017632bc65583f11b31196e0748e828c7f03a47b7461b9c92392c6438d4e8b53395c2d48d548c1b18fc9f9460981d23e022fcd4d11e2d17bea1684d48a970f841e085bd0c3e0b5426a8b8b0a950bee2f783e1139e008c1e085bd0c3e2e2c17d45ef9aa62f241e085bd0c3e0b5417dc5e90de60bea2f3c4c71aa5152e17d93570a9516ae6418d548b53394c6438e208b3b16f4952459b9e92471a2c4d185157a0e4a2afc3c308ba0f7c1dc451f8e522902288c5dd0abd115642b920c88a7515c6c541f5a1b258c48108f21148a4bcc94a845508a607d4288851f25ed10660f7933a846f46ac81083cb068610649fb82370b120cfc662459780463b422c9c9cf1f010cfe9f581ef067e46522c7c589101d07de11c81f68b170d442908539072228722c4d02121b216cc8059085232a4cac9fb93550a22147c36381f108a64bda22cc36f07960d0c99584592042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbee078836b0032015c8d982fa8647464c35b938885f70e3c9dd8a1f043227c2176c4f505d908e623083b8817f03c495780bf0472009c00883cb1a6a0e5a11cc0bf01e2010c00c92af00220bec81c823885f703c400c8207255e022400883cb0b1e0c8c60d963b28c60bea2c7c0f12abe4abc02180112072392a05fc0f1255e006400883cb068602fc69a8e3f047216dca0b880f1e424d5422792b51bc90fae1038089182e4ae47224275840e022413a40bf817e4abc07880111a6a2af470d40bf817e4abc0088e4b064734d407842ef89ee28c213acc032572388211cc207011208e205fc0bf01e2010c00c8207255e022400890390473306c95c8e4c83eb081c0448e5b18664ae205fc0f1004e010c9578019040e0f2c1a193b7140a52e440a880d1022068c42a87f521b64fd402d80bf03ea09d43918631067608bc508823903de0c8c17791ea84eb4edc40790d9002234d471f968d1c9d07d607893b71022436c40687f5004e4abc00881f51a6a3eac70d8413144907d60088d351c3646142c891c681e34abc00c80f10022008c6a840f183ea4abc00c83eb00220dac1e5802f04ea42f46a9862d17920d441038089257205449dd83df29b6055c1c781fb250a3f9c9f980f1066e0a546a684f1274109d6008858f1aa600446a78bc9040e022495c8d5504ea11646a642758022081c0448bc9257218b41e082748b1f00445e482070112557c95c8d5487d7008c00c41f58032081c957808900220f2c0fa80231a8e354c5e48d510c5a14bc95c8d5507d63534273845907ca186c40793bb20425b921f5c3bd06d609d4904913302ae42fc007945084eb00446aa836b1a9e107c27082db07d6355a0fac019040e4abc04480110686008c5e48bc71786354495c8d55276e203c13a8d4d09ce3abc0fa4275a76e203c8108023002246540f7863d1a824eec13a8d4e8b0b0774a06454d80ee35a20d2c62703490e8e2768dd68623104ca1e42ed8a5e18b4103808906765b141889455270509d61e58343074506960ff822b2571006600c81a504ea00440178dfb07962e74008854d05da37fc43785852c76350a2c2c86f101a00447978df904523cac42e8dd88a9b004485e8dfc87df13d462181790262078a1cbd3f31c7d0cf660d82fb9c9e09be0958900834b0cf400c802f235609d400883cb26fa21bc40890db034a09bc9f9854c84df00446a98d5105da355211bd3f31c89069613781a5003221bc40a9115067a09d400882371ca60f84022808f03de2faa11bc3cb005e0e5c28591ab00ba004479782370b52163a11bcf2f002218ac17d86e9066a0a0c11b804507c23c6c04781c30d2e30a48fa42fb802218ac0f189f4846f393411b8e4484df069400c83cb005e0e5c13a835100224fcc9b541a5803221bc4068807102a44544079021079600bc8cc8401072e148c289833d23564df402e8275002203a41e082fb1ca6308c6108f1b008a3cbc1f084d50b0a09bc724916b25aa023c2278e5509ca04ec6f381ef0972083c0e983ef084a069469642fb802246ac1cb850b00ba0dac17d80451e5e393420f803302560384b6794e5085a28aa2d4d10709ee28c450d859f2b75163e9f98e468b0b1b9c27a967a8adf08a4ad845698c565b121e4c5bd076909d6b1c801980220f2c13a80190ad24abc6ff8dfb079237dc22c94171bf2203c9cd856e879300446418d43008600441e44569803200446f8856926b635c22b4c0190ad23cbc766456980224b0c6f844b19e5e3dda023c12b1e890066957827500220064b038e208033006413a9607008d0fae3818a2b10be290216dc4f50dce289ca8e842d08be127a023c0111ca655042d5401984ea011c0088e211c3255046a383cb06863cbc00c8e1a808f09d400883eb1c8a39040238e43190e0b6a023c011182e3054aa093b71a9a203c01a838b21b24b94285947f008a0e9402343eb80220f2c27383e5101e204481090db20360fac80b85a888b308a422c43eb8796139c1f2881121b6406c00883eb1ca635442d784591e5e39221f5c3cb09ce0f9440890db2036203c810901707d5011e184804688b30f2c27383e5101a0d0ca8d43eb80220dac6aa8035071601147978e4d00d6107c0638a1885b70b146a64275a55e00441e5827507c215a46a383e725aa3cbc8b5880d1bba386c09d880708b61cfa13ac01104ea37ec3328d430086009c16d8df7079340e48d98df885b7010c00883cb0686139ca0b9039101e20344088df9103e1fd486d947b07924e6c2a08dd910d6115c9aa847d0b5a1b0c700861f2e2109d6008827507c20b6c72083eb1c924824797841b0cba35421f5c01107c20b6c72083bb183e308c1b584ab083e138432e8d51006a01148b58f1b107e053c98580e7144e01a427a8165209e39541048a0d145a1cb451742db80220f2c27383e5101a204440390db20363544797916b1c9204ec99e427586d60044332827507760bb416d83eb24120d7c22e873909e212c4761804d217e421c8c943eb802255046a742ed8b9201742a542db8bea00441e58673178e2f0c6a9841f09c20fa4407880d0fea116213ac66507c200441e582db05da16142de861f077a14bc2f492db0d86113c1f58d4d1aae139c92c827527510fae1e581ab20361df43bb91150fea51ec2a083ea8b0b00441e583430b1e1832176c2ed02a2) (ReplayFast.packedGroup 6 0x13dc0c4818087fb18842e4804907fa16c41f080450cbf4bf489d43fd80220dac1c6923707fa3cbc7e984f71435186e91b85e7a2ee365a2ead01b1b6d16c61b583bd0b62178496445b1840e00440d4928c87fb490c6cb43f988de141c140c3fd004104561fc83b8810b193c1dc407fa62e0ee2024c01106d60f8404281150046179c7e08fb329a229fc024807f02221f1c74e4049a9a229fc00880231b72419474e8049259501fe1df839113e201fc4ea4115802238e4008827d0501021608a8023010a077c182c01106d6352c71b81b12596009c3bc87a3155a060c70b850b23e1021600885b10109045679381148353175430d8db6822b00441b58df51c6e045432f8e17077a0c142de83e125b60ef401d80111c6e37d40d68c0f18260dac02281a90c42078c37485e90a562b5451d86b90042026c98a41a99c66303c6098e3d09d23cbc27b81a88cbf004432e4115802238dc1b5865d1c2e0ef408a83059a964b240218d8b0a160c1208ac5bd07c24b6c1de80111c66303c609836b0cbe188408a94370bda2b5471a84950e82107c26d931507f22d2232fc0111c7a38dc01992610d321a4c4fb465d9c0e38da30dc5d5035a35d2306c4950df10b9ea758f2f08dd02160118207002202240428e171c6e0b9c6a545e7802238e22eac1ab03623ba22e5c1ab25e116c682880cd1c71098e1319095215516a622792b48b3b3eb4917456d90a6043c75c4561821e214a29bc4ef15bd0ae615c8ae28a2b03a476744cf82260c72266c0452992023a246c7571531121e1638e10875b2154af143738b7a1884309436f8d9e14542e542ff878218842ce427189ba5a120e0c4572cc903962e080e480331354230845f06d9004600c93750382008c00841819502413c4e38a3280230dbc0e082710796139c1f2880d100e0604957801106e60ef424383e109aa3cbc8b5844f05fe37e21b9c1c1003209c42738373255e00441d682da890f00640d681c104e20f2c27383e5102a445402283eb87c232ca1b7c1c106de09c41e584e707ca203c81092af00223cbc72690171bf10dbe0e0801904e20f2c27383e5101a201c40a9115255e004422884590e7e37fc09d81ad041e07bc75e41c1803209c41e584e707ca20343fa83730302172402e92af0ad600441b58bc91a8e0ef41f584871aaa0dbc0e08d4e86df0f2c20f96f506dd121e00c92af002211649d7938f1a9d0fae0c0801904e2139c1b98011255e351c1de836b0ad60e4c5e484710b9201746a181c9035a2c1458483eb0c4213546ab84f726661a4c1b0953b16150fae95780190ad600446aa863908b213cc6a741a987c23c6c12a89e904120a4c14581a8875b09c49578019002213749908373102a4454011804507c2336c6f842db9e5e386a138c27106d600642b58393255e00440c08d4d07822f242e4805d05b613542f3846108be353c21684e1083e2dec24383731a8e4c541b04373962a55ba16dc27106d600642b58393255e00440c08d4d07822f242e4805d1aaa150cb6f96e91a8e353c1ef845d25b616fc9c1856106c217545c142718302008c00c960304e216f42e4805d255e00441b5804507c23cbc8b58309226a04ec98582db006a4b6c22783731c7e306c230845f1e36037c98a8069289a0a2c246849102f10dce270873f216e0fb216dd2af003215ac008836b071a3cb470d42718032580c13892af003200446ff8f2f2dd237e2138c86f101e408495780111e5e09c401a82db065b405c72642db877a4abc00c856b00220dac270841f2dd2391416d8e5b0c7226bc3f64271a55e00640088e212dd2386a0c0d2af002206041388d5300224abc437880d100e0f2c273832d1cae0f848b58f2f02764cf4725432da55e004422c8f2f1c950bee0118d5483034abc008818104e2008c6a94271979e00620c0d2af003200440c08bcf1bf9060695780190022060472192af003200440c08d5304e24abc00c96030022387c1dd8c2b00ba06b42b5836b05f6392c0f38c4b1a72170ca2693090a6e133433688d31cb10bee1e584e12072107c1f68001101e203440887a30fea20640c1836f0a1615b4af8944c84e300649578011079609c43a38e5684e300640c0c1ad10de14641d6880f102a43643d191150ede0b3c2e68181042615ec2d8866104e21a4c43b4275a41242fc64641f58a6614ac91a40f18a16085a05fc895094d006600883cb00324abc05f80f104ea3904a0b939b1bce115c9ed81f484eb0bec07841f5a6a2394a078c0bf01e24abc0088d351c9102fe00c92af01e202fc13a81f50c5a0d4402b83cb06d60e3c1b9886e83eb5a44306969100220f2c196963b28c607d2196c33b09e204ac9c64275817e03c401380570032081c1b592af011200441e584cf04ea16a4306862d0a5e0ef40a8935127760f7c89994db02ae0fac61781fb001e3f9c13684e7282e0d9419b832d24a620346ed80d5270e05bc08c8dea8c1b00441e5935127760fac72b85ab83de5484a0b45a9802246cc13a458f88ba4d449dd83df06be4b6c0fd96d6864711749a883df02ae48241af83230771133e05f80f100ae00641b592af0b1e16a43168fed077a14bc1e5834306d605449dd83df2266055c0f7800f06d242fcb8a83e509b216dc267844f247d16a600883cb0b52390c9dd941703de5c522d4d3b7101e4084b4a458f817e)) (q (ReplayFast.packedGroup 6 0x37e46fb956f20ba2044535840d224a0fba1bad5d127be172402e93e31e3644d41ba8471005e0d447038e491bce116c26e8349080a042c62c882101ba0cbc12386c31a350dd60118dfb0c2e37e2106c5c900ba0834ae893df008a008c1f093e322d64a7478d808f029a386416dc43108c2117c155842f051710c422f83c10b7a50cc1c184c11d464fa42f493c30cf6078c197968a841b0a2cae893df0b9201741f0929d1e3638746ee81ad008a023c0f780e705b611c4990880f102a20348109115270e074c1068e03052e0c3c094824700662c0437782e08517008c94e8df0817753ac2e4805d008a0f8400685bd1e5e023c0f7828b06a20dd4336913b01765a047ce466d804631843b5966e86eb0034a75828b0b9201740118c0b1be61dac7038e2a851701141f0808f03de008c79785c900ba0a2c1ba866d0ce644ec7ca8cdd019a3d5a339cec71db23184066466d805601141f0808f03de3cbc2e4805d08e219b489d91371f5a203c33940bb8c3e02ea339d3211f3919b602283e1011e07bc89a8f2f004616f47638e6118c20ef401a92db21723c6c1fc831d092a1afc123832f14950a2e1f0916b008a44d49f18f2f0b9201742de8c0b1c2a3c6c06f83bd006a4b6c0349613051619b40668e268cdb377c714847126420fe440684950d7e4e1c5258e048ccf1e24332c39b222d198671b86931c79186e017963e8c2f00bc30a4333866641ec3af4615aaea49d2306c51d2ace29aa2f6c10d2561175608990e08b075a047e644a9a8c63e8a248c1e30bd5000e0888002890350bc7d1447ba0fa10d686e81c704b210ba173c3e105cd000e22b840509ce0d24001847e84e3203c40f827087fb17a4361827087ef0464152857e860b0c5c10642d580f640dc92e42b5aa3a10b422f84a683eb18843748904832f46cc066418188ae043ca1240bb80660f84022916b1716126c47695ba80930f04182400d801a02ec02482070112188c2de80ef87c20ad205dc00d06d602ec31181ff07c25bcc89a93e3268e425417f84a881770034103808905a9000e40e80032d25016e0888de0801b3c9c1fb81f50092187c0cb805b00220d0c2de8df51a96303c02180271b161de43bb881f204243243fa93491942385c71a83bd0a5e5c441ee8473283a1b0c6f08401082e115c05d81810dd2154c71e861709d207bc006848101de074a1fbcf2703ea016c0088049181e304c3b5430588c613520fac05b002207d482c8df483eb07d402d8f2706090aee02182ba860b0044607854b060907d602d9059078200441b585bd1826303c1f084d50a9611ec22f84611c6e38d432e8e17262a10b4a2682ff083e1244a9d8c851c79016e02d83f70782135422f8f2f06d60f848b5814d086a44d40fa83fd0b0616c68318f2f019a56ec12d81c68b0700441b5838d1e5a3d821fec36b06a259ba0fac04500ea152c019849a82ab078c62140cd806a038409596cf0826471c21681f480b7016c02483c1002203346ba85bd02aa1ddc3fa8ca10b05016e06681cb00ea152c066801100b63b246ba8197257646ec650810f07f9016e55e805a8b0711ec773405b8c3e16f4b8886c3002203346ba80250086065c03c87810f0a1e1c3fa90db206a328402d8ee72736398c237c10f1a010336066819700ea00442c18351252650fc237878520ba55bc2a58db68b0703340cb83c100220dac2de927f1b2e2af40e481a9072611ec6da84d5083e117c2168b02819b01d400891370f0a1e1c86d905d206a5c6406692211b2d033623880cd002214bc1de91a10802187c2de97110d86078426a844f08fa13a40f186e91b79098e13191a08aff051c157446f994e4a4c5f143fd9dce4e6c731415382a61c5a1fbc04906eb00cc022849b0c3e16f41f08b8b0ed5065e00881971e4e38ca0cbc0111dca065c93f8db284c7125490e4197809200446778cf10ed50606009857e80930124066801104c636cc0218fb119de0604772836b19123d7c1de8196809317240244263802203340c080231dc905560088ee9259635d2080c12d010d03360c0801106d603341de810102aa3ba4011819682ab06040668101077a0dac0aa8375032f4b2431183e103fe4d1c2de8b8b077a1354b79880904c6065c8dc8ab886eb008c0aa42e783c60ef42de92610bda17c4310860c850313a4aee415583021724024801107c200ac03c86150f0235d44038f2f22d63b9c09d83d1083e136caae40cd8b9201240c0801105023ba47b183e100465bcc6db854100860334060811327de1e243c0902b0fea51ec1ba839b07a2106c7dc815513be3a6a066c011019a3ba2140c5c90092004414080c102260fdc01192e105cd0fde2e4804900220a04060811303023aec76442818b9201240c08281019b077406642e78c2a365a140c0111d921474ab792b10fe6043c3bf8e63259653ac6ba41818b061724024846f06d606042c183bd09aa0f842de8281289617a41fb849505cd0a068318045006a0ef426a852b07fa28ec14045838b92012400885831f6256847b145838b9201242c180110c35160e1b5966e88df0dac0088207226e1e243d3802b03520ef42c143fd877a16f41f084d520c62e2c56a86b926664c5c23741818c42172402485bd00220ff47d883e1226e56843c28f6321b64b6c2ea80111f8a3ec427483e106d65674797916b2b76) (q (ReplayFast.packedGroup 6 0x44541fc84d906e6160c87e91108b0f3f3487e8f6a88cf039c05c831b294e0fe423384d901720c6c073804918e207bc8ac8b930f1244541b984ed081a111403145839e12411c779437380560f64310870f06e62bbc2ab8ea51e123bcc85c820b1e6a0c3c292c6e90ec5119e7788ae900c50fe61fc84671f9913260ff84d522e213249a344cba736214a233c2e712390fe61738c7087d731c40f781098056042403c431b89ce0c6a151c10f08ae0a8a18dd4cf01710b9e0f7813f805604fa0e8c10f1ccd04fe8ac81098cce438a05cc0b901ce0f640288109079a04fc720891d0aae07bc560838309c20f94380841b101e2034810880703aa0e8425b413f8212138402480b91a9a06c407383d9294e160c6fb41098172039c1ec8e3f027e04247208557158213b43878e46821302e471f80491a9a039c0d8810907d637da09fc0b900923534073813f1c82560c48e8df703de06ac32e413f817238fc0248d4d01ce06c40848df718e207bc32e41099c7e0f642de862303fe5bcc8b893470a82132496d910d1c3102e6084845109ba0f3409f80b901ce01441ec80490b924c844068807294e07442ab865b15810746990881121b6205488a880f20421e8c1e6802707b230746108dfb0b96362c03093f3001200fc02080d7283613040f785b902fe060c0e9820b0cd20ba43e6852482130124073813f0636574402883d90b9201742de81d12e024b6c7248467266657bc6388151040200ec3f2941d05ce4874094855d2866042425f960f26010746073813f0172009c1fc891d03de51b40138e1b072e07449a443f9ac7e387218dc3d90b7a188c0ff95830c3245c472484c909964b6c2eb413f8172039c0d894a706360f3426e94792642001c4078815101a20443c89115100e436c99a8587027e4a3c30a413f809215ac0e483bd01aa12ac30a8201040604fc20684f72c8216c209fc03b0b7a0f6496d83bd08a212ac02886210cca14141bc82bf0042516c6ec83f9012e52b424a8649063a04fc2f4466587b20dcc32dc65b0705185e20d84b68c2b0f64260458781720c6c9908815222a009c30a80e7294e06c46f883efa51e4f4a18dc4e701ce012405c81b1294e15ac0e4831b07de161c63881ef0c2e19768a983ec8c2f0ef400985c900ba574440480510b7a0f6496d856b007650741738417243a07d434c9433081a12fc2d8c693161d161e0d883d91bf2160e1f68815222a4a3c260c051011d11f602883d913922c24303808e87df37c470d83ebac5231c218dc4e71ced04fe1ae8129027d02e607380490172354448e90fd03de351c202802f06aa4fcc0e8c6650fe102e607380490172353ca538c711a8607bc0d6820f0f764454810881503aa0e6ca0b40b98ad6039c02883d9009212ac1e684dd294e350c0e481ad1d7e351c1de81d10c42355c27b8693160a2c3c51a80b924b22c320e8d321102a445440790211a8623f4a0d808f03a2562217cc607070503be34992ed09ee2ea2073c049001a03bc015831b1b4e0fac76c81ab226e1e243c087850f4e417417c8f5306aa018c820840101aa00f40bf824301620f840478129023207bc07342f981de0c6c00683eb05f2172402e919f1f262024a6784ed1f3600ec0fa82e687d700ac89c93511f250c6e2c380ee85174b6cb88844f063503be024800d1c4e3524077828b1c52139c0068d491be606ac22983ed007a205488a8375a51e3b0a0d9c1b30f5d0b6e8b2847c851701240068d49004e0f341ba800d0b7a0b6c715861f2e2214bc361845109ba4c84407881f051611f216dc4dd009200346a48df3035651e41f6803d102a44541f540ef801a389c07793511c5103be2de86230b92017416d80ef1c550dd69f98e1485b751e401e91c285171004a0e40499e4e0122056c1ef22750126056828b2daa0122056c28b27be02b416d837507de1972218c51d1ffd0fbe01793df29d63cbc7038fb11d363ee4087959f00f90dd6056828b06ea00acae8804507c253ac79793e3253a44d40478f61194e3a047af81ef021e42e403e80c10f0e04a481a92bf01b90dd694e8e1685b74f7c0118ee91bea3b94a75929d1cc63b2408792e0851702b40068ccd0516152c056800d1f16008c76b82db1c0e3d4216dd135004616c2145c0ad001a38940158f8719a2333402283e129d645ac78d808f1d1a04ec0f7810f217201f406087810252400cb5893fa80930124ae893df008a008c1f093e322d63c6c145808e815b3c9c05640a382f60084051870681cf3c745c48e8e81773b1c6438edc815b3cbc05680e7005602eca7591370f0a417493a93df06ea57442e4805d008a008c1f093e322d63c6c047828b05b6160a1bad6811d590a2e218846103120aac14542db88ae043c1a440ad9e5e02b2106cf1f00ed02b607380bb0b92017405682db226e1e24815820d2ba24f7c022802307c245ac94e8f1b011e3db40f781d308620a5c0c4828a85b7039c05d802b00464a7489c8ecc815b039c05d94eb015a44dc7d6880f041a4f7c94e93211ee90836a98913a815b172402e802b2ba2011401183e1253a44d4047808d0612397c06f81ef0276043c85c807d2b7600cc18e87812c2604a480196b10159039e79780bb29d608341ba95d127be172402e804500460f849f1916b1e3644d4047814d01ce0fbc70382db1c810fbe2e4805d1bf6) (ReplayFast.packedGroup 6 0x37d4719841b03564d2420287f10fd21fccab9911520561dfc291851303aa074c1d085bb0356362c1058061000e00fc020827905d20fcc80640ad80fe24740f7970100320124ac180b90056179c03c87890f0a445482e912d0159055639184f6815b02b477240b98aae0f64028854b098e31b2056d3491d9101fe00c80ad00fe02e470b8c13181e0f042f740ad805601e4024801900fe00ac0568659035205541e086f30b7a1e243d381f502360bfa0fad5d12405055605c801900fe329c65480ad0782012426a84c708be0e54a47945b10863fa41248415269502b600c807f009202b4a5381a90092529c0e483c109aa117c23095d102aa046c9ce4155a94e078c56740ad80320304015807f163602e40248d971ec63a040d894a71d925b0c3c4911505e205547b4407f8092529c0e48019035202b405c8e17061a0ef426a80511c660f6403f86211c7a590433084e9161e023c27b84bf05f103be5888729162501fe03f83bd09aa37d471b8c131a96303c1ec85bd01de20240fa82632c8210c2077ce371bc20ef46098c0d182238cc6078e350c9e136c131850b17621e843d387a5207e1df43de8d8b007e010414d80ef1c790a6e03080d7055a1c8c26081ef03a6082c14d900880ff0ef426a80511c6e38cc60783d90b7a134c235846700fe38d431086071c7a0e0c26f84f715fe198412c90a7161d098e1de82630bd10c360f189e2815b0124a538019015a36dc1868d74815b529c00c83ef015a3b94186c3d9227607bc2604281829e0822056c3a707de02b402494a7039200640d48281061a01441ec8372861b00ac03c878521b61e243d383bd09aa113c731810f061a1884206836d1dce137c97384010306142ca0e436d8c4210341de84d5089e01441ec8c710c0e13a41c1806125ce12fcb208980861b043c01580790f0e40d43c290db0f121e9c1de85bd06da3b9c1da840d231a1b0c18685e8876b16f437482fe86db043c0e595d1077a16f440485e90d863404030428180a20f6432f8019018200ac03c8787206a398c1b68621081a1b34140436d8032398c0e580c1005601e43c390350b7a0ed4773859706da10321dad5d1077a16f440483b4874f0124a5380ad077a134c1f7802b039201e41fb87892e4240ac1d3807e88cf014496243a780a20f649628147023a07bc3038383148e0e9a224c1ef258901fe2de83d92ba20ef403f84d50bd21bbc37492bd25da10c62ae846c87ef0ef402883d9258a080c1fb43efa94e00647748051009206a41ec83c9a5fa411a17fd2510bd102b6a53801901723d7c05c801900923d8c0d482ff1d023b240568d9686e74bf482240ad854604ec056917086db156418dc29903c641dc56142ff803202e476480511ec60f6405692c481730064024831b009202e400c82ff06da06a42188db686db36dc28e8b1b1ac219642f680c081734db4024801905fe529c77491370f0a417486d87890f4e44540d4802f1642018405c840101aa18840bf82131f8a090c18b934b01810bfe00c804905fe0c6e6a58c791c6d0bfe17f80490032490c6db42ff80324db49678fb081730f042de86a714e60dca00cc049001a006417f8d49017244dc7d6880f098e50bc6d442ff8172172402e854b00920c6c00c80b9294e350c6a882ff1c0e351c5e485c900ba480a17fc04900320c6c05c8d51294e350c0d68e071a8e35142638d4f17920f042e4805d09aa118422f931505fe355c18b84e522a90c6e05c85c900ba152c05c80490032131c1e084d508c2117c8cf95d10b9201746e49243273a366a00cc0b90b9201742a5836d001a0c6c05c8e2b18f2385460583c10b920174024801886db02e42e4805d0a9602e4ae885c900ba0f0426a846108be4e74024831b06da0f24a5385cb039237c42248e2314d6205488a83ee889318841fcc39516110f261b683cd063602e402494a70b963afc6fd83cd004e1f6428582ff1caa29ac8cc880f102a204420087a3222a436c0bf821300c2090c18b80d5269638321b6c31b01720f042e4805d2ba21354a5384c708c2117c6fc8e491c0e4e7470d431b8172172402e854b27da0c6c05c804907920f042e4805d001a1354263846108be33641b68f5487930c6c05c800d22b21e1482e956d098e3e7218dd3ed06350dce1e083c8863702e4a5395d10b9201742a584c707821354230845f022e0c6c1b9805107b23ffc28591c70cbe3b321b9c5c900ba3dd489b93151f5a0bfc407916d1fbd0c6e263936d004e3bec89b80630f1248cc5c980d5222a1e9c285840102fe0bfc1218fdf2696084c18b8c9085d7009c9a74109852e15fa073d0df1a4902e602480e701720c6c08482eb233e36fa175c2eb06e636641fc8d77227607bc63843f9877a188c1ec84c886e7490c175c2eb1b7e3704b8096811b310bae1ec8dc10aae2b04b808d990e1e2adc6e341098172467c0844273879a531c1f2410981720c6c073800d0bea529c1b982eb036202e418d802b01ce0f642de8c7103de44ec634915920823fe408487890f021e14003803f00823ffc76587a72056436c28d850f077a4b6c0bf81d3266a11cc22782731cca111421f83f31a590bae0d88d191a3a3bc489b913b299e018c9608789107200fc020876f04f20bac7ff87d30a1e20ec22485510af10dce02480e701720c6ca5384670b0e31c40f791590f12)))) (q (q (ReplayFast.packedGroup 6 0xba464894e721be1542174cf790a3658142a841c381d6070c7b08e9905d23c9c71a42e985d2324400695c91f790ba67d781331c6a00b40068fbd026638d408782e925423b9a174c1331c6a00347de858503de42320e1c0eb001a070c174856d1e4e38fa2b6c2e90ab23c9c6488d6f1bca115c4e645599e4e3932174c0751ade01ec7d6880f0aa200b4a7082e88aa3525c9d48f6a838703ac0068133038638fc6f28b511c363934275845703a30d0468f41c381d600340e181d10a7700b403c87891f5a445442a880f05d20f3c2db81f30a760fb2174d5a11fa107467b58e85021e04a44ee41c38aa20f3c0758723001a16dc28d8341005a0ba40ee83310ab2070c1e781d085d33bc485d8e6683a31c8c39782e903a213dc5a645598ab22cdc0e8c1dd03a23bc22acc1291535146e28d8ecc8aa303ac0068eff1fa2008c2c284eb05ce373214ec3d50539152e82f95588a470f54933451f871229b2289cbf903ba56fa075c723001a03ac38f964921525404105814f22e217cc1c78b85170e1ccc5b540eb81d6134e3818a40899b0f6c02884e507aa1c0c40a880d0c0221544038541241a0e0c1d08616892f16dc0f992ad11d10596391902f14da50640b2838904ae429c5dd42fb802235ca152c0111d8d08de3cb902e84171c7ca80814f1d79070e52096492a0208b2075c00d01d608dc7b382a503863c9c71d41c381820c5c00682070e4613340e1820b1b75070e0608d0f1a16217409595bb01c23a7c08692e103863f0a105c1ab252645647c7878900a20f6c88a92fd04150a9611b80eb054a00340998e3b1ece1bcc17d8dbb2b76068c7fc95731f86142c0dd852285f704c437983c103563ffc28585e92a86315a152c237001a03ac7b38d0f1a161c8c7da82a51b7615647038fc2854b003409992cf1c7508de075800d0b92017427283cd046e4e5c15282ef1e4e00bc30683cd09ca4e5c1038723185e3844729831722ae0bec6aa42ef89ca1c8c17742a59e2e388418b87c71d160a645049099142108de1e684e5001a04cc9cb8e21005e144c1e684e5272e00bc11b42319f5a50fa075c00d011203ac7b38eed004636ec11880c11e4e38ec26683c110ba04ac74f90cb053204343c082a50fea5a5a118c00d004636ec7b38d0f03ba0cc42c2823103f207ec0d18c790a963f0a075c089001a13941e6851f09a6154407590e50b050beeadd812b01c2070e0e188ed1d7a596c0b740eb805e18341a083c1079a13940068e090ada0bec6178e5310ba37ac22d8587092e38bc0218ca124c603ac3fb449782560f041ed8bf927a60cdc07181ef02f248fc2d683b9092e23922c3ce1110ba37ac14c812b00460a94717838f083e2a3c54f907f05690a9602883db2b8e0a944e84551879a3b4c0118e091b425bbc71044d3801a154426945839e4e37fa2a8c56d005e3c9c2a8456d879a4cda269c4d31e4e38822a8ce451c221b3453d452388e6105228fc4e5001a147c29185508ab356ec09480e111da48b22a8c1331bfe0f3487245238e4600340ee83310b0a540429182308a9756fc94296c12521148e391828b209e287a28fced30a3707744fa44df8b6e137c80b451387821bcc098959b2ad2100428596b687ef0fdc2008c568a1f1c8c37995b70262077419895d52436322c5dd44df90ae17fa1cbc02f072d135627585d489a73dc478b9137206e165a266c4cd1f6903b607684d30e6e1cbc5dc44d381da2ddc3958b72899f3f4c27b80ec899b49e47de44c9893e05ac25344c18e3e1c6412a86410d3511ce1d2965e88db28c451e872b1481100e1d78402886301d42b64415804613320e2c1ab03890b061e9889a826f569c09b427f8d1e09fa13cc4630581036613c80d886e7097c1b943f787821a9a09bc13714e90fce3918bb287df0e1443d43b5867627ca1d3c27915d90dce134910086db139c893434989ee3f4c518430d861a044c0888dde861b3814739810f1e390bfe0a8937685f33b5c2728eda85e337cc2678ed885d300b487040df9c52139471240c989c23b32037c3d90096032402a80df00dd094e51a825285cb137472742c9947a29043928a3e857b2eb45d5872916dd0ace53e80c08537284428f8a3e8517284451e872d148109c651f8a3d0e662842029c05500a5098e5468a8715160acc5444253942e094c50a8a1284931efc5978b0e83eb3a847db86531c79032634780c883c307845af8b6683c3078415e82b716c107865ad82b316b9074e89a928481df27fc50082b3057a27f202dc0c12d42016c71940ed975a2ea43968b6e80a7562c02985808173485407640ad84e24c8203fc111069101260778afa801b3c9c0064019862e4552006c00d003201fc66680ad0a960064024807f017202b40e983e1001a36947128ed71f0e06ac30f80270b7a3ffc28581f503c23d44b88828b0dd213a47c841f5821e3a3495a857f07520b220f0c00d1c4a36949678f8683a701fc00c800d1f0e389406080491b4a02e476b80ad03c607847a8802722b21e243d381ab02fe090c3c2905d21b61e048018d8b00c62c8400380d5080252b405881191d1902e603f8019015a00346688ccd257102b600c807f00920034712800d1f16369401380790f0a4174ab68f51077a06c4172407f80fe5c0400c80ad1c2e303460880491a960f642ab891d03de0144ac180b90706) (q (ReplayFast.packedGroup 6 0xd6ca41808527cd15b6457932a856f13d40988335012650f49b9817881f70adc07d4559909206f22a8ca472ca602d229dc10f154d134e19a80930dd604c4144953c886b044c29d419b870e012c01a915f074a0df489e8a47033610d41fa84d3292910d67f484348a77527c16c409389ea1bac049451f883e29845d084471719146e28c94388a1f146499344d38c8a5b4a264d3b31e19033e06787f71e190ace16e82b28923281c3ff42ef821e447a031c063016f035405b42e98b6654aa035c04500d5045e219825918a902f605e81171dfa3bec1748ab11d990ba61748117017a3bf492f8efb13a637e2033c06714d210ec2208b9520e62ed208bc2ef017a13240e48dc9022e27aa177c0bd09a6124429c82ef146e14647ba44d3a4be0ba400880bd09a64a747cf44d38022134c01a84d500960e1c8af83a5227a0df4282c50506f1135600889d31c51134e94e8f9c899307240d689ea89831edca3489c909fa496a177c5212cd50986b038fa082c70b1c64840bd85d202f40088edb00a2098440282ee817b1304248816320b202f220ad3d303de06ac3d640bd85d20044260816301d2386c7bd8f55082a366c8ac8fad101e1e24815802500223d5402883db09ea538c87880bd1ef2453c2ab86c30706558c74284c9287a023c8bf8c9089930fd4217814d2b9513060b1906b09810fbe1dd943b04760cd4a2a83ee89830ba40b18c83002225247148fa31b520094878831100b1058e15e816324be12420b1c2df05d20af40748f6b00223d54817814d00a20f6c45787c71d0a3abc2738f791462155ca4d8163006e0e0c5238c72897b0e142ab83d914b22bca248c0e91eed0996217825904ca053498f8ade882b4f7c28f43f781d2386a148c03107120a421bfc3db070a01441bf855500723f6a1b0d3d32d524562177c38514d90ba616f8fbb2c363d8216fc27d057b079c4fa429b908240fc80b41d189c628c20e1c3bd28ee56d2077c0eb05360af40774155a72e38ba077c00d0e46070c85484d3053600440068723038603ac07781550dda124c34c93950fda3e9a077c29b001a1c8c0e180ef02aa1bb434c87ed03923c140e289ea838703ac0e19711001a1c8c0e8852f01de172402e829b059213dc344938328c2315c09884908537139451842718022288c6f9423d9fea4a120e1c00d09ca070c3918155053608f41644237944638ba0e1c723175609c40e187251fe62ea2077c4e501d61c8c00680ef0e0608dc0e88bad057b2af40aa423781de1c0c11b429b81d60ef4391800d2a76412497690a70d3226bca26847306c2096412b8645001e0e4c2179483070509c63918bad2c9242a414d42378e46003411b90a9148108de0068723046e290411ed64904e108de2608a4083871c8c15e40ef81d608dc00682df01de2af40e140ef85be15ac11e800d0e4603ac0e88011046e13942e4805d146203bc0aa42df89ca28c400880eb25120f34272800d02aa0b7c9cb8e2f22da4a744078d550f4654545d842bd857a0a6e2608a4c84f30dcc94240ef8a5e0ef4b8883b701de2eec11082e9099103be2e083b7077a1a24a7a9383193a09e42648f23055203ba0e8d21b21525c420e1c6c300224a2427281d1190e5bc46c88dc508a2044c0e1423d81d60f34272823d05de055211ec0eb077a1c8c006823d046e0f34272829b05df2af416f42e9a7224e0a16fc0eb001a00449448e531f4e4a74b778dd085371c8c14d8a570a5e17042f586f90cd62bd214dc011251213947a38e531f4e3f5c366929d08a2044ca3780251ba108de006850f05dd0746b318e2e838700aca374165a4361c6435c83b882c30f6c0288703079a139440684cd0c02201c0f7854122e212f41c1413783ba04da075c0eb038605847b0816510ba074482c8e3483a33a640068fbd1dce00b40e88c91021a01f43c4902b2cd907460068fbd1dce0d041e086f305d236d40e8884d202e513c81f844f028107467738fbd03e629b41c487ab1f710596075800d02c23ef47b081c30a1e382442e8c911c6a572474c4161838621740e180eb001a05840b281d119220c5c2ac82df276d0746075816103a23c9c6fc41d1801a03ac0e1816103a205946488e091bca5b74b2141d19dfe382472641658266143c3798e4d1bf20b146a7872304160044164829b1c520cbc5368389214d0586075800d02c232440b2831700221354016943f0f12445410881ef29c207420b2cc9102ca00b4b2882368733043414c90b900fa07bc3c487811d7a40ac801813b2d9108de75890b903de00440e8d3d31f4105966488e851d9a04340118d9b053221cc50482371ea905860e180eb001a04c41cc84d503a200b400881310de6143c3918fa100f20f6c3c2905d07ee3734105841522d60b2414d816504ae05845e094a087ef1bcc1fb948089ab581c7bc43998386003428780eb1d9a3bfc09881d1879e00b437983f72331070e07581c303a23d847d7839919221f1c8de8e3487331c8c26a8ee705d233dc6da42e9801a0b147de41d1838603ac00682e907321f1c0068e4d1c7e13ac5a885a903a1135608e81470a350e6600680eb03860ba429d8c910732570cad14399805a13ac366811309aa0e64a37453b801a03ac0e182e90aa215b429d8ef08adb070c00680eb231e0ba22a8c11d028e1c8c28dc3312af50ba63e38e1b1ed6) (ReplayFast.packedGroup 6 0xa3c00881451eb63d540fad605285d0516069801100d600342e4805d02920a3c42681f5028a5a047d141f5805a172402e828f001a5a040fa428f808a0e24ae88a2083eb004442693f31f25052603580d3001a0524a4b8a228293034c035800d02920f3c1e692431fb9052601690f101a5051627a828e80e3038401980712d6605240a2919081a701ac00680d3081a072c6328ec91dda3b9c016854b1dca0f0427a86e72ac6398c0b8890102620e6406040d380d60bac0fa804500660384ace878f02565b3c24d83890b3210b49c58d1711da05bc0699353228507d6175806b03ea3efc67a8cf901c256743c7859911da118a0fac2eb00d600340fa8f5f1ece11441ea959d07123d441a1944e83eb0bac03585711fa63edc202853d03e915c6022803301c256743c7849b07121664231813b11da33c464b8cd088c7011419cc08d25225c7c23942eb80d600341758fbf065705c40c942eb80d600342b882eb02e23da2175c06b0b960f54006834105d605c48a68ea082e313d4373875d008a00cc070959d0f1e04ac900849b071a3d149c5817106560ce41ed81892aae2b82175c6ff08c6047c1ed8f4505d515c6035800d0ae2064c7b4457180d615c47e98fb705d610141ed92d503e915c60068193808a00cc070959d0f1e126c1c695d107b64f4c8178309032605348c8912527b2526c05885510ae23fac1c145cb801a3f2c7de8f670b963ed427a83c10dce0adcab180c11d3e043414645cb9ece101426d86531d3e14f60a3807085d73da47c8800d1f960d2c7e2428d8dce0f0466a828d256101ae050806b05d602f2269c0a100d64be2175d25f25f102f603580a1017a0bac1f78eeb09c237f41e684d31bfa5a049878ed085d701ac0508eeb017a3bd417583ef09ba37f41e6929d09a75bbc6be43ef9dd6004476f42eb9dd63bd46fe83cd1e763b42035c06b24be02f4050806b05d60fbc269853d20b23b2a29ece7d05d5134e9e981ef232a40ac8ee43ef85d603a415242f189c241b2175d25f0a790a0e6bf90fd1af501ae17880bd23460284206806b05060bac27080e91be20fbc6fb845109a5170635f82e089a7134c1c290fd0bad134e6fd937b1a850bd602883db235e4b12175c28300d602f417883cd2346028420682eb01d20bd41f7c4f507de134a17acd7101925bba175c06b05e202f405083cd26b20bac6bb428385e20284252806b017a0bc405082f480d702f417883cd23460284044840d00d617042e582831bee114426e85d48baf37fc4ba8d308bab0e1c4ba95528b9701ac0748df08b8302f4050840d23460bc403584a5802237ca035c41900d50a0e19a86eb050612922b6c3352bee051cadd8045025244d41f081e7038e023c12394a305ba1b64a7e406b8ada4a7401a801101c201ac1c5859793a63b722b6c0e926b23b2a178c0a12346103405e856d0b2e0bc41888ee485e335d4178803b0b8254dc76b45c188a217046fa42f185e237d22e0c02506860f4432b45979bea452c764456d8142468c20680bd18ca022429e856d1dca129627a8131094a0ada2b6c53d253a37d419a8ed7083e038409495f72d464c2c731810f13ad14f60748ec889f70e941d7823a85eb00449f68d7285e33ba40d493b484e711c45758413240259ec07096788273044c228929d1dae136c16c881d10461fd48ae93bd1b0d02b6008831d1db20bc4368853c814302f416f80ad01d202847c1905902721bac7b283cd09ea04c419a876304e6387c37584f52ac60e947b292d52dfa367a09cc4f50b2e3d92050c0ad20b20bd405e83cd027203a405682df09f602842b686eb09ea0cd43b1813104e502860988463028e4bec67182970142368c71185b300223d748ac91710f1207bca0840a189ea50f4050967c89f70bd405e83cd027203a416f84fb0adb368cb7e8e2289f702b427a82f50b2e02f225dce7f2bf63d6a17ac13905be02b40748f6909ea365c70b91590f1240ac42e84bb02620bd225dc26b27ed1076ae88ca4827302b409c82bc883313d419a920085eb1bac19a82e98ec609ce0f38ff705c503f61e8883c815b0b7c05e82e901d23dbc20c8f651b3e0f34a0b881121b62034403880f0f461e447d680111eb213742288cbb197e06ac6c59137004e01840038009007e010470f80d728361f1c744902f0276557413980fd0876107417a818309f602b220ccf6500223d6468183db009633048b58309029a10644368f7c883300447ac804b07b6023c0f7913b285e12ec70f42e985be02f415e82e9083215b40088f532a6217043d681ab1b3117060088f53079a1384a428291157d16f625c841b02f915b605e845105d20f34990856d101d146e1ec9632883346ac174c2e905be03a46cb8f5f057a02f420c81ab004e11442d989191ea20f6c9e98051061207bc0ea87af0f4a05fc1218037024e146c7b38ce107aa23f4a27451b8aae143e2a883828833072429c851a85d30af416f80bd01d23d7c174804b0e2211447b185390a322694287839b07aa17347b3884127d640fc8cd42e99ebe3d4426d83d1068611443e38e8105d220740e080c1025a1064920450f8a1e3d8a1e4c1ab0791146e28d8f628b7700447cb4565804a564a119c4dd0ac9069eb2c8233034d16e671884f51c4d059eaf481668b63205488a8cb281a34c2c068459789c2161e0f48b4c8b07))) (q (ReplayFast.packedGroup 6 0x4b541848e03035a10846ee831b036e003467042518496065c0189059003e046c9e9828f07b640bc0f781e525aa1e5c0f189ef22763bba125c1970062012c00f811b1e5e03a49e9828f07b640bc00683c1263e01a43b884f50dce0e0c217818907ea127a105c033003d079600f841900d1070e2708f788063070c79381c3003e00c4019863483a7008432a817a8063007c9f58607226a0f8479780450062049cace95bb006602040e3838d03ca091c28741cf80223d4a0e1c01f0236065c9e9828f205e070c00681ba83870f6c02283c70c6a181c30183830312442a0ddc04507b60c249e98ce12b75065e00f80332cdd064e27582e4825b1d3ca6b4033808a00cc07094e480d318ec006863880cf150c01a881510221dbc40c85750af2142c0d1902500d2100406a844c803f007c0968c87032600d40338723135e00340228f2f041611b4164828b0de630640b68a6500d1064e03387231e5e0d22096c01f00ce3cbc075401f85be007a076c2d3062a0e8444f83e2803f007c07692f8803f019c00f80ed057a41644e78f6f09d63304681872309620114797845109ee064c4cd812d234e0e9414e83090c12074c197809283271c8c7e984f7032503b600f8067057a416439191ab032e012ca36829107b63f4c27b85390612064c5d3812d29562afc0769598832f46ac82c8723008a3cbc7e984f7032604b4a5591a7074a0c248b5930b173203b45d586c91ea6107c7b540ed8e464b44a4893c101d9064e39183f30df62eaa083c3cb2c3d03764e98f56803f019c00f8eeb1d92037482c8ee50d92555206ec01f1bea007c764914b1dd5007e06e801f20b2273c7af806709d21b24018872320ce038409383a9020e02040c995451755064e16b80b10cea2c02083c1271ebe1c8c06086fb062e2abc5ba81111d025acc083962c803f007c06ec9cf1ec9007e00f80670e4603840c9812908ea452c6548f2f0f1e33dc7b08e8109c6065c24b8f6707c244d478d93e303ce45acb0980dd065e09445a641979ebe13dc29d4193803e019c39180c10d96273c7978cf71ec23a04271810d03d2161c5418b55093213da0a4c32f064e09b2033cf2f00cd0336200967a81270384a5a406780d63c9c03340718602399cb748e6880cf01ac0068071028a01ac049806700e205242e4805d0326306c066419388e2172402e80111c62302c2dc86e709c2070c29a8b7c82d737ec6ff8df92dd237ca0a4c09300ce05240088e28829301ac038811701c2019c006809316a2172402e8c87029205540088c0b1c4e13842288d21101e2054406881f0ede56743c781a3039e05ac0c98417081e484c0b84193a83a142c2bd84390882296a0b8c3bd08020d741fe416b931a2e7c9e385f70f9d05560088e2e8293394c71584591c81024e033807100d60034049814581c20512049ce35001a38ec1ea8df5190e38dc7128f0d075a1ff2033c06b00e200340708145109a019c138809301b3004400680e1028a0982049c3cd001a03840a284e107d2203c956801102a9019e035807100ce471c0708413261e5bec0958533032e02c412d86891a2e024c12540bb80d20964555406780d601c4643800d01c2051408b80bb1f7a3e247dc85432b3a1e3c0e78067173d02ee0358071001a03840a28117190e03643c781cf01763ec47c38543083e2e7a05dcc8701c21e3c0e781a319ee015c26d81491f163a346658ccf021e02ec8f287890f0e1dbc81a925d080210e48fb941c81772e645308b9f154a151405d414989b6107c5cc8a61173e1a142a4854319f63a6c0878aa50177057c0b580ba828b0ef464383872a4643dc86e804b081e14ac7f58381164a09a423d40d981c2321c00680571a123f0c6868fb509b64a743c78cf71f1e073c74f841f021e045c5cc8b9f14c22a940af816b0a8e02ee55d8b6d074e1e3406c407180d6003403880bb028a10340e58df51bfe2ff40a4826f1bed05266fc81cb051e11646f94145817601c4035800d0b92052402e8171028a388c601826e828b172402e833d0682172402e812b032650bc407880d21920514147885d1c6215bc6f64193985e240472d417180e201ac00681490b92017405d81711c42386470d828f08b238520b8c07100d600340a48b51072e01c40358149017600345a885c900ba0384147959d0f1e045c2d0802f09c20f8c40790c927e60d5471384010a3d052605d807100d6303c71e8c1304de385c1a0800d1c7638d471984511c6a0f54a2740bb80e201ac00680bb1bea37c46fd8dff1bf2138487340bb80e201ac00680bb0656388a05dc0bb00e201ac0068149032605c4727419382e21b5c72a414996a2064cb058e46828b1b9c27a812b2cf60d4c9c540bb80e201ac71e8e37017613d40068e3b182638d4607803302563d149c586e3075e210c28584fd035a1324712804b0706034e5238500817738cc70b84051c6e147451b96cb144901c6035800d0b92034c02e81490ad60a3c4268145081a01c462e8ecd1da602ec114957904de3b2a038c5c900ba01c427a808302160a32038c0711de2139c20286530a7a399a038c5c900ba0a3c27080711db21014329853d1cc101c627085c900ba0114070959d0f1e16640dd807104520ce463582ea86730d04228938080e33bdc63b840500e2194c73642eb91da0ce20a2c06b001a1724069805d0292) (q (ReplayFast.packedGroup 6 0x3832049c627070a07f40b34087822203b2040c087012653441e7808101ba41e408bc45701ff16dcb21902b23de1f4206ec7c718923a22040c5b729a21f1c1e780ff0216045c22b81bd01ba07bc01b923f0102086445741178b6e39c4b188841207e46540f793d3277639fca958e8481ff0ecc22b81bd01ba07bc8ca923f0f620d0c0058793263a3c2a06ed3d327763c2cabc8c90810f024c0448086814716cc07e4087810e3684a53800d1b3e470c0078d9506860f2c3e394b11aba57cc10d40878f8e021c9a8946d22663d6c0078343079652c433880fe810f1f1c04380a301ba03fc00684b51d123ddc09d810188ae137493140ff98923e0206ecf5b001a52ea051c0870f8e028c8e181ff001e52c406e8343079603fc95c8627045503fe9bd8e872be63c4a06ecf551cfe3c2c1e681bc81473d6ca4b834329a219c2043c7c706d6529c7bc94971d16137404394bb037a17e2043c7c7294e3a2c817810103be021c78b80ff29362cc2049c09301ba028a070d5ad26d2523206ec0111c2a0374a368e1b01c2348207bc62d0a25038640680111c2a058471182d101b103760088e151a8e38749db880d1022436c816800901b3383ca368ddd1c3602b62db95b08147024c7108011294e3852049c0ad0146024c0448011083a009403794a7001a4ae406e8f5881770a843f24093812602b601580111b2a02b46d083cf1c1e40bc6ae813b021e01dc2db9310815b0044a538d948127024c051c3cf0b19024e0448011012600340ee812900963a2c08789ca8127004420e94bb0126470ca539351257200f47aa94791ead024e008804b1eb63a2c094946d226e115c0878887292e43aa037cf5b1e2e01441ed8e0f011e5ae474540538e062142025ce0f028e12d47ad40458d7e0ee2019c6d10a420d6401987f10742579201ac7230c4a134a019d40906b100c62e985cf0a160e848cb8366803f082c00f8069006600c41888f2f006200d40cd800d028900d60188033009600d45058045001a05ac01a80310066282c0258045001a2d4400f8069066a024cafb84d9027607a41f1880f101a4084403832d267a405c7174045803e011431a404b8066007c0348031014618d437481bb1e5e00c400f80a30c6a05140258035109a0044a5b8ed88097007c0518635006205147978031003e028c31a8033006a0044505884d01b207d411b404580d200c40198a0b0ad900d600f80310066282c02280ad1c4a092c05680310066282c0228e25003e01a4609800d07b244f42ae8605070e012c2c08335006a046c0cd8d3309e6109c1d48def227e054c029818d052601ba056c0450066007c0348335006200d494e80a30c6a1ba40dd8f2f1f123e1c12780e119ee04a4afb84511d1a04ec08780ac808b00c40198a0b008a37d471b80a31c760f4c3a34045803e01a40188f2f008a3ba477380a31dda3c343fb80bb1dca13d413940bb88a23c82051c01f00d200c40198a0b001a15b2022cf2f006200cc00f8069066a011431a83bd0dd2028c09884fb287a08ec27a916b082211840bc93ab1fc9028e022836b1e5e21340518fb90e8e3ef2051c04506d63cbc426813906d63cbc022884d003e00c40198069066a00d467b80a3021e11440708129012657dc26c813b015b479408787810f0e400c81a80f681473a7c3a38e9a80e30eec112406794c64a2a022c075001a007c034856d006700c401a801f008a00cc1dd806707161f84a3f4067806200cc00f806909ea0384095812d032d00ce00f80331e5e00c494e801f014618d4426806701763cbc94e80711dee3b641e28ef280e33cbc070925f2b7633dc72e831d253a00d40f180ad1d7a1e5c0ae8eff00e23b6a05dc031253a0114797801f017621347728ee9053e3b5c7768ee708a2136c20f8f0d0ff620a425c813b1d7a159c51440678062497c03340bb806a10cc06380ba80cf045c018929d1e5e028c426801f0c6a019c64881a11c223814b748e0c834321345114067a53a33dc0e381e9253a01147978cf700ce56ec070803503c602b475e87970341019e6738066834304ec9908451101a201c0ae873f06190576990880f103e114426e8f11069a10043619025034202c40ae8b3883d3004471340679c9a38a4724850d1bca34840338457101a3c443fa9282838f00445728113021a3a3a08bc031253a3cbc051884d19ee016c0e381171c7638dc3a38e24838f3e1c09ccfb10e8e3ed208bc031253a56ec797811719ee038406081c70062007c31a8069008a00d40f180ad1d7a023c3cb83b10272498452e41c79f123ef41808e988273030416a8401204a1c1c2ef81a10eb6057c13140ad99c209549c940a39e5e00c494e800d23f2028c18e83ef015a3cbc0188ee51bea04e477340a3801a00c494e8059008a0f8404781ef2b76028c0d196090181028e006803101c2497cadd81e91e5e00c494e83e122d64c2c9f194eb20ee44d4006801f00d2011401a81c714ca0a4c1428b3914fa46fc3a780a2849718d40a2c3bd21ee14ac07090dd04960512056c011015a3b6a128c3cd1659092e1eb8feb2279079689483a1086906ee27a8197882659ea076c6d109ce03b2018c031001a06ec0cb4031832e00c44e78ed1003e046c9e9828f03de108428a40cd819a4662018c03120b2007c08d81970096092c12893d3051e0f6c0f781e51c3a) (ReplayFast.packedGroup 6 0x6641814081881a189405e407b810202540d0925f002201ea114cd451a8206f46a9420b8416374a03dc0891a9201ec0aec00d1b5a12d40d281471b56357c08785b321f501ee6a480892b8236bc03d8d5f04520ab4198822b1b5a16bc0878bdf17b600ac11a911f00fa1b3c36486c70f020574b134235805643ec88f8dab0d9218c46d8422b845216dc0ee810f08ae00ac03e87810f9e04a44654229822e361203dc07b17c2051c198843701324694ac3407b9a9236140898daf028e01ec3c4902b011508960088dae8343529c0d041f583ea0fa207fc3cf2b8a03fa0d0c089010202542388bf9034202169e980512b8e383c5fc946d01090686707946d07b6014423881a11b9a35ac6c883cd037a064c6e941a1879e095c12c8e0f28da57141ed805108e2064c07f819b0341064e01d8cd3032503fe53f80ff1ad1064e12b8259077a066c0c9420b837a35aa0fecfad1406214c03d41f58b3a203a0efca7f022e35a20aec347068a05720e9c2351b1e14cc90941bb88d205c20b1c4e7079e34c400290e081bb00eca0e94b3268a02d204ac081012a058c06e40458d7a0112042c25704b20f6c02895d10252091c3f2819b0162516c1c1835b070a02120d0c3cf02fa2154a0a4085a7ce182c042419b8076291c0e9842e83270e0c2b19483010905c61de80e50c8e0a1c90e41679ca22a4c7594163a7a607bc1e79715282d054e20783fe82734af4913412d80760e141b3836307fe0fc46f740dda4be04e4044812d0b5e538c1e7816302a6010c0b393bb03de2bc42a180dc82cf0d0c2d794211c923244ad690c70d3d058e044812d027216bca7181630326010c19883df02a24eec7fa81ef03f62bc42a181a082c702240968331055a04e42d794e3079e17d47158c0518120e4c2738d210336203c71490d908a20dbc99585c9068e0d144ba896d12a618cc3a7872312f60c84363909a8273497c09c8089025a059c1a185af079e50840b8816282cf04e4044812d29c616bc1e7816702e316ac9dd416786865084238850d2852113c22b8de5028e048a09cc08929c604b409c905103b60f3ca1a83bf0b5e1734b18946482730f3c09c83cf0112505c40790d9101a066c7149305068a0d1c19882ad18123014805968d2c5e198c71886c70c6205763ba895f0fbe0c82096d25f02ba059ca71812d02e20f3c2db8193277607bc0fd819723aa383408b8de6832716dc1a1847103260384a10850c82e30cc42db817107be05449dd8ff503de07ec8ea81a19846561a0b8c5b702e2064e2b98e4882e3038416084d903261c043178524825b04b4728415d879e05c4828928903b605720b8c16729c638b4a71839309ce3484407880d204216dc0ea847702e1066e1988c0b02d505c62388e29260a25d44b6862f09ed059ea71816724be05c42fa847103360ef4316852f03420f7c0a8949d2776055c0728ff5001e07ec81290bf03760edc9cf9711042a493c9c884f3038f1f94a3a41bb82a20f7c44184d709e61c6a0d0c3cf034206ec64881171bc906ee114857283430d0c1e781470b6e022c81585a90fa1066e2738343079e16dc2b98e4b277607ec0cb940b1bd1065e0a8949d002a055c1ef8469187a5b4488e865105fd05c62fa84710662282c0b8862d0a5e077465a85eb273e5ab4af095bf2106405413c84c3099e30ca0b8c34302e2392c228818d845203f20b8cc2b066205ae1ef815127763fd40fd958682cf538c0b583cf02ce38b4702862d0a5e045c6ef8147086e022c3d8902b206a2054ae68e31067605c471484f32776055c61e885902d105c61de803b283a4ad41b283b702e105ae17e8e2d181647fa0b3d28902bb048453f81171d25022e2db81d5148a07bc14b808b012200543f54153879e04e61638e04825b139c07040e781ce4eda04ac0950101040601d941d15a614bc1c94095811204040968095027251b45fc925f1c9a0f3481793d303f2383ca3683db00a211c46f581bd1c22038c12381292d7e02c41fd945b07060e142c141398272497c6178e2f1c9a0f2c1ef8151277610dc0fd8279066e121c61795868273497c48c8e2e81470d0c0514095825a04e492f93d303f207bc02895c71c1e2fe4a3683db2ba211c472b8deb077a141c01d81530042384404a829923c652b20a9c1dd0fca04a412396bf2dd6575209cc12d002238bc9448fa8825b04b41b08011226e1e247d6902b101e46bc9dd942f1f4104b609c812d28da40bc707813b22b23eb440793211d6206c4151412d80223ea41de812d1d2a34943c290db0aca40b49c78fa0825b00440a3812c8273004409c8fa728da4f4c7ee81ef09ba04fa09cc13900a20f6ca36902f070a0df409d841b22b21e0440381452cc63f820a2c3cd09ba557209cc13900223a542b28d251f421e249dd902b03de40142c641398022383c0a38fa9077a04b62b28fa107be5aac9dd80e508d200540fd96d08203022408d812d26f6022408d81a5096a051c09d9351294e497c7158de702023922096c4b5028e04ec9a894a7001a497c7168de90202392a08dc1a526a2529c08d801100ea45647d6880f025a50bc7ce412da642135208dc011096a051c9a894a7001a3e7c749958f1a4903b679880ef1921024e07683d9070a0dec04940ed8c4e0f741c28af30aae0dec21584272bd2184c85587151fce41bc2d240dd858e))))) (q (q (q (ReplayFast.packedGroup 6 0x50bc69a880d1c2a201c06c839d29b10836a36835f1c2a1c0416041979806083431681e91c420f3c701885d1bba590c3d787f904c6386c07584e11c461b9c0cb4263a8da4824b238e14841b08341348e1b1a6a098c70a426982620cc4278938c84c73884a368e1b285e0584711824189ea07d2106ce031c42387c601930d1c4618c427a80c31bba0a640fa8e15071e34d45b18e1b223a0d7a0fac33b0c620144a368bf92b8e1a5c94b41e98c5a04da0c9d0072c8503be31684f512020ceca2a40e18042064c07080ef03d207d442691fb00220bb48ac8fad101e50bc25441e9802200941dd8323109a538c9a78fa081df03840f4801101de47ea0fac15704ea163a077c2ed0c5a163c71880ef1c5107a60f491fb01c107a607081e901c2009c717804307960d0c72b83bb0646393465087f719e657646f541e9811207a40088e2c83d316bc1e783bb064607a40e0819883d316bc1e78c0b0331070669a8c1a8333471c0a285290a6243e4421881529da46c20a2d1c7025614a4298884303310386ad596fd028a389c7228e4101c20ef47138e4103620b2c25940e1ab5a1ff442a8e4301c216bc2fe82c103de4eec71f84af193d05160a281e900223e64045c5b7002218b48ac8789205607540f785851e3a590c7478147011505162dd81c1028a07967138d351c7d05160a281c1804a0044a708f98828b0f7cad58e271c8a16bc0a89133277600540f781fb028a378c0218343004e576491f87f7101e113c9fa964f07d9064e0108089032607040f281f504820f6cae8820c84830094384423b879e349a0fac08903ca07d4ae883db011208361068bf8817f0eec0ee86f3026202fa10ec4e11c9108361dd803b0826471c09580e32d9e13e498a41f58112395c5a883db00a22fe49e9902f04b207bc0d0821d070507964a495d107b611749ee81e507b613fa0f2d3830c8d07060c98089129207040f285c907b62fe48178259034208349f681f4841b5a6c0be41f593a63f720f2c02507b611749ee85ad26fe01e20e0d46d16a22fe412c81c11c9a0bc472941c1a7a607bc81785c907b60684325817c83430624a8c4193811206849e981ef17f2383ca3681c107b601440c981e19fb21bc48ac41c19c8606eea3683db00a22fe470781928343068401281bb28da44e47e841bba9c60686722946d1c1e38fc6f1845b205e04ec71f83cf00f650bc40a880d10aa201c2de414baa2a3ffa085c10b033104160a5810483330eec20991c7247a129a0cbc33b09ea1d8c3b3830729ea07820b9c3070c221ba4171416389c2392a04ac4e11f9d01ee270850c804301ec0108d71012a0bec2fa8283001a35f42738a70812b01ec0108d7124be0252073c80f0a164d7a04ac07b004235fc6b88d4301ce35f404a8d5908ae043c0b14095802202546b940e780f600846b88d431afe0f3c5e88471011200446b983db01ce35e427381731ab2115c0878e0b0c8d05ce0088d7307b62f4404481ba81cf00446b98d431afe0f3c26e809503ea3562010c07b00420a9492f801101cd0516807819681cf039c6f98025041a3982073d39b2c2a139c00896ef1be50086a36807b0042139c0738ecd264220344038451079a0f6c028902f29b204ec1ca81450aae276a073c02100f63b4c1e780e707b60144044946d27a60c240b8c0370179039e27383db00a2008403d8df1282e203c7d68d251cbe0b9c962402180f6497ca368020813f014476195d108564c0410095ef0fca0f6c0948149048e05cc0a980b1097e170c1ad910a804300ec01089c90a0a516a010c09f001a0f6c02895d108e202249e9820304021f940b89635101e039c0948021012e291c98081492866054a010c03b004200ec09480af06b6141a0b8d635101e3eb4810915905ea37f20a9c24701620d6c2078417243a4c8c24a85c0825b37fc0b08df8813f027c02891332ae1047601d8555070a18dc2be84f3025a0d9490e870b1bdd039e72e831d1f5a207c8ba8df91bb237f426e81c0817b4c7c1ed80512ba2068204fc089013e02ae01c946d0455027e05580e7017a04740288ec30b9218d4ae88089013e103436491732dce203a04fc129007613cc19a817301c6036c0a986e50db2297ca7e87650482027c0f382dc82a70cd4279812905d104762e48635063a1b442739635023a079440684f31bfe37644cd9626817b172431a8471011202f439184eb0d92047439183db00a2574401d812927a6540427b8bab2a0e133c193832f059a15441c1819f250904762388e5d0df62eaca4d8aae81cf02ac9cd814707b6014496285c90c6a11c405e872309d61b2407386fb023a4c7c0cc93e70c86427a073c72309ee2eaa055c095015637f478380e71cd502ae11d826300a20f6c1de80e51d865744238808902a6191c0b88a9708020edc22794fd01561b0c374960d05b502ae09485e90c72526427982e1015605ca131ce5d04760f6c1de95d108e202240a9864702e22a5c20083b7089e078c2f886c3090a208c81a915d102645d4b1542618f3e3382125c03b045508ee238823787b6014404783db00a24c7c11b92db0c9e4f9cb6c8382846f00ec2df860b0706291c11ad331004108ae1ed80512ba24f4c8178309029a0686a0c877104ae0e0c52384ee812b0f6c0288095258906661ed80510706040e523842f08d6040a04ac57f057e) (q (ReplayFast.packedGroup 6 0x323484140cb8096008404480cb01b2041c08d80111f3e1b5c7d2411b820e03641a081a502360044b408f9e823721747258e2d1bd2395c22d818c820f036408d914b10ba00a483a83570fd21fd408383cd033a07848e1803d09c2361c2568e2a83c33284717410780520d5c3f487f50fe21dbc7248e2903620f2c9fa857b087a041a08dc1a5109a452c42e811b033a1764717419d833a34d46ef419d8b5e0d04b12411ba296557c72640d981b20d4408d40d981b2067401494a70e11067672594a704824f4c72b8e5903de03ba08dd4a700dd03be2668a6a81b3452ca5393d317f204ac0718b5103de0cdc0bc84d92a99032e025808188ba48240a8946d09e2130c09593bb02ae44cc0658175217e003c0ce80b480ff116ca03407b825603ba036cfd1001a3f3a025c02100520044036804b001a529c7cb93512b2e3e7a025c06d009600840448c4900f600a4040823b27e501ee008807b00fe31247ec407fa7a607bc04095c306821f1c7938fcf1d4e16dc963406d8042022403694a7034a17242c5406d8096534404480210096020406c87c7068201b4648807f2abe3ac203fc02908ae01fa06cd5c30a421f72040d133001e4eec0fd815107be419c09383a90286130c11e407b98923e5a025c0210112012c03d811b002200348a594a71f2d01ee010804b26a20364a538011001a38a41e684512642203cabf8e2c8097020401080890096568403d416186a201ba045c5b7019101ee045807a81934464a1f408b802200a40458f991c1e4f4c75481ef21723ce407b936d1fad022e00880c901165b7c7ca40c986a251b40378e0f28da0f3c1a8862d01ee03ac872943f09b21e240fa902b1d56590c688407b80223e5c9e981ef03c1012e010804b002200a403d8e2f28da2d449f9407b80421a0c025ce45079e0044713834128da16dc025880d00f60f92040c0210102452c01480111c4e59c471740818042452c04080c928da2d42064d14b2a5a3912040d14b00520d041e785af276e20349f9804ba8da383c71f93071bc50086040804b004235dc064906b1ae1032602580811a8635c40088d73019217d400682831a2a35f2064c04b010235fc1e78a231a8502060258081019205840088ec71d9a00347688199a85e203c81095348193020402582a5009602040108ecb033203247688f2703310586025808100423b2ca6a819881933b4c2d793b7101a535476680c902c210343e384f5114e4c1c72f41998102012c0cc8df100423b2c8ac8fad101e45b4a17840d0e723b320ccc04b01023b4c1e78df1004a0a948ac90e30f12032481596e518e1020692f804b03ca0664128800d04de004476f85970332003402581e504a209bc00891371f5a203c138961507d20be404042718332012c0f2826f226e3eb4407916d0e721032137c4a504a300341288dfd22b246cc7d6860f1df9094612891591f5a203c3c490f9238e142c9dc4251a1fa4dec6fd419983ca012c0cc80111be6538c77041cfa5b246120ccd1b312920724ae883db0332022401d9185238e073c0958d2a8333004412881991be509464a4825104de1464a62426f93a637fa128cf05282637ea106cc71070a27242ad820506160d7a0f2c021009637dc0088ed903ca43f4779800d13a63bd20f2c04b00423bdc1e796fd1bed073e31a8f0300d61a4c0d88723135e2c620e0c3bb100a2bcc1c2800f0d1e0d8c69c84bc8333504c77040858262553a025c021009602146cc9059009602140cc81bb802236520ccc0850096529c0c9cd4728263682042c021009602140c98089033206948fd41998042012c0428199032600442c48dac8333064cae08089037616cc8fd8bf3033106ee0c991fb0112064cae080110b5e2f840cc41a1802236b20c9c0111b4d05f60c990ca810b497ca53808900960084042817d238e461409591b303420f6cae88d2a834304ac6e98dcb17f250bc07181612db637520cdc4d922a105f62e491c7129246cc02883db17f2023c0468259209606841c140938a5603744218a470db50216042800d1b86024c6e089d31a99021604281bb1b8504862708dbe810b3714028946d17f20214707825904ae36246b1819b1702213c0be404b8042012c090925f039d0486a53804b0042070409081cfa0b2073a0edd64308b648ea090d05920a2076c09080111f323c7474783292c850706025802124be41640e08c491edd07067b893d303de54849db40b999d202e2070c0372471012e0e080e10022009402581e526a244e47aa41e5a94e012a0e0c04b01c20094010808900220034a5381a526a20e4c0e091391f3d070625a814726a2529c8c280111f26094474740e18096008407094a726a2385469a8e1a81c30364a5380892386003c89a9351034a0eec1c9836306ca1044205909501c245e40cbc1c1181503869f184b5077607fc1f093dd240e1874314840281b3529c9a881e48097008404480e101b2065c025820d0022538c7ad420d804a0044106806f872a09ba025c0d9032e0044012820d292e538c025806f1eb63de474580f704823e047c28a0309ca4e12131d5bd02e908361ef946d04d24eec37f8f0b03de42e473f4197a9c63dc206cce191c42065c70e82631c3e0f0410680d884df2fe44e4945b04b2095c94c420d87be117431f820c84c738742d7820d01b3386c1e7839509c2) (ReplayFast.packedGroup 6 0x6dc65d8cbf035651b400c80a1058a3e042ab915508a60c641898041007e1f4c41d854f147101860288003004201740308e1f226e06ac3c48fad222a203ca1783751eed01860018021001a018416294971c42070cb774061801a57440018021040e022c001802118e207bc0309635276e3dc2030d12f1029012e2738094805b116c5de4019840e06dc7bb84e50141000e001820701d2003400c802d044a012c82c802d00220064b288d48809700b400880190c36369a016cf270006081c006802f003235540168bf30b9201741a8808b2d023732016c00d005e00646e28d55005a012cacb8dcc809700bc00c800d1b8a35549cd8d6b021e032a017d6070005006600c813300e60064036802f009600345a880290262466403083e680e701b4ac0801880c3100440788110f46436c03040199e4e00bc031800d1c2201b4025820703561f64285851d1ca6078c55a8e5b09da0062030c1ab016e0182036c06d00c600bc014800d026616d2036c063005e01cc014806c80e700bc0068f271c8901b6793800d1c224fcc1b68b5102224e6c6f5402f805e0034083804b001a01b410380cc80db012c017960700220034ad08f98805f012c8ac8fad101e1e1486d8b93080248cc28580632ba200bc10385c900ba00341a8808b2b460fb41e684ed088a063487685691fb9018eb03804a805f012c017802922b22e4c3c484010f4e04a40d58062805f01cc01785c92d0232448de806c80e731c49cd81ef001a00bc73d91750f021e1482e807317124d247544073a6923ce2017c02929c1000e00180ad29a200bc00180ad0096008403d8073001a077437995c107ce004440795cf1a9101ce008807280f701ecabe8080817702ec15740ed83ba05cc374862f0666363a040c0111b4e3cec6a4407b8022369c6a4802d080a139c1b68653099501be2738120805f000c05694d11c1e0224010804b015a000c017835128da529c03780f7048251b403d93d303de529c1a08081229635048e58d548103374c0778dd4805f02b4a53804b00420204a36807b005e03b207fc12901c6091ca0283fb016100be01793212aee203c2908fad0a9a354a040c003015a0084044835128da03dc03740739a92452c6d6400380062174039407b9a9e452c6e54073800641640398003015a012c010808900f603fc6a2800d1b2232446ad83410b6e4c1c40687e9079a2f54590840129da067203dc073000602b40258021011201ec6a08d4f08b60f3414c80811aa616cc40587b527ed02066a7845b079a0d040068c451aa901ee06c914b25c201ec6b48dcf2b9206946e9407b801a01ec04040d9821a214a040cdd12b92359a03dc00d06a218b403d80eb1bae57246b640738102000e056804b01b2086c06c80730096008408d87c70682000c6df8d631b860f34b08411ba736012c0398021000606146e14003abfe000c6b440d980e6012c01080ff01b21e0c05640ff9652351206cc021009602b403980ed01b203fc6a783cd045103fe010804b015a01cc04480ed01b2452c07f8dd3294e00440ae40ff809600848a580fe81db35348a58dc281b34d44a3695c10452082c8a581de80e702b46248021015a012c3c180731a9a35140018d4080e7003421891bb00e63712065cd55005a0db46e240ad815a416401080e9009635dc025800d1afe0f3cb058020815b032c05640cda2660d7c9dd804f0f65032e0258d43009600346bf83cf2b460082045c35f01b24822025c04b004203a4793804b019600440458021019a37cc0068011023604ac076840d05f24392076c02909ea1b9c91184a2819b012c065800d01da3bfc6ff811b0116008401480cd266e1032076c04b001a032c08d808b004200a4066840d2b9a203c118812c819b13d437380cc8197022c065855f00960044044813518c203b209ac08b0196157c04495d101db04d428894488197022c02580cb0041036622e83c107be0ee42df80e5001a31c4213830b24261c6c6708205191a067c337827f02b618ac2d140cbab020c7422e83c1001a1284095939b08023d14a40840d20ba2044ae68dff1cda0434861408b809600840748f270196012c010808b001a046c01480d92a5a03b208dc3cf079a3bfa076d6811de1022e065800d00960084014808b01b303646fb408b81960044006804b004203b476c8ef718e207bc04540ed81960034025802100524fcc1e7939b2376043c73640d9ace237fa065c04b015b03a4010404b8096416402580210112032c06c80ed015a0034083c84d2b4502b600680ed02aa0364076800d06820d444268107023600a442e819702c20d54200819d09b20f8c40687f503b60784ad680ad1bbd078669a8e2a83b72bf4724419d82565014550928682c31fa482e87f510220f8c10e95ad01be38c208dc62f0dce13d419d876709ea04acb3d93732db5041e006862d01d601ec7278e5b186616dc0f4885d1e62076c6f640ed81b200340768161001a0d4431680eb020e0634316802917f256fc0df8b93287e4394200878509b2417496f811a831b0f3c1e68fe282370f6cae883c12b6a177495b83b90aaa123c96885a281db0364076800d02c103b606c834106a218b407581070c5a00345a88e4f1cb6383c28985b727a637b407681ef00fd041e006824081b311741e0800d28da48241af84f12776055c85f849f03f6))) (q (ReplayFast.packedGroup 6 0x176008800900d900e6004803900c601746a783cd05e2006202ed06b001201bc02e40638072006463881ef084101761f6880f21b214b400c403980a2002401c83851aa244cc6e4942f101e4364031805d1b81018e00484e1079a01e45058d8c8073002400c85c9007243f42608d50807327242a0800900060084a3680391aaa2d443a1403980720dfca6140098032172403180030042002403940638012000c01080110032081c03180871eae0e440da8f570b92072412240878006008400c81ab004e021c28587a8810f0efc03180092591018e0018021082a006202ed1b7003100b657993ad0381002600c80030042018c008805d0012021c01690fd1c520f342e48207011e037c1f4880f0f46027c01381ab2a2d027e00c85c900060084103801100ba018c0048087005a43f40478e291c4e4c8440790d90811023e04a8e30810f01740048011010e38bc00c85af00220174004808f1c4e0024008805d180e302c0318e29005a0064a17880f21b20512047c0030042006402e80110012018c0568e28810f002401683851392156c1ed8051010e023a004c0630006004400483e124be027c7aa83cd09c2000c01081ab08a6582401e92fc813f018c00480510a36027c1e18019248e04bc0a68189085e522488583f50d8616b4809819b0b9d027e0018021040e00642e480630012497c01a84f7013e52a4518859f035627a2004c0630006004492f80a11eaa00640018021002250bc40684e108a600243e384ba815b1384a17845108a6599c40640ab806e049ca5940a187b6014400180630042081c9e983092832097c0b840878006008400c82070b92079c1028ed5000600840d58ac680c751b4031805d000600840088087058a38ba043c06300060084008925f058a3d6a031c06300ba000c01080110032021c0168c0b180e0eec69c802703561eb43d481ef0a163b0c0078368810f5354031407980320fa4407881f21b2069a031c06307ba000c008801902a21f1c0488157226a4f8c92f8f53194a39fc651808726023c2c197958680c701740088e270032004402e9635101e408486c81510b66465492a81ef00f638c202ec05d0006008400c802500f23eb4407807500c6081c2e483ed09da01ac0508625105a0f9a050c0110901027e0018021040e00642e491071fa60256312806a80bb000c02e802080f718942c9406380c601ec01690fd22b23eb440796fd07da0f3427389491fa101ee0018021244a31c2016c0030042004400c8063005a38547ad802500ba17241038f55006a27847ae405da2b21e1486d913103de06ac01291d11d8500b602883db00c6000c01080190b92081c0d5805d1c42146c20d807b22e231c4233813b07ee00d46ee802d1c4501ee0f787ac80bb000c010801922b244c43c481ef222a31c48c091591f5a203c2e4820707ce0fb41e69497229e00d439a8f7a8033006402e81a1002201ea045c5e1162d01ee006805d003201b60178dae80bb000c008801900ba3d6403d906b00d901ee02e80030042004400c8e2d03563d640a5806d80060084008801900ba3d6403680110032017471685771f2d017600180110032003402e807b00c602e47ad407b801a000c01080110032018c7178a2322624b0466f884c80bb000c0088019001a018c02e925f1eb5017600680110032017442680631f423e6471784dd2ddd017600680030042004400c80631f3238bc27392c119be04fa025c60b0771006602e80190096000c6cf806d00410176025805d00f600340018021040e02aa03dc01900f6000c0068da1004207cca368d9b079e405c26f902b207e1c0438188150f72368c37380030042083c10883ed035a0c3c26c8d9d0c561d8a03dc01900063664a368d9b004200341198da08097000c010801900ba012c6a98d9f00a244dc7d6880f2c0e374c4028dcf227607bc638942f1b95012e03d804b001a000c0108207049501ee006807b18e207bc03080030042288c6a881ad2c1101eeb31804a80c3000c01083cf1aaa0714823404b801a000c0c9401980c2000c010804b003201b6103827c80970064025805100f620140308003004201b41ed820703ce06ac0e4808b00d213d4564800300420f240b1404b80a20184001802100da0f6c0d5804b0b620fb203dc06100060084103807b0c6a022e10381e7035602060e48ace80f701b4ab8801880e7081c0f381ab251901b6030801900a201b440280030042081c63881ef07b6079c0d581c9158e01cc1c18051100a06ac10395ef00ba4e6c04f8a7f02ce411418d8de880e7181c567406d800600841038c7100c2079c03682610c6a06ac567406d80c2000c010820703ce054400c95d1070a27241c2805d040e04745a0406180320174a36806100060084103800d007208aa030d46d003201740368073001a0f6cae88061039e570cb7e8e4480c3000c01080612ba20f6c0e7407380da51b400c80030042081c238800d00a20f6c03d840f00e614fc1c1887d27a501ce02882bf00e501ee01d805107b65074295807b0706291c11a93d280f75074825808e80e7003411b406da8da006402e8c9d070a516c1fa80030042081c00695d107b60992030c3cf2dfa39040da971c8033000c0108207003206ac0e48061036e0fe2030c00d00060084103839514d90066001802106d6081c2b580611e4e) (q (ReplayFast.packedGroup 6 0x8c40dd802f053658c2064c0e902e2055401c81930f8e58c436881211082211c22b8111206a3cf4241818d09b651b40b3403181d2030400f80c9007603ec0a281c5027e09448ac811303561b443c487850f0e43e488a87a721b640d4167917d0496027c1c2803081f7007c07d81c300c245640d590470f0a07bc86d917d27a601c207dc01f01f650ac0f240fb804a03ec88181d881f7044c95140c982e20554a1581928117030400f808b028a071409f80c91e4e08c2064c1ab29ce1e1486d917d013e1e1c81a878120061e243d3811323760554013803b2cc6092c876902d01aa001c0bf82432d66046c22b80fb08dd022e06482eb05d2030400f8f270466083400c802f00e6009c0d582ed00720ef4045852f283a103c0f1901703e6149c81f82050f720c12045c3bd00e600840e483932592150c56394bd01150bb60219349080a45bc3f487f3033a1fd43bf939b2b66017c105805b087e1932174c2e905d73c9c0dd42e9803e0ba4793820c85d30ba47939663005e3cfc01042e99e4e06ce01780390366405a173c3db00a251b49e9902f0c9e062459a424f8356009c9a140c98182007c064824f0386018403881ab202e43d48be424fa9ce1e240be902b202e04265228109019903262db80c1049e070c0f98f3f0192069cb318170849f0f6c02885b729ce1e240be902b202e075422480cc81bb037c95a809927360464227824f24220372172c12b238e461455e839307b634aa16bc2d701cd0b86006819285bf1b4414c85d0817f1b240314093850646cc20991c7025602fc0494187a06e061a16ed645069e0ee216dd2b3167d0256391809485af03dc09686d103610b56290851902c10b4e0c2817085a3043c36484e92bbd0b3600f80588597007c0cc42c98b6644aa163c5b32a3d0b0609493f8857f2cec527844116850af628b83b8857310b406396ce8067101401940b5816a52cca8642b38a322ec2152c3ab0b8a170c90e8368853f16cc89480c0853b007c0cb429384ea0832148d4d1018106c628c80270362579a07ec34301f90a3e01587e6806b003401a428d87a24cf2145c10d16fd020e27a8082850f095c1b941f7a07e07da041c62b01050a1685c80c0800b00141cf42838a66105ca0e427f8eca0c943b34271840a09c4b20827e83a70ef40e9427f89ee2eba13ec0c104f35724073427583ca452c0cb400380060aca02dc00300b506a600181a884e7000cad4427180061982127c003049d09ae001826a84df000caed42658006479a130c0031a19097e0018be284a3000c7e3424b80063f0a120c00319f908f60018be48477000c62042378006341a11ac00319e1030600180c08467000c6074231800638ea115c0031c7108a60018cce844b000c689421d8006342a10dc0031a11083e0018cca841b000c6a5420b80063782102c0031c7907f60018d1683eb000c68741f1800633e20f4c0031f8107960018db883c3000c7c641df80063eea0edc0031f9107660018eea839f000c76441c580063bb20e1c0031dc907060018c648377000c71941b780063eca0d6c00319dd069e0018fb08343000c7db419f80063eba0cec0031c69066e0018fbe8333000c6da41978006365a0c9c0031ec906360018f5082e3000c7af416780063d820b1c0031ed105860018f6282bb000c653415b800632a20aac0031ecd052e0018fbc828b000c6dd413f80063ed209ac0031f9504be0018ee6825b000c74d412180063a0208ec0031d39046e0018e9e820f000c61f410580063a6207bc0031d2d03be0018ea081cf000c6b040df80063a32066c0031cc5032e0018ee88173000c6db40b780063ee2056c0031f8902860018cfe813f000c7c7408f80063e22043c0031b4901e60018f8a80e7000c712407180063e1a037c0031dad01b60018cd080c7000c7c84061800636ca02ec0031b7901660018d748073000c70b402f800637d2010c0031c6d00660018c128013008c00f40038006002400f401181da13da004c0230007000c00480110376000c008800928da366c0cc80188023002400c800300421724008802f00ba01845ee8be100b255f401c8da7077634e4042403989ce002401c805d00c201b4abe406180ba0f341cd802f0072002400c806100de00b4031406fa3660182031d35d1b91018602e839b005e00e4004801921fa01849ae8dc080c3139c02e83cd005e00e4004801900de36fc1f6880f00c24084031856080df0fac01c406d80da01868b1803880bb00bc008800900c2017427084e709da36a46d387391b610186037806108e2000c010803900320f9c407902121b216cc501807280df01c4017803900120064037807909da2cb46e392191ac501e6273807080e746540ec908503e20ae2038c01900720fa44079021005e00240fe806387c246bc233406195ca00e2017c0630006008401c80750012081c01783cf079a57046e68c7109ce07bc6e2820d00c101b608784ca805f00bc03184d90072004400480191b5e0f6c1d184e109ce37346e2815122f601c488e8105165a35aa031d4cf007101769cb8039807200240088d4917ba2f8402e806d1b4e01cc19f806280e70044004806d1b4e0064039957d0b3501ce004801100da369c02e8be117ba006469c946101ce0fb2036c4e7141600440048019000600842e48d8500b201e2031c4e11b51) (ReplayFast.packedGroup 6 0x3841d2838f006200cc09d815104e6213407684db2bfe065c931818c8067081c044808d0122050c00a804d03f6086410a85370b4e2be4050403184a2047418081e08023534406093d303de40bc09d80511892008c3e3925f226600440f280e702221562008c011022204740c28120802309cc00880330ab20482008c0f30325000600382070112008c008803106620004707814727360abc15084372b0e07d411b823d03e2110c0364001807e0d440088031066200ec10380890046031c000822b0462006410685af02d602f2000c1290662081c044802300020f7c9dd815102ae4e34143814303f613cc13681fd03ea08dc11e823b0d9216bc01282ee80032134000814504a2052c48c809e800309cc07d81e50ac2066404385af09b6107c1a18f210446019c3fb88270f6a00041bb8065096d03ee07d85af01fe043c06f8573020903fe07d85af004a09cc084857301fe037a084c08f0686019a07fc0fb0b5e009410384db0ae6083c114806700fa060446688d10f121e0420384f70f4e40ac90792050e46075454e813d031605fa07dc1df0bb60782063c12900a20f6c5fc902f27a6091c07180ff0162516c1c1838506b6182c17383b880631e0c060802300b600c49dd946d03de031c1158231041601cc1e981bc818f03040638025028a039c1808086818f031c85c9103023900c60608031045608c4105819d07aa06f2018c0c1004600c40a280e70332022e1ea811680630094018884d01da022c12881bd023503b60ef81bd0209022e2db81170ae6037a018c27327a607bc0458031018f42e408d408ba1720412018c3d509b6045c2f1811c802300fc01d828300620cc409480c70022022a063c03102520cc401f803b040e022400c80c707be4eec0a88287028607ec94240c7840e022400c91ff046207741de80ed033a05cc8b482708117077409483310046031c076817301163f4c27b805d028a15849548198818f04a4103808907be4eec0a8946d02ae0a1c0a181ef03f609b40fa84c300da113c1a183d324cd022e0ee81290662081c04480ed02e63f4c27b96bf280a2fe434e80c70116043c08d80df0bb60412045c48d1546066c20f806280631e0c060803f05060ef401d82070112008c02d80310032082c14c808b033a0f7c9dd815128da44cc0ab80e5050e0b740fd801509de1f9419b817709e6081437c86cd16ca0e4c3168b68811700fc1058299046216dc011820d07aa136c045807301bb1244650408b88ae01441ed9663205e4f4c173813b25b603e430587910706209cab540318182008c018814502fa039a018c03f00b603040128031277607bc85c807d0de2046a018c02500b6030403e87810fea022c08d814b270e3284018408b818201f48ae878104e6088c0458105011e0f6c9c3408b8b6e030403e8787206a1e2481583d5022e54cc06e403f840e022401f833101f6022c0a382af054210dcac3823702b6452c00c408b80460a4c084819302aa00e409085af004a043c22b807d0f023cf40c6946d205e059c09d808a8213008c149812906624d243f4811308ae042411582311e7a417c039946d033904269a487ef206a10148a5810f0ca6552c26c938d03bd03ee01f8129066203ec008c147273600440ba40fb807e04a41988207011203ec0ad80390242043c0b5815503ba03b40b984f702ce3f4c954816281f704a41988023080a03ec10680e70ca6136426d938d033103ee1a093490fd24174084811308ae043c11885b720be200c0ce83d301f5044e19882070112046c11d905f02d60412084c33126921fcc8ae87ef206a00a410380892a9601f400c816b033903ce202802927fe03cc26d86d103bd00fe060878300b600fc11891bb02a900fe011803e81f751b4039403f81f6101401f93490fd21fbc81a954b218604241ef819c8213430c9c3820a81f700e40be8120807f09e4106403187b6027a00fd6690319001e0188007003e06ec0998a0b01d205c200fc01f00c2070c8ac8789205604fc0f9826e800f001c01f80e9021203ec017925f039d042600f820d24be0a7207dc0e9058a0326118925f02a902f605e925f031a15cc0b340bd80e615cc0ce4041807600dc01c403f800e00c401f803b00ea007c0208059028a097c0648147294a4ad415782a10596113c1ea81e7289e07cc1a1890b017a021a064c5612545010601f803b008208740e2915903561e1486d917d013e0f6c064811b028e529415782a101f503260e281ab22b21e1486d917d013e043ca98904281170f549024041825201d436981d90b5e45641478789081a43e4815833503ce291414b910f05c500fe074829d039e45643c290db0356411c8be81ef27a60632003c031000e04cc00f820d005e08c401f90170f5e436c79f8d8b0042010cb318072807f04cc118801f03660832003c03101160ab400f8145038a44dc3c2905d269205540d590db22fa027c3c090030f121e9c012821b04c2598c01d824b205a43b41278007008200fc06a80d702fe090ca8296b30f82046c3e4810f05460bcc93d408b8062108c16681cb011600ec06480cd294a4ad404c812f075e113c8d285b701fa01bc07dc0bd08cd03260158457021e16dc03e878922ba40ac11181d52a6201ba045c02b059a073c9a487f1205604241669349281e1fca018c08b018200c4064925f0456)))) (q (q (ReplayFast.packedGroup 6 0x8ac119802f054a142c67540779e5e44cc0288085001a004c9a8886300c24e6c01e802500c64b040ec81c305a2033200bc1071a0606b416882248027004c00580852266014400b800f26a23cbc006806100ee02240e080a10352072405781e70202018a03bcf2f010a01840068013001644cc0288017001e01dc11580190466028496480210a1606d46c040a188ca0edc08440779e5e02140308465076e004c005913300a2005c00780a100ee08d40d68071246e04240d340a188ca0edc9cd810701be08ec91b8109025901de797808500c20094899803d00ee1e1486d9113001a11941db8013001644cc00b800f1e5e028411b8d03021207a2050cf2f010a018401280770f0e40d43c490f908ca0edc009800b2266005c00781510222028405681130212532c1124113a99607f2084d06f06d20d9490e81090a1102b6279936e8143002c89980511e5e090496480a10a1649b405780ac822344cc02680512325002e0429133009a013c02893511e5e04441d4844f08d2003403080e902420b840e7815d02b606340b890670072456491b810f00161e1c0b08401206a11fc24284d90d861b240b191250c4a05a2088c863001a02149a880e902c60b840b886c9277607bc9a69084810b44cc026805126a205441ef84c7231248240748085007242fc03d4085a41213c4263845d2266013402881510776464c85f8645010a21d424f41098aba154c1c941018e4601a4567406380c6081493f840c81ff06ec96081c2817f02fc0f040fb89b6500202ec00900b903ce0af918681e3138c42840eda87e33543c283b720ba03c42f440918e36056404840e5a5ba12da070d29302cd03761658023033102ee14c80ba81b74eac390809186160242024c24908f20122065c41300c101b6ae8806c818f125c02e40bd80f600e205dc5b31cde1a7a03dc07b0175002e03d80c702ce002c0e78009032e00948ac8789205602f40b1921901b6032c13582e1066a0b1c74840db8c4a41140b040bd8016073c004819705c245643c4911521f201ec0638167004a09ec06085b30592495436195eb02e101ee06381670016073c0048197004a07bc638818d017a456491b878902c243e40f985b302aa054403d816324aa0b240b886cb0182031c0b380bd0012065c01282c72bd502f600580bd039d031e06380ba81974f840eb81550b660b82063c009032e45643c087f503de4f4c650818c817700240cb800b2262073a01fc3d509560e0c1be8541032a17ec381806a803f02ec0b1400b807e048406380cb032616bc00f80c1021a432c3c0800b02ce32549dd400ba0064c1c795800b031a59a497a401f818e032c0c985af007e04842fa8009032e009406e816708b6007c0b8943d02c61c0c01984e3031a0f6c0288850803f116c1ea85af021e01dc3c08f3d003e4812065c03f018e17d40048197004a032c06e80db02cd0376134800081b700240cb8025018e00fc06581210bea12ac06e817100ee036c3c040dd8662077409886f3287a184499c887104a6058a06dc45b07aa16dc0ee888e81970484060826b021a47b201fc15b02ba00fa063c15d02aa0b84004819722b21e243d382b3034a058205ec2e103e6055205dc06901d5025e04b80bb087610e452a40bb94a211045a3409794a62d2c2238b44811b17d4000406180ce0794046819700c214840f2819701d20a4c01b94b10f8e030416f80e6811b025c030808d000202ec0288805017202f409d8051001a07941f0823d04be05340a7814701ce15849e98f41226a07bc06385590181031e071803b02520524018817907f650cc0a98580817b45c40f781ff2276016205dc00d03ca066426d8451010e0d0c1e885b32656298c4138841051a04ec25a80bb24aa017205dc19908a2136c00681e5010e0f441a18a63103a02ec10682d901824cac413828d027621042d9803b012a402c1c9850b2c3a4b242b083a9024502ee043819909b60f4400681e5068611449958827051a04ec53188410b660efc25a900b24aa142c02e8095259102360008061011a497c05d870f047a097c0a884f310c6509c268846501c6036ca2c930118e102ee106800d053e0792057d13507be054427993e3038d02360468097a4be0832046c00d03ca16cc030805d09d21b2492a939b108e5abc0734067801a0002032c5af241900c605780b1012e5a0a008c1c524e6032a003c6850d0e0ddc1144001800e000400894d11e4e497c06082d3036d004611a813f040e02240088031007f051c21b878302320cc405d816e806303dc038802300c206ec0128235040e0224018803b007e06dc2d78033033e0f7c9dd81512266055c14381ef03f6005429b87e505820a1201fc0710062008c11a8207011204041de840f0b6e00fc0ee91ff03a6069c1c981a12c8254fa01fc283046a081c044840f24260ef401d80f700e2008c03080c1053203740cf83df27760544899815701ca2a5c14381fb002a14dc96487e5066e18b4b8893a109e6493a018c0f70046018411a8207011205c42db8031066200cc0b5819e8067116c07e403181ee06ecae480c08023383c09f801101ee04fc103808928da031c81793d3033e030402d813b03de116c14c85b70f2a03e2008c0f702e20d04a3693d3033e07bc22d85228003001c000801118921f1ca6880c1006e008c833925f024e) (q (ReplayFast.packedGroup 6 0x1c02e8290800f017c00c800720b2009c00580650102067c07b817100e2116c1a08521294e4c9c1ea813e81034164013800b00ca09cc040812101be04141a08521294e4c9c1ea811a8103416405d80c12962003c8e18000804f01948288a0b043203049e980710176037a003c05f20b2023400c805f0b66002c0118005000e052c92f862702ce418405b400780be001c290925f040e022416a81a502a9001e805884123ae0f44011800500860d0c1b58027040e210442287f50f4a001ca3d83710306063c21281af03ed017e00c806500460014105805f0462002c0ce845b0102008431882050116087c039408b803202040108631040a011c02f800b033a08ac11885af27a607bc22a91948103011c040405f8046001400c86270042011c03b4019808e0064103808900ca008c01b90572962030402e805f05ae0694000405f8032497c0238019006e415ca5880c100ba002c10380890046001402f817102ce1b440d881bd02c20f540d280c880bf00dc82b94b10182061402ec00b040e02240328023000a04740ef81b724be064c02e81a501160942029c1a3037e06e402f90ff2381006600c807300460014005819d19421fdc1e880650416116c1a18047265608aa00cc3db008e08ac032820b0032081c04494a7205e4f4c143823121fe002c19b819d08b600040298085040a09fc14a9080810b16bc02883db010d014e005819d0b5e01441ed84d909ea014c1024047801a000404283af00460014793809100e60194105800b033a116c04d804704090216793809100e60f04032820b0016067422d800d0046001404d820506765aec06d870d0109026e0ce800d043e08c2048c3c100ca081c793820b0016067422d800d046202241ed805117f2571c19b85b7010a5aec10280878e0603c2042c7210d6e08e2032c147096a0192040c22b00ff008c9bd800480ef4dec115406590ba0002030c4930d6a41bc1b4405d98f207a2027c4db08a2013a02cc051297e0e0a027c02528dd00f62d98032805b08245dd401388a203ea002c061009e00b427a8005028a0f8402c80e9032e0eec12f823d00ca00f48d0803b025613e4009809b29663d02016c04f03ca16cc032806100b2013c0748197077607940058199005a021c1a183d102564e9a016c06500c2016402780e9032e0eec0028145001600b4028967b234200ec98480d32865001602e800b03320f5402781e50b5e018402c80e9032e0eec12f823d00ca59ec8d0812b23621acc28593a708be41bc0d4800480bb002c0cc83d50bea018402c804f01d2065c1dd81e500ca13d431b805d0e0601dc073845b2342142c9228343137a021c1ed816480ef0184027805901d233cc0cb406580b2013c06580e9032d016602781e500c2002c02c806500ee07fca80821900fe06644fd805c80ff01dc0ff814480ef18f49e9800b009e00f4106819904ea039c043845b06860f44a8a932680cb0164005804f007a18c4314820d033202e40a2827519e6039c22d806527a6033c0434065807a0834027827519e613d402c8629028a086403280c10dd650f40989453228d0196073803d02fa083202cc00b009e00f412f819900b213d419d8065028a16bc1ea807703de07e40fd827f00fe0a5409596da80ff00f4106804f04ea33cc073825f047a2fe4942808709f60d0c03f80c080ef013c01e820d04ea4f4c1179185238e16641c94065867606940ff82b703d608b202cc03d041a013c13a83bb04be002c02c83e1034a529c25a81ff226a0a04281405980ba00f4106804f04ea0eec0058199028a16bc1ea870300b2021c1ed93d31c1e05940f780e7137a2004032405980ba051400581990e060f542d7825f047a0d0c02c80c301ce116c98387d110822154b4e80650bf603040f7854302620cc405c80c504c608ba02cc34300ba051400581990e060f542d784d9083e0394227845b01ce047c0a3863d013a040ca808ba4808b0114155404f809e0034030823d04be051400580dd00ee016404081311202031a040c081032e01dc02c800d04be08f4030804f01820214480805d062e051400580dd00ba1c0c01e820d07aa018442e80e701b2116c86584e30f121e0440d88070e7612dc21c90c2810b04ac030407780c2013c03b8abd032d01de027862d001600340a2825f007a0834030835101d601740418131023e09f2027c04f00c208f412f80c1240600340a2800b01ba0f5405c8061032e0d0442e80e72ade116c612404f80c2217404081970172013c03b408180c2097c11e82e480ef00f4106404f81b24b82026c6e701d900f682c8060805300a493b4013a0de079c00b400ba8da002c000803d2412004c00583df02ae4514048403d80160d7c000401380260224103825d0079004e00983df0016000422e89d9007b002c0a883df1fea0c7a009c4f302a20f7c005800122f61c2c8c4845d00265954a36833b04d2030c9c6815728ea464c84b80c1054e029432a8c8d0b8e07ac1dc849d1671004e279815126ce0004005c00b24be004a00bc06903520202009c01327c6002c1de83a910c64e6c042803d046600ac00b403d8016004c9a88f2f010a01841d488632266014403183bd03ce130c026804f007a003c00a826d0fca0b0406086fb01fe1b344fc401387be004c1dc800d26a2130c797808500c2002c899800f00ee) (ReplayFast.packedGroup 6 0x1482c812b2062006c37984a7089e005200dc36b00220214045806f078204ac005801b0866233c15a401b86d60044042808b00de04ac8188c8b00120e3c1e0800520b2002c00d844f00c6129c075950d0bca038c15f401b80de00340048005002b00549498009000a002c0ce8231043e081200ac009000a002c0258059043e01d2001c9ed230a00ec095800900160e4c15c9185238e165429885290b92104c1dd803b20b204ac42184a723624acc03086df006602d400a801b012e029c0b680028117004482c8009000a017402192c100710046004800500860dac042808b0722008c03f801101220584049800d1e4e055417b803881270914044409180120014021808501160044037800d1e4e4a4c010834b0461004602e806f001a0042046c009000a002c070407b80de022403d817102c64564200818681170214004800b06d600041c783e1006a003427b8fd300de059c20f80d116f502260378192810b497c04280190016067400482bb0009021e0a38138810b002400291370f021e143fa90db2e320024002800b1942012a01fc1910059001e003803e80c7001c0314083800e040200bc007002d007e003801e8023001c0084081800e025201ac007006901ae003806a80ff001c0d4407d800e09da03ac007081901be00380e880d3001c98f4065800e076202fc00700d1017600381ce80b3001c0e24053800e070a025c007025d011e00380cc807b001c0f14033800e07b2017c00700dd00b600381cc8047001c0e44019800e00ba009c2b11585003e0f380078016003c0068001000e0194009862d00321bcc37380c1004603ac0b180ef2b9204d2011c00f001a000455e80128033008c00780130c5a003400083c1040e022401980190a5e11cc2f5803d2722099c34481fd044200b201ec52f08e65c441e09383150a127c0799024803300cc011800f002618b400c800d00020f04003806501d6058c0778135068216dc98381408067003c009800d0002081c04480278256020a011c00f002618b400680010782081c04483af076e117c01197110bd203ac2628689076a07f2011c00f002618b40068001076e56dc060806508c20aa400c80070dce1224245848f25a207440778265021a2a42009c0132ba2003c00680010782081c044802305ca0e54013401380460e4c00c801308b600cc007800d000200148c2815502c206340958227043e0354b6d816280270194019812100ca003c006823b002500ce003806500460014019936d025900ce0118351072a003c00680010782009c0118005001e00340008007109a04ac019936d00f100ce0118005001e00340038019000200940218ca1083e49dc3fb84011f5a432410b850b26725b0c060402787b6516c4e493d3205e06240254019801e0194082801902ce00340038023000a052c0f880012b92030463c81370c5a02da00cc1f1001e0034009c001040e0224049400f807a00cc0038013001e002c00c80270002452c0b38065020a008c002802500fa04340609185238e0cc42c895848067001c009800f001600648a58167004e00041dd81f1040e02240198131007625248e38413057214a4298884305b500f6007800b000e004c013814b0b5e01940828023000a00943c48781205629140ea81ef27a6023c1a180431e7a03d43b44033800e01d40f540198026003c0058018804f003c0058013040e02240118005034a4dec05b401980fe02da007c013008e003c013809f0b5e01b401e80010776006425582070112008c0028007004a00ec8c291c70256104c1c985290a620ae442184a725661b0c36f94930181009e00c80270025003e00c845b040e02240038013004600148e184b5002a003c09d85b300be0304019806d1e82038c160403d8026001c8a580470032008c002803d0319011e00c845b040e02240038013294e452c5fc8001008e0554042805302c5011e25594a700020f6c14380512b8e081c0448bf92ba2001c03a803b1292038c0958413238e52ccb6d80312092291c0f580968033019400c80df008e081c0448013294e2fe4000811b010a014c0774019808e0064009404780ca004c0038023000a452c09084ab004a0e84227805d008e037c65087f71f5a4364085807c808f529c22780650026001c8a5812100ba0f6c9ee820701122fe4143825900b22524a414013802601441ed8065023a011c128800b03be116c2db8081010e076a040c2070112004c5fc80470002014e27a808a808f529c009c0130016077a009c08108b6001c0118005040e004c044823703c232843fb879120424f8c25a91350276498c14584d901821f94b5f401384a2020422d8013004600140c981e10002328410f87f70ffe076c810877f008e18c48fd4047800213d419d8023000a07840218237040e022402380532dca08ba029c023000a001c0128052808f004c95581928027008c0028065023a08dc0098207024a002c5fc8f4103be0784128845b0b6e03f2009c013040e04941a080650046001412d825704aa04740db800b066e04ac3f281df280a5b6c0b7845b09b2076c09d926303c2529c12883d5008d022e09594048027004c040c0650239004e0058023000a001c012810f0026077a02fc10d05323be407c405d84e6067c22d80f6808f1c0ca01402788b6006601180a30009001e02f804720b2))) (q (ReplayFast.packedGroup 5 0x1004a3987890f0a45c488a881903de084422587330591004e00780070016014428d8a47275a003403790fd006a0024002801100da005401b81271e8210a494080aa800f00040048005001601441ed800f12924164009806f011201740b38155007202f42d791590f1221540039473244a45c2009c12b001e002c02883db0026093400b814d00d245c200bc3c1250210bca3e81148027003c4a4800b002603ac793800d00020f0400b8225046613d402640179e4e0034000812b10ba0d0400480050016003c008806d1202066c09a820501de0f5422d8f288027003cb31800b01d600340ae8163004e0002007c009000a002c00b806f0026006c0088001001e01740c68161017a0e540da945b08fa01f4940400f8036004c00083e10bea005c0048005002201b401d801d047e007c00c82ad0252008410182010fca00c420b835b06ba008c02281470132021cb5982c1007e157403f800f05120b0c5248ac5159a2b2c56880831566035c05987e32791008e008806d003a00ec11f801b00260004010820104061f9400c81290062103c00f835b082e4c8c8bc83e10012002c00b857f057a459c35c8023066a0cbc02f8fd309ee00b4035807f0091008e00782e280434f4c00e4019803a4f4c060801b002e00240028013003207bc3c5805b0042411402980650176011a010c009000a002c0d381e9016e1b44027401f80760074009800100162724a2d948f00aa05ec1bc401d802e0024002801100f24dec0f0401980360084004800500ee005e03380138036004c00c801700ba01bc005812b003a550c818401d80ba01bc02f80eb00e9005e0098011005e4c3c8e3850b0036006403f8ffe8027002400b807f0025005e00d801100e6002c004885d011e001406f845b072646140c6834100de00344268f29013d004e00d8009000a008c009803b072a516c563812b002e00849668160802f04ac53b885d001600ec00d8093002e010405e801f024202a4a3984f5021a509c06040178a3a2c1c2f08b088027015c009850b238e0e5416a80170111004e02b8023047e093c3de8013072a2c1c29c8017801a002ca6140138046006c008806d238e104c679801d05ca04ac5b8801714de50f410982a90026030200ec01100da003c901803c80374164033925f00120014037816126f6022200ac16700f600e2008c009000a00440959059010a022c00d8ca1083e1ffc3bf80150052100400e80b08053002c1b5806f001a21340048005008600a200ac085011601bc1b5801120b2006c20f80090016003442680050086005420080288037002c025808d03390056042808b00de00441e0800d0012) (q (ReplayFast.packedGroup 2 0x2400280250016003c001800100e2019c04081e1017e0b22001c007002200340c6800f00da2af400181e0801b001c008806f001a027c0098073084600ba009c00700223c9c92f806f0319001e028800f001600240028007001a146c87e803500de106c044805d02ce058c271801320b200e405e802b22b2) (ReplayFast.packedGroup 0 0x1c008801300e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40073 : (runProg 6 (evenMask 217) (s40073,get4 s40073 0) p40073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 50] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h36 h38 h44 h56 h71 h72 h74 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s40073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1193 71),(R (R Z4836 u8 8) u72 72),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2117,Z6062,Z2117,Z2117⟩,⟨(R Z2831 u56 56),Z6981,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3883,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u27 Z1404 27),(R Z5091 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2352,Z6498,Z2352,Z2352⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7354 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4303,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1586 91),Z5372,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2523 121),(R Z6617 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3211,Z7681,Z3211,Z3211⟩⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u22 22),Z4592,(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨Z1815,(R Z5778 u36 36),Z1815,Z1815⟩,⟨Z2676,Z6828,Z2676,Z2676⟩,⟨Z3372,Z7766,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3746,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1238,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1238,Z1238⟩,⟨Z2181,Z6087,Z2181,Z2181⟩,⟨Z2887,Z6999,Z2887,Z2887⟩⟩,⟨⟨(R u74 Z489 74),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1476,(R Z5150 u36 36),Z1476,Z1476⟩,⟨Z2377,Z6532,Z2377,Z2377⟩,⟨(R Z3103 u108 108),(R Z7376 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4360 u22 22),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1630 u16 16),(R (R Z5427 u22 22) u56 56),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u18 Z2560 18),Z6658,(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3263,Z7702,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z982 91),Z4668,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),(R Z5832 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2693,Z6846,Z2693,Z2693⟩,⟨Z3488,Z7789,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2233 44),(R Z6264 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2931 121),Z7023,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4096,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1519,(R Z5314 u22 22),Z1519,Z1519⟩,⟨Z2414,Z6560,Z2414,Z2414⟩,⟨Z3155,Z7639,Z3155,Z3155⟩⟩,⟨⟨(R Z747 u16 16),Z4468,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2594,Z6715,Z2594,Z2594⟩,⟨Z3293,Z7725,Z3293,Z3293⟩⟩,⟨⟨Z1034,Z4724,Z1034,Z1034⟩,⟨(R u101 Z1939 101),Z5943,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2734 101),Z6870,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3563,(R Z7812 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3841,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1385 91),(R Z5032 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2310 101),Z6460,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2950 57),Z7334,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z4252,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1549,Z5340,Z1549,Z1549⟩,⟨(R u44 Z2440 44),Z6592,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3195,Z7658,Z3195,Z3195⟩⟩,⟨⟨(R u80 Z809 80),(R Z4540 u56 56),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1759,Z5656,Z1759,Z1759⟩,⟨Z2641,(R Z6771 u104 104),Z2641,Z2641⟩,⟨Z3313,(R Z7743 u104 104),Z3313,Z3313⟩⟩,⟨⟨Z1141,(R (R Z4767 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5996,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2792,(R Z6924 u104 104),Z2792,Z2792⟩,⟨Z3615,Z7846,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3668,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1206,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1206,Z1206⟩,⟨(R u44 Z2131 44),Z6067,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2841,Z6986,Z2841,Z2841⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z3980 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1424 91),Z5116,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2358,(R Z6503 u104 104),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7359,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4312,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1596 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2537,(R Z6621 u104 104),Z2537,Z2537⟩,⟨Z3236,Z7686,Z3236,Z3236⟩⟩,⟨⟨Z936,Z4616,Z936,Z936⟩,⟨Z1854,(R (R Z5785 u36 36) u56 56),Z1854,Z1854⟩,⟨Z2680,Z6833,Z2680,Z2680⟩,⟨Z3378,(R Z7771 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1248 u72 72),(R (R Z4878 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2211,Z6091,Z2211,Z2211⟩,⟨Z2894,Z7004,Z2894,Z2894⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4024 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1498 u85 85),Z5175,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2381,(R Z6540 u104 104),Z2381,Z2381⟩,⟨(R u57 Z3111 57),Z7386,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z4396,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨(R u80 Z1640 80),(R Z5435 u22 22),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2570,Z6666,Z2570,Z2570⟩,⟨Z3268,(R Z7707 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z995,Z4684,Z995,Z995⟩,⟨(R u101 Z1891 101),(R Z5847 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2698,Z6851,Z2698,Z2698⟩,⟨Z3496,Z7794,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u74 Z1352 74),(R Z4937 u22 22),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2242 44),Z6276,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2935 121),Z7027,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4128,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1535,(R Z5320 u22 22),Z1535,Z1535⟩,⟨Z2424,Z6566,Z2424,Z2424⟩,⟨Z3172,(R Z7644 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u80 Z753 80),(R Z4499 u56 56),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5481 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2613,Z6722,Z2613,Z2613⟩,⟨Z3300,Z7729,Z3300,Z3300⟩⟩,⟨⟨(R Z1038 u82 82),(R (R Z4752 u8 8) u72 72),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1958,Z5956,Z1958,Z1958⟩,⟨Z2753,Z6874,Z2753,Z2753⟩,⟨Z3572,(R Z7816 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3860,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1390 91),(R Z5047 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),Z6471,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2955 57),Z7339,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,Z4267,Z618,Z618⟩,⟨(R u27 Z1554 27),Z5350,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2447 44),Z6596,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3199,(R Z7663 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z816 80),(R Z4556 u36 36),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1763,(R Z5703 u56 56),Z1763,Z1763⟩,⟨Z2646,Z6776,Z2646,Z2646⟩,⟨Z3317,(R Z7747 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z1145 u85 85),(R (R Z4792 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6010,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2800,Z6929,Z2800,Z2800⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z4855 u8 8) u56 56) u72 72),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2160,(R Z6071 u104 104),Z2160,Z2160⟩,⟨Z2852,Z6990,Z2852,Z2852⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R u71 (R Z350 u69 69) 71) u72 72),(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨(R u91 Z1428 91),Z5129,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2366,Z6514,Z2366,Z2366⟩,⟨Z3052,Z7365,Z3052,Z3052⟩⟩,⟨⟨Z681,(R Z4328 u22 22),Z681,Z681⟩,⟨Z1608,Z5401,Z1608,Z1608⟩,⟨(R u18 Z2548 18),(R Z6625 u104 104),(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3246,Z7692,Z3246,Z3246⟩⟩,⟨⟨(R u91 Z964 91),Z4640,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1867 u104 104),(R Z5798 u56 56),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2685,Z6837,Z2685,Z2685⟩,⟨Z3443,(R Z7775 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1253 u72 72),(R (R (R Z4885 u8 8) u56 56) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2220 u108 108),Z6098,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2903,Z7008,Z2903,Z2903⟩⟩,⟨⟨(R u74 Z508 74),(R (R (R Z4036 u8 8) u56 56) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1503,Z5191,Z1503,Z1503⟩,⟨Z2389,Z6548,Z2389,Z2389⟩,⟨(R u121 Z3136 121),Z7390,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4420,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u80 Z1646 80),(R Z5447 u22 22),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2581,Z6680,Z2581,Z2581⟩,⟨Z3276,(R Z7711 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u18 Z1005 18),(R Z4696 u56 56),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u101 Z1896 101),(R Z5853 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2708 37),Z6855,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3522,(R Z7804 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3822,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z1377 27),(R Z4957 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2278 37),Z6286,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2940 121),Z7031,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4163,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1541,(R Z5324 u22 22),Z1541,Z1541⟩,⟨Z2431,(R Z6572 u104 104),Z2431,Z2431⟩,⟨Z3178,Z7649,Z3178,Z3178⟩⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z4512,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨Z1712,(R Z5496 u22 22),Z1712,Z1712⟩,⟨Z2620,Z6727,Z2620,Z2620⟩,⟨Z3305,(R Z7733 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u21 Z1057 21),(R (R Z4756 u8 8) u72 72),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1969 37),Z5984,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6879,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3578,Z7835,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3873,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1395 27),Z5075,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,Z6482,Z2329,Z2329⟩,⟨(R u121 Z2976 121),Z7343,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z628,(R Z4276 u36 36),Z628,Z628⟩,⟨(R u27 Z1564 27),Z5360,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u80 Z2465 80),(R Z6608 u104 104),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3203,Z7673,Z3203,Z3203⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R Z4568 u36 36),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R Z1787 u36 36),Z5736,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2656,Z6819,Z2656,Z2656⟩,⟨Z3327,Z7757,Z3327,Z3327⟩⟩,⟨⟨(R u21 Z1150 21),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u57 Z2076 57),Z6022,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2804,Z6972,Z2804,Z2804⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1231,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1231,Z1231⟩,⟨(R Z2164 u108 108),Z6082,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2856,Z6995,Z2856,Z2856⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4004 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u21 Z1455 21),Z5141,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2371,Z6524,Z2371,Z2371⟩,⟨(R Z3099 u108 108),(R Z7372 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),(R Z4351 u22 22),(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1624,(R Z5412 u56 56),Z1624,Z1624⟩,⟨(R u18 Z2554 18),Z6653,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3258,Z7696,Z3258,Z3258⟩⟩,⟨⟨(R u91 Z973 91),Z4656,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),(R Z5819 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2689,Z6842,Z2689,Z2689⟩,⟨Z3456,Z7785,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2226 44),Z6254,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z2910 u104 104),(R Z7013 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,⟨Z1510,(R Z5275 u36 36),Z1510,Z1510⟩,⟨Z2404,Z6556,Z2404,Z2404⟩,⟨(R u121 Z3143 121),Z7634,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z717,Z4444,Z717,Z717⟩,⟨(R u80 Z1651 80),(R Z5462 u22 22),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2590 u82 82),Z6702,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨(R Z3288 u56 56),Z7721,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z1022,(R Z4712 u56 56),Z1022,Z1022⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5870 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6860 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3545,(R Z7808 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3830,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1381 91),Z5022,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2287 37),Z6452,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2944 121),Z7035,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4192,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1545,Z5335,Z1545,Z1545⟩,⟨Z2435,Z6584,Z2435,Z2435⟩,⟨Z3188,Z7654,Z3188,Z3188⟩⟩,⟨⟨(R u71 Z770 71),Z4528,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1737 u38 38),(R Z5545 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2627,Z6767,Z2627,Z2627⟩,⟨Z3309,Z7738,Z3309,Z3309⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R Z4761 u8 8) u72 72),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1996 101),Z5992,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2784,Z6920,Z2784,Z2784⟩,⟨Z3595,Z7840,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3877,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1400 27),Z5085,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2345,Z6490,Z2345,Z2345⟩,⟨(R u121 Z2980 121),Z7350,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4292,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1572 27),Z5364,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2490 57),(R Z6612 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3207,Z7677,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R Z4580 u36 36),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1811,Z5752,Z1811,Z1811⟩,⟨(R (R Z2672 u36 36) u56 56),Z6824,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3352,Z7761,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z1180 71),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u121 Z2102 121),Z6040,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2824,Z6977,Z2824,Z2824⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1194 71),(R (R Z4838 u8 8) u72 72),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 Z2119 44),Z6064,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2836,Z6982,Z2836,Z2836⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3891,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u91 Z1421 91),(R (R Z5098 u22 22) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2353 u38 38),Z6500,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7356,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4304,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1590 91),(R Z5374 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2525 121),(R Z6618 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3219,Z7682,Z3219,Z3219⟩⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u22 22),Z4596,(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨Z1817,(R (R Z5779 u36 36) u56 56),Z1817,Z1817⟩,⟨Z2677,Z6829,Z2677,Z2677⟩,⟨Z3373,Z7767,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3749,Z35,Z35⟩,⟨Z1240,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1240,Z1240⟩,⟨Z2185,Z6088,Z2185,Z2185⟩,⟨Z2889,Z7000,Z2889,Z2889⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4016 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1494 u85 85),Z5165,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2378,Z6534,Z2378,Z2378⟩,⟨Z3105,Z7383,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z703 74),(R Z4364 u22 22),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1631 u16 16),(R Z5431 u22 22),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u18 Z2561 18),Z6660,(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨Z3264,Z7703,Z3264,Z3264⟩⟩,⟨⟨Z989,Z4672,Z989,Z989⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5833 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2695,Z6847,Z2695,Z2695⟩,⟨Z3489,Z7790,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R (R Z4901 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u44 Z2235 44),Z6270,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2932 121),Z7024,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4108 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1527,(R Z5315 u22 22),Z1527,Z1527⟩,⟨Z2415,Z6562,Z2415,Z2415⟩,⟨Z3158,Z7640,Z3158,Z3158⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4472,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5470 u22 22) u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2600,Z6719,Z2600,Z2600⟩,⟨Z3295,Z7726,Z3295,Z3295⟩⟩,⟨⟨Z1035,Z4728,Z1035,Z1035⟩,⟨(R u101 Z1940 101),Z5953,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2738 101),Z6871,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3564,(R Z7813 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3854,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1387 91),Z5033,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),(R Z6462 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2951 57),(R Z7335 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),(R Z4256 u22 22),(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1550,Z5341,Z1550,Z1550⟩,⟨(R u44 Z2441 44),Z6593,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3196,Z7659,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z810 80),Z4544,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1760,(R (R Z5668 u36 36) u56 56),Z1760,Z1760⟩,⟨Z2642,Z6773,Z2642,Z2642⟩,⟨Z3314,(R Z7744 u104 104),Z3314,Z3314⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R (R Z4784 u8 8) u22 22) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5998 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2793,Z6926,Z2793,Z2793⟩,⟨Z3616,Z7848,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4847 u8 8) u72 72),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2148,Z6068,Z2148,Z2148⟩,⟨Z2845,Z6987,Z2845,Z2845⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R Z3984 u8 8) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u91 Z1425 91),Z5125,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2361,(R Z6504 u104 104),Z2361,Z2361⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7360,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z671,(R Z4315 u22 22),Z671,Z671⟩,⟨(R u91 Z1597 91),(R Z5379 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,(R Z6622 u104 104),Z2541,Z2541⟩,⟨Z3240,Z7688,Z3240,Z3240⟩⟩,⟨⟨(R u27 Z941 27),Z4624,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1860,Z5789,Z1860,Z1860⟩,⟨Z2681,Z6834,Z2681,Z2681⟩,⟨Z3380,(R Z7772 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3756,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1250 u72 72),(R (R (R Z4879 u8 8) u56 56) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2214,Z6092,Z2214,Z2214⟩,⟨Z2896,Z7005,Z2896,Z2896⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4028 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1499 u85 85),Z5177,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,Z6545,Z2382,Z2382⟩,⟨(R u57 Z3112 57),Z7387,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R Z4408 u56 56),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨(R u80 Z1642 80),(R Z5441 u22 22),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2573,Z6674,Z2573,Z2573⟩,⟨Z3270,(R Z7708 u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u18 Z1001 18),Z4688,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1892 101),(R Z5848 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2699,Z6852,Z2699,Z2699⟩,⟨Z3517,Z7795,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1355 u82 82),Z4939,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6278,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2936 121),Z7028,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4131 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1537,(R Z5321 u22 22),Z1537,Z1537⟩,⟨Z2427,(R Z6569 u104 104),Z2427,Z2427⟩,⟨Z3173,Z7646,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z754 80),(R Z4500 u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5485 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2616,(R Z6723 u104 104),Z2616,Z2616⟩,⟨Z3301,Z7730,Z3301,Z3301⟩⟩,⟨⟨(R Z1039 u82 82),(R (R (R Z4753 u8 8) u22 22) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u37 Z1959 37),Z5966,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6875,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3574,(R Z7817 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3861,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1391 91),(R Z5052 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2320 101),Z6472,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2973 121),Z7340,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z619,Z4268,Z619,Z619⟩,⟨(R u27 Z1558 27),Z5351,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2449,Z6598,Z2449,Z2449⟩,⟨Z3200,(R Z7664 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z819 80),(R Z4560 u36 36),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1765,(R (R Z5713 u36 36) u56 56),Z1765,Z1765⟩,⟨Z2647,Z6777,Z2647,Z2647⟩,⟨Z3319,Z7754,Z3319,Z3319⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R (R Z4795 u8 8) u56 56) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6014,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2801,Z6930,Z2801,Z2801⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R Z4856 u8 8) u72 72),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u74 Z2161 74),(R Z6072 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2853,Z6991,Z2853,Z2853⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R (R Z3996 u8 8) u72 72),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1429 91),Z5131,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,Z6516,Z2367,Z2367⟩,⟨(R u44 Z3069 44),Z7367,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z691,(R (R Z4332 u22 22) u36 36),Z691,Z691⟩,⟨Z1615,Z5402,Z1615,Z1615⟩,⟨(R u18 Z2551 18),(R Z6626 u104 104),(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3247,Z7693,Z3247,Z3247⟩⟩,⟨⟨(R u91 Z967 91),Z4644,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5799,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2686,Z6838,Z2686,Z2686⟩,⟨Z3446,Z7782,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3783,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1254,(R (R Z4886 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2221 u108 108),Z6100,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2906 u104 104),(R Z7010 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4040 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1504,(R Z5193 u22 22),Z1504,Z1504⟩,⟨Z2392,Z6550,Z2392,Z2392⟩,⟨(R u121 Z3137 121),Z7392,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4424,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1647,(R Z5452 u22 22),Z1647,Z1647⟩,⟨Z2584,Z6682,Z2584,Z2584⟩,⟨Z3277,Z7718,Z3277,Z3277⟩⟩,⟨⟨Z1006,Z4700,Z1006,Z1006⟩,⟨(R u101 Z1898 101),(R Z5857 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6857 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3524,(R Z7805 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1378 91),(R Z4958 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2281 37),Z6288,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2941 121),Z7032,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z560,(R Z4175 u56 56),Z560,Z560⟩,⟨Z1542,(R Z5326 u22 22),Z1542,Z1542⟩,⟨Z2432,Z6578,Z2432,Z2432⟩,⟨Z3181,Z7650,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z760 80),(R Z4515 u36 36),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5503 u22 22) u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2621,Z6728,Z2621,Z2621⟩,⟨Z3306,Z7735,Z3306,Z3306⟩⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R Z4757 u8 8) u72 72),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u37 Z1970 37),Z5986,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6881,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3579,Z7836,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3874,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1397 27),Z5076,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2332,Z6484,Z2332,Z2332⟩,⟨(R u121 Z2977 121),Z7344,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z630,Z4280,Z630,Z630⟩,⟨(R u27 Z1565 27),Z5361,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u80 Z2471 80),(R Z6609 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3204,Z7674,Z3204,Z3204⟩⟩,⟨⟨(R u80 Z826 80),(R Z4572 u36 36),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1788 u36 36),(R Z5747 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2662,Z6820,Z2662,Z2662⟩,⟨Z3339,Z7758,Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1152 21),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2086,Z6024,Z2086,Z2086⟩,⟨Z2805,Z6973,Z2805,Z2805⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1232,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1232,Z1232⟩,⟨Z2170,Z6084,Z2170,Z2170⟩,⟨Z2857,Z6996,Z2857,Z2857⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4007 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u21 Z1461 21),(R Z5144 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2374,Z6526,Z2374,Z2374⟩,⟨Z3100,(R Z7373 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u80 Z699 80),(R Z4352 u22 22),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R Z1627 u16 16),Z5415,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u18 Z2556 18),Z6654,(R u18 Z2556 18),(R u18 Z2556 18)⟩,⟨Z3259,(R Z7697 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z977 91),(R Z4659 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),Z5820,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2690,Z6843,Z2690,Z2690⟩,⟨Z3460,Z7786,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3792,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4896 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2227 44),Z6258,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2911 u104 104),(R Z7014 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u27 Z518 27),Z4080,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1512,(R Z5288 u56 56),Z1512,Z1512⟩,⟨Z2406,Z6557,Z2406,Z2406⟩,⟨(R u121 Z3144 121),(R Z7635 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,(R Z4456 u56 56),Z724,Z724⟩,⟨(R u80 Z1652 80),(R (R Z5465 u22 22) u36 36),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2591 u82 82),Z6704,(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨(R Z3289 u56 56),Z7722,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z1025,(R Z4716 u56 56),Z1025,Z1025⟩,⟨(R u101 Z1936 101),(R Z5871 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6861 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3546,(R Z7809 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3833,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1382 91),(R Z5025 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),Z6454,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2945 121),Z7036,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4212,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1546,Z5337,Z1546,Z1546⟩,⟨(R u44 Z2436 44),Z6586,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3192,Z7655,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z804 80),Z4532,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1749,Z5591,Z1749,Z1749⟩,⟨Z2630,Z6768,Z2630,Z2630⟩,⟨Z3310,Z7739,Z3310,Z3310⟩⟩,⟨⟨Z1135,(R (R Z4763 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5993,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2786,Z6921,Z2786,Z2786⟩,⟨Z3596,Z7843,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3879,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1401 27),Z5086,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2348,Z6492,Z2348,Z2348⟩,⟨(R u121 Z2981 121),Z7351,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4296,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1580 91),Z5366,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2493 57),(R Z6613 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3208,Z7678,Z3208,Z3208⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4583 u36 36),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1812,(R Z5761 u36 36),Z1812,Z1812⟩,⟨(R (R Z2673 u36 36) u56 56),Z6825,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3353,Z7762,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z1182 71),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u121 Z2106 121),Z6054,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2827 u56 56),Z6978,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1196 u85 85),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2128 44),Z6065,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2837,Z6983,Z2837,Z2837⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z3976 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u91 Z1422 91),(R Z5100 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2354 u38 38),(R Z6501 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7357,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4307,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1591 91),(R Z5375 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2529 121),(R Z6619 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3233,Z7683,Z3233,Z3233⟩⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u22 22),(R Z4608 u56 56),(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨Z1847,(R (R Z5783 u36 36) u56 56),Z1847,Z1847⟩,⟨Z2678,Z6830,Z2678,Z2678⟩,⟨Z3375,Z7768,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1242,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1242,Z1242⟩,⟨Z2188,Z6089,Z2188,Z2188⟩,⟨Z2890,(R Z7001 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4020 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1495 u85 85),(R Z5168 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2379,Z6536,Z2379,Z2379⟩,⟨(R u57 Z3106 57),Z7384,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4368 u22 22),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1632 u16 16),(R Z5432 u22 22),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2562,Z6662,Z2562,Z2562⟩,⟨Z3265,Z7704,Z3265,Z3265⟩⟩,⟨⟨(R u18 Z990 18),(R Z4679 u56 56),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u101 Z1889 101),(R Z5834 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2696,(R Z6848 u104 104),Z2696,Z2696⟩,⟨Z3491,Z7791,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3813,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1330 u10 10),(R (R Z4902 u8 8) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2236 44),Z6272,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2933 121),Z7025,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4112,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1528,(R Z5316 u22 22),Z1528,Z1528⟩,⟨Z2418,Z6563,Z2418,Z2418⟩,⟨Z3160,Z7641,Z3160,Z3160⟩⟩,⟨⟨(R u80 Z751 80),(R Z4476 u36 36),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5473 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2601,Z6720,Z2601,Z2601⟩,⟨Z3298,Z7727,Z3298,Z3298⟩⟩,⟨⟨(R Z1036 u82 82),Z4732,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1941 101),Z5954,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2740 101),Z6872,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3566,(R Z7814 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z183,Z3858,Z183,Z183⟩,⟨(R u91 Z1388 91),Z5037,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),(R Z6464 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2952 57),Z7337,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4263,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1551,Z5345,Z1551,Z1551⟩,⟨Z2443,Z6594,Z2443,Z2443⟩,⟨Z3197,(R Z7661 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z813 80),Z4548,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1761,(R Z5670 u36 36),Z1761,Z1761⟩,⟨Z2644,Z6774,Z2644,Z2644⟩,⟨Z3315,(R Z7745 u104 104),Z3315,Z3315⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z4787 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6000 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2794,Z6927,Z2794,Z2794⟩,⟨Z3619,Z7852,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3689,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R Z4851 u8 8) u72 72),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u74 Z2150 74),(R Z6069 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2847,Z6988,Z2847,Z2847⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u72 72),(R (R Z3988 u8 8) u72 72),(R (R u71 (R Z348 u69 69) 71) u72 72),(R (R u71 (R Z348 u69 69) 71) u72 72)⟩,⟨(R u91 Z1426 91),Z5127,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2362,Z6510,Z2362,Z2362⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7362 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z679,(R Z4316 u22 22),Z679,Z679⟩,⟨(R u91 Z1598 91),Z5383,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2542,(R Z6623 u104 104),Z2542,Z2542⟩,⟨Z3241,(R Z7689 u104 104),Z3241,Z3241⟩⟩,⟨⟨(R u27 Z945 27),(R Z4635 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5792 u56 56),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2683,Z6835,Z2683,Z2683⟩,⟨Z3432,(R Z7773 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1251 u72 72),(R (R Z4880 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2217 u108 108),Z6094,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2898,Z7006,Z2898,Z2898⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4032 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1500,(R Z5187 u56 56),Z1500,Z1500⟩,⟨Z2383,Z6546,Z2383,Z2383⟩,⟨(R u57 Z3118 57),Z7388,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z711 80),Z4412,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1643,(R Z5443 u22 22),Z1643,Z1643⟩,⟨Z2578,Z6676,Z2578,Z2578⟩,⟨Z3271,(R Z7709 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u18 Z1002 18),Z4692,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 Z1894 101),(R Z5849 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2700,Z6853,Z2700,Z2700⟩,⟨Z3519,Z7796,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z1363 27),Z4940,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6280,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2938 121),Z7029,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4147,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1539,(R Z5322 u22 22),Z1539,Z1539⟩,⟨Z2429,(R Z6570 u104 104),Z2429,Z2429⟩,⟨Z3174,Z7647,Z3174,Z3174⟩⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z4504,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5490 u22 22) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2618,Z6725,Z2618,Z2618⟩,⟨Z3303,Z7731,Z3303,Z3303⟩⟩,⟨⟨Z1040,(R (R Z4754 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1960 37),Z5968,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6876,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3575,Z7833,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3866,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1393 91),(R Z5063 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),Z6474,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2974 121),Z7341,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z621,Z4271,Z621,Z621⟩,⟨(R u27 Z1559 27),Z5352,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2452 44),Z6599,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3201,(R Z7665 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z822 80),(R Z4563 u36 36),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1782,(R Z5728 u56 56),Z1782,Z1782⟩,⟨Z2649,Z6778,Z2649,Z2649⟩,⟨Z3322,Z7755,Z3322,Z3322⟩⟩,⟨⟨(R Z1147 u82 82),(R (R (R Z4800 u8 8) u22 22) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6016,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2802,Z6931,Z2802,Z2802⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1228,(R (R Z4857 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u74 Z2162 74),Z6078,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2854,Z6992,Z2854,Z2854⟩⟩,⟨⟨Z406,(R (R Z3999 u8 8) u72 72),Z406,Z406⟩,⟨(R u91 Z1430 91),Z5135,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,Z6518,Z2368,Z2368⟩,⟨Z3074,Z7368,Z3074,Z3074⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z4344 u22 22),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1617,(R Z5404 u56 56),Z1617,Z1617⟩,⟨Z2552,(R Z6627 u104 104),Z2552,Z2552⟩,⟨Z3251,Z7694,Z3251,Z3251⟩⟩,⟨⟨(R u91 Z970 91),Z4648,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5807 u56 56),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2687,Z6839,Z2687,Z2687⟩,⟨Z3447,Z7783,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4888 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z6246,Z2222,Z2222⟩,⟨(R Z2908 u104 104),(R Z7011 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4044 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1506,Z5206,Z1506,Z1506⟩,⟨Z2395,Z6552,Z2395,Z2395⟩,⟨(R u121 Z3138 121),Z7395,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4428,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u80 Z1648 80),(R Z5456 u22 22),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2588,Z6684,Z2588,Z2588⟩,⟨Z3280,Z7719,Z3280,Z3280⟩⟩,⟨⟨Z1008,Z4704,Z1008,Z1008⟩,⟨(R u101 Z1899 101),(R Z5863 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2714 37),(R Z6858 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3525,(R Z7806 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1379 91),(R Z4963 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2284 37),Z6290,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2942 121),Z7033,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z565,Z4180,Z565,Z565⟩,⟨Z1543,Z5327,Z1543,Z1543⟩,⟨Z2433,Z6580,Z2433,Z2433⟩,⟨Z3183,Z7651,Z3183,Z3183⟩⟩,⟨⟨(R u71 Z765 71),(R Z4516 u36 36),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5504 u22 22) u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2623,Z6729,Z2623,Z2623⟩,⟨Z3307,Z7736,Z3307,Z3307⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u37 Z1972 37),Z5988,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2780,Z6882,Z2780,Z2780⟩,⟨Z3589,Z7837,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R u27 Z1398 27),Z5077,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2333,Z6486,Z2333,Z2333⟩,⟨(R u121 Z2978 121),(R Z7345 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z637,Z4284,Z637,Z637⟩,⟨(R u27 Z1566 27),Z5362,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u80 Z2477 80),(R Z6610 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3205,Z7675,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4575 u36 36) u56 56),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R Z1789 u36 36),(R Z5748 u56 56),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6821 u104 104),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3341,Z7759,Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1163 21),(R (R (R (R Z4809 u8 8) u22 22) u56 56) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u121 Z2093 121),Z6026,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2806,(R Z6974 u104 104),Z2806,Z2806⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3742,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1234,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1234,Z1234⟩,⟨(R u44 Z2171 44),Z6085,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2858,Z6997,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4008 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1467 21),Z5146,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2375,Z6528,Z2375,Z2375⟩,⟨(R Z3101 u108 108),(R Z7374 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z700 80),(R (R Z4355 u22 22) u56 56),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1628,Z5416,Z1628,Z1628⟩,⟨(R u18 Z2557 18),Z6655,(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨Z3260,Z7699,Z3260,Z3260⟩⟩,⟨⟨(R u91 Z979 91),(R Z4660 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1882 37),(R Z5824 u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2691,Z6844,Z2691,Z2691⟩,⟨Z3463,Z7787,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2229 44),Z6260,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2929 57),(R Z7015 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4084 u36 36),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1513,(R Z5309 u56 56),Z1513,Z1513⟩,⟨Z2407,Z6558,Z2407,Z2407⟩,⟨(R u121 Z3149 121),Z7637,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z737,Z4460,Z737,Z737⟩,⟨Z1654,(R (R Z5467 u22 22) u36 36),Z1654,Z1654⟩,⟨(R Z2592 u82 82),Z6706,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3291,Z7723,Z3291,Z3291⟩⟩,⟨⟨Z1032,(R Z4719 u56 56),Z1032,Z1032⟩,⟨(R u101 Z1937 101),Z5879,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2729 101),(R Z6862 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3547,(R Z7810 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3835,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1383 91),Z5026,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2304 101),Z6456,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),Z7332,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4244,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1547,Z5338,Z1547,Z1547⟩,⟨Z2437,Z6588,Z2437,Z2437⟩,⟨Z3193,Z7656,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z806 80),Z4536,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1752,Z5601,Z1752,Z1752⟩,⟨Z2632,Z6769,Z2632,Z2632⟩,⟨Z3311,Z7740,Z3311,Z3311⟩⟩,⟨⟨Z1136,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1998 101),Z5994,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2788,Z6922,Z2788,Z2788⟩,⟨Z3613,Z7844,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3880,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u27 Z1402 27),(R Z5089 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2350 u38 38),Z6494,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2982 121),Z7352,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4299 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1584 91),Z5370,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2516 121),(R Z6614 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3209,Z7679,Z3209,Z3209⟩⟩,⟨⟨(R u18 Z898 18),(R Z4584 u36 36),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1813,(R (R Z5770 u36 36) u56 56),Z1813,Z1813⟩,⟨Z2674,Z6826,Z2674,Z2674⟩,⟨Z3357,Z7763,Z3357,Z3357⟩⟩,⟨⟨Z1183,(R (R Z4826 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u121 Z2109 121),Z6056,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2829 u56 56),Z6979,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1201,(R (R Z4843 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u44 Z2129 44),Z6066,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2839,(R Z6984 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z3979 u8 8) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u91 Z1423 91),Z5115,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2356,(R Z6502 u104 104),Z2356,Z2356⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7358,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4308,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1592 91),(R Z5376 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2532 121),(R Z6620 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3234,Z7685,Z3234,Z3234⟩⟩,⟨⟨(R (R u18 Z909 18) u22 22),Z4612,(R (R u18 Z909 18) u22 22),(R (R u18 Z909 18) u22 22)⟩,⟨Z1848,(R (R Z5784 u36 36) u56 56),Z1848,Z1848⟩,⟨Z2679,(R Z6831 u104 104),Z2679,Z2679⟩,⟨Z3376,(R Z7770 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3752,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1245,(R (R Z4876 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2207,Z6090,Z2207,Z2207⟩,⟨Z2892,Z7003,Z2892,Z2892⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4023 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1496,(R Z5174 u56 56),Z1496,Z1496⟩,⟨Z2380,(R Z6538 u104 104),Z2380,Z2380⟩,⟨(R u57 Z3110 57),Z7385,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z4380,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨(R u80 Z1635 80),(R (R Z5433 u22 22) u36 36),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2568,Z6664,Z2568,Z2568⟩,⟨Z3267,(R Z7706 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u18 Z992 18),(R Z4680 u56 56),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1890 101),(R Z5839 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2697,Z6850,Z2697,Z2697⟩,⟨Z3495,Z7792,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u74 Z1345 74),(R (R Z4903 u8 8) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2239 44),Z6274,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2934 121),Z7026,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4116,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1533,(R (R Z5317 u22 22) u36 36),Z1533,Z1533⟩,⟨Z2421,Z6564,Z2421,Z2421⟩,⟨Z3166,Z7643,Z3166,Z3166⟩⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z4488,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5478 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2604,Z6721,Z2604,Z2604⟩,⟨Z3299,Z7728,Z3299,Z3299⟩⟩,⟨⟨(R Z1037 u82 82),(R (R Z4744 u8 8) u72 72),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z1957 u104 104),Z5955,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2748 u85 85),Z6873,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3570,(R Z7815 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z187,Z3859,Z187,Z187⟩,⟨(R u91 Z1389 91),Z5039,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),Z6470,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2953 57),Z7338,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4264,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1552,Z5349,Z1552,Z1552⟩,⟨(R u44 Z2446 44),Z6595,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3198,(R Z7662 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z815 80),Z4552,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1762,Z5691,Z1762,Z1762⟩,⟨Z2645,Z6775,Z2645,Z2645⟩,⟨Z3316,(R Z7746 u104 104),Z3316,Z3316⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6006,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2797,Z6928,Z2797,Z2797⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z4852 u8 8) u72 72),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u74 Z2152 74),(R Z6070 u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2850,Z6989,Z2850,Z2850⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u72 72),(R (R (R Z3991 u8 8) u22 22) u72 72),(R (R u71 (R Z349 u69 69) 71) u72 72),(R (R u71 (R Z349 u69 69) 71) u72 72)⟩,⟨(R u91 Z1427 91),(R Z5128 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2365,Z6512,Z2365,Z2365⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7364,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z680,(R Z4320 u22 22),Z680,Z680⟩,⟨Z1606,Z5400,Z1606,Z1606⟩,⟨(R u18 Z2545 18),(R Z6624 u104 104),(R u18 Z2545 18),(R u18 Z2545 18)⟩,⟨Z3245,Z7691,Z3245,Z3245⟩⟩,⟨⟨(R u27 Z954 27),(R Z4636 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5793,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2684,Z6836,Z2684,Z2684⟩,⟨Z3441,(R Z7774 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3775,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1252 u72 72),(R (R Z4882 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2219 u108 108),Z6096,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2900,Z7007,Z2900,Z2900⟩⟩,⟨⟨(R u74 Z507 74),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1501,(R Z5188 u56 56),Z1501,Z1501⟩,⟨Z2385,Z6547,Z2385,Z2385⟩,⟨(R u121 Z3132 121),Z7389,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4416,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u80 Z1644 80),(R Z5446 u22 22),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2579,Z6678,Z2579,Z2579⟩,⟨Z3274,(R Z7710 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u18 Z1003 18),(R Z4695 u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1895 101),Z5851,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2703 37),Z6854,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3521,(R Z7803 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3820,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z1364 27),(R (R Z4956 u22 22) u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2276,Z6282,Z2276,Z2276⟩,⟨(R u121 Z2939 121),Z7030,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4148,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1540,(R (R Z5323 u22 22) u56 56),Z1540,Z1540⟩,⟨Z2430,(R Z6571 u104 104),Z2430,Z2430⟩,⟨Z3175,Z7648,Z3175,Z3175⟩⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z4508,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5494 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2619,Z6726,Z2619,Z2619⟩,⟨Z3304,Z7732,Z3304,Z3304⟩⟩,⟨⟨(R Z1041 u82 82),(R (R Z4755 u8 8) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1961 37),Z5982,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6878,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3577,Z7834,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z191,Z3868,Z191,Z191⟩,⟨Z1394,(R Z5073 u22 22),Z1394,Z1394⟩,⟨Z2325,Z6478,Z2325,Z2325⟩,⟨(R u121 Z2975 121),Z7342,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z624,Z4272,Z624,Z624⟩,⟨(R u27 Z1560 27),Z5356,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2464,(R Z6606 u104 104),Z2464,Z2464⟩,⟨Z3202,(R Z7666 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z4564 u36 36),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R Z1786 u36 36),(R Z5734 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2651,Z6818,Z2651,Z2651⟩,⟨Z3326,Z7756,Z3326,Z3326⟩⟩,⟨⟨Z1148,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1148,Z1148⟩,⟨(R u57 Z2067 57),Z6018,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2803,Z6971,Z2803,Z2803⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1229,(R (R Z4858 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u74 Z2163 74),Z6080,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2855,(R Z6993 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4000 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1447,Z5136,Z1447,Z1447⟩,⟨Z2369,Z6522,Z2369,Z2369⟩,⟨Z3096,(R Z7371 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z4348 u22 22),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1621,(R Z5408 u56 56),Z1621,Z1621⟩,⟨Z2553,(R Z6628 u104 104),Z2553,Z2553⟩,⟨Z3257,Z7695,Z3257,Z3257⟩⟩,⟨⟨(R u91 Z971 91),Z4652,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1878 37),(R Z5812 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2688,(R Z6840 u104 104),Z2688,Z2688⟩,⟨Z3451,Z7784,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3786,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2224 44),Z6250,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z2909 u104 104),(R Z7012 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4048 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1507,(R (R Z5273 u36 36) u56 56),Z1507,Z1507⟩,⟨Z2403,Z6554,Z2403,Z2403⟩,⟨(R u121 Z3142 121),Z7633,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4432 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u80 Z1649 80),(R (R Z5460 u22 22) u56 56),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2589 u82 82),Z6694,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3283,Z7720,Z3283,Z3283⟩⟩,⟨⟨Z1021,Z4708,Z1021,Z1021⟩,⟨(R u101 Z1901 101),(R Z5869 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6859 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3539,(R Z7807 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨(R u91 Z1380 91),Z5021,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),Z6450,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2943 121),Z7034,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u44 Z585 44),Z4184,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1544,Z5334,Z1544,Z1544⟩,⟨Z2434,Z6582,Z2434,Z2434⟩,⟨Z3186,(R Z7652 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u71 Z768 71),Z4524,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5505 u22 22) u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2626,Z6730,Z2626,Z2626⟩,⟨Z3308,Z7737,Z3308,Z3308⟩⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4760 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1995 101),Z5990,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2781,Z6883,Z2781,Z2781⟩,⟨Z3593,Z7838,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3876,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1399 27),(R Z5078 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2339,Z6488,Z2339,Z2339⟩,⟨(R u121 Z2979 121),Z7348,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4288,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1571 27),(R Z5363 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6611 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3206,Z7676,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4576 u36 36) u56 56),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1791,(R Z5749 u56 56),Z1791,Z1791⟩,⟨(R (R Z2670 u36 36) u56 56),Z6823,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3351,Z7760,Z3351,Z3351⟩⟩,⟨⟨(R Z1173 u7 7),(R (R (R Z4810 u8 8) u22 22) u72 72),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u121 Z2096 121),Z6038,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2817,Z6976,Z2817,Z2817⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3743,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1236,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z1236,Z1236⟩,⟨(R u44 Z2175 44),Z6086,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2886,Z6998,Z2886,Z2886⟩⟩,⟨⟨(R u74 Z488 74),(R (R (R Z4011 u8 8) u36 36) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1470,(R Z5149 u36 36),Z1470,Z1470⟩,⟨Z2376,Z6530,Z2376,Z2376⟩,⟨(R Z3102 u108 108),(R Z7375 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z701 80),(R (R Z4356 u22 22) u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1629 u16 16),Z5417,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u18 Z2559 18),Z6656,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3262,Z7700,Z3262,Z3262⟩⟩,⟨⟨(R u91 Z980 91),Z4664,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1883 37),(R Z5828 u56 56),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2692,Z6845,Z2692,Z2692⟩,⟨Z3465,Z7788,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2230 44),(R Z6262 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2930 121),Z7022,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4088,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1516,(R Z5313 u22 22),Z1516,Z1516⟩,⟨Z2409,Z6559,Z2409,Z2409⟩,⟨(R u121 Z3150 121),Z7638,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z740,Z4464,Z740,Z740⟩,⟨Z1659,(R (R Z5468 u22 22) u36 36),Z1659,Z1659⟩,⟨(R Z2593 u82 82),Z6710,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3292,Z7724,Z3292,Z3292⟩⟩,⟨⟨Z1033,(R Z4720 u56 56),Z1033,Z1033⟩,⟨(R u101 Z1938 101),Z5919,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u101 Z2732 101),Z6869,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3550,(R Z7811 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3837,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z1384 91),Z5029,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2307 101),Z6458,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2948 57),Z7333,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4248,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1548,Z5339,Z1548,Z1548⟩,⟨Z2438,Z6590,Z2438,Z2438⟩,⟨Z3194,Z7657,Z3194,Z3194⟩⟩,⟨⟨(R u80 Z807 80),(R Z4539 u56 56),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1754,Z5636,Z1754,Z1754⟩,⟨Z2639,Z6770,Z2639,Z2639⟩,⟨Z3312,(R Z7742 u104 104),Z3312,Z3312⟩⟩,⟨⟨Z1137,(R (R Z4765 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5995,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2790,Z6923,Z2790,Z2790⟩,⟨Z3614,Z7845,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R u27 Z1403 27),(R Z5090 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2351 u38 38),Z6496,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2998,Z7353,Z2998,Z2998⟩⟩,⟨⟨Z647,(R Z4300 u56 56),Z647,Z647⟩,⟨(R u91 Z1585 91),Z5371,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2519 121),(R Z6616 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3210,Z7680,Z3210,Z3210⟩⟩,⟨⟨(R (R u18 (R Z904 u17 17) 18) u22 22),(R Z4588 u36 36),(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨Z1814,(R Z5774 u36 36),Z1814,Z1814⟩,⟨Z2675,Z6827,Z2675,Z2675⟩,⟨Z3359,Z7764,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z1184 71),(R (R Z4827 u8 8) u72 72),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2112,Z6058,Z2112,Z2112⟩,⟨(R Z2830 u56 56),Z6980,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40073 ok40073)
