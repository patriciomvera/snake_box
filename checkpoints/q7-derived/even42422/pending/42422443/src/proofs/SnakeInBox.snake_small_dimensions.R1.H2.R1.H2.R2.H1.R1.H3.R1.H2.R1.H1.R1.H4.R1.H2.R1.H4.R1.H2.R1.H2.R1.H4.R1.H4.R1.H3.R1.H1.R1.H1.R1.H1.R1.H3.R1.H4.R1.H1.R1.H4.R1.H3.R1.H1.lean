import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s29571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 57349) (lf 57349)) (node (lf 15906250925) (lf 6641584554839210524696) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580942) (lf 138554572865660) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 7231970438291049119770) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11879456909) (lf 136352529252472) (lf 11879456909) (lf 11879456909)) (node (lf 16443220149) (lf 900822190524940316) (lf 16443220149) (lf 16443220149)) (node (lf 123709890978005) (lf 846775146571595802) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956283625) (lf 120958896275516) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286299) (lf 1135014320024813612) (lf 1286299) (lf 1286299)) (node (lf 68723570810925) (lf 7822284270745919422504) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930430971973) (lf 15973376110) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358756543) (lf 8781713156148537688168) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12148121763) (lf 1144037463741677664) (lf 12148121763) (lf 12148121763)) (node (lf 17248559293) (lf 9150422825756193669166) (lf 17248559293) (lf 17248559293)) (node (lf 9150666052579047833768) (lf 990866690986868744) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375389))) (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 16040468655) (lf 8264979098121896673304) (lf 16040468655) (lf 16040468655)) (node (lf 14832804051) (lf 9298276029010826690656) (lf 14832804051) (lf 14832804051)) (node (lf 1007715) (lf 990876586591518746) (lf 1007715) (lf 1007715))) (node (node (lf 14295670937) (lf 878294296783290396) (lf 14295670937) (lf 14295670937)) (node (lf 9076653869361316282518) (lf 1135039057962696732) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811278492) (lf 12013928496) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816747) (lf 1044942872669454404) (lf 17114816747) (lf 17114816747))) (node (node (lf 14832607389) (lf 109964250529850) (lf 14832607389) (lf 14832607389)) (node (lf 103915996946589) (lf 1080990365681238056) (lf 103915996946589) (lf 103915996946589)) (node (lf 134705812644037) (lf 140749501890640) (lf 134705812644037) (lf 134705812644037)) (lf 70926889590849)) (node (node (lf 11745435815) (lf 1008889889079164952) (lf 11745435815) (lf 11745435815)) (node (lf 125908377215173) (lf 1144024268595511348) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941613) (lf 7231817308207136849932) (lf 1941613) (lf 1941613)) (lf 3260721))) (node (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030849705) (lf 8412724187497681911832) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967255) (lf 12013600776) (lf 8120967255) (lf 8120967255)) (node (lf 2007157) (lf 882802289357127728) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 131951999082526) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 9298167906335885885470) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 16577429564) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658288700) (lf 127558113624156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10671595665) (lf 1135014321366990912) (lf 10671595665) (lf 10671595665)) (node (lf 4228243487) (lf 900825490133614636) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394278) (lf 8781280757807751200776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304224751809)) (node (node (lf 15637749927) (lf 1135009370343440442) (lf 15637749927) (lf 15637749927)) (node (lf 745539) (lf 1026930679088971840) (lf 745539) (lf 745539)) (node (lf 139104127590605) (lf 107761535320076) (lf 139104127590605) (lf 139104127590605)) (lf 3506491))) (node (node (node (lf 112161730035853) (lf 3277185) (lf 112161730035853) (lf 112161730035853)) (node (lf 8855301943827363070096) (lf 6862945485923151052828) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16846151899) (lf 9395658764) (lf 16846151899) (lf 16846151899)) (node (lf 16980549813) (lf 1062946276331094064) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404369013426501156891) (lf 1026927928699289640) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 8486285992607378423848) (lf 1548349) (lf 1548349)) (node (lf 70925010313297) (lf 1071964475467087940) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345131228) (lf 1062970465587003472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15100747921) (lf 1035944475614822484) (lf 15100747921) (lf 15100747921)) (node (lf 35738222010417) (lf 9150539918246993887276) (lf 35738222010417) (lf 35738222010417)) (node (lf 132506789404873) (lf 7231970428395444469768) (lf 132506789404873) (lf 132506789404873)) (lf 3547567)) (node (node (lf 1342130966160048162) (lf 136355549151352) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15906480325) (lf 131955758268502) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538181550126) (lf 1044912086343876620) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3342661)))) (node (node (node (node (lf 286727) (lf 3375461) (lf 286727) (lf 286727)) (node (lf 12684992653) (lf 9150341748868272947224) (lf 12684992653) (lf 12684992653)) (node (lf 6107603027) (lf 8265105231896812109908) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363505) (lf 107762474844186) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269907) (lf 878294296514854936) (lf 1269907) (lf 1269907)) (node (lf 1564857) (lf 131954818383900) (lf 1564857) (lf 1564857)) (node (lf 121510733455517) (lf 1112496870435356698) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410315284664) (lf 130854501072956) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684861595) (lf 1008913530592428078) (lf 12684861595) (lf 12684861595)) (node (lf 95509714830349899919622172) (lf 9371810772940340330536) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13134568226422340206660) (lf 17180917879) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 9445881521099734106302)) (node (node (lf 15369347241) (lf 1135032463510175844) (lf 15369347241) (lf 15369347241)) (node (lf 9445602264933595545776) (lf 8486529190285791756334) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315742819) (lf 1152996279988125704) (lf 7315742819) (lf 7315742819)) (lf 3490079))) (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 9297996766251510611992) (lf 1450033) (lf 1450033)) (node (lf 16443482325) (lf 9150621013826612281444) (lf 16443482325) (lf 16443482325)) (node (lf 2007251) (lf 1071941381092147226) (lf 2007251) (lf 2007251))) (node (node (lf 116560313385106) (lf 109964250284060) (lf 116560313385106) (lf 116560313385106)) (node (lf 3825639449) (lf 6862999530218191224862) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701915) (lf 990890336124108848) (lf 69825498701915) (lf 69825498701915)) (node (lf 16846119099) (lf 8560280149878373056580) (lf 16846119099) (lf 16846119099))) (node (node (lf 1288081174635470870) (lf 1135014320964337722) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 7084401006900703232156) (lf 9372062974519473537064) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443613413) (lf 999920071542030428) (lf 16443613413) (lf 16443613413)) (lf 14167680481138641207360)) (node (node (lf 11745419399) (lf 109962438246440) (lf 11745419399) (lf 11745419399)) (node (lf 1026937276696404162) (lf 9298023806540972556346) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1639370194860933164) (lf 8559982881516640485388) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3424565))) (node (node (node (lf 900812294652502150) (lf 3187075) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030833321) (lf 9150611964845915668504) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510256153) (lf 990890333439754248) (lf 6510256153) (lf 6510256153)) (node (lf 8389566565) (lf 8707746005082144538672) (lf 8389566565) (lf 8389566565))) (node (node (lf 7895918115861830975622) (lf 1144021518340046878) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 1117024659587399710) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161129118) (lf 1112519962461585468) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067180253) (lf 127558247841886) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12953313433) (lf 123158724870211) (lf 12953313433) (lf 12953313433)) (node (lf 12953575599) (lf 9298023798844391161900) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 693629114774667272) (lf 1908841) (lf 1908841)) (lf 141303956250817)) (node (node (lf 11879653513) (lf 1135012668878323776) (lf 11879653513) (lf 11879653513)) (node (lf 1695949) (lf 1144024269400817728) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167116) (lf 8707745985290935238668) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309885))) (node (node (node (lf 113260302041222) (lf 107213659177000) (lf 113260302041222) (lf 113260302041222)) (node (lf 1482931) (lf 8412471988117571960860) (lf 1482931) (lf 1482931)) (node (lf 9224371956933029675162) (lf 98415686582284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298276040562678857908) (lf 8781641067768174051376) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 837756402579759250) (lf 1116999921246863400) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311931) (lf 7084360464600666636328) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821471) (lf 1466448) (lf 17248821471) (lf 17248821471)) (node (lf 9335178535360133824700) (lf 1062971565098647632) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1008893188419813520) (lf 1035945575126450262) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 11806492703664705601592) (lf 9150593961442522431532) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789388489) (lf 107761266884616) (lf 132506789388489) (lf 132506789388489)) (lf 3326217)) (node (node (lf 4094042157) (lf 1144050654458658936) (lf 4094042157) (lf 4094042157)) (node (lf 15906480269) (lf 1117015866312949856) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735759) (lf 8191345237617185357836) (lf 140203907735759) (lf 140203907735759)) (lf 3293515)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 1062952877965025420) (lf 1080958478769815576) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698602707) (lf 1135039061720793172) (lf 14698602707) (lf 14698602707)) (node (lf 141303419314353) (lf 8560172040397571784730) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161240211) (lf 109964250251288) (lf 14161240211) (lf 14161240211)) (node (lf 1564851) (lf 8412679153700431380508) (lf 1564851) (lf 1564851)) (node (lf 123709890928797) (lf 990876588403556378) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523849851) (lf 120959433146436) (lf 8523849851) (lf 8523849851))) (node (node (lf 1286285) (lf 1144021519413788718) (lf 1286285) (lf 1286285)) (node (lf 103916399665309) (lf 1117002670025932840) (lf 103916399665309) (lf 103916399665309)) (node (lf 128108474425541) (lf 122057803939920) (lf 128108474425541) (lf 128108474425541)) (lf 2105473)) (node (node (lf 125355869667490) (lf 1135033563021803622) (lf 125355869667490) (lf 125355869667490)) (node (lf 1614019) (lf 900822192135553076) (lf 1614019) (lf 1614019)) (node (lf 8255299691) (lf 8781641045777941495816) (lf 8255299691) (lf 8255299691)) (lf 3522857))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 1117002668952191000) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631447) (lf 1135043461646352504) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 8781641055673546145818) (lf 2023603) (lf 2023603))) (node (node (lf 2080579607) (lf 131954482839580) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 9297969747952281223198) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 1044933531652653104) (lf 69825364418591) (lf 69825364418591)) (node (lf 68727732019293) (lf 8781695121958818873412) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14966579355) (lf 954870336271843392) (lf 14966579355) (lf 14966579355)) (node (lf 9298010295745849426076) (lf 6862999537914772619308) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1892455) (lf 1062977067421630568) (lf 1892455) (lf 1892455)) (lf 141304359002305)) (node (node (lf 1384489) (lf 131952939237420) (lf 1384489) (lf 1384489)) (node (lf 13490487432) (lf 1135017069743407162) (lf 13490487432) (lf 13490487432)) (node (lf 139104396091627) (lf 792710505600253964) (lf 139104396091627) (lf 139104396091627)) (lf 3359031))) (node (node (node (lf 147337511141389) (lf 3416479) (lf 147337511141389) (lf 147337511141389)) (node (lf 132504104607913) (lf 1135039057694261272) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376104027) (lf 1044933528968298504) (lf 6376104027) (lf 6376104027)) (node (lf 7852564533) (lf 122057602613296) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893321) (lf 837761894164414504) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558541550665754) (lf 6862963506918730334248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338141) (lf 16577495108) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719037) (lf 129757942218856) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15101075615) (lf 16107765827) (lf 15101075615) (lf 15101075615)) (node (lf 12819325087) (lf 1035937877001551916) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738601) (lf 8781343808202534502408) (lf 66527500738601) (lf 66527500738601)) (lf 9482770506747171700928)) (node (node (lf 15637749897) (lf 16107765904) (lf 15637749897) (lf 15637749897)) (node (lf 1695939) (lf 9371954901322555981888) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 120955675049996) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3440961))) (node (node (node (lf 9731940489) (lf 107214867136570) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 8264916049926136627228) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 1112511163147206668) (lf 68725987057749) (lf 68725987057749)) (node (lf 974935) (lf 9445795912016963928112) (lf 974935) (lf 974935))) (node (node (lf 981886983952621714) (lf 878297596391964716) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064438813) (lf 9297969753449839362088) (lf 33539064438813) (lf 33539064438813)) (node (lf 15504023779) (lf 16577691740) (lf 15504023779) (lf 15504023779)) (node (lf 69827243663455) (lf 1071984262045827152) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1008911880117485712) (lf 1135024766928781398) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 106115691421873) (lf 1117024660526923820) (lf 106115691421873) (lf 106115691421873)) (node (lf 136905372803273) (lf 9445615746041636225032) (lf 136905372803273) (lf 136905372803273)) (lf 3260685)) (node (node (lf 7315365933) (lf 6862891440528599253016) (lf 7315365933) (lf 7315365933)) (node (lf 7449747535) (lf 131956697792612) (lf 7449747535) (lf 7449747535)) (node (lf 140203773255855) (lf 9445732841830971326476) (lf 140203773255855) (lf 140203773255855)) (lf 3244369)))) (node (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (node (lf 61026184060967) (lf 7896017195049270280216) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 9150621011627589025888) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837104) (lf 122056126218266) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295474323) (lf 131951596429336) (lf 14295474323) (lf 14295474323)) (node (lf 1564823) (lf 8486529180390187106332) (lf 1564823) (lf 1564823)) (node (lf 139103053652125) (lf 1071955127940530202) (lf 139103053652125) (lf 139103053652125)) (node (lf 17114833147) (lf 130855037943876) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832345229) (lf 1116999922052169780) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472885) (lf 9150593959243499175976) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789637) (lf 129754385449040) (lf 15369789637) (lf 15369789637)) (lf 70927023808609)) (node (node (lf 1368103) (lf 139654084452478) (lf 1368103) (lf 1368103)) (node (lf 1459221260487139394) (lf 8265006135112823734324) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846266603) (lf 8781695088973470040072) (lf 16846266603) (lf 16846266603)) (lf 3326251))) (node (node (node (lf 1188972293469052934) (lf 3539315) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1369129474381414440) (lf 1080980469002698776) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 135254830145686) (lf 806241099449761800) (lf 135254830145686) (lf 135254830145686)) (node (lf 1859795) (lf 103365904662576) (lf 1859795) (lf 1859795))) (node (node (lf 10671562903) (lf 878294296917508126) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 1144024267119116318) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162911) (lf 1112519961656279088) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366109) (lf 15838576720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14966841503) (lf 1035935129564659776) (lf 14966841503) (lf 14966841503)) (node (lf 4362592287) (lf 9297969755648862617644) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777123) (lf 630578719991365640) (lf 131407277777123) (lf 131407277777123)) (lf 141304358904033)) (node (node (lf 10920940896786848227366) (lf 109963243552820) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 127556839309448) (lf 9150611983537613340730) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507057823917) (lf 7231970430594467725324) (lf 132507057823917) (lf 132507057823917)) (lf 3506487))) (node (node (node (lf 94568470151309) (lf 3383707) (lf 94568470151309) (lf 94568470151309)) (node (lf 8855301943827497320616) (lf 8412426952121298173980) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832853203) (lf 806241099718197260) (lf 14832853203) (lf 14832853203)) (node (lf 16712114389) (lf 140749300564016) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416393353) (lf 109964250382376) (lf 12416393353) (lf 12416393353)) (node (lf 1126004373065261234) (lf 6862972514117985091624) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8657838175) (lf 999906881429028932) (lf 8657838175) (lf 8657838175)) (node (lf 139104664527069) (lf 140753327095916) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12953297041) (lf 138551888470140) (lf 12953297041) (lf 12953297041)) (node (lf 17114325151) (lf 1144024268058640428) (lf 17114325151) (lf 17114325151)) (node (lf 132506789404901) (lf 8117360100739585015816) (lf 132506789404901) (lf 132506789404901)) (lf 9482761497348356702400)) (node (node (lf 8560118009301034123400) (lf 1008923973939626070) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925315) (lf 9372081002112122585152) (lf 1925315) (lf 1925315)) (node (lf 69826438291503) (lf 130851279847436) (lf 69826438291503) (lf 69826438291503)) (lf 3195205))) (node (node (node (lf 11879456905) (lf 123158389719136) (lf 11879456905) (lf 11879456905)) (node (lf 12685090997) (lf 900818891990007836) (lf 12685090997) (lf 12685090997)) (node (lf 12839366271999406669852) (lf 1071955127001006092) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023639) (lf 8707746011679214305340) (lf 2023639) (lf 2023639))) (node (node (lf 51131384569883) (lf 1026927928967725100) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977629) (lf 9150422822457658785832) (lf 35738221977629) (lf 35738221977629)) (node (lf 8634112179769926238370) (lf 16577790056) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358985967) (lf 8781650099156684619868) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1859747) (lf 131956428505155) (lf 1859747) (lf 1859747)) (node (lf 106115557171377) (lf 9372062976718496792620) (lf 106115557171377) (lf 106115557171377)) (node (lf 9150666052579048063176) (lf 127552476479496) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162395)) (node (node (lf 59926672416781) (lf 6641539518842936737816) (lf 59926672416781) (lf 59926672416781)) (node (lf 1958095) (lf 131956832010342) (lf 1958095) (lf 1958095)) (node (lf 9372026984762365821102) (lf 8117360110635189665818) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3178845))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 103915728511117) (lf 6862945483724127797272) (lf 103915728511117) (lf 103915728511117)) (node (lf 184724396580942) (lf 139654084493438) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107185) (lf 103364428267546) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456905) (lf 138551552508028) (lf 11879456905) (lf 11879456905)) (node (lf 516153) (lf 900825489059872796) (lf 516153) (lf 516153)) (node (lf 139103322218715) (lf 846761400327438362) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956185273) (lf 122058407919676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361549) (lf 1144021519279570988) (lf 10537361549) (lf 10537361549)) (node (lf 68723570810909) (lf 8265006128515753967656) (lf 68723570810909) (lf 68723570810909)) (node (lf 64328745918533) (lf 15972884590) (lf 64328745918533) (lf 64328745918533)) (lf 140204578824415)) (node (node (lf 15369347235) (lf 1035953271707844708) (lf 15369347235) (lf 15369347235)) (node (lf 12953526449) (lf 1008916279371497518) (lf 12953526449) (lf 12953526449)) (node (lf 9150666052578913616040) (lf 999873890375827464) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490077))) (node (node (node (lf 4630585349) (lf 3260781) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 8412553050711841521688) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 9372063005305799114848) (lf 14295916741) (lf 14295916741)) (node (lf 111830139851395718072385586) (lf 999883785980477466) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295670941) (lf 774704902311346204) (lf 14295670941) (lf 14295670941)) (node (lf 1515577) (lf 8264898036627138740254) (lf 1515577) (lf 1515577)) (node (lf 9298154428528259072156) (lf 16577331248) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816731) (lf 1071964470836330564) (lf 17114816731) (lf 17114816731))) (node (node (lf 121508719730829) (lf 1008913531397734458) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905971885) (lf 9150620980841263448104) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443580645) (lf 140754065293392) (lf 16443580645) (lf 16443580645)) (lf 70926889394241)) (node (node (lf 15503532199) (lf 109961632940060) (lf 15503532199) (lf 15503532199)) (node (lf 125908377247941) (lf 9298167918430513791028) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792478821) (lf 84671790792716) (lf 68726792478821) (lf 68726792478821)) (lf 3309873))) (node (node (node (lf 756688309946753158) (lf 3449251) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 106114751783057) (lf 8486511163792654336024) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510272537) (lf 16577003528) (lf 6510272537) (lf 6510272537)) (node (lf 8389599349) (lf 8117450194722365145136) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546503) (lf 131954482855966) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 9150611968144450551838) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194702) (lf 990895284127760444) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852565098911132447113276) (lf 129757136912476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12953313437) (lf 1144021520621748288) (lf 12953313437) (lf 12953313437)) (node (lf 8523341871) (lf 8265006130714777223212) (lf 8523341871) (lf 8523341871)) (node (lf 1108013067185963174) (lf 6493947543058389352456) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 141304224686305)) (node (node (lf 128104984289447) (lf 109964048859200) (lf 128104984289447) (lf 128104984289447)) (node (lf 876611) (lf 131954818678848) (lf 876611) (lf 876611)) (node (lf 139104127590573) (lf 882782498147827724) (lf 139104127590573) (lf 139104127590573)) (lf 3522875))) (node (node (node (lf 11745239175) (lf 107212585435160) (lf 11745239175) (lf 11745239175)) (node (lf 434227) (lf 7084306414808068325404) (lf 434227) (lf 434227)) (node (lf 14967070875) (lf 12013633548) (lf 14967070875) (lf 14967070875)) (node (lf 16443547861) (lf 1071953475720052784) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404369013426366930962) (lf 1035935127954047016) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 9150368779262130241576) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838161) (lf 1112519962998456388) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345131196) (lf 1071977664975962192) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15101075609) (lf 131955624009812) (lf 15101075609) (lf 15101075609)) (node (lf 70922862567473) (lf 1080981569856520236) (lf 70922862567473) (lf 70922862567473)) (node (lf 132506789404841) (lf 103363220307976) (lf 132506789404841) (lf 132506789404841)) (lf 3383707)) (node (node (lf 1342130966965370924) (lf 138554572406908) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13758931085) (lf 1117010368754810966) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735787) (lf 1062926485121794060) (lf 140203907735787) (lf 140203907735787)) (lf 3162443)))) (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (node (lf 15906349229) (lf 7822194189957278826520) (lf 15906349229) (lf 15906349229)) (node (lf 14430150867) (lf 1080981572540874836) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 882790194729222170) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1728659) (lf 878296495538143256) (lf 1728659) (lf 1728659)) (node (lf 1515687) (lf 1117002669220626460) (lf 1515687) (lf 1515687)) (node (lf 139103053766813) (lf 98416626106394) (lf 139103053766813) (lf 139103053766813)) (node (lf 1121531563521933496) (lf 140750105870396) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914386186381) (lf 131954482987054) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899516968988) (lf 1026930677478359080) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13134604255219359170628) (lf 17181892736) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 9445881521099733975230)) (node (node (lf 15369412777) (lf 1144039662764933220) (lf 15369412777) (lf 15369412777)) (node (lf 565315) (lf 9150620984139798331438) (lf 565315) (lf 565315)) (node (lf 8255283307) (lf 8191345235418162102280) (lf 8255283307) (lf 8255283307)) (lf 3375401))) (node (node (node (lf 10134560903) (lf 3211631) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365801) (lf 963880281621315608) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443416773) (lf 1117024664285020260) (lf 16443416773) (lf 16443416773)) (node (lf 2007219) (lf 1153006175592775706) (lf 2007219) (lf 2007219))) (node (node (lf 116560313417874) (lf 954870333855924252) (lf 116560313417874) (lf 116560313417874)) (node (lf 8120639541) (lf 8264952079822667284510) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 1112510066051481648) (lf 69825498701911) (lf 69825498701911)) (node (lf 9372081034554964132026) (lf 8707854102468317904964) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10671579287) (lf 1144021520219095098) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401697964) (lf 9372080988917983051816) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906676933) (lf 1112511168515915868) (lf 15906676933) (lf 15906676933)) (lf 141304359002361)) (node (node (lf 15503581351) (lf 131952670801960) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276964839618) (lf 1008916280176803898) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1639378441399517228) (lf 8781343810401557757964) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3473717))) (node (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 9298185917435860516888) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120868889) (lf 1112510063367127048) (lf 8120868889) (lf 8120868889)) (node (lf 8389566549) (lf 8781532981377116962864) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 878296496611885096) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9298275992726942973982) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918370892693662) (lf 13153894451) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180221) (lf 129757271130206) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15100797081) (lf 123158725681248) (lf 15100797081) (lf 15100797081)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755045) (lf 8117261021547782684680) (lf 66527500755045) (lf 66527500755045)) (lf 141303956119745)) (node (node (lf 15637815465) (lf 1144019868133081152) (lf 15637815465) (lf 15637815465)) (node (lf 1679555) (lf 1080987068756918336) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167084) (lf 8781532961585907662860) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3350935))) (node (node (node (lf 113261375783046) (lf 107213927612460) (lf 113261375783046) (lf 113261375783046)) (node (lf 1532083) (lf 9150341751067296202780) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 135799081926668) (lf 1810525) (lf 1810525)) (node (lf 991351) (lf 8707863098672456384560) (lf 991351) (lf 991351))) (node (node (lf 981871590655615122) (lf 1134999473396146216) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064504365) (lf 8264952085320225423400) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248821469) (lf 974928) (lf 17248821469) (lf 17248821469)) (node (lf 9445872510601273245884) (lf 1071978764487606352) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1008911880251736216) (lf 131955757334595) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 11806492703664705601584) (lf 9298167914032467279916) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 132506789388457) (lf 882780299124572168) (lf 132506789388457) (lf 132506789388457)) (lf 3178765)) (node (node (lf 3288702989) (lf 1144052853481914492) (lf 3288702989) (lf 3288702989)) (node (lf 1062970472097415308) (lf 1135030264822464608) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735727) (lf 8560280119092047478796) (lf 140203907735727) (lf 140203907735727)) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 9150359763266782461976) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9150593984532266614870) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837160) (lf 8707745992987516633114) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12147957907) (lf 954870333587488792) (lf 12147957907) (lf 12147957907)) (node (lf 1466535) (lf 8412724189696705167388) (lf 1466535) (lf 1466535)) (node (lf 139103322218701) (lf 1112510064575086618) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615675) (lf 122058944790596) (lf 8389615675) (lf 8389615675))) (node (node (lf 1548445) (lf 878307492533633076) (lf 1548445) (lf 1548445)) (node (lf 139100906021045) (lf 1135017068535447592) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241507) (lf 135804584968272) (lf 15638241507) (lf 15638241507)) (lf 70927023841401)) (node (node (lf 125356406538402) (lf 1144040762276560998) (lf 125356406538402) (lf 125356406538402)) (node (lf 1728707) (lf 8264979113515059462196) (lf 1728707) (lf 1728707)) (node (lf 909419) (lf 8560289124092278980616) (lf 909419) (lf 909419)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681343016) (lf 1144024266716463128) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135254830145746) (lf 1144050660901109880) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056419) (lf 8560289133987883630618) (lf 2056419) (lf 2056419))) (node (node (lf 5838675991) (lf 1116999920441557020) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 8412553054010376405022) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664186958) (lf 1062947930162167856) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889492573) (lf 14764703824) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1302679) (lf 963877535526600768) (lf 1302679) (lf 1302679)) (node (lf 9298023808193998979228) (lf 7084360466799689891884) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 108203214782563847118798886) (lf 5682227753418909384712) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304358969585)) (node (node (lf 26940786663433) (lf 109962840899630) (lf 26940786663433) (lf 26940786663433)) (node (lf 127556839309448) (lf 8412724206189379584058) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127639725) (lf 8191147079233580695564) (lf 139104127639725) (lf 139104127639725)) (lf 3408183))) (node (node (node (lf 1206988891270258692) (lf 3473789) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 132503030800529) (lf 6641539521041959993372) (lf 132503030800529) (lf 132503030800529)) (node (lf 6241869851) (lf 1112516660436992008) (lf 6241869851) (lf 6241869851)) (node (lf 7852433461) (lf 127555160834096) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253513) (lf 878304193193394216) (lf 1253513) (lf 1253513)) (node (lf 105016045559963) (lf 7084324435803647606824) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051153) (lf 107764152664132) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224653533) (lf 130857453863016) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537345169) (lf 16107765955) (lf 10537345169) (lf 10537345169)) (node (lf 17114325179) (lf 131954818514988) (lf 17114325179) (lf 17114325179)) (node (lf 1621361843598311524) (lf 9445426594857286320136) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 9482770506747171569856)) (node (node (lf 128105521225897) (lf 136352864796792) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794255) (lf 1117024661869101120) (lf 1794255) (lf 1794255)) (node (lf 9298240007367613317292) (lf 122055186694156) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3522881))) (node (node (node (lf 1187981) (lf 107215269789760) (lf 1187981) (lf 1187981)) (node (lf 11363716799950966136882) (lf 1080958479038251036) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057693) (lf 1044933529236733964) (lf 68725987057693) (lf 68725987057693)) (node (lf 2040055) (lf 107764756545596) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 878307491996762156) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 9371756729744811786280) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369789603) (lf 14899634270) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634747966) (lf 1153049056546455632) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1335331) (lf 1144031966183538774) (lf 1335331) (lf 1335331)) (node (lf 12953575613) (lf 1135039059036438572) (lf 12953575613) (lf 12953575613)) (node (lf 136905372803241) (lf 9127460872) (lf 136905372803241) (lf 136905372803241)) (lf 3293453)) (node (node (lf 7315234829) (lf 8412417942723020161048) (lf 7315234829) (lf 7315234829)) (node (lf 7449862223) (lf 1117018065336205412) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017742) (lf 7231916395095520575514) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3260753)))) (node (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 8412526029114077249560) (lf 11879702695) (lf 11879702695)) (node (lf 6241820755) (lf 1117024664016584800) (lf 6241820755) (lf 6241820755)) (node (lf 1153054011731804336) (lf 127553684439066) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14295670931) (lf 131954482806808) (lf 14295670931) (lf 14295670931)) (node (lf 2023615) (lf 9150620974244193681436) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344076) (lf 1112519960179884058) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599019) (lf 140750642741316) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832607389) (lf 1135014320561684532) (lf 14832607389) (lf 14832607389)) (node (lf 106115557073053) (lf 9298167911833444024360) (lf 106115557073053) (lf 106115557073053)) (node (lf 134706081112293) (lf 135805524607056) (lf 134706081112293) (lf 134706081112293)) (lf 70927023808577)) (node (node (lf 3154452519) (lf 1135043458626453624) (lf 3154452519) (lf 3154452519)) (node (lf 1459212463387459588) (lf 9298023803242437673012) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040943843) (lf 8781713103371979554824) (lf 16040943843) (lf 16040943843)) (lf 3178801))) (node (node (node (lf 1188972293469052932) (lf 3252619) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 106114751783085) (lf 9150539907251877609496) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510272597) (lf 846775145363636232) (lf 6510272597) (lf 6510272597)) (node (lf 1859763) (lf 8191201142220318539824) (lf 1859763) (lf 1859763))) (node (node (lf 10268893319) (lf 878307491057238046) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 8412724190796216795166) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862863) (lf 882808893070671932) (lf 140202833862863) (lf 140202833862863)) (node (lf 68726792364093) (lf 15972810832) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14966579355) (lf 131954280783936) (lf 14966579355) (lf 14966579355)) (node (lf 8523358271) (lf 7084387488397454164012) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777063) (lf 8117197971152999383048) (lf 131407277777063) (lf 131407277777063)) (lf 141304358904001)) (node (node (lf 10920940896786378440712) (lf 1135006071808557108) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 647235) (lf 9150620990736868098106) (lf 647235) (lf 647235)) (node (lf 139104396091597) (lf 103363488743436) (lf 139104396091597) (lf 139104396091597)) (lf 3522871))) (node (node (node (lf 112160656195725) (lf 3408255) (lf 112160656195725) (lf 112160656195725)) (node (lf 8855234388183685070992) (lf 9150296715071022415900) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16846135515) (lf 846775145632071692) (lf 16846135515) (lf 16846135515)) (node (lf 16712114357) (lf 990888681219424304) (lf 16712114357) (lf 16712114357))) (node (node (lf 32437673631771) (lf 954870334661230632) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 7084333443002902364200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329681) (lf 1044942877702815812) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527037) (lf 140753461313646) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15100780689) (lf 139651400097918) (lf 15100780689) (lf 15100780689)) (node (lf 9371810785588751483038) (lf 7896161321232462676012) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136904835916005) (lf 8191147077034557440008) (lf 136904835916005) (lf 136904835916005)) (lf 3252619)) (node (node (lf 3959808045) (lf 131956428898400) (lf 3959808045) (lf 3959808045)) (node (lf 1925339) (lf 1008922878186094676) (lf 1925339) (lf 1925339)) (node (lf 13503584176538450182222) (lf 140746884644876) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3227973))) (node (node (node (lf 1450129) (lf 126456924602470) (lf 1450129) (lf 1450129)) (node (lf 1515701) (lf 7896017197248293535772) (lf 1515701) (lf 1515701)) (node (lf 12839492374438441861148) (lf 1112519959240359948) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2039929) (lf 8781532987974186729532) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 1035935128222482476) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 9297996775047603634216) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 15839158380) (lf 1876069) (lf 1876069)) (node (lf 141304358985951) (lf 9445732885811436437596) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11611218083) (lf 131956429316192) (lf 11611218083) (lf 11611218083)) (node (lf 12953559225) (lf 9372080991117006307372) (lf 12953559225) (lf 12953559225)) (node (lf 9150666052579048063144) (lf 129751499767816) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277083)) (node (node (lf 59927477723149) (lf 8412426949922274918424) (lf 59927477723149) (lf 59927477723149)) (node (lf 184724396580942) (lf 1117019164847833190) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762097385646) (lf 8191147086930162090010) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3195229))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 130304812916909) (lf 8264898033328603856920) (lf 130304812916909) (lf 130304812916909)) (node (lf 22549364817) (lf 1144050658216755320) (lf 22549364817) (lf 22549364817)) (node (lf 141303419363561) (lf 8117414153830718210074) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1204243) (lf 139651064135806) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 954873082634993692) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890977949) (lf 882803943590625306) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315284712) (lf 127555966140476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12684861595) (lf 878307492130979886) (lf 12684861595) (lf 12684861595)) (node (lf 68723570745373) (lf 9150449844055423057960) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280644) (lf 16577839214) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 140203773386943)) (node (node (lf 15369412771) (lf 131956697751652) (lf 15369412771) (lf 15369412771)) (node (lf 17248559289) (lf 1144024268192858158) (lf 17248559289) (lf 17248559289)) (node (lf 1925227) (lf 1062924286098538504) (lf 1925227) (lf 1925227)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 8486340027006813945880) (lf 16040583343) (lf 16040583343)) (node (lf 134705007206597) (lf 9372081019704308629600) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056437) (lf 1044919782925271066) (lf 2056437) (lf 2056437))) (node (node (lf 98966516727954) (lf 878300893853155356) (lf 98966516727954) (lf 98966516727954)) (node (lf 4362543157) (lf 9150341752166807830558) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976408625308) (lf 98418102501424) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816699) (lf 1153029265336959044) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 131954483085370) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 1117024660258488360) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638241477) (lf 999920069864292403) (lf 15638241477) (lf 15638241477)) (lf 70926620958785)) (node (node (lf 11745419427) (lf 131951865495580) (lf 11745419427) (lf 11745419427)) (node (lf 954875284611965122) (lf 9150620987438333214772) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 68726792429613) (lf 693631313797922828) (lf 68726792429613) (lf 68726792429613)) (lf 3375413))) (node (node (node (lf 900803498022609030) (lf 3473785) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 132504104607919) (lf 9150593950447406153752) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120885273) (lf 98415418146824) (lf 8120885273) (lf 8120885273)) (node (lf 8121131109) (lf 8191237171017337569328) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429708439) (lf 1116999920575774750) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 9150620975343705309214) (lf 16711688377) (lf 16711688377)) (node (lf 8265145767599913156766) (lf 1112510066856788028) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768237) (lf 130856648556636) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15100797085) (lf 116561655914580) (lf 15100797085) (lf 15100797085)) (node (lf 8523341855) (lf 1080969475228434476) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365787996326) (lf 6936669400828223897608) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 141304224686273)) (node (node (lf 128104447402121) (lf 131954281414720) (lf 128104447402121) (lf 128104447402121)) (node (lf 876635) (lf 1117002671636545600) (lf 876635) (lf 876635)) (node (lf 130307497500845) (lf 8191237151226128269324) (lf 130307497500845) (lf 130307497500845)) (lf 3178813))) (node (node (node (lf 11745353873) (lf 107212853870620) (lf 11745353873) (lf 11745353873)) (node (lf 483379) (lf 900812294920142876) (lf 483379) (lf 483379)) (node (lf 14698569883) (lf 9396215820) (lf 14698569883) (lf 14698569883)) (node (lf 16443547829) (lf 8191345257408394657840) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008792731) (lf 131954482937896) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026797) (lf 9297942731852075089960) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490653) (lf 1153029268759904324) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345000124) (lf 1153042459476590672) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15101075601) (lf 1117009268907638868) (lf 15101075601) (lf 15101075601)) (node (lf 11806208975238779568176) (lf 9150548925446248644652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 136904835915977) (lf 8117414143935113560072) (lf 136904835915977) (lf 136904835915977)) (lf 3211529)) (node (node (lf 1342130966965354530) (lf 139654084034686) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15906611405) (lf 1144031966519083094) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735783) (lf 1071933684510752780) (lf 140203907735783) (lf 140203907735783)) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 15906218125) (lf 7895981166252251250712) (lf 15906218125) (lf 15906218125)) (node (lf 14698586323) (lf 9150548947436481200212) (lf 14698586323) (lf 14698586323)) (node (lf 132507057856689) (lf 8117450182627737239578) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403111059) (lf 878304192119652376) (lf 10403111059) (lf 10403111059)) (node (lf 1515671) (lf 1135017067730141212) (lf 1515671) (lf 1515671)) (node (lf 123709890928845) (lf 135800021450778) (lf 123709890928845) (lf 123709890928845)) (node (lf 1153058410315186360) (lf 8560280145480326545468) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506572230797) (lf 1116999921649516590) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187765) (lf 1035937876733116456) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134604257418583777348) (lf 120958292295760) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 9445881518900173848766)) (node (node (lf 15369412781) (lf 131956831969382) (lf 15369412781) (lf 15369412781)) (node (lf 680003) (lf 9298194936729743179822) (lf 680003) (lf 680003)) (node (lf 893035) (lf 8560280116893024223240) (lf 893035) (lf 893035)) (lf 3424553))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 1008916277895102488) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364932) (lf 1117024664419237990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056439) (lf 8191345245313766752282) (lf 2056439) (lf 2056439))) (node (node (lf 116560313417880) (lf 963877533110681628) (lf 116560313417880) (lf 116560313417880)) (node (lf 4362543145) (lf 8412526032412612132894) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 999897535378866224) (lf 53332690001951) (lf 53332690001951)) (node (lf 2072701) (lf 8707863109667572662340) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 109964048228416) (lf 1302683) (lf 1302683)) (node (lf 9298023808194401697948) (lf 900815594528817196) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16443547845) (lf 1071977669606621276) (lf 16443547845) (lf 16443547845)) (lf 141304359002353)) (node (node (lf 15503515783) (lf 837764098355052588) (lf 15503515783) (lf 15503515783)) (node (lf 128106595131529) (lf 131954818629690) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788191944845590572) (lf 7231916387398939181068) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506485))) (node (node (node (lf 147336437276676) (lf 3375485) (lf 147336437276676) (lf 147336437276676)) (node (lf 132504104607917) (lf 9150620972045170425880) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967193) (lf 999897532694511624) (lf 8120967193) (lf 8120967193)) (node (lf 8389566517) (lf 11811815472) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261038683667218440) (lf 810740296400142376) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1531963) (lf 6420241649148895789096) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 13154803780) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067049149) (lf 130856782774366) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12953313425) (lf 125357748936804) (lf 12953313425) (lf 12953313425)) (node (lf 17114341567) (lf 1008916279237279788) (lf 17114341567) (lf 17114341567)) (node (lf 57731273498665) (lf 8191047997842755108872) (lf 57731273498665) (lf 57731273498665)) (lf 141303419248833)) (node (node (lf 12416524425) (lf 125357748519012) (lf 12416524425) (lf 12416524425)) (node (lf 1794253) (lf 9150593972437638709312) (lf 1794253) (lf 1794253)) (node (lf 8855504637150434525356) (lf 9445615748240659480588) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375425))) (node (node (node (lf 113261375897744) (lf 107214061830190) (lf 113261375897744) (lf 113261375897744)) (node (lf 1466531) (lf 9297915703657241051164) (lf 1466531) (lf 1466531)) (node (lf 53332555816989) (lf 990890333708189708) (lf 53332555816989) (lf 53332555816989)) (node (lf 1040503) (lf 8781650074967428808752) (lf 1040503) (lf 1040503))) (node (node (lf 981886983952629915) (lf 1135014319756378152) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064504349) (lf 8486313014205142695976) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589668572) (lf 2023504) (lf 140752589668572) (lf 140752589668572)) (node (lf 2089087) (lf 1153043558988234832) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880251736208) (lf 131955758227542) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 11806492703664705568816) (lf 9371954890327439704108) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 136904835899593) (lf 8191237149027105013768) (lf 136904835899593) (lf 136904835899593)) (lf 3195149)) (node (node (lf 7315267629) (lf 5829873772398985314328) (lf 7315267629) (lf 7315267629)) (node (lf 1695823) (lf 1144037464077221984) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 8781641047976964751372) (lf 140203773485231) (lf 140203773485231)) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 6862972505321892069400) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1080990368768245846) (lf 14698569875) (lf 14698569875)) (node (lf 9445818464107210014896) (lf 10335420442) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14295441555) (lf 1008913529116033048) (lf 14295441555) (lf 14295441555)) (node (lf 1466519) (lf 8486511165991677591580) (lf 1466519) (lf 1466519)) (node (lf 139103322218653) (lf 999897533902471194) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833435) (lf 127556503011396) (lf 8523833435) (lf 8523833435))) (node (node (lf 1810589) (lf 109964250480692) (lf 1810589) (lf 1810589)) (node (lf 139100906021037) (lf 1144024267790204968) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307497681093) (lf 127555362160720) (lf 130307497681093) (lf 130307497681093)) (lf 70927023841377)) (node (node (lf 125356406571170) (lf 136355549569144) (lf 125356406571170) (lf 125356406571170)) (node (lf 1859779) (lf 9150422829054728552500) (lf 1859779) (lf 1859779)) (node (lf 16040960235) (lf 8707863076682223829000) (lf 16040960235) (lf 16040960235)) (lf 3195179))) (node (node (node (lf 1188963496369373188) (lf 3391859) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369121227842879528) (lf 7896161310237346398232) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108007568553951382) (lf 1144052859924365436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056403) (lf 8781650062872800903194) (lf 2056403) (lf 2056403))) (node (node (lf 2080563219) (lf 1135014318951071772) (lf 2080563219) (lf 2080563219)) (node (lf 8120639529) (lf 9150422816960100646942) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862875) (lf 1112518862144634928) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889492541) (lf 14898937936) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1564831) (lf 1008913531800387648) (lf 1564831) (lf 1564831)) (node (lf 4362592315) (lf 900818893063749676) (lf 4362592315) (lf 4362592315)) (node (lf 13208400238713586335782) (lf 6936606350433440595976) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 141304358969569)) (node (node (lf 57727649128457) (lf 837768496401563700) (lf 57727649128457) (lf 57727649128457)) (node (lf 127556839309448) (lf 8486511182484352008250) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104396091621) (lf 8707655913298387664908) (lf 139104396091621) (lf 139104396091621)) (lf 3424567))) (node (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607889) (lf 6862900449926877265948) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087579) (lf 1112519958971924488) (lf 6376087579) (lf 6376087579)) (node (lf 16980582645) (lf 129754184122416) (lf 16980582645) (lf 16980582645))) (node (node (lf 1515673) (lf 864783491928686632) (lf 1515673) (lf 1515673)) (node (lf 138001394393243) (lf 900814494748737576) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329693) (lf 135802840023108) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653501) (lf 140753058660456) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12953297049) (lf 136352865214584) (lf 12953297049) (lf 12953297049)) (node (lf 12819226783) (lf 1117002670294368300) (lf 12819226783) (lf 12819226783)) (node (lf 1621361843598311464) (lf 96766150443016) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 9482770506746634698944)) (node (node (lf 128104984289417) (lf 138551888052348) (lf 128104984289417) (lf 128104984289417)) (node (lf 1925327) (lf 1135039060378615872) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 127552744914956) (lf 1957999) (lf 1957999)) (lf 3547567))) (node (node (node (lf 11879456909) (lf 13422952515) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460663054386) (lf 9150359765465805717532) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 68725718556701) (lf 1062947927746248716) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 8117450201319434911804) (lf 2089207) (lf 2089207))) (node (node (lf 33537051025421) (lf 109964250415148) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 7084387486198430908456) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772475619) (lf 16577708126) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634616894) (lf 1071986461069115472) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 319523) (lf 1026943873429831776) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 1144046258291195948) (lf 12953575601) (lf 12953575601)) (node (lf 132506789159081) (lf 120955406614536) (lf 132506789159081) (lf 132506789159081)) (lf 3326221)) (node (node (lf 33538393350157) (lf 8486204919017992585240) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040845519) (lf 1135032463845720164) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 96767358402586) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3293521)))) (node (node (node (node (lf 1597603) (lf 3178861) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 8486313005409049673752) (lf 12819243183) (lf 12819243183)) (node (lf 6241820741) (lf 1135039062526099552) (lf 6241820741) (lf 6241820741)) (node (lf 1153054011597586608) (lf 129752707727386) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12147990681) (lf 1116999920173121560) (lf 12147990681) (lf 12147990681)) (node (lf 1368215) (lf 9298194926834138529820) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 882803945067020336) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980599003) (lf 990899676335702084) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861581) (lf 1144021519816441908) (lf 12684861581) (lf 12684861581)) (node (lf 139101174472877) (lf 1080989266169593896) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307766132933) (lf 130853897093200) (lf 130307766132933) (lf 130307766132933)) (lf 70927023611969)) (node (node (lf 6912548903) (lf 1144050657881211000) (lf 6912548903) (lf 6912548903)) (node (lf 1459221259480481796) (lf 131954818580532) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846282987) (lf 6493947545257412608012) (lf 16846282987) (lf 16846282987)) (lf 3211569))) (node (node (node (lf 110511187435657) (lf 3375481) (lf 110511187435657) (lf 110511187435657)) (node (lf 132503030849709) (lf 8265105198911463276568) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120885333) (lf 1112492471180820488) (lf 8120885333) (lf 8120885333)) (node (lf 1728691) (lf 8707709976285125509168) (lf 1728691) (lf 1728691))) (node (node (lf 14429659287) (lf 109964250300446) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 8486511167091189219358) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862815) (lf 1112496872717058108) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419804) (lf 17180917840) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14966579351) (lf 131954483134528) (lf 14966579351) (lf 14966579351)) (node (lf 4228341791) (lf 900822191598682156) (lf 4228341791) (lf 4228341791)) (node (lf 131407143526567) (lf 8190984947447971807240) (lf 131407143526567) (lf 131407143526567)) (lf 141304224751857)) (node (node (lf 11879653543) (lf 864793392700719162) (lf 11879653543) (lf 11879653543)) (node (lf 745551) (lf 1117024661466447930) (lf 745551) (lf 745551)) (node (lf 139104396091565) (lf 8560136003903971360780) (lf 139104396091565) (lf 139104396091565)) (lf 3359035))) (node (node (node (lf 112161729937549) (lf 3441023) (lf 112161729937549) (lf 112161729937549)) (node (lf 8855301943827497320592) (lf 9297870667660967264284) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853147) (lf 882803942651101196) (lf 14832853147) (lf 14832853147)) (node (lf 16980549861) (lf 999895880608383024) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738724379) (lf 963877533915988008) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126003273486450842) (lf 8264925063722461151272) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510321745) (lf 1112516664463523908) (lf 6510321745) (lf 6510321745)) (node (lf 139104664395965) (lf 999920069864292432) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15101075613) (lf 963886881576763476) (lf 15101075613) (lf 15101075613)) (node (lf 1581121) (lf 8265096202707324796972) (lf 1581121) (lf 1581121)) (node (lf 128108608659625) (lf 8707655911099364409352) (lf 128108608659625) (lf 128108608659625)) (lf 3318163)) (node (node (lf 7181033507) (lf 1117015862554853472) (lf 7181033507) (lf 7181033507)) (node (lf 1053962173398220994) (lf 1144030867007455316) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13503516619794991923246) (lf 990868890010124300) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3260741))) (node (node (node (lf 9731940489) (lf 16107307075) (lf 9731940489) (lf 9731940489)) (node (lf 1548469) (lf 8264952078723155656732) (lf 1548469) (lf 1548469)) (node (lf 12839492372788973043740) (lf 1153019920293822476) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658034793) (lf 9445615774628938547260) (lf 8658034793) (lf 8658034793))) (node (node (lf 1279072875734867994) (lf 131954482970668) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 68723839311917) (lf 9371783751342576058408) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930162520133) (lf 16577822828) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358887647) (lf 8781695135152958406748) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12148088995) (lf 1117015865977405536) (lf 12148088995) (lf 12148088995)) (node (lf 12953559217) (lf 8486313017503677579310) (lf 12953559217) (lf 12953559217)) (node (lf 8855486620552901755048) (lf 130851011411976) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293467)) (node (node (lf 12685025453) (lf 8486213926217247342616) (lf 12685025453) (lf 12685025453)) (node (lf 184724396580942) (lf 1144040762612105318) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372022478413690945710) (lf 8707655920994969059354) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3277149))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 130304007577741) (lf 8486258962213521129496) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 1144052857240010876) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 8560136011600552755226) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237139) (lf 878287699444989976) (lf 1237139) (lf 1237139)) (node (lf 1515699) (lf 963880281889751068) (lf 1515699) (lf 1515699)) (node (lf 139103053766869) (lf 882790197346467866) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445854497302812360888) (lf 129754989428796) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14832345243) (lf 109964250431534) (lf 14832345243) (lf 14832345243)) (node (lf 95507501207548606221221916) (lf 9298023796645367906344) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13134604257418583777378) (lf 17181335680) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 9445881521099734106334)) (node (node (lf 12148121769) (lf 1117018065000661092) (lf 12148121769) (lf 12148121769)) (node (lf 17248559281) (lf 8486511175887282241582) (lf 17248559281) (lf 17248559281)) (node (lf 7449976939) (lf 1071931485487497224) (lf 7449976939) (lf 7449976939)) (lf 3440927))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 1071961176731410598) (lf 9150422813661565763608) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832804037) (lf 1080990369707769956) (lf 14832804037) (lf 14832804037)) (node (lf 2007267) (lf 1062934181703188506) (lf 2007267) (lf 2007267))) (node (node (lf 116558702772370) (lf 878307490923020316) (lf 116558702772370) (lf 116558702772370)) (node (lf 3825639465) (lf 9297915704756752678942) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 135801497845808) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 8191345268403510935620) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777399830) (lf 1116999922454822970) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100905906333) (lf 9298275998224501112872) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079493) (lf 999920075568562268) (lf 134706081079493) (lf 134706081079493)) (lf 14167680482238421467200)) (node (node (lf 15503515811) (lf 109961767157790) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878649893058) (lf 8265006138411358617658) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1639378441399517284) (lf 8191048000041778364428) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3391797))) (node (node (node (lf 900812294115631238) (lf 3539321) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 106114751766697) (lf 8486529178191163850776) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967253) (lf 135798813491208) (lf 8120967253) (lf 8120967253)) (node (lf 8121131061) (lf 8560172052492199690288) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642887) (lf 1135014319085289502) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 9298194927933650157598) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194654) (lf 1071960077420576828) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768189) (lf 140752253354076) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10671562897) (lf 117661167542358) (lf 10671562897) (lf 10671562897)) (node (lf 12953575611) (lf 9150449846254446313516) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720846502) (lf 84671522357256) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 141303956250849)) (node (node (lf 12416589993) (lf 1116998270368809024) (lf 12416589993) (lf 12416589993)) (node (lf 1486246157188972610) (lf 1135017070146060352) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127393965) (lf 8560172032700990390284) (lf 139104127393965) (lf 139104127393965)) (lf 3277117))) (node (node (node (lf 95668115996806) (lf 107212988088350) (lf 95668115996806) (lf 95668115996806)) (node (lf 417827) (lf 8264898035527627112476) (lf 417827) (lf 417827)) (node (lf 16846119067) (lf 16577036300) (lf 16846119067) (lf 16846119067)) (node (lf 16443416757) (lf 8707854091473201627184) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073901723) (lf 1116985074618228776) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026781) (lf 6862999535715749363752) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101321437) (lf 655411) (lf 15101321437) (lf 15101321437)) (node (lf 9445872513899808129212) (lf 1044957166320730192) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 864778000343957648) (lf 1135023667417153620) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 96718788228421268288241712) (lf 1080987067414741036) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136905372803301) (lf 8781496930589865377800) (lf 136905372803301) (lf 136905372803301)) (lf 3227913)) (node (node (lf 1417261) (lf 1135043455203901560) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 131956429357152) (lf 14832738445) (lf 14832738445)) (node (lf 132507192058031) (lf 1152998479011381260) (lf 132507192058031) (lf 132507192058031)) (lf 3260747)))) (node (node (node (node (lf 548883) (lf 3539301) (lf 548883) (lf 548883)) (node (lf 130304812884109) (lf 8264916047727113371672) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916691) (lf 9150593983432754987092) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347121) (lf 8191237158922709663770) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161207443) (lf 878307490654584856) (lf 14161207443) (lf 14161207443)) (node (lf 2023609) (lf 1144024266984898588) (lf 2023609) (lf 2023609)) (node (lf 139103322218709) (lf 990890334647713818) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 13153992772) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 1135014320159031342) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187757) (lf 131954818482216) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307766132963) (lf 135804450734160) (lf 130307766132963) (lf 130307766132963)) (lf 9408965512754617893054)) (node (node (lf 98967590600866) (lf 1117019164512288870) (lf 98967590600866) (lf 98967590600866)) (node (lf 811075) (lf 7084387492795500675124) (lf 811075) (lf 811075)) (node (lf 7449960547) (lf 8707854069482969071624) (lf 7449960547) (lf 7449960547)) (lf 3457321))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (node (lf 35737416622121) (lf 131954818351128) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 9298276032309361573990) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 8560280126788628873242) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 9150395795362336374814) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 1112511165563125808) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889607277) (lf 8781650085962545086532) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 12819095707) (lf 109964250579008) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808194401632412) (lf 1080959579623637036) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9003074085041039229124) (lf 1153043562411065438) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 141304359002337)) (node (node (lf 8486285992611741450374) (lf 109962706681900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15570903236) (lf 1117002671233892410) (lf 15570903236) (lf 15570903236)) (node (lf 1639378441399468076) (lf 96766418878476) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3522869))) (node (node (node (lf 147337511018500) (lf 3391869) (lf 147337511018500) (lf 147337511018500)) (node (lf 132503030833297) (lf 9298194924635115274264) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 1112511162878771208) (lf 1794139) (lf 1794139)) (node (lf 7852564565) (lf 120958090969136) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253527) (lf 878300894658461736) (lf 1253527) (lf 1253527)) (node (lf 4094124059) (lf 6641602578033813061672) (lf 4094124059) (lf 4094124059)) (node (lf 1843297) (lf 13154312260) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 140752387571806) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15100797073) (lf 126457260564582) (lf 15100797073) (lf 15100797073)) (node (lf 12819325103) (lf 1026930677746794540) (lf 12819325103) (lf 12819325103)) (node (lf 66527500754985) (lf 8707556831907562078216) (lf 66527500754985) (lf 66527500754985)) (lf 9482770506747171700960)) (node (node (lf 15637881001) (lf 126457260146790) (lf 15637881001) (lf 15637881001)) (node (lf 1925325) (lf 9298167925027583557696) (lf 1925325) (lf 1925325)) (node (lf 9298240007368015970476) (lf 9395896332) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408193))) (node (node (node (lf 113261375897734) (lf 107214464483380) (lf 113261375897734) (lf 113261375897734)) (node (lf 1466515) (lf 900814493943431196) (lf 1466515) (lf 1466515)) (node (lf 68725718605853) (lf 1112510063635562508) (lf 68725718605853) (lf 68725718605853)) (node (lf 974951) (lf 8781713125362212110384) (lf 974951) (lf 974951))) (node (node (lf 981886983818403986) (lf 1144021519011135528) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570860085) (lf 9150395800859894513704) (lf 68723570860085) (lf 68723570860085)) (node (lf 6913040483) (lf 14765416540) (lf 6913040483) (lf 6913040483)) (node (lf 70927023726687) (lf 1062977062656868432) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1008911880251703440) (lf 1117010368419266646) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 11806492703664571351088) (lf 9150620983040286703660) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 136904835899561) (lf 8781532959386884407304) (lf 136904835899561) (lf 136904835899561)) (lf 3244301)) (node (node (lf 4094009357) (lf 6198808653873847435288) (lf 4094009357) (lf 4094009357)) (node (lf 6376005711) (lf 1035953272043389028) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 8781650055176219508748) (lf 140203773452463) (lf 140203773452463)) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 6862999526919656341528) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 1135039061855010902) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1085498367919587504) (lf 120956614574106) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12147990675) (lf 1035935126880305176) (lf 12147990675) (lf 12147990675)) (node (lf 1564839) (lf 9371954881531346681884) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 1112511164086730778) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833403) (lf 129755526299716) (lf 8523833403) (lf 8523833403))) (node (node (lf 12684861581) (lf 131954483036212) (lf 12684861581) (lf 12684861581)) (node (lf 106115557138605) (lf 8486511172588747358248) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676963) (lf 135805256138832) (lf 15906676963) (lf 15906676963)) (lf 70927023841345)) (node (node (lf 125356406571176) (lf 138554572824700) (lf 125356406571176) (lf 125356406571176)) (node (lf 1613893) (lf 9297996781644673400884) (lf 1613893) (lf 1613893)) (node (lf 15906726115) (lf 8781650052977196253192) (lf 15906726115) (lf 15906726115)) (lf 3309867))) (node (node (node (lf 1188972292462395396) (lf 3473779) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1369129474381430828) (lf 8265096191712208519192) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135254360342678) (lf 806221308240166920) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056371) (lf 7231970450385677025328) (lf 2056371) (lf 2056371))) (node (node (lf 5838725143) (lf 1144021518205829148) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 131954818400286) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862871) (lf 1071955129416925232) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889361469) (lf 15570108496) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1826975) (lf 1026927930309902400) (lf 1826975) (lf 1826975)) (node (lf 4362592303) (lf 8264952087519248678956) (lf 4362592303) (lf 4362592303)) (node (lf 13208400242012188368934) (lf 76974940848136) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 141304358969537)) (node (node (lf 10920724719606218145800) (lf 864790094165835828) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15570903176) (lf 9298167921729048674362) (lf 15570903176) (lf 15570903176)) (node (lf 132507057823949) (lf 8781442889593360089100) (lf 132507057823949) (lf 132507057823949)) (lf 3473719))) (node (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 7084346957107568115856) (lf 8264852999531353325596) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967087323) (lf 1112473779751305228) (lf 14967087323) (lf 14967087323)) (node (lf 16712114405) (lf 130853695766576) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393353) (lf 878307491728326696) (lf 12416393353) (lf 12416393353)) (node (lf 855787295844221082) (lf 6641611585233067819048) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338129) (lf 990899682174271556) (lf 6510338129) (lf 6510338129)) (node (lf 141304224522429) (lf 130857722298476) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15100780697) (lf 138551887888451) (lf 15100780697) (lf 15100780697)) (node (lf 17114325167) (lf 1135017068803883052) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843598295080) (lf 792708306576998408) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 9482770504547611443392)) (node (node (lf 128105521160329) (lf 139651399680126) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794243) (lf 1144046259633373248) (lf 1794243) (lf 1794243)) (node (lf 69826438324327) (lf 129751768203276) (lf 69826438324327) (lf 69826438324327)) (lf 3178821))) (node (node (node (lf 1187977) (lf 13423370384) (lf 1187977) (lf 1187977)) (node (lf 12685090997) (lf 900815593455075356) (lf 12685090997) (lf 12685090997)) (node (lf 12839492374438441861204) (lf 1112518859728715788) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023655) (lf 8560172059089269456956) (lf 2023655) (lf 2023655))) (node (node (lf 51129237069837) (lf 1008913530458210348) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977645) (lf 8264979106917989695528) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504007331) (lf 15570722920) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711701987074490430) (lf 8560289170271767347292) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1368227) (lf 1035951072684589152) (lf 1368227) (lf 1368227)) (node (lf 17248559295) (lf 9298276000423524368428) (lf 17248559295) (lf 17248559295)) (node (lf 136904835670185) (lf 122054918258696) (lf 136904835670185) (lf 136904835670185)) (lf 3490073)) (node (node (lf 59927477755949) (lf 6198817661073102192664) (lf 59927477755949) (lf 59927477755949)) (node (lf 1827023) (lf 1144039663100477540) (lf 1827023) (lf 1827023)) (node (lf 8855513644349823500462) (lf 792718202181648410) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342673)))) (node (node (node (node (lf 106663500726406) (lf 3195245) (lf 106663500726406) (lf 106663500726406)) (node (lf 131404458762415) (lf 7896044216647034552344) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330785989) (lf 1144046261780856928) (lf 121510330785989) (lf 121510330785989)) (node (lf 958563) (lf 130852219371546) (lf 958563) (lf 958563))) (node (node (lf 14295474329) (lf 1135014318682636312) (lf 14295474329) (lf 14295474329)) (node (lf 2023591) (lf 1117024659453181980) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344028) (lf 1112496871911751728) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980598971) (lf 999906875724660804) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345229) (lf 878307492936286266) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472861) (lf 9298185926231953539112) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906709733) (lf 135805658841168) (lf 15906709733) (lf 15906709733)) (lf 70926889590881)) (node (node (lf 6912598055) (lf 1144052856904466556) (lf 6912598055) (lf 6912598055)) (node (lf 117111747322053) (lf 1135017069340753972) (lf 117111747322053) (lf 117111747322053)) (node (lf 1126030764565946594) (lf 6936669403027247153164) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3244337))) (node (node (node (lf 110512261177481) (lf 3408249) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751783081) (lf 9150548914451132366872) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167513) (lf 882803942382665736) (lf 5839167513) (lf 5839167513)) (node (lf 9224480056518695862450) (lf 107763951239216) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546515) (lf 1008913529518686238) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 9150593953745941037086) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612375) (lf 12617932860) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658419772) (lf 122060555403356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14966841503) (lf 1116999922857476160) (lf 14966841503) (lf 14966841503)) (node (lf 8523341883) (lf 9297996777246626889772) (lf 8523341883) (lf 8523341883)) (node (lf 1108016365787996386) (lf 8707493781512778776584) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 141304224751841)) (node (node (lf 11342766217) (lf 109963646206010) (lf 11342766217) (lf 11342766217)) (node (lf 876623) (lf 1008916280579457088) (lf 876623) (lf 876623)) (node (lf 132507057627309) (lf 8781496932788888633356) (lf 132507057627309) (lf 132507057627309)) (lf 3440955))) (node (node (node (lf 918828892453732493) (lf 3539327) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8855301943827497287824) (lf 6641584557038233780252) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967070931) (lf 1112496869495832588) (lf 14967070931) (lf 14967070931)) (node (lf 16980549845) (lf 1044931877553176624) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404368998033204142098) (lf 1008913530189774888) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 8412499016312405999656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838173) (lf 1062957276212330564) (lf 8657838173) (lf 8657838173)) (node (lf 139104127525053) (lf 1044956066809086032) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12953264273) (lf 1008922877850550356) (lf 12953264273) (lf 12953264273)) (node (lf 35738356260913) (lf 1080980470344876076) (lf 35738356260913) (lf 35738356260913)) (node (lf 136905372803303) (lf 8781442887394336833544) (lf 136905372803303) (lf 136905372803303)) (lf 3514795)) (node (node (lf 1342104577880981538) (lf 1135033559599251558) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14832738501) (lf 1008923977697722454) (lf 14832738501) (lf 14832738501)) (node (lf 13503584176538449985582) (lf 999876089399083020) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293509))) (node (node (node (lf 97316510998665) (lf 16107724944) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443220149) (lf 8486313007608072929308) (lf 16443220149) (lf 16443220149)) (node (lf 12839492374438441811996) (lf 806241100657721370) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 113643749955258445950943288) (lf 12617121852) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1279072875734867980) (lf 1116999921515298860) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 68723839311901) (lf 900825489865179176) (lf 68723839311901) (lf 68723839311901)) (node (lf 64328745951333) (lf 15972810803) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358887615) (lf 9445777922907221852254) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15369314467) (lf 1135030264486920288) (lf 15369314467) (lf 15369314467)) (node (lf 141300197728433) (lf 8264979110216524578862) (lf 141300197728433) (lf 141300197728433)) (node (lf 9150634525732254580904) (lf 140746616209416) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326235)) (node (node (lf 11879686285) (lf 9297870665461944008728) (lf 11879686285) (lf 11879686285)) (node (lf 22549241934) (lf 136355549610104) (lf 22549241934) (lf 22549241934)) (node (lf 132507192107241) (lf 8781442897289941483546) (lf 132507192107241) (lf 132507192107241)) (lf 3293533))))))
set_option maxRecDepth 524288 in
private def p29571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a1a830c4e707ce046422b84c9093a1284381865f0dc5417e014807100d141761c883e30a4a0e9a82dc0891ef541361df904d0b56207c42590598fde415282bc02120754136743836320ae411476184e12099415e743822907da375c820884b0f3a08dc11c8213036201bc0098015005235ec010804f0ee620143e4905701e603ec07a8ec31ef6387282bc30b04e208440c7505589c61012820c3ed2082414e014807700d1413674383ef1d96413407980f91c3a4146044904f88c603aa826c3bd08f61ff441687f30809412e02890498eea1f2c3fb8404a08f3a2c37e8e88a0870efc76590431d0541161f380731ea9410e0fb85aaa0831db440f83bf0b5635ec6eb903f8042013a81ed0150fe940ee1df901ca07319e433a84cca06f0eec26784a1093e404c20c8fcea06b0f341e490338cf219d42615031827e0d5c0374541852618ec2a0502f8b7e16ec199502d80f60884035501389ba404c81684e31d3540b680983df09c63b1a80dc021006d404e80d902d09ba0f7c1f884cf079a0f248098ec4a05b406c1f884cf079a0f248098e988ef720b43bd47af846e0ba40f140b581c2038c05a87af025140ae4248779059e0382368c6fd09911b1e36386d10c7d3f6e40e8825109220143bc87731fb54076810804ea037407480d502983fa095a813c6bb03f603ec2d58f1700a11ffe26587fe86ef0ddc1c282a0a04b0f2c811c26f04da007a810cf170b55407e8058f0aa03b0f7c1f784dd1d7d3d0e01081b51e85406e1f78e92a0331ab42d550178eb217ac3a95015900a1e8a809c6fd026e1322808c1370989403e3fb880107fa0ef423c4efb89b2403c26b84dd1df5403e26c8ee509a23bb226cc4d909c6137c76e500d87be109c1d2500b826604d41505009833a3c0a265c8051049131e26583d3098d178e2f485e307b9401e06084349f2319d41a98f908e1719d43855005862a1a7c37150038592076216bc26b05ad400627384a09fff013c7fec7750f961fdc1ff47eb8fd60f1a7fdc27d06593fe63ec87ee9fef00947fac04f1fe70ff47f8c7750f961fda7f7c2bf01490b5e1a882d68f7b0d341c446898ce61a22168c2650d260cf406d82d10f031ef442c878101f93d2e3398f4a9fdb013c3b780370ecf20ec3b3468d8ce60b142b8868c9f6319cc34648579f62215a7f5c84b103d3ca63398f289f273e4c1394fe985963ca27f3c5731fb93f9613280db05a13f8e13282d09fc31f347efc85910ad3f7633982c90d0d3f6e026800301bd1f6642587d89fb33d7c1ce4fd787163f3e0128fcf00993d2e2bb8f4a9fab03147e9c40b086d3f461c5804f1f9f0e6c7e6c7750f961f82401c80310921fb23d4c8430f513f2e42c87bc9f3b15ac7ce4fc98ac63f0a7e3c66101553f1615d81d89f87068c2a14fc18a1e18fa3bbc67305921dda7dfc6730ade1a1a7dec6730eed3d46132833d01b619ac15b80b11ea13eee32e85b50dc13ee631a86e49f6f0d5c2fb4fa38cba3e8a7dac2c1069a09441c44f51824e1ebe1428f510f0d1d863b087ae84e7098c1394fb38cea1a643834fb190b220f23c7c8310f1d3ebe13586a505bd3eb63e88841908621027d5c65d0dc93ea62b4861c9f3309ac7cc4fa78d321b8a7d2c5c303253e8e2da86e29f431e9c41f4f9f849e18727cec65d0b6a14bc31986e09f37198437247d38ec21f4a7ccc34705ad205e41888169f2f19cc32b8f9505161a1a419c6730cb60afc34347638ec620cc3114f9589e2150a7c9c7cf0f4f21443d34f918d4a1c2a7c7cf2304e91ec63b187b105093e363e8878d90861e32408c85910213e2e0d585e70a891dde32a86868ebf1d7c3bb4f0f84d63c3a7c4c26b0cea1a9431f4f0f8d4a3c3a7c3c31703253e160f98f838b1a16aa7c0c6990e113dfe509844714153df60bb81ae9ef7117407546eb825e04ac077826b05b218b415046e78dd618943734f7994c62ba41768af49eef19cc32b8a3a9eeb09ac16b4f6f8ce63dba7b9c65f0dd128f63398a3c9ee319dc0d384f70a813dbe16486590d153db65e98c310e2e30ca7b5c115084e12727b4c08901d53d9e331852e96db2d0c38d8b6c9ecb0b1c0ec481b8222016a3aec75d10353d8e10683e900b93d8679d8f3d1ebf20847aec83b0fb53d6e16081d91eb30a5c1c44f5787ce3d5608f805a9ea70b143464f5190861ed27a7c6731e953d361f1805c9e970b243464f498c4a18d42164a4583fe017251fc1a30a8928ee164868a946f28dc51d8a3f087629127a3c2cb0d1928f6165868a946f28d451e843d146d28d6220844714693d1632b86849e87013c11a8f418eda212c3ce4f3f90921e4a79ec38b0a02008c1ce475b809e1dbc3ad87db07393cee28085a89e731dc479bc82d0ff93cd63ae87969e6716541ee4f3181a60292797c45f0c7d1e5642587949e5b118c1ee4f2b8b26085c0f04f298caa1a22793c85110693c962c685a89e470a143d288590f613c860e480469e3f1e4c424876a9e3b07440234f1386b21a647894f1b877e0782068c0d105413c6642487789e2f209440287729e2b11c432586c09e2719d425e872f0e153c4633b81a305413c3e1a982de9e1b0d4c35282da9e170fe4037417f82fe007a784c3e3074d3c1e33a85ef185b06ac2a34b25985a153459241c383a6070c1504f05854a0b8c1b34f0389de14ca0bdc17b003d) (ReplayFast.packedGroup 6 0x1ebe0388f568f2f05a41ee44378cf23f4a0b4c59d0b3618fa05ac05507da0efc4ef80b502d20d7c1f883ef086e0eec84087af026e1bf43bc905307b6118c83f8021009e1dcc3b6880510961e5c3b287c7204e20ec70e47c787da385c835806f0bf2009c30290891d811ebe1df90828ef304dc36843bb8d6a1adc761435f9d721aec75941699bae1aec6e840b593be015405a877921260eec75c8dcf0d6a3af427586ad02d20f6c1af8e8f022a109c25243bb8d5a0eec1f78dd31d961ad476784eb02d2117483a8115094a10642138fcf1d2505a635681688ef31ab422b84e702d3045425040b593be01541e683cf07be02d484981691d72373c74786b51d7a13ac1afc6b51d7a00946748ced0d5a0fb41df804f0ee6201441287a30f2e3cec75b860506be17e42fb86ff0a760d84146802f203d0d861bb82a10d061d621afc3bf04261eba0b4c9df00aa1ab41f78dd31d963a4c35a8025009e3b3c3ba87cb0fc213ac1dd839b0832045424f40b593be01540b48eb91b9e1ad475e835f07be3a3c0128ce909ce40d425383ed026e414c034806d1ae600c40178213009e0ddc3b9876b02da201442480f30f461de405a435f8d6a3af41ef8e8f004a013c3b9876b100a21243d18779094e0fb409b807720ca35cc75d8217046e0bfc05acceb19ce11ac1de8237046a0d84174835f036602d470a810720e105a627383cd13be08a41f683f11a0605a476b813700da13242f587c682d3015435a8d0307e2139c81a83cd07da04dc829806900da13242629037006200bc1ab8cff01e60c2c0b44d0387e20f7c4ef822907da0eec8338dd71dae3a5c09b802520ca013c76c87730eea0d8c40287cb0f461f8411b8239073a084c0d884fb1a05419e02a86b507e2139c81a84a7079a277c35683ed026e01dc2629067206e008467f804f01e60bfc3b9849f100a102c3d1823704261bdc03750379bb61b446ec4cff87da0fc425380550d6a04dc83389df04520efc0288773100a20943d185a909f633fc11b8239042606c4681c06f002a40da67fc3bf13be01443b98805104a16a427d876d10961d943b588490ef21dd43e587f707da139c1e6813700aa1ad481a84a707be1ab4114836105d20d7c681806f002a009c018802f19fe41948428d071d360a8479d8ed5039e40de108819099ff008467f81b3006d340e0288773100a1e5c1df821303c533fe1f883cd077a33fc68180b51c3e10140839036a12f06c40c95095832609ec1505093a1223aec1f98eb4a1230fc41f78ecca11f07b42d5508d88ae41947d384c8a117045424e5089836a00da843c0cb014d1b4627486d0a10b1c1426450839d96409c75f5081877e376c76c90271d8d41fe1df8d371af6409c6ba507d89ce3dae1ef8f6aa0f7197c31f50798d3e0b62820c3950c7d1fee08187fb00b540ae57d82e315e1217626a847a8a6f3cfc40e405580aa14dc73f405590ba14dc1f6805500e640ac0968e1501f23d5c759502b81e601cc82280691d66004c07c805b1c2a1fee1e680ea80ab14dc8158055024a04b41df83bd1d721fec70a40558a6e2174822902b00e60efc1de8eb900aa3acc2d5835d104620b43fe847b099e410242ec53710ba39fa7edc0d30089217629b89df10ba3f6a83acdd301ea386242ec3ed1b9e217407a9053025a3852839c21306ba08da42eceb91b9e415c6b947c7842226c221bc3bf1dae37648138ec486170354150863d086d015681583ed077e3ae42d5881f10462174425882d1c2a1e743e3823704720c2c1848213036209c4166806d00de004c00a80e900aa063a838ce1520b63aca826c2cd03c5410e20c847ca05707dc75c4fdb8a6e373c4ef8537077e01443b98805104a16ac75c4d09905a1f1a4efc1f703ea375a42ec823105a1f1c16783088fb71f2c3ba45378a6e04941f783bd026e04b474190431c322074424877910ba1f6c6e9485d877a01cc16780e101f23d5c75f47fb8ff616aa40ac79d046d1fee815881c8fb703d47ed479390961fea29bc3f120c641341f783ed0a6e3a0c7458e871982411c82984e91ac61324263905708be1e4c6dd453787e2418c82683ef07da0efc82985371af635dc6be8c431afe419c27486fd1aea1324263902708be34dc3c9c07300d21bde01784368a6f0fc483183ef07da0efc29b87db1d963b348219057103a207c6e98849109601cc3c9879d00da084c11b8235036a078c76482e7059e181470c8103134914de1f883ef20c6413483a822907da0efc76d8ed91a121b9c83985ab00e6207c03689e31096084c30e85e70bd61e742a489df13d608dc11a819d0a6e0cec37b8815108621723edc3f107de418c826907507da13a43ed807300d200c401790710dfa1324263845f20ef19e421b50719a0a34041bb9041822205b23edc3f107da4104838884b0dfa1d9426484c707ae0f341ed84630cf21f6c6eb8e1d0042013c3b988050f2e20ee835806f0bf2009c3028037036a3b423edc3ed077e0ef42d59057103a20844118dd11b46212441d882d01f21e4c3ed87fd08fa1064835806f0bf217f401886051baa3e5479e83ab1b8141d61f6904520e241cc8328ecb20ae374a839ced920ae376a838ced720ae3762837c8231e6e11ea836c4cf080941ae1df8213059e078a834c4570991419e6bb8d7d1afe419622b86fd09ca1322831c1e903da)) (q (ReplayFast.packedGroup 6 0x43d622890f4a21b1f6c026510b8c1a442628f85cca20f0f8429385d10cbe2092882c65f0dc9440e0e88042a1d7181436886fd21d5130e37e84c285b71aa416d40bf817e030c00f510183ce016287fc3e3103543f60d88234a1f71acc2d750f987c643de039881aa1eb134423c4f2d87ea3cb2879c6b30b5541461fa9050a1df43bc0f050f183fe0162877c7990fd543b61f1805aa1d70f6c2f950e9839a41c2289c1790a25439e0808f68a1cb18d483b50e387a61aa403690e1843a0b6286fc02521bb10741cd50db884618fa86cc3870c12097a782c1011e0942c628c852d0c7d188e3e98622a11b3c6422980e3001e1ee2842c021009902d61ef80b4a10700941cd50798b1a1ee2837c1f9207d419606780d50541144e289853909f1416e03d822107f201b2804d071037e07348054f058112029a781c42707be3dac1d5882508b2116c28c863e946b1a941a982d890c30064052485989ce115c1fa84c890a30fd4846430b817a0c2a02ac38b00a9213e1fc906e8da30fd4368477987f21de2425c3f52109212633790089087113451a48398cde3c0a29ac66f0a6914ce337853287370e2c1cd439987160e621cec38b073919fe335867e8deb19b437a46f38cda1bca41bc54b17fd09d61318274906b0cd478248318202416a403c26b20f11f561fb90828f970fd483247c38faa1f0a3c8c7d50f211ed642187b48f331f2c3cc477f8f961dfa3f2c84b0fc91e0e4038782901b20c4406482d90a220d2405c851109d2016428880a8f0b21643c247c9900a1f22414c82d10c11ee642487b88fd3212441446239072188a3f3c8370c450f1e3f383c68fcb1f941e347e38fd20f1a3dcc7e3078d0a163dc82848f6f1edc14247b58f6a0a127f4c6731fd11a363a4868c9f8719dc7e14fc98cee3f22803c413200d3e0633a8f809f7f0b247df4f8b8cee3e2a7cbc55b1f2d3e5633b8f949f6b1cec7da4f478ce63d1a7a2c6731e893d4e3398f52947719cc51d4a3f8cee28fa383c6750e0d0b7e13582de85bb09ac16e470f8cea1c3a384c6750e11105e1c984168d1719cc34546878ce61a1a342c6730d090e961c883a48e1b19d438645438cee150a616c6771859151e33b85468a7f19dc29f45458cee151227cc39509f10ea61c883a8886719e421944358cf210d221cc67908710eae1c883aa8c630fe485845418c6215027bbc56f1eed3c261c88f08a1af106424e50d58542035413d80a48ecb1f643b243ab87be109429683aaa15b116c85650d381a6072402150d187920f4c24e50cf8d5a127a1bac07b025a3dec0b68013011a0dd41c18067219b086c150482f900a20ba865c5110a4218fa864c3df074f0e441db83a6a0030f7c1c890012019431e37785dea01b0e44806501187ee115c27390108edb212c3b650bd81a642f23b6c76d218900b6015802ca18b07cc027500d876e4032016c02d054142f685e80a6a187161c2ef50c181023d5a85fc1f300a542f60098042a1773d7c2d450b7804a42da85cc39120191da63e587689eab0f7c7aa50b79ffa0132793c6bb08f51ece14286231e4e1eca85ac1cf054142ce1088196a16300c4111806aa15f197437450ad88b218fa855c00d01c51d6e012875a83af075c15050a99e6a1df23ddc2850faa1eea853c019015142962c1858109e2151a851c3b10af9420e231813b210542860da8000a13f1d94662c84b0ed9330e6618cc5054142761c983dca1370e441d34e7d9cea1acc73e4f0d84d63c3284cc93512861c6449f47fd8ffa20b43ee508381d6420600980689c5b38b46f480f91b4d38b607a80fb1c59416e096905aa0ff1a8c38550758d7616aa7a0c021036a013c7a08238a0e70d5c11350718052010a837c6ff044a17e216dc26b06a20b6a835c8cb11e608bc4785047877e0ef435d9046a0cf00bc831d077098d418613582daa0a3419483040d7839a035c0215047a0de16aa41ac8350c453f667ec80e2a06f00540c85035802a063a3c4c8070f114006213852507553f6600681e499d700140f246f787220eb480640b5872233aa02ac0250a021d6a01cc0b51d0e015473f83ef1d0600e474086b31d1613a437b4fd588f21e8e3c987ee8def1e8c05a8e7f07e20fbc7418e8700aa00e474086b3208e3a2c7448cc107da01cc09b877900d2131c22f86f69fa704ec828481f903e212c3f747a3816a3a1c02a80391d021acc7458e7f07de3a0c27480b51cfe36ec1f883ef1d063a1c02a80391d021acc8238e8b1d12418c35683ed026e1de482983db1ac6008402787730eda201442587a30eca3f3c3028e85036a3d0c01b8213004e3c2a7e7c75520e617e201cd04500711dd60128753a092013a01cc0b51cfe36ec1f78e8307e23a2483183ed00723a2c09b90531ac6008402787750f961fdc82a403b87be1d4a01cc45707da1de2000c03b000200e2681c0fb19ff10747eb4cef9e7614047ec4ceb884e0eaa3a9c3910ea6126a4efc425083e05a2412c39107551d4e212841f0f2d0eee33c8fd486bf068411342d984d60b6205ac055016a0eec822835e877702d402a83ed07e20fbc41289df07761ab4039813700da01a4018802f19d61aec67e8cfb1dae1d4c76c4ceb826e33bc6788ec51d8e1d4e1bb822509d21bf43a9816f19cf0b2c15049df9d7e1aec765483b805201c40354825a08a02d23e3c4572001) (ReplayFast.packedGroup 6 0x2092921c1b10001490636f86dd0a5d48ce09080ac967f123c32f86e0967712f41ac870c8cd70f9c0918060856f19ac15b80b10f6901060208575076d210e21a8842967308048f44b3384d609a49194b3196622d2459c82e3167d2cc65988b3b05de2cca598c2e905f62cc291fce7303ee38fa91ec115084e02aa91dcff907f900d60118034a4730094027523784d209bc055523582361b5c24f523382360e0436b832ca2d718048f44be3804a45aa518c0c1003d28b61ed83d30cee19d42fe4a2b94562f8c516844114612f8e222844317d128ae5ef8a2b089a2f8a5d8c30305da2ec28dcc4d7233f0fbc2014fd187b60f3430085c89827191c8cf4c0f8ec22152606c0251fa1302633b86750be52ade04380a4951308dc01c90152371295652e8a5305de295251bcbad1512036c55b4843946e210c6048443087e303a604cc0d0892304a421c44b1086111460451ad815a029c13491aca4632c3c5f8855117fd48be2c383f10f7148b62c39026a38b4714200522b83f216aa914c113070205aa913cf3908f148963f783fea4470fbc90f92218fde1a9a90fc45107de1f92252c76f198a3d743f7839b07fa1064267849f893e0f3425246a789ba0ff209dc13b0d4e005c0345021a042014a90ec37d04b9486e0838f7aa4330fe482952178ffa11f290ac0d5070605c2909c39b0ffa11e254bc6ef152d484613c80a4a41f16340f250cf804a013c66287ef0ede3d741e6839b080a0ffc20c84cf219e40ea906c4dd083a0ff4905cff907354826012804ca40f0fe403552058f461002901c3f9107548060ce854d03753e360c781910ace20ca2e9c70d0e0e0a2431286888b97172c1e785d28de7118c07641a5803e408c0d282a086db3e341b6469b8d361a741ee434386861bca8ffc015032947f6112813500d947ee10b81e2a3f30e441ef83dca3ef0f9c08c849ca3eb3ddc7b783a88eb70e2c3ad472f8d321cbc37051f38d2e3f8a8f8c64b08ea1b028f7c64b055e47b617d827297f71cb41ab85eb1f012fce38b8bef86760da2588c6250c5212dc21a82990e152c362f2870c96170ce41b4480390062c44586854b1615200e40185510a9e2fba401cbfb0a9a2fca259c3ef07f6200c25951eb9e7a3d847ae83bf0fe20ffa8f4c5950b9d479e34c870a90bb114442e51e588ae0fd41ee51e38c060fe42fb51e187e20ffa8efc4e107f547763dc881d0b55476e3c787aaa3b301ec09b816ea273181c89c4375820e0dd28ddc4572375475e1ed85cca3ab047c03050db8856436a8e9c7db201d017e08c805e89870fd42614ceb8f2a33142c681f30fca014402780dd19d5474679b8476a35704048d551cf8ce615ea8e6c3f7026e01a2353c3f70d4d472e09b816ca393084c03651c78b32165c212841f0c7d47163dc87eca3871fb41fd47698ed21fda8e0c6fd098d46fe369849aa37b14ac86451bb87ee13128dcc7f507fd46de22987e4a36b04dc82d510f826e443a8d9c07b20b608848058383038e095a677c38b19dd437601190dca36316542fc51af839a06fc0bd91ad810e0a82889d11301c546ae09d8f689e130edc78440df8b1a1fac3bf879901bd3cee0f68f3aa35304f403451a1802602a206fd1a101bd421e0119086a34f16343f25149875a45228d2c58d03da07828d1c58d03c145be077916f01d5468600681e0a33f0aac33f519d853a089a8cdc4a1093a197c34d863ea3331a941a98708840f081c02e519788ce11948cb46a78276118c034806d07ba004c10e86a701e1465e28a85270c7d4656292819283af031421c41c5838a075a79dc58d1e75464e22a919187e61ee2866c069219a01aa8c7c223044a0a828c6c42122ad462e09e9189827e0a82866c35521993c8601480791e41461e2099076a30b0224077518387ee0f72353c6a705b1460629280b4a2ff061400f517d87f201a28bdc02f00620a828b6c3e122d945e61e6846708ca45de8588824a2eb00540c951738b0e16a28b8c3e50db210a42514f2d8b2a3cb28b7c351100d105e20b863ea2db14ac88a516ba2b201328b4c4d508ed43de1f490f6a2cf0fa4106806080bf0fa4040820700bd459601480770089451e32d9146a2c7029433380a6a2c304dc1fb9052a2bf01dc1fc86312016414a8aec4eb094140b61fc902ca2b7013c8accfcd0739455e2cc85970c7d45560f58593207e1f6c3f55153a15a18fc2cc83dca2870fe42ff85950a3e450a8a8c51d0169453e1c883e107b945367ca85f6a10f0e6c01a8419210d452e0d88036a2930f8428e909aa24f0f848935147857e1a2220bc08b082d451600c8190a287144c89a509fa07e427c80d5141998a44fe0f5804ea27b04b4037513b88ca18fa89cc07b20b6088431881350266402c0e1838304bd44de40988050a0d44d61f285c9213b1b6436490ad213a18fa899c12d21cd44c61a78806a0f7103483d512f83d640fa88ac59504024452896c52b0169417e1fc905ea2570f94894c6d30b91449e295909a9e3f3c7c795507b8d3a41ea892c76b00a5448e2958824a24301ac0a0806e8e1f0d4c352870e9f83146c7e047e78a0e20343f3511f8e561b9240bc3c907aa17323dbc8170f6d4476805806900da00bc10e82a0a23701a401782a0a233102c21a51178b2a445630185cca2271dec1e351118b2a17fc2e6510f87ee1322068c0d901a1))) (q (q (ReplayFast.packedGroup 6 0x17241ed849a93d30f244f4536187de490e22a87b8a14f09f485381970196490a9afc19723fe4d76129824100d54646228859323214d6e306910ca6b3114c2288e22a6af09a41358330a6ab09bc13580ee8ecb065c0ca81b10032029405580cb083200043b29262a6a700947ff5351883a3032840c12d00d234261e99132860f014c68483069ef7041c09690811ef54d3e044810904fa02aa89dc46722754d360148fdb80ee3f6a988c02522b24c429a2ccc526894d2e1cd8ff99ff210129a4c3ef24194d1e1e683db0ba145068a0919ea68b1fbc8cf534382ee06429a0c3f7026e01b299fc01d031d4cf613b8196a3c70f241ea85d0a237402c88d40c384420fe42ca91e3240e17e412d825d00da030c1ac82c11e21473e33b91cea677044c8328166a16f0fc485b533987ca1b7c08d87c6a18f0fcc86353378dde279299ac4ed02d94cce1ce8ff9233d423607c908ca4f307ec93c45f19f6617c2977c64925dd42a60f490a8a6630fc48ef50eb87ea43aa185c67906154cbe1558fa0a517114c945470189d21c02007c011001d4cb60f6926aa3c708848f1510b8402442a971c2ab25c51fee03987faa5af0cec96b52d1867e4b42939c54d24e549ee323927aa65713ac91a51f3867e47ca8fec3f923f921262a68848a17742ec1ce503187ee40c28eac3e723a91cfe39f8fe8a6530f8c4125007817a10da289c59b0a253efe33c900693d7195c7df49e987aa173a133c27d032d079613282670b2607924e5c9e913961c844f55327a64e0ffa964c3e525914c9e7fc839ca51b1dcc2c9928ca64b136c200532383d6303298bc6df262d4c861ce8ff923c14c7e332852e9e0b034c7824fb79f6e17ca98ec4572637139c24e53198a4a0ea286bd08321ae482298bc45d021e128a097c10505a604bc07453158a3e0642989c2cb0d114c46012913ea61f0094906530da45e470a985c3fd2613469c3f75307883a43d2049c093003d120e24183dca60b451c2c1530387ba41061c99040a603008c9065087804e421a932c20d0ba1291627d926493b30f8c52249a1934211144ec52ff8cb21a123cbc391083e12043cb476d87e20ffc3b687eea1c3119c03690e125e94bf62fb85f506b216748d5c4bd0e15118e23191aaa5f70f84412522188f20fbc902512381ee4214662922085b70f8489140e781ce0b6a97cc40b086544c6228919080f300a403c92068bf713ec05a4315862a44c22fac5fb07aa17d27d0d2e31f42304a97bc3e900c1444e16785932225499e269922f0ff2499a97ac08901d14bce0408f628be31c347c8834d065d17b62f685f107b91b0634986c0a5e3194413952ef85fa169435f52ed8c8a154415a867ea59b0cfc96652eb84fa0652974c57303254b9e3268272a5cb15cc7a752e38c8e09ca970c741058a3ca236bc11b0dad4b7e0e48190a5bb195434252db8d263f8a96cc3570e194b5e38b86f58d221bd296ac34f05bd42ae1a785f883c7451c7a7819283bf3cfc78c81e303be0f1485552d38d82202c41f46d78dae1282968c6970de92ce63018b38a59f13ec5f152cd8d2e12bc37a42bf8cb60afa1b6c2ad06da06e215fc2bf0d1534266848770a597183c36a85cea5931b7c2e752c7899e1002962c393249521e643c801e8f7b0b1439b87bc8ff704b408187fb00b6004c1e48068a587196451e47018e0204e426450a988a60b3c94590a923f54b0616382a08cd7082433552bfa07a08da874c07701b3457c06c90e8a57b04b482f52bb80fa4a2273cc235055a08da6e4ce7903ea3722086c10d00c14ae60fa80fb00a14ade06992b5808a15d40215141a2821fba959c0212563013c66292af8fde478236ec6dd0c7d4ab608980a4a5571b5c94252a988a60b3c945800d23914a9e1ec85fca54b082403043c186c60f028fdc59323f54a8e3a28170a11b0b3c2c9908ca5430fc427086b723be1e8e3d1847a8407080c08e807500b14a7e1ec801ea53b00cc1d8529b869a0fdc38652078442481a94cc48f01554a5e6e481ef1cf14a5631891b2a5271bbc4eb4bc58e3a2f12948c71d0bbd13c6278853ea51f19f44e94769822a05b21e1c3ff0ed2406a1e0c6b70611003e1e0800f07864a2c167877d251b3cd40f2528b859e03e4071412b811a04ac0755289822e0162943c27d031d3f4e0848fd2a50b044c1c08332a5073ce402845558a52145c31f45538cf620cc2aa8553036213ec0cb528180de053c035519f89a6467a93fc3ff2026101293ec3f107de3aba8ebc3cd23ad49ee1558274a4f31aec2c39020a4ef099419e87baa4eb15847c55273833a14d62778534a4e30c74373526f9ec6056c8b3526d8a52145c856526b8b1a3d822c8c5870b221f9a934c51f07d2083488843c78b1a07c416783c70fc61dec79a80e3001a483a933c4511e4d472678c8f3f01c2077c09291c8a4cb07b42c68401103e16a2931c023073549861d6909aa4bf0f941ed85b10945497635685a6a4b707e402752598a2a149c856849aa1af03cc86b525783f240ea92ac39b0ffa11da929c06902de00bc0188376a21b147c2e5480188f644344005227a44e014a928c1b52035493e36a85ca86f30de40e38260a37f115c27291be8807138c20150a7a14e06525aecb6908962d72926cff300991ece27787b2a49702f483b52498152491e00c8192a3434684021524587be) (ReplayFast.packedGroup 6 0x435264ad3d5233d20ee0348013014a0ae40b341c584f602b2068c035071603440e293e303a620ec6af87fb208a350c9868d58989f13748e1483b838a03449f187fb208a313c41d83991a9920ee3fd81d300e620ec9a04c8fa0ee133241dc2131076114c6a34c4fa08a4f8c6ba4c4d989a0e646fd8e6d09ba14de9df8536989b39949b68df9277a39a229bc3f12385071606893e31b36074c1c587fb208a353c6c7845309ba037e2c991c481a3037c0e28d5500e647f4318802920be04cc29b87af073232ac65480d11b2e010a29bd161072e32bc65693a6838b01cc31891fd072e357465a8cb3274d037e7ed80df071641149fe81c51aea1144984919e838b071401780150ff601cc29b838b189a4dbc6954c4da682084c2c681ed1076113c22987791aa613748798c4b903e0fea41dc1ed0b1a0e2c8d387b921de1fbc40e87d7000a0fec9d6908e8a6f4114039863123fa0fe46248c4b1b16446c9a082131b1a42d40f693b909f64f120e2d0450ff60e2c0e2839927da352a0e2c07307f201ac10980690266473431891fd189e313429b81ed223642d49dc84fb0222435413d924681bf01cc31891fd071600a43d7905f257a04cc06f83ef073220ec64981c527d6323a649c3ef27d6324a41dc0df0f5e480c10992bd27ee11541f7838b09ae4c2a06fd05f026601cc01491610c6247f406f883b19ea33cc0e2483ba2c220ea06fc07323fa18c401491610f5e480c109905f0266349c09292bd071638cc64b81c5204a32540f6805b08a603cc06f4c979dee325a719c07323fa18c401491610f5e480c109905f0266349c95e838b1c663bde2298d2b89ba4c2a693cd2b1a4e3bdc0e2c0d1038a010a7edcd7b00e600a482f813327e647f47ed8cfd038a4daa7edc39700520ebc7ed53a781a24eda6cbccab19524e9a6a6cd4d07e2365a9fec073251200e26a6c38b1b2e35346c58587042e114c9df81ed21de1f5c3f691dd000a0fec9d6c4710735364e33c8675098d36366c58d8d275a4d0229bc5371b2516b60fb85aca7f7061c05653f78a6e38ba719c5371c653bde29b8ef6a7e7409440d53ef8fca20aa2d1c1370f9500d69f78023006a4d2c6e84035a7de168c1f883ef00660e5c6e98dd9026e4fdc3e5803520aa376a2d1c5a327de008c9068dd08b47375c2d183ff0fde0e2c41893f28b47375c9f783ff0fea20bc01a93fb1ba637641fb813709ce115c2c385a300dd00d63f787d924c610643f887670026009c01a80cb022a029a9fdd3ef00660e5c9fb53f981aa4194112901ea7ef0fe41d88dd3026e139c22b8f0b0f9613246ed85eb09c62f9a9fac11304fa02b223dc6bb01f211ea9f9cda327e311548d353efa7c634da1ccc41d09ba0e2c8dc87ef0732487a9f6c3ef27d746e422a9308a7d304b490d53e789ae276a9dbc02900ee4eda9f2c34907114f8e1cb915f80ee00a406993b682df402c8af806702de0d2411345ad8d7616342d64f5f873a3d7c2d653e189f606529c8c27d023a02b405580cb003200040d89390a78f40549e353df8012483a8c4c34d0e1942ce8c4827b278642ca9eed21f0fdd4aa607c92a8a7b7060400f534b883a13749a553d983da079473c53d7a7a24f563f787d921b94f4e0bc84f8a11f163484745a38b4613229e8c4dd08094f3e0fb86bb279b161c2d545a38dda084c2ef4399878a1f643c983990b4611da9e5c7030d554f2600c80aaa78f085c0f48236a26f02ac00c81948a67153427791370a6539e62c381ed042e47ec3dc85ab046e39e42ef869305d210243118bf2a78b09ec0c9482d905a204c42453c3824209f41cd839d083213ec91980ab058e491a8c4d18f1e164e3c8c453c18642064a9dfc453245d4c3626e845326194ef62c392430fda46e29ddc42d0151467614c919ca773163479290bb103a001479f91a4a76f011488183aea4cf114493353b585f64cba9d9c26904da064a9d8c3ef1ca14a261049288a75f09bc13480a890770fb41f7883b1d924eb61098536a7570fc476b503d87fe40f411a53a984d209b4315863b0a5e064a9d3c1cd037e0a829d2c10901dd4e8e0c9819104fa084229bc5010b1a07b429b800521754e863f78feb1e494e7e2c390ba9e77114c07c83c68a6f3cec29b91a4a73b0d3c11353878b264e1a9cdc019031d48ce13e9232a73307dc83a4f2583da3c928eec58723b94e5e13e832a821b0f9c0865395844a04fc7855393a45e1fb29c8c209250d42d60e090b4a71f14ec7be538d81120424052538b88ba03b29c4c5230c7d466e8cd83dca70f085c2ee53858052408a9c1c26904da06528a5c027229640da9c0c02501ee4dfc79ccf3900a546a601791a8a6ff114c07b847aa6fb19d433c813709994de613e9378a6f707bc6b3537982264dd29bbc3b310ed4dd61be8332a6e70f341ed85cea23b447414e90cd8062433288ec07b2239070e100860d0a3e072c8e7819704d2070a92fc3e50b96497c2e8440387e2100a7e6c0531f9a0e6a946c02501ea0b3c9468052a6e301ec10e813500cd4dbe22984511a994db61f883ef1df1074e1f88d7c838701ec40b81c30436087488d838303a609820e1c07b00d601b412d802f026a070a9b5c0d320e14da61f78d76818701ec110934123fa16541fc86030bf2030c12e8637070e1c2a9b3c3af008d4d9610292c8a2a70f948a9536387ca)) (q (ReplayFast.packedGroup 6 0x40c420c84631bfa350c66287ef009639bc7c083f1246a1cac1fe8e3d088e03d41088a74827b00d40f98035195a1274012804f0ede3d74606841d256234948f580551bf2138c09e8e50893b00d40f98055072e457c6568035181a349420c841d1ab6356408a84e708ae433c24e4df9806a1dd46564d29a7623fda09ec055006a328c6508e531c9e395c09e8e58995b0154726447180a613ec8ac405588e23ae401a81f9181a10742388eb3006a07e471d903f0ede3d743b38471022a1d6c6748ced00a91d6e009908680ab38c401a8e3b03f2303420c84711d6a20c470a84551bf2015475b903f0ede3d743ad84fb071632b491980cf1a5132b673f80f5195934a6012804b1a524f0c0e08e329c774f8c2388d729c67463c80f4e31806a07e4606841d006a11c42c6802524b61dcc26581f9181a106475990191a8537e62388ebb006a11c46fc90930b0e00941c5925b0ed61ee422791331c2a115475a4df9806a11c42c381f9004a496c606877308321074265922b0d5a3acc6a1c4e7195534a613e812127924e8a2c8c13721d5163e01480771e3911c601a81eb006a350c2388025009e33143f791e1181a107420c8fff0eea133c9d592570d5a1642238c0251a5207e492d8fff181a33141f7925708321fbc3568405099e11c42718df90072163c75f4df98072163c7638d978c0a1bf41c087549abf0b3c0ef4d299a52357a6a1cd43006a00946cb81f924b601547ff8c0d198a0fc492b84190fde1ab4202934b099e32ac77e4d97806a350c0f58025072e013c7ff8c0d0eea1dbc1f884490ece3c048af90a11b35350e01a8d4303f20154012934b1ffe303420c877509c600e4760932b1da9350e01a8d431abd36361f784d71b1707ac7fb4d5f804a44fc7658d53998a1fbc8dc4d43806a34a609b802526963b0c89f87cb198a416476c4d2587de135c7fb413d804a0e7427d804b0f9604f409f90b5274600548594caf820e4e2a0b5c381020a05aa655c115093d325e35990209927084408d858f063a05aa51bc39502f2007a415c277054112a62c3804f0ee61dac662882f245e1fbc2ed84a9080103461f880d090430fc49a947fd83de38f23f1c4191062429c6fe80f51c79164601c8ec50b1f046c24f44fd8b1e164206cc2b9054100d601a839709fa036469280730ff6389c6fb8e290b0e41149448e211cfe4e64410915f1eba43746a440d989fa00d469287fb1c4e37dc039863107f247f43fd8c8b191a446c14680d889fb00d47268a37006a349403992891cfe1ff427e9045071600e43f1845301f232b23f1c38b1dc6161c0fb82cf042e47ec79a8f3f0f2a1f8c40e882b089e115484785df1dba1ad437683f719263b9251bc0351a4a01cc9448e7f0ffa13f482283f923fa18c482f806d00d2084c009802f146e396c6ab80f903e2350a51bce7f071600e479d8d0f1a1a325a3fec13709fa34948228073006a4a2473f8cab27c628dc72d8e5d0ffa355a655c0351a4a01cc9448e7f026e13f4822838b1956114c07c8cae946f01cc9448e7f026e41141c593e3146e34a420e845301f21aec90b90dc9a5301cc31883f9026604d482283971a1e343488d932d1dbe144c85a811120ca09ec05690d51e9200640459389032528de0fb8d831b02115407c84d1208e0f1a27ecd25006a398469490451dc228dc109807307164a2473f80391aa63bd4088910109f9354e07c905f1b0a07a46a1c2cf03be1f5c86e4d29826e3ba48228ee100e60e5c944915f1cfe36143fec0f921ba1ff49834d25806a373a657ce4d195b39fc01c83c681b301cc31890451c42322c64692891cfe16340f686bb0222036486a827b1a920064011932d1ebe389427d90b5032532ae1c58e5b1dba3b8c22a858707e61f8c79a81112512016473f81e719230b3c8fd4c4d859a1ab41964a3780e601b41e4881a89fb114c9448e7f2152164c00690ee86170fdc09b806e84f317ac2f7857a81a3161c2ee4035806a03446a1830b04f20e2c3fd9045189a41143fd8d43061609e403983f7026e47348d49341002600c427e90dd09ba3d743f883fb07e2395a27ec39700660ec46558df91952206c08883cd21aa0d3c3808619146d09e627e8279073241147274279a08a1fec1fc8073072e39946578cad1bf6437420e84dd08a61f7479b847708f21ab435d80f304f238ea27ec073026e13f486e841d09ba1f747ae8f370fe2206c1e6877907f60ef423b86b31cb113f682280730c6247f41fc8cab1952446c088906510750c2e011934b0616350c648830b208a350c011803300e60e2c088805903ce3b141f8858723c242ec3f787f50fda140c27e8feb0f2a1f6480a882f24c6354c6928d291cf1354e1f88073072e0e2c1fb813726820ec410989d1218648bc30c86ed089e324e27484c88617008c9a58073208a1fec6a1838b06160fbc1ff87ef0fb2498c20c8111246e18c48fe83f91926446c83281c486170c2c8228ebe861701cc31891fd07f200cc1cb8137239a46a49a083b1002627442f5881b02220f3426690770616102c0534279a3fa18c488d906504f20dec056832d1e920b7a6a6c3f12419350e82293d71d85324601183ef07fe1fbc3ec839d09fa498c32787ed0fea20bc80a838b0ff6411464a87951fd6350c2c3924319224f626a1d3f11c6134ae3f6919e9a4f163485d4c978222) (ReplayFast.packedGroup 6 0x40b4013905b026601ec11091fd0c6201e486c81f30362071c2c680251fda33bc628407984ba01ec09d8221268201e40f9858d004a42ec2808ef31a4a3bfa12ec13b00f6088412e81cb21b1097609d83f90c0e07cc03d8221268247f403c8f1d0b3a1c2c2fa8677227234846928d2e827707cc09d825d0b1a00946778ed284bb04ec03c807b04ba072c3b48eda84bb152409d807900f60e5c10d81cb1db618443fe8d43004a07cc09d82130436087412e822900f601e476d8387072e0ec402789a7138626a43b9833906da3cd40ba91a284bb04b40998c990eb63324663900a827711c403d813b268200940f98dfd0b0e01e411483970b020ecc8498387078e0b840fe902904ba2d045968a3f066e0dac5a890bb0fa21764281884116b21ccc5aa82b10cfd0f1e03d9341004a37f41c583c7106220841f58e7e878f00946fe838b10423b9c73f83c71c4911c603d813b268207cc84981cb205211c43b4c3870c22097a238c07b268201e47458471025a342403644718716208477683c71c550dd607d80f51c4104ee2388213004a07cc6fe80790b42012c1cb838b0b021da41d98df9104239fc68a8d171b3204ec1ba83ea9bfb161c67743eb9dce0fac76f4df983fa2d4a6ccc587004a208473f875b1c4a3d846a4476980f207cc2388581070e086c2c3807b045200941cb823d048242ec27d8501206e47342a283b316a22b545a0819d06da0cd419d8b3d0e1e2d622c0c587004a42ec28088211de511c60e5821b03e601ec1cb8df90c221ff423888211cfe350c3b48d990cee19cc1d885809b3339fc10e821b00f600941c58d091ef6446c68683eb1a211da610980250ed21d6c6464769804a084c71d821b00f60e2c80587690eb6388c1f58e208ed30e1c27587689a870a3c6cc44718c220e1c0e5807b004a0e5c09b84e91bfa05b46a180f308e24eca6fcc1cb042601e403d85a1004a012c1cb838b1cc21ff46fc8e8b0276208477683eb10623b921f5d19101f6449209dc07b07ee04ec7bd83ea9cc3072c2c38025047a42ec27d91451aba084c03c80251bf23a2c9f487e310423b9271dc75b191537e67458025104239aa1bac4eb06e9366634183b12149350e10e821b00f60fdc27491d922360ec416590a48fd30ec45a9455b83961844130407980f20e5c69380790ab607cc3f480251a86416c096807b0c62345c68a8e25236616340fe90248fd307cc2ad80790fd23bc49358d868fd301e42ad81f3004a4e7c2808eb68ab701e41cb8d2700f601e40f9855b0fd200946cc822126824da47ff43c788aa03d41e34d99872e0ee438885a10c263664280867d17e23d145ff455b804a0e5c01993530ab60ee481d804f135e093466289c30fde1c8c2024d27875e3c82538c6b527991fa6012876c8ab700cc65a453b81a220bc1c1c7f523c101e603d81d500f21acc388807b004a0e5c0e581f30762156c11083f920b6181c8fe8f1d04be04cc2c283831ebe13ec29d455b872e01e40f9855b07621acc23587110b421fa42768e3b09aa2fac5a681fd0dcd1fa603c81f30d661c4401283971fb613ec538455b80f207cc0e58025273e1f8c27d88211bf101e6388807b072e072c3f4822107f2416c03c860723fa3c749a0825f026605242ce838302a210e438585f5076214ec2ad8a2a8fd307cc0128d27072e457c27d81cb03e61c4403d8025072e3f6c80c87fd0fd238ec6928ee31cfe163473088311c511fa60e5807b20321ff41cb871109f63f6c0f980250b0e208473f86b50b5640c440e83f30dde1fa42ed8531214540661cb871109f63f6c0f9909320324d4c75d501980f6072c0f984fb072e1c447ed83b1203240a484980250b0e4d4c73f86b5204216ac40e88230fd220a481886ef0bb614c42bf867b228e174c39382f9174140c68188edca0530df481450319062357471190259cc239fa80cc711047a087412281970e1a2d048a38b590e362d527edc1cb00f647349a08015206e0ec411e930503253c7603d8221268247f460485f9227218dc3854e3b9c763baa0eac1d526d53bde22a8ef6993710cc0644c999932326c1504f019066064a629c7db207d14ee2be8583239e14ec344862b054131466298c510541020e04190d29dfb19d42fa447788a211da77bd39323c139e61e284769ce310747634e6f8d6a278a430c861250d39ae3ad8e2a9ccf451c0c94e618d6a03d48104e3b89c61dd23fec37d0ff938ce27d915a9c630efc2d54dfd8ce619d43ab4df99cfe35760fe82669ab7161c7b04d5983fa4de26a1c58d19dd32d61dc89d0995b1064649d20b07fd29d64038a350ea929c62c68f5e8ffb07f413047e381f649e23b2c3ef09a63fda3adc2cf01ea077c892449d998a1f6486b413d804a126c250841901e63f3202ac27d271900d624e81e700aa04f47308035004a4f8c6ae87fd04fa044c3b284fb073a3d743f8875b237239aa3adc055027a398401a8025093a1ff408993e31aba079c13e876509f60e747ae87f117c6118c6fe80f71cce4aac82a8e70893b015409e8e61196632d401a802500964f8c6ae8c0d009e349420c841d0ede39ac73387671eba04dc08a84e7073a1d6c27d830b093a168c1118e7127f2138c64987e314e1127609e8055006a39849f18d5d1a4a39ac012804f0ede1d9c7ae8c0d083a399c08a875b026e115c1fb84e70992)))) (q (q (q (ReplayFast.packedGroup 6 0x4206014807721014e3622b91f6a1e3020487844ad895a3a0a9c5c63123fa446a9c4c05126f333143f793d09c7b07cc0f58e3ca40b481423c4fd5880210647ea451b83d63ffa287c50f0a354dce10691d4a6af183c369937322b943c608890f0a6ab08342e6532d8be63edc83f522b8b0e48aa991c3d50b91446625c911882cf034c0898166945f1114517531ba28e0292986c67d17fd4c2e20e9322a6134f040c853058bd60d5c38452f786aa089a120c24106bd4b3e61a8f6c97ab3db45ea8c358e3630d25eac71317a930d63908c34a57b1c4c38c8bcea55708fc16093e496e72d145b9871716e9437e3b78f5d21bd0b5623382d4882f42b420b4f5580e63d528aec6d322b94886269845124414a2e27d9328a1b301ec11090d8a4f317ec792526b87ea17f42fb86fd0c3941f622b907ca4bf00941c584530f721dac026525d8efe1faa90dc1312435495e1c883af10ed277e4ef8fd8a48703dc842523787e21a9a8dfc3e5237d13de0d384f70a8548d6088922f80fa43b290bc27301fa1e0c3d6520b8e92159c34351e5858a195c3a58688a3b71c849da41bb84e6476c0dd482d855209d205dc66f09de20b205cc0b9017601a24e4c71313911f2e0ed89be89871cac2f943bb88ae130c1dd87ca9fb30e441ef91e486ab01ac1aa8068897745d402444b5897612d41ee404d81ee01323ccc6590d111dfe3bf87991fb1434e00485a10c6e18ac135826906fa434c0fe811b0dc20caa901c1cb218533ae66290c5000e33aa8e9c11321a542ce7ab811119f52e76135826f025a0404074479f85260a1c3cf8b9d0a3e076261cc11722cd00260048c39199933ee315863d04d209bc21680aa98a347843f78fff0f2a030e0028f2a801333ec00480c304da09a41008194818733ec00480c318a242ca061ccfb0012080467d800923a613ec8598025073a1f847ae87db0fe2013c0f791e10186331a8e9c26b04d20df41028328a16709b413490b304024bcc61b80231e3631e49f093209e3708040614cbf8402072c28f8196973b09b4134820d032900268e98cfb187200245ce851f19ed00261368269276606540d881e7041a31040118c631942349484f800919e6009c109830a973b0a4c143854903b209b41358269031e064c10585b90b860ecc5ce8bad18020bbc65f479f84da09a4106818e801308d43ce879f202a1e543b387f5006e0ffc0048f1aa3f7041c84351eb8b2a0f948f251d3987218ac31e826904de034c05293af022a10b289bc07d1ec5435e0418034a1a709ac134837d03fa0ca2624c9bf13720b8c4e14c3b8a8617da61cd0d719f647ac1c8826d04de007c0138c391876427c0d891fa9877079c8694c399e7230e41378269247a3124025912505b630ec89b841901f6014426e91d2a3f709b4134852b032547ae1f091eb1036318a8f5c07318c5435e86b8cfaa38709ac137812d020a03a263ac1eb18e946a62a185fca32b082c1954be3804a2f8c02780f30949456e1f0851d0b9144de0f581e918b5449610590d2a22f0be457349bd845200d24dbc9b7137a0bbc4e45101841a434a23ec3c508f9276631d862b04da09a40ff89d9219e43be2978194a19f07fc86750eb80423ffa853c121214d435e10090d2a167080485950d384da09a42958194a19f072c28050c384da09a48ca50b383921402854c07513b1429e36f9356a14b07bc7fb50a388320b6a850c22107f2165430185f69f273ce464e483585c63e4c41a4f3980523ce2360c64d0d8142563268f92a1173fac7c2420f841e4bda843c45d26a9417e01281ef00a64a343b5800d20b33c64945451b8a36454a78bcf1722e540c6005922ea04b00843b643a989f610641d44e2b8a32167a6a1cf1903e2350c84642d581120b549d244f1947e13c47154d5d83fa072c13e80ab00324a1a3f9c1cb0a4a3572394c72910521fca596c1cb165940660e5851f04b53c2627d8f089ff307bc0294fed8ec62024285447183fa11c27edc3b7224d3ee627d925c840f0fa410340838052020a7b8d157134d3ce61c890229e4318d437140bd817a10e240fc81f22e53c761fb91a89dff0fc41f78dee827704b409d4ef18c523ee2245c48b0ba105c61c384eb02e137e60128cc50fb201341ce839b01e637e21bfc20506fd3bb607880eb020a0b621bfc60f06fd3b9625c84348dbb1b3436e4b6d96da2da276fc11304fa0ca2735c4210116029a6fec27d1bf939865ff8bf90a9e2c3a71dc3e5211538ae7b881909c4b071c0de82a09bfb0e741cd84fb083244da6fcc4fb0832497a0d2c1a503520a826ccc3e50b964dcc62884a09a870b3c693425b8c1a172c2e6911704c2096c2cb92e1185a15ea697cfe925c205c220bc3e522e2128c36484169a4f0ef41df8fd89a13115c08a931a90bb009407d8f390d6e2172664c205249d32661ed84a284bf0d1c12f46eb8dd63da2628c0f3259d2d66044810101492cb628f8d5c94e33fe41ce49a78dbe0f942e84821886213123b4c6df24bd1606538881f0805156e8a386890cae064a281c34d0bf104260848f6886ff0dfc130450184d209b40c7447186fe156a1f5c39d073613ec20c81fd04fa048489b43c79e521a2432c84a286db4ecc00a802f2129036613480d884bb0b349ef41d580624e3a03cc1d500f20e5c69341d580f201ec0ea413b820a059a03cc25d0276) (ReplayFast.packedGroup 6 0x1cb439e8aeb15e62bbc15883690f9a11b67ef84d725a103761ae854900121c4415288cd066a0da43e887cd0f9e1ea44208fcb1fbe202c60980dd0d5a1cb439e85ab11ce2ca440e91f326c24b4206ec0090e22163c1498291050e0a541358269065a331c1f8846d19861b0484388eb14da320406e91dc88db4b9c4758a6d164e47743a3846d163523361ae85490b1e0a4c1488287052a09ac1348a61119a2bec1968ae1198e330c1f888d095c309ac2a488cd15f60a9438884eb15ee2b843998afd09ae4b5c7f08bee95c309ac388932f15f1234613588d108e611bc8e248cd854a1c44396873d1ed915063cf87110b1e09ac1348d1d0a821e5c30b85870a922b841ae8b2b205643fc73f8b33065a3434396873d0b56207446682a5222e3db657e8af91eda2fba88bc2a5066a0da43e887cd10823f7c60988e7165244c496848cd84d609a44668ae715de2bcc89882b117de3f8496850ff84d609a487f82e7222d43fe135826914be0b8c530502b8c6e18ac0898e7f15be04543744b2b95c20d7413582690d5a270473f8af182260cb2570c58f0a82185c3cf8ae115e215c43a48afe95e3152473f871104d20e04574932f16092b863cf8ae115e22c063a4873d160d2bc63cf85410b1e185c57082e10a9218dc315826b04d22a9c7bc8b07160a1d0c3748b03092e111c5804aa78e2209ac134873b0e8a1d345958afb15e22c9c58d82ed182629b441e81431fbe4b345534ae195c21d243a6826b04d240ac5738aeb15de0bd452f844d02aa2802815c2ef06062bdc57c8a6102aa11345014ae184d609a457482ef15e915062c78d1d0f3e182c2a08d1495bf09ac134902b138309ac13482e905f62b9a2a0c58f0c161504315829305220a1c10b8227159a2b842dc8adf0a961a2c571479f8b1e0a4c14882870c3216840048d1d194a34841138217159a082c1c490ff1cfd163e4e092790b1e180c3cf50ff86c62b6a2c7c9c10b1e094e4ec81ff04a614022c7c9c124f2163c03982870526076487f93a8a4f3270403e927899e733ac9124cd989f64eca4e0ccd92816270466c940d194246d46318c41004233cca07c3ef1ffd503666c940b0f2e31146348ca500421634304804f203a34843b986b5099639fc2d481fd09f64e0aa05c5a10c0650260048ca499b3336487ec5a11f2700246744cd984520fe42c78797006a502c0148f3928123e4c03b93ad22c201ac6428cd904260fbc675879d21fa4d6aa05c63b0c5633dca05852f0722408c0138c63188206d484f540b850e0a4c11481d92765270604189c0a4f343fc8594f93a1ae3ce466949c1a1ae3e4a08bc11721d9163e30385ff0c0a163c4e085ff0c0e00d487c8ccc9a0f11548e249c18f2e00d466689c1194a31a46908c45004240fc2c6901d0ee61acc26592791a1927066318c41207e33143f790551a0d163e0e893b30ad2163a4ddc9bb05c62702a04d0d71e723172260c4c106b2031438586350869501e1a080b10f614a7e0f681f31b5906160c2866504d245fc94f93f3280b1aac820540399324b22a00c34d0e154ffe3518f2ea7fb0d2c1a48066a7f300d472453f78e3e1c545bc53f387ae007a9f8d037008d433614f90cca69700949a553ed87960f642e84fe5806201a26dcc33d1fc912be25783450de929de5328db914ee29bc1158e38915322a400f52a787a24a9a033c02900cd36d674381e91b692fc62a485431005215e42b92d0906f20dc5f84d6582f218fa6a5cd4b1a7603d46b24d9d9c7203ec07c8d9ca7d70bd46de53e387920f342644e2d9c5a3a0a9f0ce8b1d06136c73f517da2fa089a3adc1ef0eb506a61a481a901b137ae122806a9b7b1c7c7454da99b5236f407c8dea9c5f03d407d8e2e99330f3c64c53df8ce619d43a74eab8a3e160a73eceab1cfa3a1a755c6b70d6a3aaa6dcca8d15020bcc5374c2b8cea0d3406c4bf9946e150a41bc83717f12c960f88db8906b20d45928c2aa7b300c410d80669b9337240fb81f91b711a5e34b8fdf042e0d0a8d0c2bf1e9e4bfc8d053d58716469a9e6c59d07b94f2626f86b326fd207e40f91e0a78b1bbc74553c39f6e479a8acc02322b240fa9e0c6851e8a19542e453bf8f2a469c10b92c18022469205cc07100b901161fc80290c620114023835501724b02978c2ed25e14ef63508706a76b0f9422b86d3237e128420c93b4a3230e2c8c84f3387f23cca9dccf1700a14ede1678e10984f2e8c1718bce897312e40eb4b218c7218cc2344b1d8c72189c2164835906a2c742a58b20906b15442a78c26869f0ac4323883484bf3dd41a7825ea6071dfc41352a5a14611e208ec11d254916c636485b10db24c0a9dac0f31fad4ebe2fc85f30356150a9d6c12d20a54e9e3ed804ca74b05a47ec53a3844a3c2a9cfc55123b5158e2b18a3e86df09a415d82a086d70dbc141836aa71f1ccc9824b8f86020bcc5c74fad87a60f543554f6d9f5a304a56cc337066a2b625cbc2e505fa0bdc5cb4c3597aa3db461a8bd69c7b07bc71e4bd58dda2f5295ec71b257945761f2915c8d830bbc360538d855e2c2a0eac1c103a94df60e0938e86f307f41bc536b89ce4e32905c2c5241527667b189d8905b194c4164cc98c1e33229adc07726d5461e1fb937ca23308049ad4d19818a4462060c0c1230d1e5e0048d18891b12343cb45538a92154a9c9c6a107b9)) (q (ReplayFast.packedGroup 6 0x13ec8954805a3a2208a3e6c4dd1fe91f0e0f78ffe8f3f16340f89074891312442448497007512361f89300884b109424640c383d6030c89f479b804a03dc22992128ea71b2c31f474b83d61d4a396c1eb00421d4a37ac20120311b0691d8f3c8927098c19c8f230b1d120e24984828d2f0b143434689858a1d2c3cc463b869a41fa2c7c64d23d9150632c93128a030c947cd446d8e620c641c440e581ca0b5a063c0c714610cfe9de8fb30b9d09ae002805284a7459c1f3852b05b6471c24b926483ff1064945408184da07fc6508cd304a6020465d8b3321a5020665081ff04da0cfc129808118ba01ec08a91fb190a03d41d889a284a7328403d81ff04da334c66b84dd08da337c19f8c3f04d609a45ce90b3190a317422980f70042200435686bb04a632ec1c38af084a707fc1368cd319ae137431e862b085a11b466f8075050e339434486b3182230c460e844b087a13b45288c1702c612dc129446d83fe09b42d083838012334a1a7c49108590ca6247842c83ff07fc7c942838396065a0ffc5a1050609b4650863b0c5607fc867834e85070a0c650807918d10a0e19f8ca100f20e0c0408c79186e008c2c691d30652316c6778c7303960a0c35a90d918f90a0e6508079067e30dc2c691d300460ca46778c73039633647af408199420204141438384da328403d90b31942474c6508079067e30dc011858704da0ca41c190bb0396336219fc08319410a0e859826d9942020c1368cf724063282136cca100f6152403a83b713a1094e5ea92cf17b108260a8806880eb094c136833f19660a0c658807503ce07cc0f88c591c7208242b58500867f094c236826d867e150403a81e704da09a42c7856b0329163e03a81e70a011506129807503ce0a4c14381d90a010cfe141807503ce14040e8833f03da34c219fc2830b42002468a428380ea0a0c0f5833f04a611b62d09408867f0a0c1298075067e07cc659433f8506012c03a81f918e90a0e2a482830f2e094c03a81e705260a1c0f681f118b238e428092bb03b10a0e2d0800900ea094c6528c6903d20a0a194c1f308d90a0e61c8e7e84a701d40f3826d04d2094c0e5818e84a743f43cb8283067e1824869807504a60ca4236c1f118b50d3e136826921dd0cfe3098797070e01d40f3826b04a60ca40f88edf18b50ca60f9807485071e5c03a825303e631a203ac0751f2503761fb84e7026e41a203ac0dd050601d404190cf24060ca403c8c6286530d3c669407599d2037403a8083050607fc19f8c6280eb168406e80830506163c309807500f60ca44ec83838b0e0d3c03c8c371ec231ca1a7cc5d256630fa194c0dd01060ca4669407599d2037403a8c6301ba020c141833fa566310203ac0751e990ca614180dd0c1e311468a8d5b0f2d0a0e2c78d0084673c5c81f420984124e0a06ecce901ba163c00485a10c32185c2b5857503a20a0c1198c408507168401a8ccc846741749c180090b420844004858d02260cfc35685ab104e314c631411989de204c402850a81bb08cc06e811905064d6c6224283836a345486193b319a6147c01a41198466163c00485a10c2e046408a858f001216841198617023209a4137923d208a163c00485a10c2e0d3c134826f015610641418c37181a30fa141c0090b4211b460692b319c104661498291050e0a541418329023203cc0898cc32712316a1a7c26904de3cc219fc26b04d20e04196428385060ca40048d2d18f21634813428380120a0c1948c6d023203cc66c93b88653044408c42838012161c9cc84cb070508ce2c78cb7194a00242c386c109961fd48f08ca48233430c67d40dd84d609a43cf871101ba046471c8b33070232a4119832d06521cf41048c59050603dc8e18c7e850709ac1348a6b14be29841a78a628467044c71c41198b1e037465280090b42185c2a4879f0c6e18ac17082830d2e046465486e90d761bd208ccca50012168408c821081bb1e7c2c785410012168430b80dd04660cfa37acadf16022a9c583469784d609a45688acf05c60bbc5698b01154d08ce00485a10466430c01a8ce0846703cc00485a10b0e1a5c10b846d05c2168431b862b02321ba456f82330f3a3fac360ccd90b5111b6861846c8d2f00240288773099640542d589c1047111b601a8c5c867f0cfc0898217198d0cfe00485a1067e430c01a8cba867f1c4414982910702089c135826915b62b3456c8ad7054a0c9c1b4909515c903762a480090506163406e428384d609a487f8f790e922a9c14182ef05ea297a141c26b04d22b9c1818a6081bb1524388826b04d203741418af515ce298439d87490e8a1d3457e8af915f62bdc3488647182611cc969428381ba152400487110b1e1f343e186c108da1a5c141833f1f422c1439d8b288d831c4435687450e5a1cf42d588d516122c1440e91f318264d8442b469781ba163c3e687c30a921c44236932f0e22163c58288e7119a2c9c1c0873b109a1a4c6638b291fbe1a5c7f186f50466464c3cd446d8e221d24399874716122c0c360846d10991f0e2a487110f7e1f0c420885518261b04466cb050e8a2332360c7110e921d1c5808b0309ba1b02466c711160a29ac593874d0d8211cc58c47cd84d22ba41c088cc81bb163c135826906ba037457387cd065a23366638293052209a410b822715ad1f3619a87110e86) (ReplayFast.packedGroup 6 0x1d7e32c8bdd0c5210fc5f282a9855211245f642a9818a3b92066c65b174219645ee8655180e47bc3d387cf0f5a1d7c17d82a901620ce4066836518064b942af8b1517fa06cc337849286d319645ee8a3308921e845f642f98b8642ba04fcc05013e2e845f6878917da111c0508bdc813f30145e48bed013e191c15882730f4e1f3c5e4809f0e4a0ac4585836915720cdc5c2806513ad027e17c8a8f089a111c519809f17b91ede160824707111e860b289d68f13113451947278cae482a379cffd00a1148e3c092da84eb1cec0a682750d46015c1bd93050e760d3433a8075068217a494d44c581b623aa13ac34d00ae05341bd867500ea09d42f585e9068345ec037427584aa0d3439d8bd100ae0c6c13a91890e121a841a04129894e04a2221c2a925cd09d60af8274824f036c09341bb8ca206ea1a0c6190b7e460a093c0b111d5015e12a834d0e762f441c481270d4618d40ac815f029a0a340b2805723120fdc83b84c480af1a8435185e900ae0f7413ac01b0149049e12a834d0e762f447da815902be053451a8389054605943de835d0e164c1438484a70de6179402b8127144a27d427d85b91f461f1c13a844318322e9454d8ac5185e11cc1a0864d01b6485a221c4430a460bd41778a7e8a473a2c74386b30e3e381455e80db1529110e54e8ac7171a2ed4527434185da0bbc54e4275962e2bb459189f913ed049e12a834d0e762f447da815902be053451a93050e12015c3858389054605943de812704ea16e47d18fa9175e2e441a08a2113e220a45144341889a2eaa13ac5d504ea0d045548ab51566212440987a724f50d060ce866f0baa110c5dc8b95144e2e04424826301620d02221c4431726113450b4443833a19bc2ea8263088602c42268bb316fe21241a0c3410f6d110e0ce866f0baa288c50a888d10920d042f18819097e1eec05b8a1e84eb280c57b844d15f1049e12a834d0e762f447da815902be053451a93050e12015c2ea870b0de6129c1c482a3051a05943de86750dda01d41ae89ed0e4e148c2de85b904ea41042f184bf024d09d63858a350e1216f42dc85d513da129c33485d5086e049e0ce8275067a099433787a113de02c41428789024e036c54884431525148e1ae82550dda1cec1a68bd10f7a3ed40ac816502be0e2415193050e121c2c253814d146a1bcc2ea89ed0e4e015c33a80750422414430e92710a2627cc2f1801d2082148c56949f3833a0cf4132866f094e19d425f93ff04ea190429187a113de02c47c749ef949627cc5208a4910531c7c1818e8a8f43286c19e82650cde02c41428789024e036c53d844314f909d60ce866f1092206493b80b1016e09d450c405780ae16fc10842759092204c3d3865104e91c9e19e82650cde079c3d08727105229ac5718a09033e02c479192f09053152c41489ef089a299a414c2ed01b63a2c71c8e07047217fc3ce90151d0e39fc7f587f5080a0ffc38f8e308f43297c5008aef13f62b5a393c1e713f23a2c71c82390f4227f44148a6b16321c9c06d8473173927f64fb8a67140a2b744fdc19f1ea127e617682ef14da3e8c53449f783ce3a2c71c871f04721e747f585af1d0e16f42dc8b1e93db27b45528aa3089a27da4f6c9ed13f227ec55f8ac314b616e47d182ed159611cc4fe92e693f7191c4fd8a5715760bb42dc8fa31d163a1c56082730d6627f63d6878301fe012c10849fb93f629647d18a5d14aa36f24fdc2ed1d161c7c22689fb1f4627fa4fccaaf15562ab45298fa327d62ac24f6c84910261e9c4f689f9155e113455549ed8ca209cc1768a5714b611344f649f58e12179438586f3094e4c1451289f5158a27f42268abc93eb27d458b8b23089a281a4faca1d13ea30a45238b89176a2a624fac33d04ca27d45c58a9b149a066c17680db25e202c46418f2293eb2df452189f505da3a2c2718e7e96fb2df42268a9496fb3d440cd844d170d28765be8ba514fe28745dac19b1ea128965128bbb089a2ed25e8c2b9062e0e225cec64d0606485a5bdc67703560a825bcc569075d2dde2f981ab0bf12d261f0852b0b992b6e5e18c0105d22eb230fc58d0ee61dac79a92c10f7114362ca85ff0be51426284861f0a192b6656d8ad8966716541f283f9181241048568f328a1f143c7994b2b89aa107492a4b298daa09f41059284964f009486f925a9637082c2e54b058dbe2c120b9c173212d2c261058f70960f215464c4b05a5922154a014a7189c229c2553c6cb0db60b6c29584231aca2a9a581c3ef26492c0660d8c1d0e422f2a57ed08b0fdd2bee1f784db15e12bd60fc8ffe95e73d1497f924495e33fcc92d4aeb883e42b48cd4ae980f23a1a573c7ef15cb079c6fc4ae1984630943908bd095bf42b420f816923f12b6e56d8b490e262d1a56dc71b0e2e2dda56ccb7b16961c845bc450f88b20f4c28743bb88ae13941dd849a95a70ae4160819295a329842e740478ad6011a567c023264d2b361d98952954f082c9754a638cbe10b2530c6cb0db64102528c4510d6645a2518c297051207624ecc0250dbe4b242e481e71c6527060cf85d9107123ae19e8fe3024e1e243e048e7833608bc0dc48d585be0cb236bc4570dad23468e3912a919b44cc096810100f60f4c87048578d2636e242ac3db22e24632426c4e52769209e5a98189161d12261fc84889047))) (q (q (ReplayFast.packedGroup 6 0x1c9e2a483950e4e150c1458fb0912f23b438b88ee8e4f1524127801d0e4e16f42da877703211c9e2a481851402264439389930e2e3d4c49c4727830a2644127854907b20f2c44b89390e4e174413a887a912f28041c9872312ee3d1c97f889712c210fc4b48a7d896e10ca534c1630149093e2a48185072a26342a1828b14ce093a0c2c1850a920f641e593c114d129b62a688e494d30614127c24f1329291e1648a66849f19f450041858a92280400e8075030a291c53693ed032a1ddc330824f11f229a42a5871b131629ee33a8699208123e649f854b126d093e0c28a6d148e15249f6877711f200740ca82070632093c5104a6d948e06142988549040e28042de820b14d2152c4c487210c3629ac49b4a69948e06142a48a690f76296c440458f854a163a535d2ab1f6a4a9a47cc8ff0a9623e2534d2e5148f06142a48391148e15341d7894c948f15241c883af11b106162dc8a47140e28542a48207030a186a52fc54f12a9061629485b90a62291c5038a590b6a01d45008395003a0e4c00b8185254e06bc33a8f890aaa297c52a89ff0a9e076c4934a5f8e060e4c99f8017003630ac0af814d1935297671f8a5783d637020c2ca470b724cfc2988a0714b216d41038a010bd6295c15c93e5061a061252bca550a9e266c52b899c830b15241c880170036061464f81eb18be293c03883b2948f16d42dc8a0113d614a40c58a4714ba152452d839507263e245258fb502b20cc2523c529148e27ac2da85b90a620e541c98a5f254e3e24435886d03b621c252fca010bd622144418713110129762a48a01149e296e1c8803f0765293e4aa89590e26256a523c549143b081c30d49ff86d22412127c1e904870e4471f4207943a090c10385b5149e093c12182070b6a16e450e839514be14fc4ff8a010722281c5238a5514ba39dc5028a5b14d223cc390890094d30e541c98a6b1252250417b871b123629a44cf4a6b872a0e4c18082fd0e26244c48f894314d319947c44a5b94b623fa52eca591442153c52d4a5594aa23b252dc99b05fa24fa50aca1510d1291e00b83d104aa37aa510c3911ce5093e50e839514be14fc1274a07803a3e32103c243143a0e5452f853f13fe081c510824f87220ebc4a742078722007473b8a47040e093c0c842078722081c6e3839103de020c50383b311e9291e00b83d126b928861ec83cb144208042e84a21943a090c2de8391003a4b7c0c883b30eee1eee4a6854b12a9090e114808107b20f2c12182010b99090e1ec83cb140228743dd85cf14b627fc1c9855514ba287450087bb14420f641e585cf0d92090a510c01d106627ce4f5818e8487280450e8a5f0f7623f41ec83cb0b9e1a7c1ca853f13fe26544c68999124a1c6c38c893d12f6076c485823f0486239402e815d0a9e27cc51088b08f770e541c887bb0b86195c5238a4894cf0f641e58fbd0d0e195c2e44a5f943a180c1c883af12a529761ec83cb072a0f4484e86991f5527fe4ff8a5b87223342529ca531321296647f88fb0a9e232a4ffc20507b20f2c50e89ff00ea29842e8801d149e4a1a52bc717127d295646b872111d1294e4c787211271293e5008391039227ac1288a4d8766292e49789550e4225624ffc229010227fa524c997132a1c8449e4a47802e0f4411d824b00d528ce519897a9487220c520c15b12fd28ce4cb871f132928a634c8a2793321c6c4ca4a2593321c5c4cb4a238ada254a510c3d70722006c0798a2122de39d407b8e0094430f5c1c8801b01e603ec07a916f1c19287e1e59108943b0f641e5910a9437255450cc441128d285e448844d12a928562a78880941319840c94a07802e0f4411e824f00d50bb648f88a705da061c4894a05940a0b941748900940b23cc179894094070f2c02e831b00b5280643b80731402376a3c5c19b280e1e2c0dc4a0190ee01ec75e8e591402009443b801700ee00d46bf81eb227e303466287ef14063d0c1ff821307de0c2c7674a039402478476d85a10012342c76a91431ce128061c88e9a93ff0f641e5820515a121de4ff8391076221da4ffd257002e034c88149fd87220eba4afc947258a22424aec95f12ca224e1c9844d0882224c925895c93f710743cd49f9914e247c17a894093ef0fdc23093cc93eb18a4790486184fa082c089886093e7147c6ea49f180464cca4f7c451165527b65bb8f950be523ae33b86731cc11d063a08696911b117c2aa484588c2155241fce8b03ea3962414cb7116ea1c645b34813852e150c7db454583d6456227ac5430a8a13d438283f50bf11eee100852e8f5b3fac3c984e10d6639e487947a787161faa3d0c6990caa1cac37147898e261a448f8424586321d1415c824527c918862d286490aa24bb4422883f101a202c283862125dd1d7e32b852e88773dfc224844d16c10da6487872112190aa61a5834900d9033606682a91792057c4eb42a9819a0aa47a38369162a15cc601436986d22ae406682a91e8e1954603865b17420a943148c030abe2ff4337819d0926492c05b8be486d303340a389d68553033432c8bdd0c52300c3a38bed0876492c5f240cd8cb62e8432c8bdd0caa301c3148a33019a1c441b48bc905f647bc3d387cf087e4e341548be4819b28cc066828d0cb22f74314843f20ee2f92154c2a9157103361b48bc914663ec43af80cd1571) (ReplayFast.packedGroup 6 0x15d44ad46eb87b20f2c2e681c113290e0e0d58245140216d4513824501e216841c883930cea1a641c18fc0835706ac07888d7127a1b0e2ba892e8a0b16f449e43298cbe0ca2122c1ab01e2280412285048c8f267438b899a8a0b06ac0788a0114aa23942b888d881cb06ac0788a01002e0f4407288d70a0a23b444b872311ca237c2ff8b3b00dd141607288e5140206ac0728505003a16f47c6450591ae005c1e88a5511d21c9438d88df11de0b5e789806e83831c8438d899f0b7a2662072c1ab01e2280407282d7120a14140e089fe8a0b280428289110cea298403a890a8a0b1c6c485857312190b5e07281ab01e2081c50083d907220f4416b86470a0a19cc2b98a610bf2327410b8ce08a0b0e541c88505127a250c03a85ff1f92298449c85d919c5191e2d083910cea0e0c53045058722191c38d899500ea16f4530850511fd191e1c8899900ea16f453089030a0b08b464f42d7835603c4500801707a214140e0806f05ae0d444cd87250e3625fc59d899e86a3280447d87210e2e2cec4ce42d79402250449f87130e3e250c59d8934858729242ba8a4a83830f641e585730ade1722072c0f10586073c0e083d7002e0f4400d806f01ca1bac16b42ed86a201ba161c0f10356081c50081cf0382147c2d083d907960b0c2e68391002e0f441c1806f2016448464f8cbd06c60bb2161c1cf038201d41c8801707a201bc668900a848b147c1ec83cb0b9215d42b98a4a835703c41038a0107b20f5c1e5839303560b0412282c307120a6c148834d068e1aac7e085c90aea15cc52742c381e206ac122820b058514161ec83cb07a217fc2fb855d0b910b0e1ec83cb0b9e15ac9f6424583560b040788207003a09141c48319063a0b0c2da819485870f6450f42a382b202920d5c01d035623942de85b5032106ae0788207140223b447285ff035623a4389871f11de237c1a687090e1a2cec34786a5094e12dc45c88d311ba02dc15182c3088a2222151c34d0712057417084c5114106ae078820711ca23b40c285a107b20f2c2af8567058a238c2e888e109de1924282880d10a606ac0d7c245071106ae16282e106360c3c45088d30d261b0c23a879911b503c607881ab0546191c1ae81ae8c8f28045248a4711c90a8e0d580f1030a081c1c88e4719b633745008a611cee0d8c0d7c8e5058224f20d5c185040e0e447238cdb19ba28040d781ab14c216f473b872706c623ca0d5c1af03564fb4151853f93d6281a151ca01030a081c1c88e4701e20a8c9f683950726295415d8647127e244c47987130e3e0c044a189351cee0cac7c88f89096e198c29f464787220d8c39088fb1cee0ccc0ad888085470e44476894105920aec1b1899b1cee220c3928a41066506ae0d780f1054606ac0c282070722391c2d08a010b72232c16482bb14a623c44cd89411312246c323836309de1d82478c0f1035e16e446582c9140223c447d893f12d31c7c49a48fb8e421c8c4be48f1940206bc07885b911960b2415d8185040e0e4472388fb11e1258644e8721111d23ee1ca839107260d8c35b893f12263aa4389830305de250c453891f092219a47c448f1830a0e441058e76919f17ac30d48cb81e20a8c0d58185040e0e4472385a11402238c52a88d711da2384419836309de192446787618a0a203c3b08272835f03c450082c5058223a40d788ed0e2623bc465827510d1232e07882c105724cfa0d7c5bd0e4e232a078c1ab030a081c1c88e4719b6337450081af14c239dc1b180f10b7a1c9c46588f311f629ac9558fb51d6223c42ec89028e4f06141c88cdb19ba298473b820703d2391a078ca01030a081c1c88e4719b633745308e7706c603c449e453f926210f449940f1830a0e4473b820707ae006c1c4834b068e03c49db8924835f28041ec83cb035e299c2e78a3314920914103801b17a2057453441af830a0e4466d8cdd040e06bc50e87270a7e243e00b83d100d605340374727835e28740c282070722391c50087270bd625841b18e7712d2243c116820b120125a60d78a1d0e4e17ac4b08a010e46005c1e8806b2502296c4a54961802e0f440358a5b125d1c9e0c28391035e28740d5820719b63374953853f834243a40ec424f83d62b620d7ca01002e0f4447681af14aa235c34388970e4618949c7824e835f06ac0c28a01143a06bc2f588ef0e2a237c0b28868835f0e4466d8cdd003a005c0d7901e848b005c1e88349069601ba0d5c3951f8623941ca8fc3048a23b42a181ab0a7e14c4500801707a217944c88715049f4a0446f42458a62061410383911c8e336c66e8a0114c22a3c73b8363130506162a48185049e1c9c4b085bd0b6a09141ca801d131e3f0c0c84245849e25842da85bd00ea06142a4820707b20f2c1ca801d07a225a42a882450cea1a6484e8a611f360652548c5e50a7d09162da85bd00ea28044c8871b13062a3c12292a70c35091600e824503292a3e1ca86770a86298453fc28b1eb126461ca89931f8623ba4c1c39512723f0c46b49698b6a01d45008395130619dc29f85430bca2984145829713160e2438d893692c315241ca8185049e1c9c4b089690a7e17945008391075e293a4b4c391131e15444c18b79129d2586393824f030a15245008961131e294c4c8871f12ee059443d4961872a14fc1ca8fc30bca23a4476871311dd)) (q (ReplayFast.packedGroup 6 0x226c236c43f12d9113618b822b01e203945008391089a05741e583d709461a244ca89990e26265a18bc317045603c40728a0107221b9c226ce7d132d0c5e08a80f110fe08ac07880e514020f5c1c8801b029a057c87380a522c609a47cc897b1162249446180db1c26322470090410d6a265c34c914713321c644ca422b81e20c5c115837d01e203941c8818511f90c5e18b831b063a280400d80a50156058c2a08a3286930074162855a861f007432e8a08849b2cfc055424383964cfa0d7c3490a0503c602e80e501e20b142af81af049a0c3c1218a030f7a4f949538618848701740788571035e09342af82c501ca0f641eb83cb07a205640a6816504ea132430c85fd27ca0c7425082428093057c024430f835e0394078824d0422007402e85670ae63e1a0d7c05d01e215c40728391045606bc10388f4835f08ac1be846d11e903c607283911d2e01d450080f104560c3c0d7837d08da11340b2886a88db0e440c2444d86e60dec1be80e514020e541c9801b11fe23dc38c871f1206240433a869908da1b74370831f8cbe02aa187c0f1045603941c8820711fe21ac0af81651116113447b422b879608aa078c0f101ca0c3c373824d208a0842187c0f1049a039450083cb061e142413a881b04210c3e1c88e9702ca220c128c6b51ce503c612680e507223a5c02e8a01062e0c6c187831d0c3203c40b2815111022194441887110de219c35982ab01b62e72078c01b06360c7418b837300ea005c28486750bd602949be906480bb039402e80f106fa18720d7c37d07220c6c18f815d253e23fc480871f11ed01fe25e8f9080bb0e4407881af079601fc126805d01ca092e103886a841f0e5454841af81ca03c41c88e9700fe185410785eb27ca0b1412581af1cee391c0fb821110d506be072807f01e2185410785eb27ca0b1412581af072a29fc2a183910422081c52c424b94020f2c02d8f5702ba1b9c284420f872a29fc2a180f101ca18540d7807f07b20f442fe87bd041e285443d420f81ca03c403f83d907a218541ca8a7f0a8617f41a6838907223a5c500801d1cee1ad444186991f462b4a0d7c3951f8629ac128861481e321fc03fc0e5072201fc0d780f100fa2b32078c0f100fe092c0728210835f092c30e407f81ca01fc12a861c80ff03c407281af072223f4103807f1599081e94b81f3164906be07880e507960e440ac88fd00c237246d68e4903f638da078c37d02b2057c0b280e501e1061694f8e9681e3280400d80a5063220cc30e8a3281cb28041c8818501e206bc0728ea1040e0e4466d8cdd14c20f5c1e5801b02b205340b2820f094203ac6e38ea91c22138407b88ae840f081c078880f01ca057c00d93e502b20c5615c80a481cb06bc07281b10629203e48780f0862b0e4400b936726ed06be0d783148a13142440789810e2625fa407c7190e3e267a284c99b133a1c544be4209802e0f440b28208835f06bc07880e503620c5c2844127917e22bc4918127112906be0788207062a0ae40d74505a78e1fd2121cefb129508ae030815900b906ae2b8892e81e306ac10581ab048603c407281b1030a081c500839111e608ac482893d00ea141466e8a611282281c49f8713119e250a282c1b10a1106ae07281b103561414284c01d262914160788243035623cc0c2839103d239da0d5c0f10a0a2504500801707a214240d5893f0e3e4a0449a41ab87b214141e581ab031a1724419855f101d14260c285a101e206ac0c689370a12202440883d90a0a0f2c2e480e5040e1c9c49c88490baa186c407c0f10356063449b80e5030a16842848939101e1e440d88391228e24fc2bf82b5253a4802393c3950bce30b2282c0f10a0906ae07281b1003a3e9407281b114020f641e5801d032606ac2dc93c114911bae06d8e008487081c1214569925e07042b68a48848b15b44ac422783821baa078c391040e03c471f41c18ad2159c52540f1844e039411880f11402091451281c10c8e15c439347618ec2267c38e897e8ec31c8c38b89808e4f256438b895a848b089c078835d14020f641e582450b921bae5118a48848b03c411380e50bfe1bac8a382448dd728041b1822f06ba0e544ff8f07260a4b64529868f0d4a129c0ce83830dd623ec3908351096e220449388c512de056c05b84c511651bae4cd8883125225fc0ad814f02c222d44638f51113d0e0e39187251335089e50080e5045e03c41ae8207044e0e0c4ff88cf149115ee47d899b0e4a25fa1c1cf4710664bfc172c01b0151089e50080e5046203c400d81c10c8e20cc97f8f47015103c60c2820714020e440788cdd19b6391c53083631ced03c6072820714020e44078831504d21984113838320821a6434f857b046238dc17289270e3624aa2bdc1c111fe16f44ca41c18e3607044814383993e0d8c65e422784d20d740d8839107a20c8c530867705360a7c33a8c9f0a1a08c4113906a862b0394122c1b10357007428f819281cb091407280f18caa19cc1ec83cb072a0e441c983d100363ca48a38fe9050e42749dd40e58356091407280f1030a168450083d907960e541c8839307061bac5fd8f0706ae17342bd91e7062a061c393872512f612dc4b6843d0652258a393c987131e249c48c84ef054a0b8c32887608dd7280407881ab07061bac39388e90aea2552393c71b11de) (q (ReplayFast.packedGroup 6 0x78e49984411269070607881b981e6006c055865f07220e4c21641b785ce1baa030c0f101e6016c500801b127e042c0308123891e02ac50080f100b624fc085848f01ca06ac079801b0246029a0d5c6610d3e0c4c3714123821603cc1eb8391003603bc49382e704fa380406d810f82962312030c3910726298c07286e701e203cc1e583911d2e043c191806111fe357494f410f81e6006c055410b81e6006c13f897d0cea1a6415980752082197c7e340f180b6039450083d7072a00741c980f10372048c0f1823b0216043c24a849704fe19d434c81ab12fa0acc03a86dd20823e8c187819503960b5a0d5ca0100b603c40dc812303c608ec085810f092a09fc34c86750e4a25ec03a9041061e15d44a5410f803a292416181c10325042e11d81e3024606e4078805b01ca28041ca8391035614bc312865d1492042c48c899b0c8e0a942c7820f260a1eac52983690f1e06dc52a818911fe076c4938a3506a6043c16f41b7833e0e4411788e7036e297c01983b2821703941c88a0103c6016c0d583950a5e1974524812301e21c840858f9f110506ae11d81e3024606e4078805b01ca280400e8193032a092c1218725072a3f0c1c88495064e06ac4bd89770492152c1438e76849708ec00e81950326078c09181b901e2039450083d70496125424b832712fa0acc12482d7a3ee0842125c23b003a064c0f1819500b6039450082439492092430e423b83c6048c0dc80f100b603945008391003a0b5c5248e9704962954121823b0e421ad4323820f14a6094498489870a9a39da128c39507224c7a11dca0103c6039407881b902460b5c11d424b81ca0e4450081e301e206e409182d71d2e062c0c3810b0e42261c2d288fe8487039450081e300b603c40dc812305ae15ec00b809d02b6440c1c883b11495078e072801d0496078c7338227872a0e4432b85670a5d078e0f18123037203c40728a01044e12543d08242844f092c02d80e514020e541c8801d228e089c0c9424ba5ca092a0f1c251140203c40f1805b01ca0e541c8801d2612089e32b82270a5d0946078825104950c5600e89f303290b5e5008495064a19847d3827e85671c944ca428786c6391a13fc27f13021c6c4be427f8e4a1c744ce424393321c744bd41e38ce606e41ca83930dba0a1c79441ab92ea1c944c34185872215c41d7412381e20074091818503c606ac19283270329078e078801d0246061498482e100b624dc07283911d2e090c489865103c624fc128c3171e9d090e192832112821694479418580b603945008391030a25041288e9683c724dc1ca801d1226064c9718fc90f5624e4406854b09de142a0d5c05b0246280452481ab228e0b5a0d5c01d03c5061609181b901e2016c24a8497126a24c449e805b003a0614223893f0eee3c020c2c05b0356111c49f4123837203c402d80e514020e541c88123030a125432e86e3126a14bc34c89430e3224f42b3893e830b016c0728a010ad225041c88e970d6a0e5473b852f0cae19f449f412381e2016c0728a0102460c9c0fe83150ad21872091c0f10372043c02d80e514020e541c888f30246061413f85690a5d06164a08a01003a0cac0c789eb127e1c4c78789428247048c1ca839124820c941218184837303c402d80e5072200740dc82b312821b9c1928327031e06547ce893c8567280407283911cfa1ab402d801d06ca292415986c30ad24c22159ca0101ca0e44356805b14923a5c359893f0e26250c754820f1272153c52a82b30c390d961c88a0101ca39f41ca8315062e1d7c50080e507220c5473e801d25ca4c2218bc01d0ace15cc984431580b624f216bca01003a15a44978577032506e60788391140203940dc81131cf9092e7a5895284570e4c53e41b981e203945008391003a08ac0dc86e7064a0c9c12581950cba3e7451486e0849706e407880e50dce0c9c00e8325031d06e611580f104762802085ca0113361c6c4cf80e50722016c5248e97120206e41258369045a0acc0c281f103b638dc494810b1e1d0ace1c881cb03922932125c3570bd609020dcc9011402266c38d899f0562016c52480e5072a0e4400e839311da06440c782310cca14bc7c485490ab224a45298335140a06740dc878d0fa20d9211dc383148508ae115823a848b1964216423b81ca0e541c8823b0cae0914297423b803a451c0c98f4b12b108ae07880e5003a1b9c32a8325064e06541ca83910a5e15bc99f40f181e222cc1159147114908ae00d8271014a03c4459801d1e8e4c4c32b92e9116103c6078805b114e039450087210e4a1c6c45a88af116e1cbc32f88ab0896221c457816110c903c602d88a71402005c1e8805d01e222cc392871b115e22dc4588bfb05ad03c602d88a700ba03945008395072619cc07888af0e3a22c445b80750dba1e82078c05b114e017439f8887091e22ac1eb83cb07260f1c1469077087e22b202eca0107ae0f2c00d88b509461c8445985412635016e078831702ba22c4115831702ba006c226834d02c6016c18a838880b70c5c0ae801b07ae0544075822b089a3c341e5816500b6058c02e854901ca0e44114823b040e21ac438886d10ce218c123826501b621a464382b30f1508ee18b815d04560f2c0b2805b01ca0e4411d824a889b0c5c0b1822b01e203941c9844d0dce139c247843312c6) (ReplayFast.packedGroup 6 0x294a02ec05b133e2804059835d13360ac405d8989149629241c8805d0bd603944ff88190f220ebc2ba88e714a9017602d899f140202cc2bd835d13360ac405d8989149608ac4b88a49072246644948445087a0ec41d7889f12ce00cc2b085750142294c52a805d1235039652485d50bd617944ff8a53033e20e205dca0106ba02cc52580b314020d74524839116f102ce02d80b312b215b44fe40b380b602cc4cb40b7803615043cc810f1fdd02ce02d80b30ae22562059c05b106625647a5801d032501fe2b892fe80bb15340ce82e30375016e500872300b602dc03f805d0ec2039498286251fce052a02ec07f00b602dc02e80bb01e20614393895b04564c14312868f0d4a4c4c7f388d9128a253444889471242253c156819d0c9602cc338840704ca0cd43d940f1817628041ca8a2512c626141158f070c96254c4b6898d1e9619c42038a6d09de451c48b82630b1e1e943d58763101a1abc28340bb9402195c9898123144a258c44d822b08d901fe02d80b71402042c0ab805d033201fc512818512b501fe1ec83d1045601fc59d80f10d1e06ac05d8f97024617da0d5c3d113fa06142b292fc817717544a988d9128a25344a389210bca192c20382650176253a0cccf4b12b603c43128fe712a5055e50087230331052e0ab814a8333039497281990297052c4ba8123824614fa0ccca0101ca055e2b8894a829713ec00e8f0080bb0e441c98659021e017421641238b72089a087c3910726124412240ff872a253c7e488d8816f2804390835d116629242bd824901fe2314091810f124e1a947c88353260a12dc38489ff12de179405b8a53033e09243908a35062224641528492821f28041ae810f12c228040ab857a821f09941ae8a010e4215ec124812301fe231419c8a49055e02c408787b5025304a42f285eb14a6067c4ff41298332280452483950a8e294c0cf819d13fe29541ab82408247280452483950cde19c4529896f0bca151c25b82970e19043e500872101fe2314058833904920d745248787021617ac09492d88217005c1e8806e81ff28040a2857a80b72804390835d003603cc17f80ff149215ec124824b021602948b180a704d2249c19a810f118a0d6425e8b0d00b5043e1c8839301b6148c235842c821703cc50080ff0af6092412582ff0e42052c462810b067202848038919021e25bc15292e7124e02dc3d28f910f0a04a2085c2ff01e6006c055896504d211d4493833501b6148a07fc0f3003603fc2a09147015503fe079801b2635016e529810b0cde28042bd824906ba292420c82ff0e42016c1ca839308d610a47c4892704ca0cd408780a1113a0abc29180db118a0d4468c85eb12de27fc059819f050a1e0c07f81db1819043e17f80f30036246405282a525ce1e947e58857021d042e3378a01049215ec1ae8a490e420e441c9842d1e92199c5889305123225bc4ff8263054a4b9c19b819f0f4a1ec405b88c501e30d648d54061887e251a02dc06100b603c4079801b01df02ac2a080a481cb265c391897a80c3451c02dc0f100b60394500839100c206ac0e081e301de29244cd8e97021609444c385a511fe3e7c440410b924e0b9c0798391065a39ca077c1c101e206ac0f18927036e006c07983d701de28041c8810b1e26231406d8c8514f6048c33081b883c7078c0e08a010e4206dc030805b072229241078a530476152c4c48b79149508ee0e080f1035624a40308a010af6006c07983d701de0e4470880db118e053c44141c1836e03c407981ab00c2016c0728a01072a0e4449f81c1149225044fc8e97041e1abc359871f14a624d414088bb06b212f438586250a5e23e474a41c180b6078c49f41b780b628040db893f12861c4c4a0823b0382016c0db823b127e28044a18713128209fc07880f300364a6211dca0100b606dc49f89430e2608ec4a041b7940203c40d58061072209240db871b125626641738075049a0a1c33e8e76850f0e541c883930dba490433b8cdd1316152c4c9424d847607020dbca010492016c13f80f1036e048c13e81b8824703c4079801b024506de07880f301ca006c09186e6835703c4079805b01ca280400d81b704fe09340d58248849b280402d81b704fe03c407980e5003624fc4a18713128206ae34f81ab049909fe13f9098836f016c500839507263e240db82870af624fc4b48940850f03c407980e5003606ac18f41b781e203cc1258f0e80c303c4079805b140201840db893f12821c4c38f8943126a092c787805b036e2804030894101ca0e4474b86b5144203c4079805b00c23fea140c91f01b61e046dc41b781e203cc50080610af609241258f0f0502018407880f300b60cb40db428181e203cc50080610af60924125826904fa06de07880f3140201842bd82490496016c524801707a206dc59d85eb250106de1c882810e42249c0db88c485030e4449481b7118d09a61ca83931e1a0a047c4424b87ae006c077807f01d5092632387210e36267a030c06103c7078c11dc0e5035603c402d8a01047609f4373423b84d2198453d801b01e608ec4a18719126a123c053893504870584439423b84d2198453d801b01e60f5c07783910e3609fc495848f014e09f40db814b1191078e07880f300b6280400d80ab014a197c80381c1091e078c392827f12f619d434c80752081)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x453c58e40b380e6045a051ceb309a23ad204ec7170e36279a030c017034e06b400f405d802e41fc9c9870a80b748c47ca8e6080370bec00d40178722005c1d8807710ed00760d085f6803719342c78c0f0d7d005e4a9807500ba018400b801b0e6606ac02d401b80c2006c4a54017925e252c4ad80170037255450b894b088e25148038a18802f1c74500801d002e006c39e895901660bfc17d88a9122a027444880a308922512059c71d14021cf44ac80b310be1f4c42d880b0d223c544a28bf3055a0abc46c88910ae64b0a059d2d701fa129c25588bd02ba251a02ec06110ee0174059815f12a601d40aa8a7a81670174030894b12b6254c3a28a010e324b844aa405d92b20174059873b12a502ce4ac805d00c2252c0628a1b0e92254a030c95300c2236407f81d512aa0704388874d0e861ce4497895912b61a440db856b0166055c0cf89068383018446c81d512aa01d4500805d12b20824497871b12b629ec32f81c083ab1d1c97240b380ba1c44321839507220e4c42d880b01662514331842d1ece11ac2d086bc833f21dc1c9819f25ad06de158805d0e2219ec43b8393129a1eec0db883d10223f7c4e092d7120e067e253843300ca251c25888bc80c321dc0308955033e076c0f189590e8628040ea871b045e256c5fd890683c701844aa894d00ba1c443a692ed125e20f41178811120e1c9c939894e83b7076c4ac805d0e9a24bc1178231120e23d4393894f031a153c8ed8914833f01844aa82b5003a005c00d819f03b6256402e874d0e7224bc4ad81e3115207041c883930cc60d3a0f1c33b0d2201743888643072a0e4417f83670fa21f3c420880b0cfe1e2435f8549128a16847b341db90ee01d43a1865d140229ec4ad871b03ab0594497419f80c225544a681d503b6067c4ac41db856a007400b801b00ba1c443a6873925da24bc4ad8847273e0cec3e9891506ce028c17f88a883ab01844aa81c1928a02ce21e844b12bd018626783930e8e02cc02e89590e7e3ca4448828d20ee01820ddc6610c7d06e634c8655223d055632f865502a906de322854b0cfd06ae32a8a7a833f0e441c98328833b2ddc5fc85f2833319cc33a8750830b0a3414e81d882ab25740aa844b089225f20aac89502aa2272062c3d707260f442199077018a13220aec393018a10d20abc5d90685016e02d805d128102de07c80b682ab111c449414b83d232420a4c205259504a627286d6824f4404129412387d24992087c2fd171d042e012839c81fb1c5425740f184460752077c6550e810176356805c81cb035441d40bb9e324aa205bcf3f1a8502c6018836c815f0f949ab40a181ea417a03fc1ef2519017602d80a1015e017449a893d00fe0b2c49785711f6101fe49e888f00fe1124498407f80fe24ba02ec0af00b6028405b805d128608ac4998243126210fc44740af814202bc0ae80b70036058c05340af814201741eb839307a202bc14c8291069a0d2c1a380bb06e6260449588c90992196c21a891d12e60bbc25640af815e02841628389003602c418d8bd101dd02c608980a1015e02c48a383308163039418a40af814202bc1238348815f02848a3831481432804057871f00ba016c0588943126a02847c884b712661114121888e81432804057871f00b602c449a80a1029e21ca050c05b01622804057871f126a02840ad88728143016c45d891f0d26229c4fc8db901b61efc3e087a90f0603f423a893101e2223c050891305564b9a078c33d04ca017402d89431402292409482b681632804057871f00ba0f5c00e8017003603c407980b10a1228cc43c834d04ea05340af88f7117e03ac44a83050216248c1328693067a215c09387bf094e0adc8c48b0d0bd625dc0cf89088163280438f80f101e60f5c00d815102ca058c0758867110a218c058810b10e102c6058834d10fe099434982f5067a36e426287bf094e0adc8c48b0d0bd621ec0cf886c81e303c40ae816510c903c600e8017003622bc0ac887881cb0d1c15c830d071102be02e805b127e26741a680af0572039413e838881cb016c49f8a0101ca03c451940af9232016c49f80af0606048a057c05b127e246407880af021e110c44e412391660564440410f92fa016c49f805d133a0f5c00d814902aa231407588b308e6042c168892682170d347d740af80b624fc02e899d069a0f5c00d87a51f9602bc44e814902aa231407588b310ae3ebc49340af8196016c49f801b0546220202ec05b14021bb402e8509015e1c4c49f80f182ca2202072c255110102be3768a0100ba016c4a080af0a1102ee1ec83d705360d1ca0240af82ca220a02eca0100ba02bc05d80b712c6451c078891b0ca63d4c8f2854901ca2562078ca01015e02ec05b89630c9601747a991e50a92254c072cf4b0aca28044cb866d0d22245c4c288e5131a098c15384ef01ca4b144b684070ec61e9440482730d6a141a072c41905c902ee4cb871512f502be02e868d12b201743468a010e2a02bc059c94b016e2512057ca010e2a0174336839312963d4c2af8573129e23640ce9147122a098c15380b3128e41dc96284b9015e224445e882d068a3c8a059ca010e2a252c21f81631121017602d893d030a24ba02dca0100b61bb438b8249144a06144ac405b86ba280402d899f016629244cd80bb131201742a4854b041e) (ReplayFast.packedGroup 6 0xbec17b4597804a3f322c7c461279515ee4ea89d30e26275a17dcae1257a308438b8bcc85ef0bdc74542e985d2309c5db42e985d20bec1778ba685d32e4c1748b988aef005c2e54193851605dc00e81928aeb18c488d45158a2a39fa2b9c9b713760ba417d89b48a2b145474145719b5238bc70380f71d190dd61ba8e7e803b061400e81d88adf0a2414b81d922ea4e8a00ecf11003914563ac8e8b09b62c021bac3750a2a3772264cddd0992377a180c22104b10bf637e84e90ead0bae60f8c1b0e362f2a087c56f1662043c5cd82eb17510bde2b882fd17460bdc5e742fd86020bf45cc4571966e2dac17d8b428adf0d745cb8b308adb0ec4624456b946a42ac16c45699fe2490a2b3c4dd0e9515860f787cc8abf118c6a3455d83624d6a2add379009915666f0867d1bcd0dfe1bf8f770ea1154e07d924c8a9f00943e1400381f2000a23cd1b91d9d0f0616783c0844f09f408980cf156d000e229841d09ba089c0018478878307a407c83c11abe1f12221c5c90d5a110a2a3c0250eb502fe2ca85f7236213dc37f80bf1e2114fe105933c8a4f09a47cd41ab88a603dc91340bb81761daa0abc1ab02ad148e155926d066d000e3fc800320b1145607c8da48a1f0f94155845b061a180428b852916650e4e06981151cd6109c05a84330725143628f850b8416124400c92ea8a1304b408042b5855e0ad2264c4d51bcd12e61f08595220e17342e88601099111f62ca83f918120f84893852b09720edc2e48f3908f9141e0f5913f0ee640543ae82350aa215342a98b6e89ff30e488242ff8972441416d4179897a41fa04bcaff16260bfc532409382f202c451b81930126025c04d81c48987213c1fc8c090162130c0c0827b002e024c04b808b010e026c0e2863f231e14f47be44c3832613fc27b84c2876b0fe41348f9b0dca189c32a84ff1f860ed441b450388f63f6a27fc19309ee20d2264c2690dc9131615582af111912f614b8f951f6d09b630383f904d912e62ca820b169112de2279132896b082c888426d87be08a413681cb0a4a473c19d44b1a266107c1e69179081a12be85883a6895b0224114826d03fa09f416a8a370a3247fa239c52b08e512ae6a380f71a95129e07b8d46892f0fe499682aa89270ecc5a943eb8fde1f641f541a5834a0d02143c08f050d124613e92ac842b402c0b3400583f2331402780050f2a3fac847920f05ea0852245c0fb1c7112260f58c5085ab0b5486d934e84ab0b6c215842322ae0f842958254890700a403b92f700d511ee874862d08f511f616d842b00520fe42ca83e10a5609a437290db0c02213c0bc8a371692099404d8192879713b477d83ca88f743a41fc82ab22c218bc9d6846888ef07bc379447581a60152239c6df163511b61f29316885310a48c6434587be0d1222ec3e508ba0aaa233c20b134d11362ca86010be5112635c84ff0b4d0e461058390861b0f94300830c856f3f4436782b6888f34fc63b90e88887134c23b4425822602b220fc4672265105e229847a880f020c80043e7883e0b6a1eec3f708ae096c08a88551a110c462cc831087b3165c9e943d7832a06141b743d180c22fe21e5c0411e9626844ee43c7810635021cac12d24310e4e2938515082d0e46300924e87070d649d1436d80f6472a1b4c4ed13b50d9e102921c86a7181c1a94365884e4caa1a9c22103b644e21a8c4eb27cd0d3e8988d2a86971aec23e902686930eb49a6434780422bd21a2c3f904120cec1db43438e0a17e219ec45109a61e8c8cf433b8756144c2928adf10490ce64ef936a866f165424582aa866b3c24792433180e64a22194d03726cd0c8e1d989a886430fe48e4431f81a64fec85e41c5838a46b20eac3f503a904e61e683c902710c6e26e831482731c1409c84cc862f1acc7c143158d7639e49cc431188c2096a133c20b04cd0c3e16d914f20f6456a038cf63224e01c41db430d8b2a44a2182d0b922a20eda181c3e705cb115c1fb825a85af16cc58342d18dce39ba161c21723490ade1fa8269056b0fd46048f2f04b508de948823685670e8446842b189c2493200bc01727b50abe00b89f6855b005c24140bf802e02fa0d2c0170349031e00b80c68127005c04942ab802e3cca153c0171e590a9600b84b48547005c8f54287802e45fa142c01727090a0600b915284ff005c2f64273802e408a134c0170d35099600b91ae84c7005c2f1417f802e05fa12dc01707b905ee00b817a803f005c00f425584162a9c2e842158f2a3fac8478ceb234e468c907846f042a148a129c20b221909460478554849b47843f7824b998a1e54061424988a24812123c77f0f4d09161b18b42821b083408642438176313a120d1a7244908ee0f6822a845f1aa416e422b801e3cea113c41d09ba484a107c60b2255082600b83ab07be0fe484d83a50a3212242128aea83c74f0c28641db8cee3bf20d5c5950c1a0fe48508c090a7206aa0eac6fd13d907068c5834082af055c88c41b78d6a423a0d6c0fb1e4d06ae00b859507f20f942879134834f1aec2d590471895067e1ff87ef1fd61e7a0aec20107c214ac1d381cb04b5055e1fc85ff0b2a32fc1108201039617e412c8699165a1cc47cd410182024bd20aac593042e4fbc863411780ee019a07fc1a30aba3e5207ec6d307ca36640f3813d17c60f6c41140c58b2e)) (q (ReplayFast.packedGroup 6 0x374c26d8dce82833adc2708ec080af0b2c2ca82630246198c893814100ae09dc7c8834d280218cc15481e704161edc53f8bf1045a3b52154c5cb0bd626cc3e589ae84ef015c0a082cb0b2a098c091866304ee051e2ca91e3028e0b0415c8196828f0aa430385750cee200c67c40578282449c165859504c6048c0a68147069a0bcc0f3820b00ae1edc17d923104590bce1a6867507f2172c2f5806f06820b0481b414782821654131812302ca0b2c0a381e704160bec77d860c828f05043318263029a051c7ad8197206e0ae49d18388828f057c28541418596165413181230cc605040a382f303ce082c4ea89d313861c8417d42f38c620fe42e585eb00d647fc7e29036828f0504165859504c6048c0a3827783ce082c2bd82fa828f198c131912705e60504165859523c6051c0a0801a828f0f444ea89d30af6270c4d786210645050689382cb0b2a098c091866305ea05040f3820b05f6051c0c3822d10061794918422d9baa3b047648e9510ba3a120a3c59502460fe40a3803100c645d4518805d0e1616fc3198c3a828f082c0f38f9107f214cc0a385bf0bd601741ac806e828f2b6c28a414185ea3e4433a86630b2a098c09183f90596172c2f285eb028208b413b8a3105760d040a784c1028e28aa13bd037100644f4890857114ed08b61fc91ff250208b20a0d19504ee0cbc0a09121068228c481b42f58cc61654131812307f20b2c17a833307a20f040f382fb09da125a04bc5ed012e17e46068dd51a6e06d46d745f99ad23a540da8e3e8bdb36ec6068e7287a30aec30343c1a68e0fe42ca9145206e44cc9a18a3707a22fc42fe8ec11daa3a147298e1b04260f02199c27d05eb198c2ca82630246449c165833305ea079c07382fb092e056c17785e39cfe36ec7418d251ce50bee75e8ec71bb63b3c17d8e8a8a67056c94082ef042615ba17ac333059613b417a43338cc6165413183f90596082c199819701e6056c30385ed092e106475e8ec724423b3a165c3b71066165413181230cc60b2c2998f910bc6079c10587bd07f218c4801917500d6084c2b9856e8a670b2c89382630cc616842ea85f9058a1a5c32086270c8e082c7ad8a7f27ca150c0cdc9cd064626cc0cd8533139d17e61658833003716844ea89b913ae270c348871700350b2e7a9866304c620cc16585f920fe28c4112835922ea3c2a2fcc5e30b2a0fe415585bf0bf2189431388130e1517e62f1859502460aac2df81e710663e448ca83f90d0e0a2c144870b0c66150c2fb821315b615ba2f1c8330c2a065c3128a310e150bee07d83ef0de50b2e2ca866304c6048c1fc85cf0c8e20cc10580e7065616fc15581e7059618a431282fb08d1173e164860685f704b48ba9247227a03a4109815b05f615be7428dbb1c723d0c6b142cb8d0e0b2c7ee826310664bfc924432b8b2a0fe433985f316ee17e42a19003044a024a073c20b065616fc15586a901ce15bc16c432b87f216542e585f316ee082c2a186330ad50bce5fa8bc10cca1c5c5fb426384c63d8c8b3815904c649bc1f4820d23d2198c27d852b0cca0cac1d984970bd63e441798c390bc5125e04f860d257a2f12131c4fb0a56199419583b3092e16dc32f85cf0af618ec131465f892e16e42db866309f614ac332832b07660aac2e7863b02ca18342cc84c927ee2d5a306cbed17d61c4c5f445cf8b2a145c24b85b7055614a427d852b0b9e44ec30685b90766198432f84ed05e73bec5f58bab05e62d32332cebd1d8e35fc74d89f11d9d19862ca8517092e16dc155852909f614ac2e7913b0c1a16e49cb460d87f23e4435482df052e08948d445cf98ce33446768cf10c1a33d224bc66309f614ac30c832b076616541fc84bd13da01742e284970bb2016c53f85cf0c61186675b8d791d823b244f88e948b9f057c43044978b2a27a44f68f910a560ecc27d8edf15b6197a195d0f7065616e42db85290d2e19cc295851709f60aac89d8619045e198432f432b8b2a0cac1f4820d0b9d0cae7cb85950656171424b432b8a521a5c419852b09f616544f489ed1f220caa331c0830cc50cae330832a8cc7080430189e90b2a172c4f684bd0e1618d459c83e522da0ecc2768f451e923bec2198bdb17d210f45ef432b8656197a21ac0c7086919864198697021d197e73f8dbb1d023a0c739860d804a4cca24ac495091e0c7a264c60d03d6132232ecb5d141d195e7c88ede8b4f306c2d38c1c8ca7165460485cb0db61d4a326c45f1089192e160853e8c8f20cc7a781968c8b0b0430346438eee1692317cd6d210a371230cc8330d0e0cac14486a905bd18564198fdd032d183627084db03d637a2303ca31030a076478881a10bf917b610583330656065c0c282c7020a28c416f8635108516662cc84d509c239722ccce6509b6396a17bc9e113ca1c4c4f1422d821e38e474593e10b320bdc2f5822c85c72d0459a82e31679178e73f8e391d16138c1168b4c8bb328c4160801c8a4f38e429389eb138a26c411889aa8b4f1c4c60f45a5938a278438d89e48a4f3a2c4f189e10e422712232c5bd0b76149c0cb426f8eaa1d6437f8ce6837704b48c280e908ca1a7413781bb248d08b65df822d17050bd677d82f685df0bbc5d88b9105ea2e7a177ca8d15020bbc53c409d939602744e489c68b332dac5b4872116850bee77d82e885ef) (ReplayFast.packedGroup 6 0x26c923401b808a45841db80e70c06054c518809d008a064c2df8187049e026400d424f855604dc1fa85950cea17ac15284bf06820b241638a2a813301142ca809d0246039c0a98193041616fc15382af0c0628c483082ab08be079c0c281b107ea181c2e7828f051602641858013004e43540ad84971afe427c6ed4099830e079c1098f8b00c615bc9e9817b05de18fc04c86688327011409b8603030a28c41fa8595268e461c0c983d1057617ac1a041938b2a17449a381370c06048c1fa91ff239a0c2c2f5910f099a062c0ad84130c6a413c81782dd045e14ca0a9c04501ce02740c985bf054e082c15782dd0556079c30185950246449c09b8153106606641858a2d01621c141ad419984263e2c2b788031baa3a542a38e1a82a7011409b80e7013a064c2df82ab08be0a9c10582af05ba079c301859502460fd48ba91cd06160ae41098f8b0bd6364c2b793d305de18fc0a992490cb2125c4018ed48327180c2ca8123032e40dc419830b1f1617ac4018dd51daa093c72940e78b2a0274091804505460fd42e485cb079a079c100820b0312039c0d88a31030a061c00e8193059220dc2a186390c660b640c585ef0616009c56d8d63213e36ea0c5c137191d039e15185cb04160624918883322ea039c8e641899daa3a1476086b71801039e2ca81230b96080409b820b03ce17241e691751e16084c2b782f5041608040f3859502460fd488780e7057102768938045054613ec04e85b7029b13146218cd119da33c4685802314e102762948517008a0fd42ca8c09056a27b425e864d0b8a1c0c2aa814d026e02740c580ff0bee06248e680131dda0b7c8ca810f0a4d0626031808b02fd02762ca8517008a14a415a83e90b8a05341fa8c0913da1c0c2aa864d097a04dc0c4809d04f64e2a04ec595097a302413d809d068106269cd8eed05be4654143414da14203fc1804045829a01140c4830d05d209da016c1cd005a09920c4c14d04ee011430085950a2e14a40c185c507f200a428782ab003e30244f686a322761054234414d84ee082c100820d03ce01143008595029a062451881870b920f241f085d9003a178c16487510eb228d42ca85c907c20ecc177815b0ae5053613b820b041a079c02286010b2a066413785c907c20ecc2f185950c0217241e481af18123f441c2857502b205341a08063231e0cce0958f7505de021c2bb426f833209dc02286010b2a13ec28b852b0a5217141d983f90a1e0aac60489ed0c321a8c89d8469082a1cdc730806100b50666022860104ee08340cc85950b920f841d9830d03ce09bc15f92310657375476093511d2909be0f3820d041618042ca85c907c2178c42783c922ea09bc034812d1eea15ca137d1750c0216542e483e107660f241058201041a079c13787510eb228d4299426f83ce083410586010b2a17241f085e3076609bc17aca3515b509be100832a83330fe429583b304ee17140c184fb008a18040cc859513da1be42aa82ab08b21054137861927e61cd4018805a84df011430081990b2a27b437c855504ee06340c1840d082a4fcc017803104de02a213bc0450c0216544f48c0921d23c6c022860122d60fa42ca8b49076609dc143c22f16a509de5948044813b018c143918e80af03fc8504045808a4dcc02282f5066602d402283e50b2a0bd419985c900ae00a41fc820b03ce198c066827700d60d542f590e901ae19cc1c4809c86670f94155845b0a2e14a42dc8b328647393426d8e5085eb01141f286630b2a174427d85170a5614a415590ad18ce33449888ca2808b015c89b8057008a0ba61fc859521d211ec2df8c08859736bc2458e4e855339346d78d291c7d0a066e080fb1d21066e92380a4808b066c02b86630b2a17442e591e307c200a413b806b04263e2c0228c6719a2328c6768cf119f233d40128507266508be1178280852f376c72c81eb01990a0671c81eb1b75066e13b852b00ae066c33a8045875e011213bc07700ad08be0f481ef1b5d066e02e847b00ad025e6ed883f05f501762ca83c90b6e27b202bc6630b2a16842ea805707ca46f41d982a904ee17242e88097045e17942f585e9139a275402e8649030e066a02ec3b3139a26e4328805d1462066a117c09700ae46f41d982a907ca165413b85d103ce03342bd809700ae20cc7a991bd0766006a04bc057237a198c1d982a907ca165413b85c90ba2079c0c0809707f20aac33a85e500ba11649e9829714620d649d1828117e2196c8ba41819d6e37547648d251d29025e2ca8057237a0ecc154827708ce0f942e8845d055608bc22c81e7012e05640b2815f093e10642f682ef1066060421a8a2a812f165402b8663237a0ecc154827708ce0f942e8845d055608bc1fc81e7019a172404b8497099e1214240814f02c24fec16588030cee3e2c037835b01610b2e75b8dd50eea3a5215cd1750a65033675e8ddb1d36349476740978b2a119c1f285d1237a0ecc154845d055608bc22c83f903ce20cc2e791750a66025c8908213019a376c6bf8ed51e86396204bc49f0832025a066c67307ca17440f385c908ce46f41d982131f1615bc9e982e90502033438a871d178d0aa61f28f6322ce08340ac82ab0a4612143398675092e342a13bc057237a198c294851709f60f9415590ad18ce310c66885451945015e1db805684c7))) (q (q (ReplayFast.packedGroup 6 0x16541fc8c0900361b54022805b109e053402b822f075e00b45a9401d803218042d08f9300361b4c23e805b00ae16847c980190c02006c04582fd0766016c2ca8057146216847c980190c020fe400e82c70576006c36a8045029a08bc362856b01161b4c35685e3018a171c1558061076620dc7e18b591641022e51881850e560b248018f11034217d202dc0450b423e4c00d80190da6180402d847d003218042ca85a11f26006c36a814d00ae08bc36286cf0da60cac41a84f70986064202dc0450b423e4c00d80190c021654339872b00b501c607c8da280b70fe44278b770be6024c2a140458b423e4c00d80190d8a1b4c30086ad0b2a0754038916701e6016c07f808b1ec618042ca83f90bee0114031817e80b701c42ca80190c0207542d08f93003617042e1852b09f61b1436a86d307f202e44f683b30c3206e402d409d9d06488473f408b99da33d419e8cf080e314ac1d785a11f26006c00c860100ae1b542e1828680af08042d08f9300360064300859500ae1cc403888170be646c427b823f032101c600c80570b423e4c00d87310c0216541fc89ec80af08042d08f93003218042ca8057102e302442782210602071c05f834080c33adc7648e951baa3b04024c451004a134c07d8800803300640248f6302b2459a024c5a11f26006c02483e105b60aac2438502809316847c9801b003203bc03886df07f23c6c151822f013a01842de808b0052012403b92ab00d5022e1d98f5b03022d545a7855115a901862d08f93003601c4151809d00323c6c36f822f07f203bc2ca8123076603340c04049875e012202dc8eb00b639842aa808b00c101c60a991610b423e4c00d815300e2006478d83f901de16541d98141019a16f42dd80e705560abc0c981851462066422f818a82a716847c9801b02a605da091c3f9024505de2d08f930036027400c8f1b07f203bc2ca83b3028203342dd82ab0c761914073c5bd032e0c6423240cd8bb248c2038c5950a2e14a42da85c10569006606680e7041a01c415185a11f26006c1f483f50622459c280819502ee00640cb911509fe02e47b280a8819b01c406691611fb5033603882a300e24584066807107ea039c2d08f93003616541d981790282061c2de85bb0622096c22f8189030a28c40c9818b033316f431386db1f9208bc5a78b550a962d420c9c28f053e07620c5c63f27a614f47c5836f23fe0c2a0c4c3b3100640dc7c5830a830f16847c9801b01ce01c40bc83f50b2a30249188837030a28c40d18fc306de18e431386330dca082c8eb91ff07ea0c2c2f7818a82833adc6bc8ed51ca637540a0872c82f320cc7de87770caa14fc0cb86e50b8e0aba066c07107ea16543018c09040216847c9822121420c040d184f5038e070204fce831cfe48847404071a1ee16847c9801b013e0f8416d8071090e0aaa038c09f224e0b6c2d08f93003601c43bb80cd03ce082c2de91050d323f6c17d803f0b49033604f80710b2a2d2489382db1fb600fc97c83ca813f16847c9801b00e21ddc0738595013e0f9488a83f9055a0a5c06685bd181243a43bb83b31462479c04d40cd8b423e4c00d86df07ca4454117859507f20ab41f285950b9a44542d08f9300361b7c2f180cd0646064c33a85e90bca4f4c84e40cd848a0aa204fc5a11f26006c0738595013e079c10585bd0b8e033411683f9181243a41da409f813e16847c9801b02a7054c2dd847a82a70fe42d08f930247165460490e8813f16847c9801b02460a5c03887771462479c276809e828f39640f58dda813f0ecc0c3815317d22efc38d809e824701c40e483b30c06025e2768efb17cd01c60738189016a01c42d08f930036051c2de818901ce065c419812302f212e411780970bd213b477d8b6c8313039c2d08f930036051c2de81970b7606248b3832507f20cdc232419386c62d1c38c8b4a83130fe407385a11f26006c0a385bd032e20cc091859504ce08bc23280cd055a061c03b8328830f0ecc5a68b550e4a2d020bcc0e704cd054e2648598828f039c2ca814d028e16847c9801b07c20b6c1fc82ab04d2121c17f414d87d24d520a3c12301ce16847c98595028e0fe460490e9076648c475b8ec91d2a394c6c68dd4828f16847c992dd0035048e07385a11f26006c2ca86030402096440b9145206e087c8f3819c81cf16847c9801b0b2a145c29485b50b820ad42d08f93003602762e085b50139031611782e30bc5026e04f809b05d502762ca83f9055605e44f6409b8e3a2f0a02bc0570b423e4c00d85b50b860c02022c08b0aa9006e2ca804507ea006c30086fd13da3f443bc405d9b76380c07b8e80809340dc02493f08037006c8b080448037006c02285951ea60edc893805d054e2ce404d81230b9217440f3820b1eb60664155813726820c2c22f816504ea419a04dc05d013a011202ec3b700363d4c02283cd00ba026c2df80c5026e0bcc8878165028d026e02e83e5076e006c7a9804507ea026c91885cb04160622062c6030402172a02ec04500ba1c0c33a855507ea006c2db809b0e0a0f941e683b71ea60314145837b00b60622062c13707ea4e2c1a081651042463a04ec2a309f614ac0a6409b8b2a1764100823f037a45342e5401b808a0fd42ca801b0c021bf43aa875113da2ddc2f984e5057e3f442a18627018a28f451d92488133) (ReplayFast.packedGroup 6 0x1c441fe8ff70fde1fc40f387d90ece37e419f81c302161b6427d8615102e452c03485a4809300640bd81811cd238e40248187a1ee36da024c6b7009106060c090f7078e008c6f68dbf0d6e27ba0c0c3ef09b63fdc0f78e8882f7392c73d807b25e608046e581ef1361057e00c815f02ae006465c8179841601c20afc01902be05e461c8db7004a4d24734417998721c4400c807b040a0df41b3826125b205e42a48b030fde1f640bd83c721ba37b20bdc711021613ec32185ca82f3070c769415f8032392c041807b038632d2049c093083232620abc7110dbe4d9408d820506fa4dd49de9147186904ce2708552811b0234771412388761972090c71b168903c617580f10e4a1c7461940f185d62f5c38c8bd28193044c10586cb0192142a075c4e101d603b640083bd056103ae01080251ac24dbc9508d6e81d32f0c5ff871b1805033e0f78dee819309f476f80a5015a2d6416f840f0536155204dc0eb01da0c4c9cd40979dc61354775408f9df613b4175408d90ba3baa037c3e507b6116c22c85550b9101963868707051218943434057a5fe0b6a00ec3c9264500662d080190a3e17fc2898f93002e007437e859509d204dc3bc93e3056d007600c85a11f2616542ff8017008a144c1fc8c09061e458400e80570b8e0ad432a83b100ca3aaa02bc01d002e165400c85ff008a0fe42d08f931812015c032c065010e42d202bc0190a260fe42ca85a11f2617fc604830f002e458428f85c9079a0ec4755857d228e45d418591cd0bde443c0b0815b0335007600b9161003216847c9815724d2007411785950bfe144c1fc8c09061e1fa2022c3f9044a0d0a00ec01902420f3428f85130b423e4c2ff820b07f2194c12980170b2a302418780f122c204dc1d880451d5615e40e7801d0e0a17bc0e0401d87f246c4266822508622dea00bc5a11f26007402b86c5003217fc2ca83f91812144c367863f002e06bc078838506ee05dc805802f011e05640af80c90816071202bc595003217fc28f801d1fa216847c9815707220fe400b81af0a26302418780f101de0e141bb8177201600bc0ac816500de04ac7ba80570f7a17bc1d8857880af00bc00c851f1fa216847c9815724d20e44117851307f216542ff8c0922860c3c3a786ab0762015c34082ef0c7e023c2bb401d803217fc2ca83f9002e06bc28985a11f2630241878157024600741c482c1058a05e2034c06902a2060200ec5a11f26006428f80170bfe16541fc8c090c9605dc0af850c802f00642ff859507f2302407785a11f26025c00e86cf003217fc2ca83f91812144c362863f0a3e0e444279143061e005c0dc808d0b8e0aac20a809a811b06e407883f90a2602340e790b5201600bc03783b11e0e15e2046c1b901e20fe48a2903704f201bc890813321a9005e00e85a11f26025c36780190bfe16541fc8c090a261b1431f851f072215ac4279143061e055c934844d236202342e382ab082a104400b809b82f2019685a802f02f5005e117868300ae2dec01780170ada019406780c8811b00642d08f9302ae49a428f801d072208bc2ff83f90b2a025c362856b0a2630248a1830f011a1d5c1d88057135e2d0459e815b05ce29ba046c0190bfe0fe400e844d0b423e4c0ab92690a3e0e44117856516a5007600c85ff0b2a0fe460480ef012e0fe400c85130b2a16847c985ff1812450c187815724d2147c00e809b045e3bc40c3808d0d32479c51a8f9b070647fc2e382ab0a1211a2046c0190b423e4c2ff859507f230248a184d9012e144c28f91b10b4a0bac112806502b6201c0c485c7055609a423481bb01d2023485a4189812e00642ff83f92362089440385a524d216847c981570b2a30248a184d905d6056c032822f0a3e475c53980ed1c5a006c6a583751ba2051e010940e813700741fc80190a2616542d08f930bfe30248a1830f02ae49a4105865707623bec276809b028e2d3200ec09707f2006400e85950b423e4c2ff8c092286055c93486550aca062411786e504d2171c5a941898032025c28f820b0089025e00c83f90b2a16847c985ff1812450c88682e9003217fc2ca8097221a079c129851307f216847c98c0922860c3c934818b0eb20ec402b8eab039e06220c5c0190bfe165404b884f221a079c129851307f216847c98c0922860c3c07892690a3e1a0c34083b100ae0a8401781890eaa29d437c863f011e005c0bd82ef0afa17bc89041898b423e4c00c85ff0b2a0fe46048097109e03c4150802f0a3e17241e6825302ee056c1994097803217fc88683f90b2a16847c98c0922860ba400c85ff0b2a144c1fc85a11f2630248a1830f0762025a0c3cebd1bb63a6c76387651d9d06064ed89e10e3227920bcc3b11d5505de1fc938a82a7012c255414d8106120a038d0a700e105067a286468243147c25a40ffa24a095202dc29300b503be14290e881cf16742c740cd8a2e0f62062c3ef095102fe9ef836081270f944ec408b80ea16c2038c1211609018600c926a80b70a7486640579b7639cc9a88e80808b451c79481cf032d00b62768efb13b500762ff859503c5006e02e80fb00e1006600c85a11f2618042ca83f9181243a400c85a11f26006c00e87310b2a18041fc8b770be6150c4f68c09109e015c2ec8092803b16847c9801b00321b4c300847d0b423e4c00e80190c02)) (q (ReplayFast.packedGroup 6 0x2d9a05ec3ef09a6114404cc979048100161f783ff0fde07e43798fff000e0012015ceb921f203a40158eb7076e35cc0da8b0f030a47d421c8be1013207e46e7409997fe2c3c413883703463d94517403f81f6055a015d23501c603a49a6802b017a02d407180e9269a00ac05e803f0132373c0fc8b6301a628442228b71057e3dbc0cb40999b9e07e45b18b5f087e034c508403f81c603a49a6802b017a079c0bc8ebd1b9e3acc0518451007e39fc07d815e807f034c6768ce90702124404c803f037e073410a417981a6079c6e78eb3014611447828e1501ee057c9fa8e7e82bf373c0abd283035902f61d080bd1d7a33a467680ce817b02f40f68b6316be10fc508803d136102f6069818d09f6109473f8dcf1d66028c22885ad0ffe06b2015d2f903ae10e4015801f104a0f24829401fa5f210bc0f680bd003d05565af8a11087e2d8a05ec4330c5202f421c828d018e1a2c0c18b710896284200fcb5f1816060c7df801e81d343e4074413581ee4082099c58710fa44c2074cdcf0a4a02d407183491ae641bc3b88f370ed63c643b98f3503f23af46748ced1d66028c22881ad1cfe044c13e838101d2424c28982d51c2a03dc9bf8c4d1a4d03ae166832c81d31dc479b81ad1cfe163413e8ced19d21dcc79a87db03f2187c3f5821700223aec9078513059a0b541968e150d5a4dfa071ce5101d63b2c07180b300e61fec7aa887d1d0600e470c8f3b1d7d038e75a80e301d204cc1cb8dd31aee0edc0fc81b50042045c4138af52026426a099c0e31d9103a675a8155026603a403e92890f5e04d20aad235026504d67418ebf0072067a099ceb51ba633d4077810a822f4124837410ba122122476640e39ca203ac76580e31eaa3ad407186f71ba63b3c6bb802115ea0d9401c40e381c603ae01a8e9281c743e40718eca81d300d475640e39d6a038c6e98ebf1aee4de483740e39d960d246e98ebf164e3a4a06fc1f92565033e2758f0281931ba47b9852d104902e61f183f9017209a417c8f732651026e1f0925926c5025e61a816505ed024e02d911a80e3085c0f5824b1029017e0fa80f500a61dcc79a814a8093012475a80490032024c04b805f1d060d8c0678e830a0a478202fc0490126017c87b8db280bf0124038809300be374a04bcc391ba5024e024801901263a0c74980e91d99024e03880490032046c04b809b01263b3204dd27d09123aba04bc0710032055c0248e451cda046c049c3f1004a1b7c0498c9280e3012403880971d3e3b7404d8e830ff6340c6ef409b8ff6377c0968711020a032472e809b2102360a04dc1eb00323bac10b8f4304963b9c3ce851f046a082c12981b123ae026a04bc07100923a4c06f87fb003237bc6f484e11dfe12dc04b40c9820a04b406440df8032012474980df1d06038c9b6854e81c7009427086b701f604cc1de880081bf006402480711d26037c07580e31cc903ae024934b1d25037e082812d0e22032603d837d266901c602480711d3e3b747119359019243dc6ef40c99dba0324741801901423baa064cedd071630e46ef802500323bac61c8ddf01ee032472e81eb0b26014c3b590930f7103266898d1100d101c6024801900e2032406f90f71bd1037e06480cf21ee3a0c7168da708a64a82067d0f71bdd0326741804b1c5a033c0fa8051198a1fbc06f80252562032206fd27d23be3a9a067ce8301be033c074c3f10a9d033e0258ef91c6a138435b80cf2701037e0258e2d1d06391475380830d6e03aa038c049003230e40388de91b4e3bfc6e28def09c2114c04bc38b01bd01c661c8049003201c404b80e3804a07ac89f8773198a405441787ef01920fc42c98217046e1012064d3511df1025e7578ea71c1e4cc407b87ef198a044c31780771349023607b924c80e302342c9808d07e21684004804900e23994722925f1bf502362d08009009200647368071810601c2042c3f302a901263888019009246247d9806f0ba60ec45ff8c010e422f0a024c0490dde02141d88c0280df01dc037408580ee2792038c711003201ec1be836700d2070c96c8673076603a2037c70d25b204d403340498092042c0388e7f06c6006475190f71bca07d404683e500323a8c87b8de5004a39fc68f8d1d1062045471484550eb603d4167821300a60c1c3b9876b04e21f2478c830901c603843568085024a01bc05281170942058c1d88a8280e3042c00c8071012e0322038c20b0032347c03840c98216012400c820b0e22044c2f883690416006461c8de51a3a07ac5b3816502c203245b9410b8092006408583ef09b6057c6c5817882f74ff41c44179a1ee37620afce7b06c643dc6e581f508021fbc3fa8cc5202a40fc11c855d1add042e61c83ef09b6006474c810b02be31ec0bc415f8dbe10043f78cc515ca48e2085c0190092136c1f78e9918721c446c58ded192a350403b83688093006404080491cc6042c73f80191d46020c9798201038637940f7808d1062045471480f5076629ba085c0191a3e01a603d8367043a086c102837d04c20de4712911b005e205c4f4817f0d960942024c15f00920fbc26d801902f601a40c390a51c7101a61c583e507de136c00c807b00be01a41e3820100462c0c3f787ed0fb20e7427d88170b9a3dec2c293611b5501a6041801900d24dec10081c3092501a6012807b07ca) (ReplayFast.packedGroup 6 0x6fc03b802901ae05ba024c1f52561010e0f68e3d1b6900f63a192a2805b00a403b92b6803f187400c861a802f00f403b802901ae007c8a480170e22015c8b0801900de00b42d2847302f500b603b9161005900f600f801722c2012200fc017003e03f438880e300ee05ac4f0867d1da1007e00f80fd00fa1ebc00b871101661b9c4f186b30215007e00b8043003e03f404787110dee2bcc1d583df0136046c01e86ad0f8e059c0c381110e22053c04b8e531f2219f45de8caf153e2b2406d8df4807b005c38886f715e6044472984e3261a19f460d803d028e30c204dc1111c721ad43888daf1ca6138c07481f30cfa026c1738b71186240145de40439c9a007e03b801f0d5a005c07e808f0e221bdc579916103160bda00fc01701fa023c38886f715e601dc8b0818b003e010c0fc818d13c5010e4f0867d1ba9007e00f801701fa023c37b8039017a138c20087ef1fd6010a05ecdbb1baa0d8c074404383f217ec2d7401f802e03f404787110dee2bcc1ef8077003e1ab435a8e7f02361f1c0b381870052062c61a837302c605440218067037e45f200fc18900ee005c07e808f0e221bdc57980f122c2062c00f8c6b0ab2377c0778c330dde379200fc71122c2062c01486f715e6278c0fc8121091e491400f89e1017a0c740b18154817b1c448b0818b017a046c18f418d93620c742d2412182422d9a078c017011e03f437b871115e601dc0c489e3099e45840c580f1063a07b4414418b8cea03bc037418981fa023c37b80170e222bcc03b89e307561b8c34c8e7f06c607dc01480d702f603c424a8b44830f1c442508b010c76169a0b3c6ad0e22133c38f87230e2a12845e9863b1865051e24792328223278433e8e52811f023c00b81110d66393a088c111011e005c6d78afd20a9044600b871101fa038c0478db11cb6397c35984df0cfa044404d816b18622a7c373832703e62dc2088c0f701f637dc23a8e7e8137026c96e8c1b02b62a7a047c0170e2201dc04784e3028d038e1d68166811f005c04786b31d65023e0718077002e03f438889e3269a0eb496e81ed0052458477d84ed16ce49c4193808f02220e0c037416b9e8e4682071c07701c5059e0e885252632160c8a385410975038e071801682af069c82383c50f460fea0a3d16106d1048618e80f082231c44697927123ce03c2085c9e30d6a3a0207ed0d7002e1c44668807722c203bc749806f266e3a62074c4e30cfa1ca482a40e38e220b4473f40cf84fa066a05ec12116e9026e550815b1839005e8b08016803b10742cb4017812a44dc04a80e3003a457c00b85a10012026c6388392813711ac2d080091bb6319c05e86d309ae026c1598be6802f00746e9809522be033c069801d002e038c77f85a1001245246ea8dd918ce374426b8451246e1fbc3fa87ed0f261d7403b934d20e206c451f80e9021610ac211915701f9042e97d84fb0aae10f42228a3881fb0f8420c83a1088503a64b58c150966175c3dc40e39b9e00768af8095225a02548af801d01c6394404a915f002e00740718e591c9e395c91b87ef0f260b6c5948419059643d2071c0e3002e042a071c3ef002e135c20087ef049610043f78cc51a0a3b1495c80ff1d11007604a915f002e452403b80d320e228fc79c8ced05b614ac0df80cd029a436c00e86c51d79033e97c82da813313ac07e405989a6006c9264005800a01649fc409580b2001472a4059812a43e40718005012a026402c8035208a390a02cc3ef073201cc088805903ce033c9448e38819f1fec1158df2813343e404c4095800a36bc04a80e301d200140674095800a396404a80770702020465180d32012059a074c0051c99026601a8e40812b001472c80e3006a025404c8e3903e2135c27580e8819f07cc0a38d548133025472084eb194e02047814095805636c40f98e391cb61144268803e805738e472782cb0d760cf2002c005006a3a5c06790450056038c1f78187006a033c0028157012a02646b883471b9902661f784eb02d6368422a84d7013105ae1f781f921d635a204ac12d27d23a6c275932b012a05aa0abc02b01c60fbc0c38035000a37240ab8d7121d637320abc0cf09d600ac0ab80e2830f00ac01a80cf000a038c03b83511d35033e00280cf006a3a5a067c005006a3a440718451030e0fbc067919f0fde469c039887c830f033c00280351d3a1fec0398e0b251239fc0afc1f7007208aa067c00501c600ac06780351b820fbc7488d6909a6057a067c02b000a038c01a8dc103f23a442698451233e00fc3f78e73198a034c13e8b5900a203dc704402b806a3a3c002c0050f2e00ac67e80cf1db100ae0c39235030e038c015800507de3b0c6eb84d308021fbc66280d325723a1c13e811300aa02b470e841901ee48820c3d00121f20014071802b1d86375c6bd802122810616003922283073f5499441818b5a07fc18a4005a1f20012099caf10fde001c8d340bd9bb613ac6e8400581c600ac05e8005026505fe077839518ad04ce6ed84d723721fb4633807701de276c6ec84eb026637420bcca450169057e0108af0817b00ac0718005017a40046e840bd88a246e43f783ef017a21f48d340bd817a11448dc87ef1fd6318463283ef02c2053c0b2908f1e4a09040cf86490d620e3c1c6893b11322304311938c82af135c0f680e98422)))) (q (q (q (ReplayFast.packedGroup 6 0xec8754093803601941d580811b5e328c72b802107e2409472a852b07ce2c2404b401b80ca006c727406782364c72032c0651ad2006c0328d7500ce09b48064067803601940338d75060a35ea033cd7503a60204049858d201a315403340939aea40340408d7503a6161c621806680cb006c03290a921823a42032c0bd0172008403280191d2e46d40498e92817b019405c801b010202f201dc02103e6431482b8cc50d5a1fbc836803a817b00641a983b7017a3b0c67e8208817b416c09691b521723afc06d8e168173019400d8dc11ba20204633834480cb006c05c8dc11d22033c74c91e10fde331484280f300420fc47ff81e70766034c74b8e951d3201ec05e80af1d263a6c33e86ef13a601944eb40d3a04a3a62067cdc11d3240940e18e96817b01ec1fb80bd26823dec73982130eb6382205ec11b06fa139c1b640b98036400405c4067816a019c2888521099642b43fa92c71ed5019e05a81150a2214848568066817302e46e880211d8a1db47ed8ec28173070c7618dd100421db4762409d87e24932049cd532189023e0988cae80cf0f7c21380b51f72128a01fc70f0be21b54197401b8036355400d8e3f21f200fc6d780210ab637d201fc463276213746d78021194611ac3538ff50fde331484282cb03e603fc72a401b803600fc8788066811b34d4699802d1a7d015e02b8d9a80fb04b489990e30a11019e040806700ef00646bd8c4300f640b482d91b502ee004c09693691a8e00b46b1806981aa1242033cd370102074c6be80671a8e020403b80691af607f426e81f301ee01f429b406980ee03dc2298c4300d20b6c30784191afe1384902407d8226228a03bcd63001f03dc229800e80cf019c621807b025a0df49ec8089025e4cea033cd7d1a6e358c07d80671af61f8c003926708c635da033c07b02b901666a7845300b101761f8936f00b311ac69f8e871a9e054c007c59303de0b3c007925c80af00b46a8403f803600fc87c808100ba015c033808100ba0df417080590b0e015c1f885d51baa318463283b709ba48dc03b87ef1ba63fac2288449234e16841c7838d12a2252449686130e861c444ab836b0d62188a02cc08100ae017485483f10fe6016202ed0a900ba015c7ed8dd680ef0df403d8c6700d501d6832925280d70fdc09b93411fca087499d405d80ae42a40e18dd680af4094025846b00ea015c1db92370fde331484280f301f601747438cc1025a3da41f091972135015e03a83b700d6449c02b406ba46e1fbc662908501e60df403d846b025a01aa03ac07b07e201d403b80210ac23a1a03ac3f1224601ec23580751c3a01de1f086f480eb0df403d812d020a01ae3ea816d09da04141be807b027604b408492f501aa0f4c1e683db05a6024c0a48cfc80cf0fc402cc19f1b75015e70e856923c100fe00d808100ae00fc87c8dd8807f0164682802100f6019c76683f7026e4d0410e809309ba07cc7fa80e5077a044c01f8e8880cf00841f784d308a200fc7448067011a387a033cd050959016603d815d1dad015e04091b5007a015c8548dd320b604b4269919f0fde1e4c7f5805903fa019c20b8dba80cf1e7c6cf405980f618c463391b280af006487c8dd6807b416c096807b240e00bc01391b523fa088402b803d0c1243640ed8e24807b008402c8ecf007a386202cc021009611ac1f783c300b206c48144057a0b604b48da80191d9638749a29242808f134c4bc92228087134c8cf894927b900f607b803c807f07ec01f403d89c21acc076403381f200ca00dd0f1003500ce0f880bc805b07c411540298b264d8200dc01b1b8235a401483f108d639cc140847680533a6400c8207207e1dcc26580191d2e39cc35d8f84803702046e08d690042006c13e81fd08d635641be807b1dbe1a7c01481cb08e20a0c7dd87fc8053164c1d9876d10ea3a5c1a789d10b6a3a4c1fb935e803733440fe807b252a3a62002c7110c0a001200bc07d0036005c0e885250226023a00bc0170052006c00b801f0702034c089827d08ea01dc8fe80ef007a18b446a402ba0f21dac85f40298c2e007c594801b80fa005c03b802900360f7c01583ad008e4982015c07d003601dc00b801f09d6034c08a803d019d006e00b802d22c201f400b802b0c2e424c00d8e4d1c9e420491a91611b3a0b6c20c8e5109a6092200dc07d246a00cc03e91610056424c00b86172102006c740805d2146027200dd1612102010c6e88dd309a6114416d841900364812021c1f50de603ec07a8e16806700ac03e801726b6158c30b80d3003e00a403b807505b6035c06681bf084610ac0a68ced0c7e015c80586c50e72019c9ce8fac8057005c00f916100fa006405c80331caa00ac7264033803201f400b801f0172010c01c802900ee0fe4035821326b600cc0d8903d1cfd02e61fc9053005201dc035922f0172050c0a280ef0ce6405a019c01900fa00e41fc802900ee01ac10991fd072a3dd400b8075006648d4108804301c603a4077817f088e08ac63740e98de626b41738a8881c70e5400c80ef1a36343c1158c8c805700ac72840db87de33ca04dc0fb03ea01443b9877109963cdc04d40cf884e32aa05ec6bb09ba055a04dc0fb0b5a0ea41a5407d80ee01f400b4097845e3ffa047c0d3019d01f60698029256a0ebc8b2406f8d7620149cc4057a6b6) (ReplayFast.packedGroup 6 0x640018009060a3a62004c00b001246f4001801b07e208a401d8dc08013000c00d83f10016002411480470a3a0f9c1d580491612455c117820f21d636ec6ed84e3080a0d8c10b92be80930fc42448c66808f000c00d824d1b81002e87b800a806f01cc8e6400b8032000c00d80370092011c01b91270006006c1db824d1ba2374c10b8593233e1fbc3fa87f1105e1d9c863800b0c16376a023c0370032000c00d804700933b146ec80191a0a0b6c20c84dd225e1f6c07f900f01f63a22023c0370006006c00483f105b60f841268dd118ce4f443fa882f270e0fdc2988311019a436a01bc003006e006a01dca5d21d500de6e080191d320fc452b90ea8053047474340258042159a005c795030a487c0238011001621f40b281e1006e08c449d400d8042146a001c003137a00ea001c019001a35f40018c39001a34dc02b80490007015c012810d000600346b180291a6d0096006802521ee34da012c00d1a8e000c6b1802500bd015e87b800d0032074c02c40498dbe00948f08ae7256100f6126803a80530094024400d801a00a402b9373004600641c58dd907e2324c20c803d08da4cac99c807f1ba500f600c8dd923c21fd4417901507e22b3c3f78023192608a42d0838b045e00f202bd0f70052374400c848d1bb100f63278593007a10243f2403d8f2a085c0f29387046a153401e4029801a07ac02b802300324ac481f80291d121b7c99c811b21261292014c0190052424c9a94029801a303420c801900464ac4682805707ca08a41fb884d08ae4c7427380291db604f412d815906c6022c2d98b4480af00340f5800d049a00649a88ec4807b00f427e87e50bbe177434a84ef0fcd00f6336866f0bc100ee001803b0406000c01d800d0036015c01e8019040a1b7c0e983ff0fde37e469b405780ae4da402c405d840a00fc36a860f06fe332202ccd75261e34da02bcd751a6e107426e879b0abd00f669b80791af5000e0018831000600ec860803d000600ec006801b0102016402b8d350032359c7418d450716164c8c987ed0fae0fbc61e908308324b1c0554059807a000c01d800d003634dc02c8079004a01ec02e8d4f1b2a0fbc22a875b059e07bc032824700a6366c0ee83210ed5017602c83970386080408a83b303de29ba02cc0f51a8d00f6001845709ce016401e81070262023c90d812b012228d48314059800600ec860800309ce115c01d800d0036015c69a801907ca359c24e92ae807b000c01d90c1003600ec01e8079001a34da01ec00300764304001803b001a006c040803d1a9e34fc012875b042602e201ec3e50032139c22b81151c7645c43e384210d92080401e83d52216310c27880cd0c7d00f61f28457206610a412d4003807643c4001803b001a006c02b803d119a00ea02bcae91a6900f600d800d0076000c02b803d00b234f41f7808c80b3006c006803b0006020402b803d00f2016403b8d9a80b3003400d803b00f2017202bcd3b00f2363a01ed1b503a6023402b807900b1000e01d92f3003600ec01e800d00fa000a032c2cf03de164c123400380ca34ec69a80031a65019600c815319fe42dc6c8403d80f600ee0068d548053473406e9341006241ca006c00d003600d487b800d007a00ec00d8daf0032395c0148023022a20c46fa80931cb20c8c04e80651fed024e01184eb0da632b424f406599262b3c0f380f5083213ec3b48e38807b00ec01e8303001a0204651811f05ae475201ec03b001a006c99c8e3908ae0f9400c8d09022a118c20c915d24c639647ae87f1080636dc6ff80f51fad00ee00680651c9d00a61f883ef1cd9003601d90c10076006c040800d007a00641cb909300f600a404c81c30766024c76d8ed31d9a136c7fb81e7012d024e00c9093013201ec1ff93530fde079c6628df924121b7c3648fb310620b744eb89bf05e24f1474140298032376401e802880ff376c1318da30b26341a014c0190716424c0e1807f004620c463380930736106405584cf07f61fb46e980291b4502ae08a807b242a434488e40939eba1fc41fd82631bb501fe03d860f0da613ac1c3875909d6045465592c302e100f622b83e5003201ec80880dd09ce02e478e8437093608748df8f80801b00ec00d8081015601ec01183971062045401e800d0766375c4d18ecb1c3a03d48dc83eb1d0d003601e883100f60e2c1a993ab1bae3b2c76b8e1d08aa072c0498e8700fe03d40069112807b01e401e8dd307de135c3608dd4807b01e4418839707160d4c01e8dd91dee368a01ec07b1062072c04983531bde0ec46d38e8303e21604167803d1be102f616781f11a4d02ae01d845700f6404409b84e7230e045405c8f1d239a03040b68437035202aa05cc07b268102663078098812f0504947409386fa07f46ac8edf20521b3496a403d8c22097c5d6403ba1e2006c040803b012600f400c80791d85024e00d803b236a374400c8dd307de11448cf87ef27aa375a032d3d7003500ee01d801b00ca024c2468023012e424c906409788c633fc07b8e1e81273b0c762807b00460e5c0e183b323c24c844e887f109f6183c3b3820122963b1c9b891cd0e1a4a4c75f40659bb2006c2468dd08077006c03c80231ba235346ec401b80ca35540328e3f21f2019400d809307560fe400c83df010236bc6518e550676432428c90ad03e6)) (q (ReplayFast.packedGroup 6 0x46f14117800233a2088c0011a4104360008d1c8217000469c410980023692083c0011a4504160008d1e8207000468940fd80023bba079c0011b0903c60008eb881df000477440ed80023902074c0011cc5038e0008e5a81bf000465340db8002377206bc0011dc1034e0008d0c81a3000476e40cf8002377a066c0011b05032e0008d6a818b000474740b580023a72055c0011d3d027e0008ea4813b000466940998002335204bc0011d4502560008d8681270004771409180023972047c0011c1502360008e2681170004714407f8002322a03ec0011c4501de0008e2080e700046a440658002385202fc0011bed01660008ef280af000468b404f80023aea025c0011d6901260008d72808f000475b40438002373a01ec0011d6500ee0008e4c80730004676403380023af2012c0011b01006e0008d88801b00046ab400b8002370a004c0011b61001e6358001800200160418016800701742764001800600046b48001001600146ba8c4318820d12002c4dd000200140039369001a000c00d8005001207e482540078016000400384d709ba138c6bb8d750b4635fa006c0f70abd002e005803d0009002e0008d7c800f000c00d8005001207e400084010fde33147f5805100160f142d5846f000d002e001801b001200140998400800f40046ba4005800234dc6208c43000a002c6ba800d0672001a006c001001635d40048003003600349b48178801b00040058d75000a310c62080090006006c4ef9329080a13ec9d0400b89ba02cc00080090006006c2d08d630072011a002c001000a3d546ba400789ae35da002c00103a6000c00d800901661fec6b1823b1a8d000600480030036001400580011b823a540fc81b521d63d0c84f83ef0426009c1858e9280030014001801b00120edc00081f920de43ac08b8773077e404c26585a909f6426a000c005076e002c00090b91ba1000600680030036002c6318c67036a00141db800909ba4f443f787f50fda1fc43c990150ece000406584b11b46001c20b8dd91b760fe40f68491046a004c109858d06164a040218dd2801b002c0028003003600246ea81f9004241bc6628fff25621fbc1f7903b1da649fc82a93d11d921ab476a83bb1d81002e001800b001a4114748400d8016000c00d80090b4201cc3fd92891c12057c739400b8006006c00485a1016600e41ff87ef1fd6001419a400787e200242c380030036114c8db9031000e4222002c00d000a00cc005804b00121684001801b045200340128005006600ec6e981ed1ba2467c3f78feb062d00ee0148dda8067003400280251dfe002c6ec8525006602d46e84033800a00340128dd30012000c00d8451233e4efc3f74005804a000c00d800904521684019803b000a3a4c74d91b90fde3fac024866b036e39ca024c00900063a4c8dc87f10ece1fbc3c984d71d360ec42d08e9109da2944359841917d64e44373403ba0020f8c2928825083200cc0128003003600242d0803b080a1fdc03987fb01663d34876803903ce03cc04f80471d7e385c2c68455059e1dfa019d0450006013c01290910006006c00483ff0fea20bc3f787951fd61e4c1f18525104a10642a480b300920024001801b1d8a0c6c744402580ae002c006802523023742012c549001a015c0198dd90006006c10b800903da0fc49e8881f207a14ec3f781b3004a3fac324908e80af411402b40499e4a423c32482c300924e1a02bc033000643e4027ce911d320fc4001801b0452002403987fb25123824739923f045501260ba8024806700cc00680490016012e6338c63068901268228032808f0024001801b08021fbc3c98feb030100ce02383f50006002409b80730ff601b478e863123fa43e47488cd11c123334019918f1ce60dec99d4047801a37440048003003607b4001801b00124f443fa901509ba00346318c6707ea08a42d080471bb6181437e87790b2213a45b383db08be14e410886c71f9d011e001800927a21fbc7f5800d18c231942a490f321f61eb42c4858b0c9e106c7f6400d801a000c00d800903f200840278cc50fde08a42d0840509c6025423c860521220ffa01dc003003608a400485a109b23bec014c60501290036014804b0016149409b800d09ce0eac8088fd9248a364c21b840b052a05a2006c0290006006c00481f90042013c66287ef0b420ffc00684052076133c3568d9709ba415476340298006006c00481f90042013c66287ef23c241bc66287ef0b424f4482a800d24fe3b140948eda8017000c00d80091b8200ec8378773105e132c0fc80211996333c2a48e9300160fbc74c8587046600a491582190c92009406285db071e0e343788fec80770024001801b1b82037c74c906f198a1fbc9e890551d22168c74d402983f208cc8378773099648ac324882f202a034411a81b3004b046429a400b8b4208a4749800515f63a6a004c0091af6000c00c800903a635a400591671886049c6ba80f30a5613740c184530206351a005c019001235f400181d30036122469b40098012002c00190011d2d002e001801b00123a5c761800b1dae00941fc80b300e61fec74380391c3a07a4121400d80720032012c003003600246eb80251d85002e001801b00123a5c00583e323c21fb401483f11d8642343fd8e1c801709346eb40098012411400540098016) (ReplayFast.packedGroup 6 0x4f4c04385ef191d01560078019001a1064139846322c2012401b91b500120154267805f21b6017428983a680bf001c0948121004206aa02ec5190019015600684230856014c139800f0616088c09b93951b26419486d805d0742432c02a8685145501760068273084610ac09b8d9302d2003c86d916121364f4c02dc539076d014e0068273001e04dc00c830b04464e548b086d109d21bf41e6845f1b26131c8329229019245dc86d80552136016c93a80530e9d016e00681370da2117c27486fd098e364c139800f21b601541ed93d280ab13cc063907680a715941db400f80a647342308703221e056c0b087790c6e18b431a800d0c4a4e9400c830b04464e5420f800f0dce3dd40734053a39a1184381910f02b6058409b800d07ee133415787790b3a18cc8da830b07460e7c029801f275d014e21b80c1051a031c052879902fa15fc2f38582801b46d400c814480130034004405187ae0642020c15701e100b6384813f005900ae167802a807f4b5417682de805b0d5c036400d83d60032015c58d0f3e114c9814025a37e000a004c00903da0462011c023141a2d942258b5a8047008c505844516c1008e21f843d1425007614e8299051a46740a3401b8c620fdc09b84e923fa01d200bc77d0ef63cd43b8826b241d004600c8002801f029c0568087105500360f98e54801704541f283f7026e115c06e87c7207245747c0829107ca0f72001c03d00030034878800d00f608a4040800300160df4000812d02020b4c9ec80392675000600083970006002c00d811306fa01ec11480810106003c1fb80b9026e3c741b6805b01ca087427482a1020e0414093812b02521acc2c3802103e604d2007d0930092003c07b8064801f04ec078802103e600ac0fe88a280172334041800f0172084c021811f00160084024400b80161d6c3f1808c801f047c00781190236042406783f30059003e08f9093001e04c4016808a801f003c032400b8eb6022a001c00100f6020c0ae400180f608a4040800106fa000c005812d02020b4c9ec933b024e026403c800680170314041813d02260df486e87d7002e010c86e87dd1e6e107403c80f70f364c1c267836d01dd000e000811306fa01ec005812d08c6000c0b6400b8002044c1be807b0452020400880990016023c07b806b012e081402e803f09da02ac77d8a97013d0046089837d01061074008810b00e61e6c26784d106da0332008d0dd0fae004400b80f70085005e1be807b045202040458129232201ac03e4011a1ba1f7479b841d040a044c04181c307722a1459482271ab2050421b86ad15162a1c220847e8003047c46680010022046c00e8096802301ec04180110196002c047802103de003c02983ed01750046041801121ba008c3f087db1ff2010a008c10b014201ca006c06f001a004406d8c39016600d405a4011802e0094071804101ae07e48378773012609f400840418226005c0718121008203fc05a4041804a0084049820b1bfa1f7c3f08f350fb6030a006c06f001a0cc4021401b808643e40624011842e132c80a8f3522e608d479584fb02e5003600d806f002e089c008812b0266010400b8011001a025408980f304fa129c039821703e601c4028835d0ee61dac26581df189a48aa008c011009d010609680552266022408082d301aa0f4c0d240118076089c00891c3025a01547e991330112040416980d507a606940b1810280230084089827d0082114c07b804d0ee61dac3b887db09963cd478c8f37002203c42c381f924564f243f586ad0066349c1c080ea8023004416180f080830084046858703f241bc10b8071203a1dcc1ae86ad1e6a4134196401b80de006c61c8042803701bc00d80e9020a03fc9858096803701bc00d81550042037c07f80ed21ba028c3eb805f1fa64644048401b8416006c295912701fe099c285829b00820d7c10b81eb165d006e5948017016e006c0a484df071627ec0398fd32266054c2278084816f02dc985808f1fa6058c05540b781ee33fc06240a382aa43749d387e080df028c01e811f017a01bc074811b02621fec0af808a80df02f40a2811f21f2046408e80070012161c05b81092266118c2279179019e106403740b7a1f2002408f93cf016e207205ec035023e005c0a5809501d204c404b906f0ee23cdc35d810d020a03ec05e808b2266113c8219178817b41bc3b58f190ee63cd407d80bc8297047c0a581551caa00843f1414b823e005c0a5922d01e5052e0f5811f207e1dcc26593cf01e1051601a80c48147028c87b8042814700f402780170092047c0a2803b023e03ec0fa903f0ee61dc479a8f370296028a0a2c0fb028a03b400ec1ef0039051607d81f5207e33fc3b98f350296058c0a240a380ca44cc231844f01464a920b1c1eb00420fcc2289155227e004478f40bd817a00b20abc6b3006500a6388802882ab005c0064153802e03320a8c58d03e640720a7c113242105361e7859d0b36436c4124149802e032a09ec13d0215050e7a3814280b70a2c02d414787ee0702037c4d100dd051604784630155050e41992ff015904f60798079019500060008374827700049ac40a38002028a099c001188904c60008ef4825f000468a412b8002311a094c0011919049e0008d1a82430004687411f800239fa08ec00118d1046e0008de48233))) (q (q (ReplayFast.packedGroup 5 0x40d41b880d8801f43c4021400d803244b4001400b825a416c4188002800f03e40f8802a8003001c005846b0001002e00a800f000e45841fb800b001a115c273901123f20f7c3508709053241dc21b83a5104a126c03383b70a3a27d2005c0070016000c00a90110076003c00383f700f63c74872802c801700f41148145000e002a00ac00701ba000a007c01f003a003c04089bd0139003e00e8015001e401c00f813709d2364c1fb925300f6051200ec01d002a003c00f840b000e002c216401d802a003c803813709d2364c00383f70c56494c03d801d086d007e83e800c8037010c01d803d013603c200ac13709d2001c00a82db07ee000c22b9069248a47e437d8e2a802b003c09b84e91b26001c1fb801b00260054018802f000641dc22b91bf0c5218d431c863d0e020ddc0d280c5006a02e4712836d23b2167c15e82e522ea063c24c852f047a02fa00dc007239a01ec06280250069003e2748137237600360018007801a43e48b08023001a001c02483cd230e1de41f08463001e00bc8da80090036007c29280b1216a04740108026803f0f34007802f002604dc8fe884b027205840ad8437014d006e0068007236a45841e691870ef20f3c007802f00620054009801f008a045c1f082a120ca09ec0a780a904220e8c028400787ee001c12d859b230e4584157800d003600fc08e8036807f4584011800d055e00640039187236a0fdc004825b0b36006c3bc804908c6008401380378a4a0532013c07f0f2e034c08880f7006d006e1db83a5022e436a003c45f055e00340078015236a4584003808101be009a003d16108be0abc006800f002a006c003811d004f12bc22f83db00a9006e0118027003600f2013c46300c9006e8b080490042003c013804d0ede1d9c928801908be0f6c157800d001e00548b0801b024e1e5c02a80fc803745840248021009a1dc479b87730996117c1ed82af001a003c00a813703f200fc00d805300ae01549e4811080af4f240834055a196209484d90db00b613e2029c4e92381006e006800f006246d48b0812f074e015c27d8f9521f6018402c8063003500fe007802f20ed00de2c68c96804746d41518035018a404427382a308ae003c017813707be41dc21b862900ce214424d400f826e0c2c006800f08ae21641ef827e801f00dc8da91cd00320c2c111939500a60154007816102b602b48a380ad0012071413e86790422008a007c05500a609cc09b800f07ee118c01f8037236a473400c80090616088c9ca8d9320ca07140ac8113023e08443738123228e043a02ac00d04e604dc007830b07ee108c02a83cd079e0e8c8c390db146e) (ReplayFast.packedGroup 3 0x43e405a80150ff6001c0474015801e3a5a005c00b0035002600580088027002c014400f801600d2006c03b001700340e1800a801b011c006800b0402020c2a483b9001600642a4800300f604540578143251e00ca006c00d001703c4007807900260004055801f0026000408180f1001e01e4055800b00fa01ec1148081010640b48fe905b0c6200bc09281f3068a389400a801d002e047a009c0130046007e2038002802701ec00f84550452020400780f1205a416c009812503e6005c08f803900d205da011c0f1001e01e4062401f8016019200bc0f5059e005c070401d8276034422a8076802b08840fe920704ae)) (q (ReplayFast.packedGroup 2 0x2600b800f018a001c00b8009003600140248021002a011c00680f1076e06d489f8f41001605443b9876f06ba047c3568f350ece044c13e901b04ba0cb200dc0070085005e0088015801a001c0218001000a20c4025804900ca11541db90b9018a0e2c0078019212645540274007a08a0044198811f001e) (q (ReplayFast.packedGroup 1 0x248008003007a004400980f100820542005c005009200040258007008600341c5800f0032013c84980151062002c03240158022003a005c45522a9) (ReplayFast.packedGroup 0 0x2c06280070086001402480210002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29571 : (runProg 6 (evenMask 217) (s29571,get4 s29571 0) p29571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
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
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h56 h71 h74 h80 h82 h85 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s29571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1134 82),Z4939,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5784 u36 36) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2887,Z7343,Z2887,Z2887⟩⟩,⟨⟨(R u80 Z393 80),(R Z4040 u8 8),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u74 Z1352 74),(R Z5128 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2356,Z6250,Z2356,Z2356⟩,⟨Z3089,(R (R Z7699 u35 35) u99 99),Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4364,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1518,Z5364,Z1518,Z1518⟩,⟨Z2553,(R (R Z6594 u35 35) u99 99),Z2553,Z2553⟩,⟨Z3247,Z7849,Z3247,Z3247⟩⟩,⟨⟨(R u82 Z914 82),Z4672,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u80 Z1648 80),Z5529,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2698,(R Z6857 u104 104),Z2698,Z2698⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1184 71),Z4995,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u74 Z2150 74),Z5850,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2923 57),(R Z7371 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4128,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1393 91),(R Z5188 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2379,(R (R Z6458 u35 35) u99 99),Z2379,Z2379⟩,⟨(R u121 Z3142 121),(R Z7744 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4476 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1543,(R Z5408 u56 56),Z1543,Z1543⟩,⟨Z2581,(R Z6626 u104 104),Z2581,Z2581⟩,Z3277⟩,⟨⟨(R u91 Z967 91),(R Z4744 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1752,(R Z5616 u36 36),Z1752,Z1752⟩,⟨Z2753,Z6922,Z2753,Z2753⟩,Z3548⟩⟩,⟨⟨⟨Z187,Z3860,Z187,Z187⟩,⟨Z1234,Z5036,Z1234,Z1234⟩,⟨(R u44 Z2229 44),(R (R Z5994 u35 35) u99 99),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2946,(R Z7644 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z554 91),(R Z4239 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),Z5296,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,(R (R Z6500 u35 35) u99 99),Z2427,Z2427⟩,⟨Z3181,(R (R Z7783 u35 35) u99 99),Z3181,Z3181⟩⟩,⟨⟨(R u80 Z805 80),Z4548,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u27 Z1570 27),(R Z5454 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2642,Z6729,Z2642,Z2642⟩,Z3303⟩,⟨⟨(R u82 Z1019 82),(R Z4847 u8 8),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u37 Z1882 37),(R Z5711 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2796,(R (R Z6992 u35 35) u99 99),Z2796,Z2796⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3890,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1253,Z5076,Z1253,Z1253⟩,⟨(R u101 Z2316 101),(R (R Z6065 u35 35) u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2979 121),(R Z7664 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4292,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,Z5335,Z1500,Z1500⟩,⟨Z2449,Z6562,Z2449,Z2449⟩,⟨Z3205,(R Z7805 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z821 80),Z4604,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1617,Z5478,Z1617,Z1617⟩,⟨Z2679,Z6829,Z2679,Z2679⟩,Z3339⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4898 u8 8) u56 56),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1937 101),(R (R Z5764 u36 36) u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2831 u56 56),(R Z7012 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3775,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z1138 82),Z4949,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u57 Z2070 57),Z5789,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2894,(R (R Z7353 u35 35) u99 99),Z2894,Z2894⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4060,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1379 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2362,Z6256,Z2362,Z2362⟩,⟨(R Z3101 u108 108),(R (R Z7703 u35 35) u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z703 74),Z4396,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1524,Z5372,Z1524,Z1524⟩,⟨(R Z2564 u18 18),(R (R Z6599 u35 35) u99 99),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3259⟩,⟨⟨(R u82 Z922 82),Z4688,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1654,Z5572,Z1654,Z1654⟩,⟨(R u37 Z2706 37),(R Z6862 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3465⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3818,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1201,Z5000,Z1201,Z1201⟩,⟨(R u74 Z2162 74),Z5854,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2933 121),(R Z7375 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4152 u36 36),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1397 27),Z5235,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2385,Z6470,Z2385,Z2385⟩,⟨(R u121 Z3150 121),Z7755,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4508,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨Z1547,Z5416,Z1547,Z1547⟩,⟨(R u82 Z2585 82),Z6655,(R u82 Z2585 82),(R u82 Z2585 82)⟩,(R Z3290 u56 56)⟩,⟨⟨(R u91 Z979 91),(R (R Z4789 u8 8) u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1762 u66 66),Z5661,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6928,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3566⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3866,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1240,Z5044,Z1240,Z1240⟩,⟨(R u44 Z2236 44),Z6006,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2951 57),Z7649,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z560,Z4252,Z560,Z560⟩,⟨(R u91 Z1429 91),(R Z5307 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2432,Z6528,Z2432,Z2432⟩,⟨Z3192,(R (R Z7787 u35 35) u99 99),Z3192,Z3192⟩⟩,⟨⟨(R u80 Z809 80),(R Z4563 u36 36),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1584 91),Z5462,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2647,(R Z6771 u104 104),Z2647,Z2647⟩,Z3308⟩,⟨⟨(R u82 Z1027 82),(R Z4857 u8 8),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1889 101),(R Z5716 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2800,Z6998,Z2800,Z2800⟩,Z3603⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),(R Z3988 u8 8),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5082,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2325,(R Z6070 u104 104),Z2325,Z2325⟩,⟨Z2998,Z7676,Z2998,Z2998⟩⟩,⟨⟨(R Z665 u69 69),Z4304,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1504,Z5341,Z1504,Z1504⟩,⟨(R u80 Z2471 80),(R (R (R Z6570 u35 35) u99 99) u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3209,(R Z7809 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z825 80),Z4632,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R Z1629 u16 16),Z5491,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2685,(R (R Z6839 u35 35) u99 99),Z2685,Z2685⟩,Z3359⟩,⟨⟨(R u21 Z1097 21),(R Z4902 u8 8),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1941 101),(R Z5771 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2840,Z7022,Z2840,Z2840⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1145 u85 85),(R Z4962 u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2102 121),(R Z5812 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2903,Z7358,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z450 65),(R Z4084 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1383 91),Z5166,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2368,Z6271,Z2368,Z2368⟩,⟨(R u57 Z3106 57),(R (R Z7735 u35 35) u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z4420,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1532,(R Z5379 u36 36),Z1532,Z1532⟩,⟨Z2570,(R Z6610 u104 104),Z2570,Z2570⟩,Z3264⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4704,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5588 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2714 37),Z6872,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1212,(R Z5018 u36 36),Z1212,Z1212⟩,⟨Z2209,(R Z5869 u56 56),Z2209,Z2209⟩,⟨(R u121 Z2938 121),Z7386,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4176 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),Z5245,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,Z6478,Z2401,Z2401⟩,⟨Z3166,Z7764,Z3166,Z3166⟩⟩,⟨⟨(R u80 Z754 80),Z4520,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1551,Z5431,Z1551,Z1551⟩,⟨Z2594,Z6690,Z2594,Z2594⟩,Z3294⟩,⟨⟨Z989,(R (R Z4809 u8 8) u56 56),Z989,Z989⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z5670 u36 36),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2781,(R Z6974 u104 104),Z2781,Z2781⟩,Z3572⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3875,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1245,(R Z5052 u56 56),Z1245,Z1245⟩,⟨(R u37 Z2278 37),Z6014,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2955 57),(R (R Z7655 u35 35) u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4267,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1470,Z5315,Z1470,Z1470⟩,⟨(R u44 Z2436 44),(R (R Z6536 u35 35) u99 99),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3197,(R (R Z7791 u35 35) u99 99),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4575 u36 36) u56 56),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1591 91),(R Z5468 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2662,Z6777,Z2662,Z2662⟩,Z3312⟩,⟨⟨(R u82 Z1031 82),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1894 101),Z5737,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,(R (R Z7003 u35 35) u99 99),Z2804,Z2804⟩,Z3616⟩⟩,⟨⟨⟨(R u71 Z380 71),(R Z4004 u8 8),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1307,Z5095,Z1307,Z1307⟩,⟨Z2341,Z6084,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7686,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4316,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1508,Z5350,Z1508,Z1508⟩,⟨(R u121 Z2516 121),(R (R Z6580 u35 35) u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3225,(R Z7813 u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u80 Z829 80),Z4644,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨Z1634,(R Z5503 u56 56),Z1634,Z1634⟩,⟨Z2690,Z6847,Z2690,Z2690⟩,Z3376⟩,⟨⟨(R u21 Z1104 21),Z4909,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1961 37),(R (R Z5775 u36 36) u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2852,Z7030,Z2852,Z2852⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,Z4983,Z1155,Z1155⟩,⟨Z2117,Z5844,Z2117,Z2117⟩,⟨(R Z2909 u104 104),(R (R Z7365 u35 35) u99 99),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4107 u56 56),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1388 91),Z5178,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2375,Z6286,Z2375,Z2375⟩,⟨(R u121 Z3132 121),(R (R Z7739 u35 35) u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4460,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1539,Z5400,Z1539,Z1539⟩,⟨(R u82 Z2577 82),(R Z6618 u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3270⟩,⟨⟨Z936,(R Z4720 u56 56),Z936,Z936⟩,⟨(R (R Z1733 u36 36) u38 38),Z5601,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 Z2734 101),Z6879,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3525⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3841,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5025 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2221 u99 99) u108 108),Z5982,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z7634 u35 35) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4192,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),(R Z5276 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2415,Z6488,Z2415,Z2415⟩,⟨Z3175,(R (R (R Z7773 u35 35) u99 99) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u80 Z760 80),Z4536,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1559 27),Z5441,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2621,(R Z6723 u104 104),Z2621,Z2621⟩,Z3298⟩,⟨⟨(R Z1011 u18 18),(R (R Z4828 u8 8) u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5695,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2792,Z6982,Z2792,Z2792⟩,Z3578⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3881,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1249,Z5067,Z1249,Z1249⟩,⟨(R u101 Z2307 101),Z6054,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2975 121),(R (R Z7659 u35 35) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4276 u36 36),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1495 u85 85),Z5328,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2441 44),Z6550,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3201,(R (R Z7795 u35 35) u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z817 80),(R Z4584 u36 36),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u91 Z1598 91),(R Z5472 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2674,Z6823,Z2674,Z2674⟩,Z3316⟩,⟨⟨Z1040,(R Z4876 u8 8),Z1040,Z1040⟩,⟨(R u101 Z1899 101),Z5752,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2824,(R (R Z7007 u35 35) u99 99),Z2824,Z2824⟩,Z3633⟩⟩,⟨⟨⟨(R u71 Z385 71),(R Z4024 u8 8),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u74 Z1345 74),(R Z5117 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2351 u38 38),Z6094,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7694,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z681,Z4348,Z681,Z681⟩,⟨Z1512,Z5360,Z1512,Z1512⟩,⟨Z2537,(R (R Z6588 u35 35) u99 99),Z2537,Z2537⟩,⟨Z3239,Z7835,Z3239,Z3239⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4659 u56 56),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1643,Z5507,Z1643,Z1643⟩,⟨Z2694,(R (R Z6852 u35 35) u99 99),Z2694,Z2694⟩,Z3441⟩,⟨⟨Z1111,Z4924,Z1111,Z1111⟩,⟨(R u101 (R u71 Z2000 71) 101),(R (R Z5779 u36 36) u56 56),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2856,Z7337,Z2856,Z2856⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1135,Z4940,Z1135,Z1135⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z5785 u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2889,(R (R Z7344 u35 35) u99 99),Z2889,Z2889⟩⟩,⟨⟨(R u80 Z396 80),(R Z4044 u8 8),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u27 Z1363 27),(R Z5138 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2358,Z6251,Z2358,Z2358⟩,⟨Z3096,(R (R Z7700 u35 35) u99 99),Z3096,Z3096⟩⟩,⟨⟨(R u80 Z699 80),Z4368,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1519,Z5366,Z1519,Z1519⟩,⟨Z2558,(R (R Z6595 u35 35) u99 99),Z2558,Z2558⟩,Z3251⟩,⟨⟨(R u82 Z916 82),Z4676,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u80 Z1649 80),(R Z5544 u36 36),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2699,(R Z6858 u104 104),Z2699,Z2699⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1193 71),Z4996,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u74 Z2152 74),Z5851,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2929 57),(R Z7372 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4131,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1394,Z5201,Z1394,Z1394⟩,⟨Z2380,(R (R Z6460 u35 35) u99 99),Z2380,Z2380⟩,⟨(R u121 Z3143 121),(R Z7746 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z717,Z4488,Z717,Z717⟩,⟨Z1544,Z5409,Z1544,Z1544⟩,⟨(R u82 Z2582 82),(R Z6628 u104 104),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3280⟩,⟨⟨(R u91 Z971 91),(R (R Z4758 u8 8) u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1755,Z5636,Z1755,Z1755⟩,⟨Z2758,(R (R Z6923 u35 35) u99 99),Z2758,Z2758⟩,Z3550⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3861,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1235,Z5037,Z1235,Z1235⟩,⟨(R u44 Z2230 44),(R (R Z5996 u35 35) u99 99),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2947 57),Z7646,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4240 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),Z5300,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2429,Z6510,Z2429,Z2429⟩,⟨Z3183,(R (R Z7784 u35 35) u99 99),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z806 80),Z4552,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u27 Z1571 27),Z5457,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2644 u99 99),Z6767,(R Z2644 u99 99),(R Z2644 u99 99)⟩,Z3304⟩,⟨⟨Z1022,(R (R Z4849 u8 8) u36 36),Z1022,Z1022⟩,⟨(R u37 Z1883 37),(R (R Z5713 u36 36) u56 56),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2797,(R Z6993 u104 104),Z2797,Z2797⟩,Z3596⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z3976 u8 8),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5077,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2317 101),(R (R Z6066 u35 35) u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2980 121),(R Z7665 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4296,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,Z5337,Z1501,Z1501⟩,⟨(R u44 Z2452 44),Z6564,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3206,(R Z7806 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z822 80),(R Z4608 u56 56),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1621,(R Z5484 u56 56),Z1621,Z1621⟩,⟨Z2680,(R (R Z6830 u35 35) u99 99),Z2680,Z2680⟩,Z3341⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4899 u8 8) u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1938 101),(R Z5765 u36 36),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2834,(R Z7013 u104 104),Z2834,Z2834⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1139 82),Z4957,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u121 Z2093 121),(R Z5792 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2896,(R Z7354 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4064,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1380 91),(R Z5154 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2365,(R Z6262 u104 104),Z2365,Z2365⟩,⟨(R Z3102 u108 108),(R (R Z7704 u35 35) u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z705,(R Z4408 u56 56),Z705,Z705⟩,⟨Z1526,(R Z5376 u36 36),Z1526,Z1526⟩,⟨(R Z2565 u18 18),(R (R Z6600 u35 35) u99 99),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3260⟩,⟨⟨(R u82 Z924 82),Z4692,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5578,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2708 37),Z6869,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,(R Z5013 u36 36),Z1202,Z1202⟩,⟨(R u74 Z2163 74),(R Z5857 u56 56),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2934 121),(R Z7376 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4156,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1398 27),Z5240,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,Z6472,Z2388,Z2388⟩,⟨Z3155,Z7756,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z751 80),Z4512,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1548,Z5417,Z1548,Z1548⟩,⟨(R u82 Z2586 82),Z6656,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3291⟩,⟨⟨(R u91 Z980 91),(R (R Z4795 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1763 u66 66),(R Z5665 u36 36),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6930,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3568⟩⟩,⟨⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1241,Z5045,Z1241,Z1241⟩,⟨(R u44 Z2239 44),Z6008,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2952 57),Z7650,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z565,Z4256,Z565,Z565⟩,⟨(R u91 Z1430 91),Z5310,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2433,(R (R Z6533 u35 35) u99 99),Z2433,Z2433⟩,⟨Z3193,(R (R Z7788 u35 35) u99 99),Z3193,Z3193⟩⟩,⟨⟨(R u80 Z810 80),(R Z4564 u36 36),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1585 91),Z5463,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2649,Z6773,Z2649,Z2649⟩,Z3309⟩,⟨⟨(R u82 Z1028 82),(R Z4858 u8 8),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1890 101),(R Z5734 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2801,Z6999,Z2801,Z2801⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),(R Z3992 u8 8),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5085,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2329,(R Z6072 u104 104),Z2329,Z2329⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7679,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4307,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1505,Z5345,Z1505,Z1505⟩,⟨(R u80 Z2477 80),(R (R (R Z6571 u35 35) u99 99) u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3210,(R Z7810 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u80 Z826 80),(R Z4635 u56 56),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1630 u16 16),Z5492,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2686,(R Z6840 u104 104),Z2686,Z2686⟩,Z3372⟩,⟨⟨(R u21 Z1098 21),(R Z4903 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1957 u104 104),(R Z5772 u36 36),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2841,Z7023,Z2841,Z2841⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z4963,Z1148,Z1148⟩,⟨(R u121 Z2106 121),Z5820,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2906 u104 104),Z7359,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u74 Z488 74),Z4088,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1384 91),Z5172,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2369,Z6272,Z2369,Z2369⟩,⟨(R u57 Z3112 57),(R (R Z7736 u35 35) u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z4428,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1533,(R Z5380 u36 36),Z1533,Z1533⟩,⟨(R u82 Z2571 82),(R Z6612 u104 104),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3265⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4708,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5591,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6874,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨(R Z1223 u56 56),(R Z5020 u36 36),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z5870 u56 56),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2939 121),Z7388,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4180,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1402 27),Z5252,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2403,Z6482,Z2403,Z2403⟩,⟨Z3172,(R (R (R Z7770 u35 35) u99 99) u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z4524,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨Z1552,Z5432,Z1552,Z1552⟩,⟨Z2616,Z6715,Z2616,Z2616⟩,Z3295⟩,⟨⟨Z995,(R (R Z4816 u8 8) u36 36),Z995,Z995⟩,⟨(R (R Z1867 u99 99) u104 104),Z5687,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2788,Z6977,Z2788,Z2788⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3877,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1246,Z5060,Z1246,Z1246⟩,⟨(R u37 Z2285 37),Z6016,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2956 57),(R (R Z7656 u35 35) u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z4268,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1476,Z5316,Z1476,Z1476⟩,⟨Z2437,(R Z6538 u104 104),Z2437,Z2437⟩,⟨Z3198,(R (R Z7792 u35 35) u99 99),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z814 80),(R (R Z4576 u36 36) u56 56),(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u91 Z1592 91),(R (R Z5469 u36 36) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6778,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3313⟩,⟨⟨Z1033,(R (R Z4865 u8 8) u36 36),Z1033,Z1033⟩,⟨(R u101 Z1895 101),(R Z5747 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2805,(R (R Z7004 u35 35) u99 99),Z2805,Z2805⟩,Z3619⟩⟩,⟨⟨⟨(R u80 (R u71 Z381 71) 80),(R Z4008 u8 8),(R u80 (R u71 Z381 71) 80),(R u80 (R u71 Z381 71) 80)⟩,⟨(R Z1330 u10 10),(R Z5098 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2345,Z6086,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7688 u35 35) u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z671,Z4328,Z671,Z671⟩,⟨Z1509,Z5351,Z1509,Z1509⟩,⟨(R u121 Z2523 121),(R (R Z6582 u35 35) u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3233,(R Z7814 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z830,Z4648,Z830,Z830⟩,⟨(R u80 Z1635 80),(R Z5504 u56 56),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2691,(R (R (R Z6848 u35 35) u99 99) u104 104),Z2691,Z2691⟩,Z3378⟩,⟨⟨(R u21 Z1105 21),Z4915,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1972 37),(R Z5776 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2853,Z7333,Z2853,Z2853⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1180 71),Z4985,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2118 44),(R Z5847 u56 56),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2910 u104 104),(R (R Z7366 u35 35) u99 99),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4108 u56 56),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1389 91),Z5184,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2376,Z6288,Z2376,Z2376⟩,⟨(R u121 Z3136 121),(R (R Z7740 u35 35) u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4464,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1540,Z5401,Z1540,Z1540⟩,⟨Z2578,(R Z6620 u104 104),Z2578,Z2578⟩,Z3271⟩,⟨⟨(R u27 Z941 27),Z4724,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5606,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u101 Z2738 101),Z6881,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3854,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1229,Z5026,Z1229,Z1229⟩,⟨(R u44 Z2224 44),Z5986,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2943 121),Z7638,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4212,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),Z5292,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2416,Z6494,Z2416,Z2416⟩,⟨Z3178,(R (R (R Z7774 u35 35) u99 99) u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u71 Z765 71),(R Z4539 u56 56),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1560 27),Z5443,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2627,Z6725,Z2627,Z2627⟩,Z3299⟩,⟨⟨(R Z1013 u18 18),(R Z4836 u8 8),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u37 Z1878 37),Z5699,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2793,(R (R Z6983 u35 35) u99 99),Z2793,Z2793⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3882,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1250,Z5070,Z1250,Z1250⟩,⟨(R u101 Z2310 101),Z6058,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2976 121),(R Z7661 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z621,Z4280,Z621,Z621⟩,⟨Z1496,Z5329,Z1496,Z1496⟩,⟨Z2443,Z6554,Z2443,Z2443⟩,⟨Z3202,(R (R Z7796 u35 35) u99 99),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z818 80),(R Z4588 u36 36),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1603,Z5473,Z1603,Z1603⟩,⟨Z2675,Z6824,Z2675,Z2675⟩,Z3322⟩,⟨⟨(R u21 Z1044 21),(R (R Z4885 u8 8) u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1901 101),(R Z5754 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2827 u56 56),(R (R Z7008 u35 35) u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3635⟩⟩,⟨⟨⟨(R u80 (R u71 Z387 71) 80),(R Z4032 u8 8),(R u80 (R u71 Z387 71) 80),(R u80 (R u71 Z387 71) 80)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5119,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R Z2353 u38 38),Z6096,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3052,Z7695,Z3052,Z3052⟩⟩,⟨⟨Z691,Z4352,Z691,Z691⟩,⟨Z1513,Z5361,Z1513,Z1513⟩,⟨Z2541,(R (R Z6590 u35 35) u99 99),Z2541,Z2541⟩,⟨Z3240,Z7836,Z3240,Z3240⟩⟩,⟨⟨(R u82 Z910 82),(R Z4660 u56 56),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u80 Z1644 80),Z5508,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2695,(R (R Z6853 u35 35) u99 99),Z2695,Z2695⟩,Z3446⟩,⟨⟨Z1115,Z4931,Z1115,Z1115⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5780 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2857,Z7338,Z2857,Z2857⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1136,Z4945,Z1136,Z1136⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5787 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2890,Z7347,Z2890,Z2890⟩⟩,⟨⟨Z406,(R Z4048 u8 8),Z406,Z406⟩,⟨(R u27 Z1377 27),(R Z5148 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2359,Z6254,Z2359,Z2359⟩,⟨(R Z3099 u108 108),(R (R Z7701 u35 35) u99 99),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 Z700 80),Z4380,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1520,Z5370,Z1520,Z1520⟩,⟨Z2562,(R (R Z6596 u35 35) u99 99),Z2562,Z2562⟩,Z3257⟩,⟨⟨(R u82 Z918 82),(R Z4680 u56 56),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u80 Z1651 80),(R Z5550 u36 36),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2700,(R Z6860 u104 104),Z2700,Z2700⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1194 71),Z4997,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2160,Z5852,Z2160,Z2160⟩,⟨(R u121 Z2931 121),(R Z7373 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4140,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1395 27),Z5205,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2381,(R Z6462 u104 104),Z2381,Z2381⟩,⟨(R u121 Z3144 121),(R Z7747 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,(R Z4500 u56 56),Z724,Z724⟩,⟨Z1545,(R Z5412 u56 56),Z1545,Z1545⟩,⟨(R u82 Z2583 82),Z6653,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3283⟩,⟨⟨(R u91 Z973 91),(R (R Z4764 u8 8) u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1760 u66 66),Z5644,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2771,(R Z6924 u104 104),Z2771,Z2771⟩,Z3563⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3862,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1236,Z5039,Z1236,Z1236⟩,⟨(R u44 Z2233 44),(R Z5998 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2948 57),Z7647,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4244,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),Z5304,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2430,Z6512,Z2430,Z2430⟩,⟨Z3186,(R (R Z7785 u35 35) u99 99),Z3186,Z3186⟩⟩,⟨⟨(R u80 Z807 80),(R Z4556 u36 36),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u27 Z1572 27),(R Z5460 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2645 u99 99),Z6768,(R Z2645 u99 99),(R Z2645 u99 99)⟩,Z3305⟩,⟨⟨Z1025,(R (R Z4855 u8 8) u56 56),Z1025,Z1025⟩,⟨(R u37 Z1885 37),(R Z5714 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2798,Z6996,Z2798,Z2798⟩,Z3598⟩⟩,⟨⟨⟨(R u71 Z334 71),(R Z3980 u8 8),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5078 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2320 101),(R (R Z6067 u35 35) u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2981 121),Z7673,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z647,(R Z4300 u56 56),Z647,Z647⟩,⟨Z1502,Z5338,Z1502,Z1502⟩,⟨Z2464,Z6566,Z2464,Z2464⟩,⟨Z3207,(R Z7807 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u80 Z823 80),Z4612,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1627 u16 16),Z5485,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2681,Z6833,Z2681,Z2681⟩,Z3352⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4900 u8 8) u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1939 101),(R Z5767 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2837,(R Z7014 u104 104),Z2837,Z2837⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1140 82),Z4958,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u121 Z2096 121),Z5793,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2898,Z7356,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z443 65),Z4076,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),(R Z5155 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2366,(R Z6264 u104 104),Z2366,Z2366⟩,⟨(R Z3103 u108 108),Z7719,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z706,Z4412,Z706,Z706⟩,⟨Z1527,(R Z5377 u36 36),Z1527,Z1527⟩,⟨(R Z2567 u18 18),(R Z6606 u104 104),(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3262⟩,⟨⟨(R u82 Z927 82),(R Z4696 u56 56),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5579,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6870,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,(R Z5014 u36 36),Z1203,Z1203⟩,⟨(R Z2164 u108 108),(R Z5863 u56 56),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2935 121),Z7383,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4160,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1399 27),Z5241,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,Z6474,Z2389,Z2389⟩,⟨Z3158,Z7760,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u71 Z752 71) 80),(R Z4515 u36 36),(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨Z1549,(R Z5421 u36 36),Z1549,Z1549⟩,⟨(R u82 Z2587 82),Z6666,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3292⟩,⟨⟨(R u91 Z982 91),(R Z4801 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1860,(R (R Z5668 u36 36) u56 56),Z1860,Z1860⟩,⟨(R Z2778 u38 38),Z6972,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3569⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3873,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1242,Z5048,Z1242,Z1242⟩,⟨(R u44 Z2242 44),Z6010,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2953 57),(R (R (R Z7652 u35 35) u99 99) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4263,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1447,Z5313,Z1447,Z1447⟩,⟨Z2434,(R (R Z6534 u35 35) u99 99),Z2434,Z2434⟩,⟨Z3194,(R (R Z7789 u35 35) u99 99),Z3194,Z3194⟩⟩,⟨⟨(R u80 Z811 80),(R Z4568 u36 36),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u91 Z1586 91),(R Z5466 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2651,Z6774,Z2651,Z2651⟩,Z3310⟩,⟨⟨(R u82 Z1029 82),(R (R Z4862 u8 8) u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1891 101),Z5735,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2802,Z7000,Z2802,Z2802⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),(R Z3996 u8 8),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5086,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2333,Z6078,Z2333,Z2333⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7680,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4308,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1506,Z5347,Z1506,Z1506⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z6572 u35 35) u99 99) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3211,(R Z7811 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z827 80),(R Z4636 u56 56),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R Z1631 u16 16),Z5493,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2687,Z6843,Z2687,Z2687⟩,Z3373⟩,⟨⟨(R u21 Z1099 21),Z4904,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1958,(R Z5773 u36 36),Z1958,Z1958⟩,⟨Z2847,Z7025,Z2847,Z2847⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1150 21),Z4967,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u121 Z2109 121),(R Z5828 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2907,(R (R (R Z7362 u35 35) u99 99) u104 104),Z2907,Z2907⟩⟩,⟨⟨(R u74 Z489 74),Z4096,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1385 91),Z5173,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2371,Z6274,Z2371,Z2371⟩,⟨(R u57 Z3117 57),(R (R Z7737 u35 35) u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R Z4432 u36 36),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1535,(R Z5381 u36 36),Z1535,Z1535⟩,⟨Z2573,(R Z6614 u104 104),Z2573,Z2573⟩,Z3267⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z4712 u56 56),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5595,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2729 101),Z6875,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3835,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5021,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2219 u108 108),(R Z5871 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2940 121),Z7390,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4184,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1403 27),Z5255,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2411,Z6484,Z2411,Z2411⟩,⟨Z3173,(R (R (R Z7771 u35 35) u99 99) u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z4528,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨(R u27 Z1554 27),(R Z5433 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2618 u35 35),Z6720,(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3296⟩,⟨⟨Z1008,(R Z4826 u8 8),Z1008,Z1008⟩,⟨(R (R Z1868 u99 99) u108 108),Z5688,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2790,Z6979,Z2790,Z2790⟩,Z3575⟩⟩,⟨⟨⟨Z287,Z3879,Z287,Z287⟩,⟨Z1247,Z5061,Z1247,Z1247⟩,⟨(R u37 Z2291 37),Z6024,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2973 121),(R (R Z7657 u35 35) u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z4271,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1483,(R Z5317 u36 36),Z1483,Z1483⟩,⟨Z2438,(R Z6540 u104 104),Z2438,Z2438⟩,⟨Z3199,(R (R Z7793 u35 35) u99 99),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z815 80),(R Z4580 u36 36),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1596 91),(R Z5470 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z6820 u35 35) u99 99),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3314⟩,⟨⟨Z1034,(R (R Z4866 u8 8) u36 36),Z1034,Z1034⟩,⟨(R u101 Z1896 101),(R Z5748 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R (R Z7005 u35 35) u99 99),Z2806,Z2806⟩,Z3620⟩⟩,⟨⟨⟨(R u71 Z382 71),(R (R Z4011 u8 8) u36 36),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5099,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2348,Z6090,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7691,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z679,(R Z4332 u36 36),Z679,Z679⟩,⟨Z1510,Z5352,Z1510,Z1510⟩,⟨(R u121 Z2525 121),(R (R Z6584 u35 35) u99 99),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3234,(R Z7815 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4652,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u80 Z1640 80),(R Z5505 u56 56),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2692,(R (R Z6850 u35 35) u99 99),Z2692,Z2692⟩,Z3380⟩,⟨⟨Z1109,Z4916,Z1109,Z1109⟩,⟨(R u101 Z1998 101),(R Z5777 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2854,(R (R Z7334 u35 35) u99 99),Z2854,Z2854⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3810,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1182 71),Z4986,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 Z2128 44),(R Z5848 u56 56),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z2911 u104 104),(R (R Z7367 u35 35) u99 99),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u74 Z497 74),Z4112,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1390 91),Z5185,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,Z6454,Z2377,Z2377⟩,⟨(R u121 Z3137 121),(R Z7742 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4468,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1541,(R Z5404 u56 56),Z1541,Z1541⟩,⟨Z2579,(R Z6622 u104 104),Z2579,Z2579⟩,Z3274⟩,⟨⟨(R u27 Z945 27),Z4728,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5613 u36 36) u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2740 101),Z6920,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3546⟩⟩,⟨⟨⟨Z185,Z3858,Z185,Z185⟩,⟨Z1231,Z5029,Z1231,Z1231⟩,⟨(R u44 Z2226 44),Z5988,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2944 121),Z7640,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4216 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),Z5293,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2418,Z6496,Z2418,Z2418⟩,⟨Z3179,(R (R (R Z7775 u35 35) u99 99) u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u71 Z768 71),(R Z4540 u56 56),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1565 27),(R Z5444 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2633,Z6726,Z2633,Z2633⟩,Z3301⟩,⟨⟨(R u82 Z1016 82),(R Z4838 u8 8),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 Z1879 37),(R Z5702 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2794,Z6988,Z2794,Z2794⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3883,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1251,Z5071,Z1251,Z1251⟩,⟨(R u101 Z2311 101),Z6062,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2977 121),(R Z7662 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z628,Z4284,Z628,Z628⟩,⟨(R Z1498 u85 85),Z5333,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2446 44),Z6556,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3203,(R Z7803 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u80 Z819 80),Z4592,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1606,Z5474,Z1606,Z1606⟩,⟨Z2677,Z6826,Z2677,Z2677⟩,Z3326⟩,⟨⟨(R u21 Z1055 21),(R Z4886 u8 8),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5760 u36 36),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2829 u56 56),(R Z7010 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3637⟩⟩,⟨⟨⟨(R u80 Z390 80),(R (R Z4035 u8 8) u56 56),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5120,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R Z2354 u38 38),Z6098,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u44 Z3069 44),Z7696,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z4356 u56 56),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1515,Z5362,Z1515,Z1515⟩,⟨Z2547,(R (R Z6592 u35 35) u99 99),Z2547,Z2547⟩,⟨Z3245,Z7838,Z3245,Z3245⟩⟩,⟨⟨(R u82 Z911 82),Z4664,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u80 Z1646 80),Z5516,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2696,(R (R Z6854 u35 35) u99 99),Z2696,Z2696⟩,Z3447⟩,⟨⟨(R u82 Z1132 82),Z4932,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5782 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2858,Z7340,Z2858,Z2858⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1137,Z4947,Z1137,Z1137⟩,⟨(R u57 Z2067 57),(R Z5788 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2892,Z7349,Z2892,Z2892⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4052,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1378 91),(R Z5149 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2361,Z6255,Z2361,Z2361⟩,⟨Z3100,(R (R Z7702 u35 35) u99 99),Z3100,Z3100⟩⟩,⟨⟨(R u80 Z701 80),(R Z4384 u36 36),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1521,Z5371,Z1521,Z1521⟩,⟨(R Z2563 u18 18),(R (R Z6598 u35 35) u99 99),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3258⟩,⟨⟨(R u82 Z920 82),Z4684,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u80 Z1652 80),Z5567,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u37 Z2703 37),(R Z6861 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3463⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨(R Z1196 u85 85),Z4999,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u74 Z2161 74),(R Z5853 u56 56),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2932 121),(R Z7374 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4148,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1396 27),Z5206,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,(R Z6464 u104 104),Z2382,Z2382⟩,⟨(R u121 Z3149 121),Z7754,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4504,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1546,Z5415,Z1546,Z1546⟩,⟨Z2584,Z6654,Z2584,Z2584⟩,(R Z3286 u56 56)⟩,⟨⟨(R u91 Z977 91),(R (R Z4774 u8 8) u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1761 u66 66),Z5656,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6927,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3564⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3864,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1238,Z5042,Z1238,Z1238⟩,⟨(R u44 Z2235 44),(R Z6000 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2950 57),Z7648,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4248,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),Z5305,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2431,Z6526,Z2431,Z2431⟩,⟨Z3188,(R (R Z7786 u35 35) u99 99),Z3188,Z3188⟩⟩,⟨⟨(R u80 Z808 80),(R Z4560 u36 36),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u91 Z1580 91),Z5461,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2646 u99 99),(R (R Z6770 u35 35) u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3307⟩,⟨⟨(R u82 Z1026 82),(R Z4856 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5715 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2799,Z6997,Z2799,Z2799⟩,Z3602⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),(R Z3984 u8 8),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5081,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2322 101),(R (R Z6068 u35 35) u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2982 121),Z7675,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z660,Z4303,Z660,Z660⟩,⟨Z1503,Z5340,Z1503,Z1503⟩,⟨(R u80 Z2465 80),(R (R (R Z6569 u35 35) u99 99) u104 104),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3208,(R Z7808 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u80 Z824 80),Z4616,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1628,(R Z5490 u56 56),Z1628,Z1628⟩,⟨Z2684,Z6837,Z2684,Z2684⟩,Z3353⟩,⟨⟨Z1095,(R Z4901 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1940 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2839,(R Z7015 u104 104),Z2839,Z2839⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1141,Z4959,Z1141,Z1141⟩,⟨(R u121 Z2100 121),Z5799,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2900,Z7357,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z447 65),Z4080,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1382 91),(R Z5156 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2367,Z6270,Z2367,Z2367⟩,⟨Z3105,(R (R (R Z7733 u35 35) u99 99) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z707,Z4416,Z707,Z707⟩,⟨Z1528,(R (R Z5378 u36 36) u56 56),Z1528,Z1528⟩,⟨Z2568,(R Z6608 u104 104),Z2568,Z2568⟩,Z3263⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4700,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5587,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2712 37),Z6871,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1206,(R (R Z5017 u36 36) u56 56),Z1206,Z1206⟩,⟨Z2170,Z5866,Z2170,Z2170⟩,⟨(R u121 Z2937 121),Z7384,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,⟨(R u27 Z1400 27),Z5244,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,Z6476,Z2392,Z2392⟩,⟨Z3160,Z7761,Z3160,Z3160⟩⟩,⟨⟨(R u80 Z753 80),(R Z4516 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1550,(R Z5427 u56 56),Z1550,Z1550⟩,⟨Z2588,Z6686,Z2588,Z2588⟩,Z3293⟩,⟨⟨Z985,(R (R Z4803 u8 8) u36 36),Z985,Z985⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R Z5669 u36 36),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6973 u35 35) u99 99),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3570⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3874,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1243,Z5049,Z1243,Z1243⟩,⟨Z2276,Z6012,Z2276,Z2276⟩,⟨(R u57 Z2954 57),(R (R Z7654 u35 35) u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4264,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R u21 Z1455 21),Z5314,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2435,(R (R Z6535 u35 35) u99 99),Z2435,Z2435⟩,⟨Z3195,(R (R Z7790 u35 35) u99 99),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z812 80),(R Z4572 u36 36),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u91 Z1590 91),(R Z5467 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2656,Z6776,Z2656,Z2656⟩,Z3311⟩,⟨⟨(R u82 Z1030 82),(R (R Z4863 u8 8) u36 36),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1892 101),Z5736,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2803,(R (R (R Z7001 u35 35) u99 99) u104 104),Z2803,Z2803⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),(R Z4000 u8 8),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5092 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2339,Z6080,Z2339,Z2339⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7685,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4312,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1507,Z5349,Z1507,Z1507⟩,⟨(R u57 Z2490 57),(R (R Z6578 u35 35) u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3219,(R Z7812 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u80 Z828 80),Z4640,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R Z1632 u16 16),Z5500,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2688,Z6846,Z2688,Z2688⟩,Z3375⟩,⟨⟨(R u21 Z1103 21),Z4905,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1960 37),(R Z5774 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2850,Z7029,Z2850,Z2850⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1152 21),Z4979,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2112,(R Z5833 u56 56),Z2112,Z2112⟩,⟨(R Z2908 u104 104),(R (R Z7364 u35 35) u99 99),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 Z491 74),Z4104,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1387 91),Z5177,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,Z6276,Z2374,Z2374⟩,⟨(R u57 Z3118 57),(R (R Z7738 u35 35) u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4456 u56 56),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1537,Z5398,Z1537,Z1537⟩,⟨(R u82 Z2574 82),(R Z6616 u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3268⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z4716 u56 56),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1712,Z5596,Z1712,Z1712⟩,⟨(R u101 Z2732 101),Z6876,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3839,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5022,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2220 u99 99) u108 108),Z5954,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2941 121),Z7633,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4188,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),(R (R Z5273 u36 36) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2414,Z6486,Z2414,Z2414⟩,⟨Z3174,(R (R (R Z7772 u35 35) u99 99) u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z4532,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨(R u27 Z1558 27),Z5436,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2619 u35 35),(R (R Z6722 u35 35) u99 99),(R Z2619 u35 35),(R Z2619 u35 35)⟩,Z3297⟩,⟨⟨(R Z1010 u18 18),(R Z4827 u8 8),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5691,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2791,Z6980,Z2791,Z2791⟩,Z3577⟩⟩,⟨⟨⟨Z289,Z3880,Z289,Z289⟩,⟨Z1248,Z5066,Z1248,Z1248⟩,⟨(R u101 Z2304 101),Z6040,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2974 121),(R (R Z7658 u35 35) u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4272,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1494 u85 85),Z5327,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2440 44),Z6546,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3200,(R (R Z7794 u35 35) u99 99),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z816 80),(R Z4583 u36 36),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u91 Z1597 91),(R Z5471 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6821 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3315⟩,⟨⟨Z1035,(R (R Z4867 u8 8) u36 36),Z1035,Z1035⟩,⟨(R u101 Z1898 101),(R Z5749 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2817,(R (R Z7006 u35 35) u99 99),Z2817,Z2817⟩,Z3632⟩⟩,⟨⟨⟨(R u80 (R u71 Z384 71) 80),(R (R Z4012 u8 8) u36 36),(R u80 (R u71 Z384 71) 80),(R u80 (R u71 Z384 71) 80)⟩,⟨(R u82 Z1344 82),(R Z5105 u36 36),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2350 u38 38),Z6092,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7693,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z680,Z4344,Z680,Z680⟩,⟨Z1511,Z5356,Z1511,Z1511⟩,⟨(R u121 Z2529 121),(R (R Z6586 u35 35) u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3236,Z7833,Z3236,Z3236⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4656,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u80 Z1642 80),Z5506,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2693,(R (R Z6851 u35 35) u99 99),Z2693,Z2693⟩,Z3437⟩,⟨⟨Z1110,Z4921,Z1110,Z1110⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z5778 u36 36),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2855,(R Z7335 u104 104),Z2855,Z2855⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3811,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1183,Z4994,Z1183,Z1183⟩,⟨Z2148,(R Z5849 u56 56),Z2148,Z2148⟩,⟨(R u57 Z2916 57),(R (R Z7368 u35 35) u99 99),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z498 74),Z4116,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1391 91),(R Z5187 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2378,Z6456,Z2378,Z2378⟩,⟨(R u121 Z3138 121),(R Z7743 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4472,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1542,Z5406,Z1542,Z1542⟩,⟨(R u82 Z2580 82),(R Z6624 u104 104),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3276⟩,⟨⟨(R u27 Z954 27),Z4732,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1749,(R Z5615 u36 36),Z1749,Z1749⟩,⟨(R Z2748 u85 85),Z6921,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3547⟩⟩,⟨⟨⟨Z186,Z3859,Z186,Z186⟩,⟨Z1232,Z5033,Z1232,Z1232⟩,⟨(R u44 Z2227 44),Z5990,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2945 121),(R (R Z7643 u35 35) u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4228,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),Z5295,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2420,(R (R Z6498 u35 35) u99 99),Z2420,Z2420⟩,⟨Z3180,(R (R Z7782 u35 35) u99 99),Z3180,Z3180⟩⟩,⟨⟨(R u71 Z770 71),Z4544,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1566 27),Z5452,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2641 u99 99),Z6728,(R Z2641 u99 99),(R Z2641 u99 99)⟩,Z3302⟩,⟨⟨(R u82 Z1018 82),(R (R Z4839 u8 8) u36 36),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1880 37),(R Z5710 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2795,Z6990,Z2795,Z2795⟩,Z3593⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3886,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1252,Z5075,Z1252,Z1252⟩,⟨(R u101 Z2313 101),Z6064,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2978 121),(R Z7663 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4288,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),Z5334,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2447 44),Z6558,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3204,(R Z7804 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u80 Z820 80),Z4596,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1608,(R Z5477 u56 56),Z1608,Z1608⟩,⟨Z2678,Z6827,Z2678,Z2678⟩,Z3337⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z4896 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1936 101),(R Z5761 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2830 u56 56),(R Z7011 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3639⟩⟩,⟨⟨⟨Z391,(R (R Z4036 u8 8) u56 56),Z391,Z391⟩,⟨(R u82 Z1351 82),Z5122,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2355 u38 38),Z6246,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3074,(R (R (R Z7697 u35 35) u99 99) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4360,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1516,(R Z5363 u36 36),Z1516,Z1516⟩,⟨Z2552,(R (R Z6593 u35 35) u99 99),Z2552,Z2552⟩,⟨Z3246,Z7845,Z3246,Z3246⟩⟩,⟨⟨(R u82 Z913 82),Z4668,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1647,Z5525,Z1647,Z1647⟩,⟨Z2697,(R (R Z6855 u35 35) u99 99),Z2697,Z2697⟩,Z3449⟩,⟨⟨(R u82 Z1133 82),Z4935,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z5783 u36 36) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2886,Z7341,Z2886,Z2886⟩,Z3747⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29571 ok29571)
