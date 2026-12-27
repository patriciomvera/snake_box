import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s25411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 9150620972045170425880) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 8590590003) (lf 1925339) (lf 1925339)) (node (lf 16175194289) (lf 10737991712) (lf 16175194289) (lf 16175194289))) (node (node (lf 106507) (lf 864777999202385950) (lf 106507) (lf 106507)) (node (lf 34637904994319) (lf 6862972514117985091624) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295834777) (lf 74772159971336) (lf 14295834777) (lf 14295834777)) (node (lf 17114816699) (lf 8707863092075386617892) (lf 17114816699) (lf 17114816699))) (node (node (lf 7895918115861830975622) (lf 131954483036212) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 999873890375589896) (lf 1564851) (lf 1564851)) (node (lf 8657805345) (lf 76971183226892) (lf 8657805345) (lf 8657805345)) (node (lf 3244303) (lf 8191345257408394657840) (lf 3244303) (lf 3244303))) (node (node (lf 18144022421519) (lf 136355549110392) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 98417297195044) (lf 12953575583) (lf 12953575583)) (node (lf 16712081609) (lf 990899676335603726) (lf 16712081609) (lf 16712081609)) (lf 3211591))) (node (node (node (lf 1204359) (lf 105562781081664) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 9297915703657241051164) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 720650709317566472) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 1071944679626948640) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980976582794) (lf 878307491728326696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622121) (lf 1135039059036438572) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967087323) (lf 792710503452491788) (lf 14967087323) (lf 14967087323)) (node (lf 1139548161054703836) (lf 14764703804) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416458905) (lf 1144016569262653498) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 1071955127001006092) (lf 8120639513) (lf 8120639513)) (node (lf 55531981545509) (lf 738675003700232206) (lf 55531981545509) (lf 55531981545509)) (node (lf 3277083) (lf 107760730112068) (lf 3277083) (lf 3277083))) (node (node (lf 999887088878043286) (lf 864777999537930270) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 96716463925156082222497824) (lf 1466448) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040960235) (lf 720660611364814874) (lf 16040960235) (lf 16040960235)) (lf 3408215))) (node (node (node (lf 4630814725) (lf 139647641542782) (lf 4630814725) (lf 4630814725)) (node (lf 97318121808009) (lf 9298023790048298139676) (lf 97318121808009) (lf 97318121808009)) (node (lf 51132995625029) (lf 8707583853505326350344) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549845) (lf 120957285662756) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 864785695783780396) (lf 1204243) (lf 1204243)) (node (lf 106114751733905) (lf 9150620987438333214772) (lf 106114751733905) (lf 106114751733905)) (node (lf 8389369885) (lf 720652914783420428) (lf 8389369885) (lf 8389369885)) (node (lf 8658083965) (lf 15972810822) (lf 8658083965) (lf 8658083965))) (node (node (lf 6862900449933387776138) (lf 1144021520621748288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026805) (lf 806241100657721370) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906676933) (lf 11006148622) (lf 15906676933) (lf 15906676933)) (node (lf 3522863) (lf 1062970465587003472) (lf 3522863) (lf 3522863))) (node (node (lf 106113677910161) (lf 16107765904) (lf 106113677910161) (lf 106113677910161)) (node (lf 1613893) (lf 98418102419504) (lf 1613893) (lf 1613893)) (node (lf 132507057627309) (lf 792718201510559770) (lf 132507057627309) (lf 132507057627309)) (lf 3408231))) (node (node (node (lf 4764852231) (lf 878300893853155356) (lf 4764852231) (lf 4764852231)) (node (lf 33538124849165) (lf 1080959578684112926) (lf 33538124849165) (lf 33538124849165)) (node (lf 134705007206597) (lf 122054918258696) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693419988264583224) (lf 882795691616272420) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 954862087250788484) (lf 109962840858670) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 93091568025198314593337380) (lf 98415686901772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202699579599) (lf 129751768203276) (lf 140202699579599) (lf 140202699579599)) (node (lf 3449251) (lf 15972958318) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020239958042) (lf 1117010368419266646) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570810909) (lf 1062937480976498720) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108016365720846502) (lf 15972810766) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3522871)) (node (node (lf 24741763391523) (lf 8486258962213521129496) (lf 24741763391523) (lf 24741763391523)) (node (lf 13490495625) (lf 129750358917180) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735787) (lf 999883785980395546) (lf 140203907735787) (lf 140203907735787)) (lf 3391859)))) (node (node (node (node (lf 155655) (lf 13087408139) (lf 155655) (lf 155655)) (node (lf 8412526040113757855906) (lf 6641539521041959993372) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14832738501) (lf 120958292590684) (lf 14832738501) (lf 14832738501)) (node (lf 958547) (lf 129753110380576) (lf 958547) (lf 958547))) (node (node (lf 1269899) (lf 131954482855966) (lf 1269899) (lf 1269899)) (node (lf 11142328850567662002214) (lf 9150395800859894513704) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 117661972889752) (lf 74775381196808) (lf 117661972889752) (lf 117661972889752)) (node (lf 70926889492573) (lf 11811651632) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1261025489527685128) (lf 1135014320561684532) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1564823) (lf 806234502648332300) (lf 1564823) (lf 1564823)) (node (lf 1859683) (lf 990868890010124300) (lf 1859683) (lf 1859683)) (node (lf 3358995) (lf 8781650074967428808752) (lf 3358995) (lf 3358995))) (node (node (lf 34636696870927) (lf 139654083887115) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 1112510065246175268) (lf 17114325179) (lf 17114325179)) (node (lf 1117024664420122792) (lf 5369282574) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3342667))) (node (node (node (lf 1335435) (lf 116561319952468) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 7084333436405832597532) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731087) (lf 990866690986328072) (lf 7449731087) (lf 7449731087)) (node (lf 8389599349) (lf 1062937480238071840) (lf 8389599349) (lf 8389599349))) (node (node (lf 9961593105863866925062) (lf 1035935127954047016) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751783085) (lf 1080969475362652206) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967070931) (lf 999876089398542348) (lf 14967070931) (lf 14967070931)) (node (lf 69827243663455) (lf 1048636) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 101715631349897) (lf 954870336271843392) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 135799082319884) (lf 16711622837) (lf 16711622837)) (node (lf 64328208785445) (lf 84667764260878) (lf 64328208785445) (lf 64328208785445)) (node (lf 3490079) (lf 120952453726278) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 109962706681900) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 16577691740) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16846282987) (lf 738675006653104154) (lf 16846282987) (lf 16846282987)) (lf 3539287))) (node (node (node (lf 13221568645) (lf 878296495538143256) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222793) (lf 9298185919634883772444) (lf 101716705222793) (lf 101716705222793)) (node (lf 1531287651155091538) (lf 7231862342004387381256) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 9298276040562678857908) (lf 11006902308) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237139) (lf 1026927928967725100) (lf 1237139) (lf 1237139)) (node (lf 8855234388183685070992) (lf 9150611983537613340730) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 995415378645057692) (lf 738667309400621068) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 8658083905) (lf 15838576720) (lf 8658083905) (lf 8658083905))) (node (node (lf 8043618172539877081226) (lf 126457260564582) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504365) (lf 738678303241830432) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369543845) (lf 90165322481678) (lf 15369543845) (lf 15369543845)) (node (lf 3309873) (lf 122054381387856) (lf 3309873) (lf 3309873))) (node (node (lf 106113677861009) (lf 138554572406908) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172896167502018) (lf 96765009854512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298240007368016167084) (lf 8781442897289941483546) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539303))) (node (node (node (lf 1122313) (lf 109961632899100) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 9150395795362336374814) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672278) (lf 7231916385199915925512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 990882084149575716) (lf 2056315) (lf 2056315))) (node (node (lf 1677910035) (lf 1116988374428614702) (lf 1677910035) (lf 1677910035)) (node (lf 16443154597) (lf 135798812950536) (lf 16443154597) (lf 16443154597)) (node (lf 1144036915530088606) (lf 792710504929165324) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3383707) (lf 8117450194722365145136) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682651) (lf 131956697292900) (lf 121506840682651) (lf 121506840682651)) (node (lf 95509714830349899516968988) (lf 12013830180) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504023721) (lf 96761721257998) (lf 15504023721) (lf 15504023721)) (lf 3309885)) (node (node (lf 55528357437477) (lf 7896017195049270280216) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175328519692063621130) (lf 990899678147739716) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735727) (lf 1062934181703188506) (lf 140203907735727) (lf 140203907735727)) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 107212988088350) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 9150296715071022415900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14832738445) (lf 6493884492663606050824) (lf 14832738445) (lf 14832738445)) (node (lf 811091) (lf 792721500716531744) (lf 811091) (lf 811091))) (node (node (lf 1206988891270258698) (lf 1144001176099864606) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 104465417232550) (lf 9298185926231953539112) (lf 104465417232550) (lf 104465417232550)) (node (lf 136353670561944) (lf 1071931485487497224) (lf 136353670561944) (lf 136353670561944)) (node (lf 114852675792889672658288700) (lf 120958090969136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1261038684137005064) (lf 878307492936286266) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 4362543157) (lf 882803942651101196) (lf 4362543157) (lf 4362543157)) (node (lf 7181492323) (lf 8191345237617185357836) (lf 7181492323) (lf 7181492323)) (node (lf 3375385) (lf 107760730013756) (lf 3375385) (lf 3375385))) (node (node (lf 88521357615255) (lf 1135043458626453624) (lf 88521357615255) (lf 88521357615255)) (node (lf 9371810785588751483038) (lf 16577331248) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1117024664285675688) (lf 120952453726222) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3293521))) (node (node (node (lf 1597603) (lf 126453502009446) (lf 1597603) (lf 1597603)) (node (lf 10920724715757726105608) (lf 8412526031313100505116) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5839167571) (lf 84671522357256) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 999887086797176864) (lf 8389566565) (lf 8389566565))) (node (node (lf 97317584773261) (lf 1116999921246863400) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751783057) (lf 1135039059170656302) (lf 106114751783057) (lf 106114751783057)) (node (lf 16846119067) (lf 84671790792716) (lf 16846119067) (lf 16846119067)) (node (lf 140204578824383) (lf 122058944790596) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1269787) (lf 1035935129564659776) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 107764152565774) (lf 1531963) (lf 1531963)) (node (lf 13134604253569890156580) (lf 87964957016078) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375401) (lf 8590590022) (lf 3375401) (lf 3375401))) (node (node (lf 2214846489) (lf 131953073455150) (lf 2214846489) (lf 2214846489)) (node (lf 869299194036617376) (lf 15838666860) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1639370194860933164) (lf 107762474844186) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3375457))) (node (node (node (lf 1351813) (lf 109961364463640) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 1135039057962696732) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1745107) (lf 8707601867903835865096) (lf 1745107) (lf 1745107)) (node (lf 974935) (lf 8117360116132747804708) (lf 974935) (lf 974935))) (node (node (lf 12147990675) (lf 1116987274916986924) (lf 12147990675) (lf 12147990675)) (node (lf 483379) (lf 1117024661869101120) (lf 483379) (lf 483379)) (node (lf 1135028616360984732) (lf 738667313292935180) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 8658034753) (lf 129757136912476) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129505521691) (lf 136352865214584) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860077) (lf 16577200160) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074083391570215076) (lf 11811553294) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 8781650099156684619868) (lf 3473717) (lf 3473717))) (node (node (lf 864779649745617040) (lf 6862891440528599253016) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412670172895966150788) (lf 999895880608145456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298240007367613317292) (lf 999883785980313626) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244397))) (node (node (node (lf 1188972292462395396) (lf 131954482839580) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 96768634421388) (lf 9150422816960100646942) (lf 96768634421388) (lf 96768634421388)) (node (lf 1108007568553951382) (lf 8707655911099364409352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523833435) (lf 990882084149657636) (lf 8523833435) (lf 8523833435))) (node (node (lf 5838725143) (lf 878304193998700596) (lf 5838725143) (lf 5838725143)) (node (lf 516119) (lf 12013600776) (lf 516119) (lf 516119)) (node (lf 6376104017) (lf 882782497342455820) (lf 6376104017) (lf 6376104017)) (node (lf 3326217) (lf 96762392526896) (lf 3326217) (lf 3326217))) (node (node (lf 10805813389) (lf 1135032463510175844) (lf 10805813389) (lf 10805813389)) (node (lf 8523358271) (lf 90163980427300) (lf 8523358271) (lf 8523358271)) (node (lf 16711999689) (lf 1062946276330831886) (lf 16711999689) (lf 16711999689)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 7896044216647034552344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925325) (lf 7986610246) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 7231862355198526914592) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 107213927612460) (lf 1204357) (lf 1204357)) (node (lf 6912598055) (lf 6862945485923151052828) (lf 6912598055) (lf 6912598055)) (node (lf 6376005711) (lf 8117197971152999383048) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 882793493264105504) (lf 2007267) (lf 2007267))) (node (node (lf 112711552868493) (lf 878297596123529256) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176731410598) (lf 1080966176693501996) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241869851) (lf 999873892657643528) (lf 6241869851) (lf 6241869851)) (node (lf 1139548161054703836) (lf 11812208688) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88520954929289) (lf 1116994971498381370) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543129) (lf 990868890009886732) (lf 4362543129) (lf 4362543129)) (node (lf 8634112179769926238370) (lf 8707863078881247084556) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522841) (lf 990899676335620164) (lf 3522841) (lf 3522841))) (node (node (lf 122608365609119) (lf 1144052856904466556) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221944865) (lf 13154803780) (lf 35738221944865) (lf 35738221944865)) (node (lf 8255283307) (lf 120954869743630) (lf 8255283307) (lf 8255283307)) (lf 3473749))) (node (node (node (lf 2483101701) (lf 136349106659448) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824393) (lf 1080966175619760156) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107586579) (lf 6493974564656153624584) (lf 6107586579) (lf 6107586579)) (node (lf 16980582645) (lf 11006345252) (lf 16980582645) (lf 16980582645))) (node (node (lf 96766755176584) (lf 1144021519011135528) (lf 96766755176584) (lf 96766755176584)) (node (lf 132503030833321) (lf 8486340042399976734772) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725718605909) (lf 6051252709085342334988) (lf 68725718605909) (lf 68725718605909)) (node (lf 1148555360443547838) (lf 655430) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 85232590831888008332066826) (lf 1116999922857476160) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454618) (lf 129754385448974) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789605) (lf 999887084514967566) (lf 15369789605) (lf 15369789605)) (node (lf 3522857) (lf 1071978764487606342) (lf 3522857) (lf 3522857))) (node (node (lf 88521357631633) (lf 864793392700719162) (lf 88521357631633) (lf 88521357631633)) (node (lf 581699) (lf 882802288551682096) (lf 581699) (lf 581699)) (node (lf 139104396091627) (lf 122056126218266) (lf 139104396091627) (lf 139104396091627)) (lf 3391845))) (node (node (node (lf 1006706695) (lf 1134990678310223896) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 8486258965512056012830) (lf 59926672416805) (lf 59926672416805)) (node (lf 1810645) (lf 107761266884616) (lf 1810645) (lf 1810645)) (node (lf 2023639) (lf 990882084149493796) (lf 2023639) (lf 2023639))) (node (node (lf 14295670941) (lf 1144008872681259052) (lf 14295670941) (lf 14295670941)) (node (lf 1532083) (lf 9150621006130030886998) (lf 1532083) (lf 1532083)) (node (lf 8523603999) (lf 9395814412) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 130856782774366) (lf 3227907) (lf 3227907))) (node (node (lf 33537319477261) (lf 139651400097918) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311917) (lf 87966299349024) (lf 68723839311917) (lf 68723839311917)) (node (lf 13208400242012121219110) (lf 655374) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408183)) (node (node (lf 11208532131) (lf 9297861658262689251352) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504384708614) (lf 107764152565820) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69826438291503) (lf 8117450182627737239578) (lf 69826438291503) (lf 69826438291503)) (lf 3285391))) (node (node (node (lf 7379454313395251101828) (lf 1135014318951071772) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129753983254668) (lf 9150620975343705309214) (lf 129753983254668) (lf 129753983254668)) (node (lf 16711868617) (lf 882780298453483528) (lf 16711868617) (lf 16711868617)) (node (lf 16980599003) (lf 90168544067620) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 109964250480692) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 74772159815688) (lf 1564857) (lf 1564857)) (node (lf 6376005665) (lf 8117450174931155845132) (lf 6376005665) (lf 6376005665)) (node (lf 3293453) (lf 990888681219424304) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084556) (lf 131956831969382) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341871) (lf 882803944261713956) (lf 8523341871) (lf 8523341871)) (node (lf 16175112361) (lf 122052099407886) (lf 16175112361) (lf 16175112361)) (lf 3260741)) (node (node (lf 99517413499043) (lf 9297996766251510611992) (lf 99517413499043) (lf 99517413499043)) (node (lf 1925327) (lf 129749620490291) (lf 1925327) (lf 1925327)) (node (lf 9372026984762097385646) (lf 738678308409212960) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 9298194924635115274264) (lf 99517413499013) (lf 99517413499013)) (node (lf 1794187) (lf 12013535312) (lf 1794187) (lf 1794187)) (node (lf 16175177905) (lf 10738073632) (lf 16175177905) (lf 16175177905))) (node (node (lf 122891) (lf 878307491057238046) (lf 122891) (lf 122891)) (node (lf 61026184060943) (lf 9150368779262130241576) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711852185) (lf 990866690986786824) (lf 16711852185) (lf 16711852185)) (node (lf 16846250171) (lf 999889285820432420) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 1116991672963498036) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 76969236611084) (lf 1466535) (lf 1466535)) (node (lf 8657707041) (lf 990868890010042380) (lf 8657707041) (lf 8657707041)) (node (lf 3260687) (lf 8707854091473201627184) (lf 3260687) (lf 3260687))) (node (node (lf 34636831121423) (lf 136355549569144) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114341567) (lf 90167940087844) (lf 17114341567) (lf 17114341567)) (node (lf 16712081577) (lf 1062957271447273486) (lf 16712081577) (lf 16712081577)) (lf 3227975))) (node (node (node (lf 1335431) (lf 107215269789760) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 1080958479038251036) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302181903) (lf 9126920200) (lf 5302181903) (lf 5302181903)) (node (lf 2056371) (lf 87969520730144) (lf 2056371) (lf 2056371))) (node (node (lf 7527046286980775231620) (lf 109962438205480) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369121227842879528) (lf 8486313017503677579310) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832853203) (lf 882782497342078988) (lf 14832853203) (lf 14832853203)) (node (lf 139104597410012) (lf 14898937916) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1319065) (lf 1144021520219095098) (lf 1319065) (lf 1319065)) (node (lf 12953526453) (lf 76974404296716) (lf 12953526453) (lf 12953526453)) (node (lf 64328745918533) (lf 10334978062) (lf 64328745918533) (lf 64328745918533)) (node (lf 3375389) (lf 8707854102468317904964) (lf 3375389) (lf 3375389))) (node (node (lf 999903581619609754) (lf 109962438246440) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96718788228421268288241696) (lf 974928) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726115) (lf 90170288537626) (lf 15906726115) (lf 15906726115)) (lf 3424599))) (node (node (node (lf 9463472261) (lf 139651064135806) (lf 9463472261) (lf 9463472261)) (node (lf 11879653541) (lf 8412670146501176623132) (lf 11879653541) (lf 11879653541)) (node (lf 64327672045637) (lf 8781370829800298774536) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549813) (lf 122056797306916) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812127763) (lf 878307491996762156) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607913) (lf 9298276004821570879540) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492372788973043740) (lf 90169349013516) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023841345) (lf 1048646) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8043492070650799079562) (lf 117661167083606) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026797) (lf 1112485875318915098) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676901) (lf 792723697592205326) (lf 15906676901) (lf 15906676901)) (node (lf 3178801) (lf 1071977664975962192) (lf 3178801) (lf 3178801))) (node (node (lf 88521223381137) (lf 1135023663994601556) (lf 88521223381137) (lf 88521223381137)) (node (lf 1459212463387459588) (lf 96765009772592) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 139104127590573) (lf 792718202181648410) (lf 139104127590573) (lf 139104127590573)) (lf 3424615))) (node (node (node (lf 10134560903) (lf 878304192388087836) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723173) (lf 6862999530218191224862) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832804037) (lf 129751499767816) (lf 14832804037) (lf 14832804037)) (node (lf 1693423836756623416) (lf 882795692287361060) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 954862087519223940) (lf 109964250431534) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11363716799950966136882) (lf 98418102820912) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202699579551) (lf 130851279847436) (lf 140202699579551) (lf 140202699579551)) (node (lf 3482023) (lf 882802288551755824) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020239958028) (lf 1135024763170685014) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 95509714830349899919687724) (lf 1071944679626792992) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16175128805) (lf 1048590) (lf 16175128805) (lf 16175128805)) (lf 3359035)) (node (node (lf 55528088969251) (lf 9150341748868272947224) (lf 55528088969251) (lf 55528088969251)) (node (lf 1646729) (lf 130849870561340) (lf 1646729) (lf 1646729)) (node (lf 140203907735783) (lf 84670985846810) (lf 140203907735783) (lf 140203907735783)) (lf 3473779)))) (node (node (node (node (lf 286727) (lf 83572548526104) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 6862900449926877265948) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906480325) (lf 129750962987116) (lf 15906480325) (lf 15906480325)) (node (lf 958515) (lf 130852622024736) (lf 958515) (lf 958515))) (node (node (lf 1155085) (lf 1116979578335592478) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594819598) (lf 8486340035802906968104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136353804877976) (lf 990866690986868744) (lf 136353804877976) (lf 136353804877976)) (node (lf 70926889492541) (lf 107763951239216) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1261038684137005078) (lf 1144013270727770164) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 2023615) (lf 12013633548) (lf 2023615) (lf 2023615)) (node (lf 6913040483) (lf 999876089399083020) (lf 6913040483) (lf 6913040483)) (node (lf 3391763) (lf 107756837699644) (lf 3391763) (lf 3391763))) (node (node (lf 52228882915343) (lf 139654083993726) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 1112511164757819428) (lf 12819226783) (lf 12819226783)) (node (lf 1080990369708572840) (lf 120952453644302) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3178833))) (node (node (node (lf 1597579) (lf 117660831580246) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 8486285986010308657180) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040845519) (lf 999873890375286792) (lf 16040845519) (lf 16040845519)) (node (lf 8121131109) (lf 87969520812064) (lf 8121131109) (lf 8121131109))) (node (node (lf 9961593105864873598986) (lf 131952670761000) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524526737) (lf 8486529190285791756334) (lf 97318524526737) (lf 97318524526737)) (node (lf 16846151899) (lf 1062926485121253388) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634616894) (lf 13153910852) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10805780617) (lf 1026926277485690944) (lf 10805780617) (lf 10805780617)) (node (lf 12953526441) (lf 417806) (lf 12953526441) (lf 12953526441)) (node (lf 13134604257418382426180) (lf 999883785980035086) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391779) (lf 122052099571782) (lf 3391779) (lf 3391779))) (node (node (lf 18144022470681) (lf 131952939237420) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115624272048) (lf 14899634270) (lf 106115624272048) (lf 106115624272048)) (node (lf 1941613) (lf 8707601877799440515098) (lf 1941613) (lf 1941613)) (lf 3539291))) (node (node (node (lf 1155205) (lf 878304192119652376) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 9150620974244193681436) (lf 12416589993) (lf 12416589993)) (node (lf 1531287651155091524) (lf 738665110377365512) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 991351) (lf 7231916400593078714404) (lf 991351) (lf 991351))) (node (node (lf 1269907) (lf 1035935128222482476) (lf 1269907) (lf 1269907)) (node (lf 8855301943827363070096) (lf 9150620990736868098106) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1135028616763703452) (lf 738667310071709708) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067577) (lf 15972810832) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 16107765899) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 738678307805233184) (lf 33539064504349) (lf 33539064504349)) (node (lf 134706081079493) (lf 990882084149297166) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326257) (lf 1071986461069115472) (lf 3326257) (lf 3326257))) (node (node (lf 7084274890716363292816) (lf 139654084034686) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 7822338331541218279556) (lf 990888681219186736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8855504637150434525356) (lf 882790193923850266) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3441003))) (node (node (node (lf 22541666164741) (lf 109964250284060) (lf 22541666164741) (lf 22541666164741)) (node (lf 130304007577765) (lf 9297969747952281223198) (lf 130304007577765) (lf 130304007577765)) (node (lf 14967038163) (lf 792708305905909768) (lf 14967038163) (lf 14967038163)) (node (lf 8523849851) (lf 1062939679261245476) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080579607) (lf 1116999921649516590) (lf 2080579607) (lf 2080579607)) (node (lf 1098979476296319140) (lf 693629112828510216) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1144036915530023070) (lf 792710505600253964) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178761) (lf 8191237171017337569328) (lf 3178761) (lf 3178761))) (node (node (lf 10537361549) (lf 131956697751652) (lf 10537361549) (lf 10537361549)) (node (lf 1564735) (lf 11006828580) (lf 1564735) (lf 1564735)) (node (lf 16712081639) (lf 96762392346638) (lf 16712081639) (lf 16712081639)) (lf 3350935)) (node (node (lf 55528894308389) (lf 8412526029114077249560) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695949) (lf 107764153057348) (lf 1695949) (lf 1695949)) (node (lf 140203773452495) (lf 990876589007536154) (lf 140203773452495) (lf 140203773452495)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92368641548328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782947) (lf 9297870667660967264284) (lf 2751782947) (lf 2751782947)) (node (lf 15906480269) (lf 7231754255613330292744) (lf 15906480269) (lf 15906480269)) (node (lf 679987) (lf 8707655924293503942688) (lf 679987) (lf 679987))) (node (node (lf 9887652997285959254020) (lf 1144021518340046878) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176731410598) (lf 9150620980841263448104) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376104027) (lf 74775381278728) (lf 6376104027) (lf 6376104027)) (node (lf 114852565098911132447113276) (lf 122057602613296) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805780631) (lf 109964250529850) (lf 10805780631) (lf 10805780631)) (node (lf 3825639449) (lf 98415686500364) (lf 3825639449) (lf 3825639449)) (node (lf 15504023779) (lf 8707854071681992327180) (lf 15504023779) (lf 15504023779)) (node (lf 3408153) (lf 120952453644348) (lf 3408153) (lf 3408153))) (node (node (lf 105014166282395) (lf 1144050654123114616) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 1466428) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 122052099571726) (lf 1925227) (lf 1925227)) (lf 3342673))) (node (node (node (lf 7158066364012550996100) (lf 126456924602470) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920724719606218145800) (lf 8486313007608072929308) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5704933395) (lf 693629114774667272) (lf 5704933395) (lf 5704933395)) (node (lf 8389566517) (lf 8781713116566119088160) (lf 8389566517) (lf 8389566517))) (node (node (lf 97317584773257) (lf 1134999474403246120) (lf 97317584773257) (lf 97317584773257)) (node (lf 132504104607919) (lf 1144046258425413678) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810525) (lf 693631313126834188) (lf 1810525) (lf 1810525)) (node (lf 140203773386943) (lf 129755526299716) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 17044376608787) (lf 131954281373760) (lf 17044376608787) (lf 17044376608787)) (node (lf 11585104751533025091634) (lf 12013060110) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 13134604257418382180388) (lf 87965628104718) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3408169) (lf 999920069864292422) (lf 3408169) (lf 3408169))) (node (node (lf 4362346527) (lf 864790094165835828) (lf 4362346527) (lf 4362346527)) (node (lf 106115221553312) (lf 15973376110) (lf 106115221553312) (lf 106115221553312)) (node (lf 1639378441399517228) (lf 10335338522) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3490145))) (node (node (node (lf 1613957) (lf 131951597019160) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 1144046257217454108) (lf 1417261) (lf 1417261)) (node (lf 14832804051) (lf 738665114269679624) (lf 14832804051) (lf 14832804051)) (node (lf 2040055) (lf 8191147092427720228900) (lf 2040055) (lf 2040055))) (node (node (lf 12147990681) (lf 1116999921515298860) (lf 12147990681) (lf 12147990681)) (node (lf 417827) (lf 1135039060378615872) (lf 417827) (lf 417827)) (node (lf 1826911) (lf 96766418878476) (lf 1826911) (lf 1826911)) (node (lf 14167680482238421467200) (lf 130856648556636) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 33537051025421) (lf 138551888011388) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 87964957171744) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 491534) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 999920072146010204) (lf 3506485) (lf 3506485))) (node (node (lf 864779649611399312) (lf 8412417942723020161048) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12027736550504854511682) (lf 1112511165563125808) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 1062934181703024666) (lf 1957999) (lf 1957999)) (lf 3309933))) (node (node (node (lf 110512261177481) (lf 1116978478823964700) (lf 110512261177481) (lf 110512261177481)) (node (lf 129754184655012) (lf 9297996769550045495326) (lf 129754184655012) (lf 129754184655012)) (node (lf 14430150857) (lf 882780298319200264) (lf 14430150857) (lf 14430150857)) (node (lf 8255266875) (lf 999889283538616356) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268893331) (lf 864790093830291508) (lf 10268893331) (lf 10268893331)) (node (lf 319511) (lf 16577003528) (lf 319511) (lf 319511)) (node (lf 8657821789) (lf 76970512056332) (lf 8657821789) (lf 8657821789)) (node (lf 3178765) (lf 990888681219342384) (lf 3178765) (lf 3178765))) (node (node (lf 14832378013) (lf 1144039659006836836) (lf 14832378013) (lf 14832378013)) (node (lf 4228341807) (lf 98417297031204) (lf 4228341807) (lf 4228341807)) (node (lf 16711999657) (lf 107756703416334) (lf 16711999657) (lf 16711999657)) (lf 3178821)) (node (node (lf 88255274414894044026257412) (lf 8412553050711841521688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1679499) (lf 8590508083) (lf 1679499) (lf 1679499)) (node (lf 9372026984762366017710) (lf 738678305187987488) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 107214061830190) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 8412471988117571960860) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 8707493781512778776584) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 8117450185926272122912) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 878300894658461736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130854635823270) (lf 1080969475228434476) (lf 130854635823270) (lf 130854635823270)) (node (lf 8255168603) (lf 8781713103371979554824) (lf 8255168603) (lf 8255168603)) (node (lf 139105000128748) (lf 13153894460) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10805780631) (lf 1116999922454822970) (lf 10805780631) (lf 10805780631)) (node (lf 8120705081) (lf 990890333708189708) (lf 8120705081) (lf 8120705081)) (node (lf 1876069) (lf 999876091680899084) (lf 1876069) (lf 1876069)) (node (lf 3162395) (lf 107760730030148) (lf 3162395) (lf 3162395))) (node (node (lf 122606218076311) (lf 954848892573876252) (lf 122606218076311) (lf 122606218076311)) (node (lf 70922862567473) (lf 573491) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449960547) (lf 130850474541070) (lf 7449960547) (lf 7449960547)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 136352529252472) (lf 4630585349) (lf 4630585349)) (node (lf 11879653543) (lf 9150422815860589019164) (lf 11879653543) (lf 11879653543)) (node (lf 14430134419) (lf 720650711196762120) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 107763145932836) (lf 16712114405) (lf 16712114405))) (node (node (lf 96767761850508) (lf 878297596391964716) (lf 96767761850508) (lf 96767761850508)) (node (lf 106114751766673) (lf 1080966177230372916) (lf 106114751766673) (lf 106114751766673)) (node (lf 51133398294557) (lf 87970325725196) (lf 51133398294557) (lf 51133398294557)) (node (lf 1148553160883421374) (lf 14764703814) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85232590957989897477251082) (lf 1135012668542779456) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 137451705688242) (lf 135805524606990) (lf 137451705688242) (lf 137451705688242)) (node (lf 130307497681093) (lf 1062937480237678606) (lf 130307497681093) (lf 130307497681093)) (node (lf 3359023) (lf 122054381387846) (lf 3359023) (lf 3359023))) (node (node (lf 106113677910173) (lf 131953878761530) (lf 106113677910173) (lf 106113677910173)) (node (lf 1614019) (lf 882803945067020336) (lf 1614019) (lf 1614019)) (node (lf 139104396091621) (lf 129752707727386) (lf 139104396091621) (lf 139104396091621)) (lf 3457381))) (node (node (node (lf 4764803079) (lf 1135014318682636312) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350157) (lf 9150341752166807830558) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443416773) (lf 9127378952) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 999889283538452516) (lf 2039929) (lf 2039929))) (node (node (lf 810733705035399300) (lf 1144021519279570988) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1466531) (lf 9150621013826612281444) (lf 1466531) (lf 1466531)) (node (lf 52232909938719) (lf 9395896332) (lf 52232909938719) (lf 52232909938719)) (node (lf 3252619) (lf 14899216478) (lf 3252619) (lf 3252619))) (node (node (lf 51129505521677) (lf 131955623551060) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311901) (lf 87968916832288) (lf 68723839311901) (lf 68723839311901)) (node (lf 13208400238163494748198) (lf 14764703758) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424567)) (node (node (lf 15235063971) (lf 9297870665461944008728) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 4698112051) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538450182222) (lf 8707745992987516633114) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3309935))) (node (node (node (lf 7379454317793297612932) (lf 1144000076588236828) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062946280693858444) (lf 9298194927933650157598) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430052505) (lf 882780299124572168) (lf 14430052505) (lf 14430052505)) (node (lf 16980598971) (lf 8191345250811324891172) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546503) (lf 1026927929504596020) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 98415418146824) (lf 1515687) (lf 1515687)) (node (lf 8657821729) (lf 8707745985290935238668) (lf 8657821729) (lf 8657821729)) (node (lf 3326221) (lf 999895880608383024) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 1117019164512288870) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 882795694904606756) (lf 8523341855) (lf 8523341855)) (node (lf 16711983305) (lf 129749620326414) (lf 16711983305) (lf 16711983305)) (lf 3293509)) (node (node (lf 99517413531813) (lf 8486529178191163850776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695883) (lf 129754385449040) (lf 1695883) (lf 1695883)) (node (lf 9372022478413690945710) (lf 96767761055776) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 3277185) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 6198817663272125448220) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925259) (lf 8590909520) (lf 1925259) (lf 1925259)) (node (lf 132507124990128) (lf 120957017227296) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 221195) (lf 963877533244899358) (lf 221195) (lf 221195)) (node (lf 61026049777679) (lf 6862999535715749363752) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711753881) (lf 999873890375745544) (lf 16711753881) (lf 16711753881)) (node (lf 9372081034554964132026) (lf 1062939680603734052) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18143619768329) (lf 1116999922052169780) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466519) (lf 98415686041612) (lf 1466519) (lf 1466519)) (node (lf 1585337443887579168) (lf 999876089399001100) (lf 1585337443887579168) (lf 1585337443887579168)) (node (lf 3293455) (lf 8781641067768174051376) (lf 3293455) (lf 3293455))) (node (node (lf 52229017165839) (lf 138554572365948) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325103) (lf 135800692539428) (lf 12819325103) (lf 12819325103)) (node (lf 16174882985) (lf 1071964470836232206) (lf 16174882985) (lf 16174882985)) (lf 3162443))) (node (node (node (lf 1597575) (lf 13422952587) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 9297933718055750565916) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 792708304429236232) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 990879885126402080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9961448981879698046982) (lf 109964250382376) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369129474381430828) (lf 8412553062806469427246) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16846135515) (lf 76970511679500) (lf 16846135515) (lf 16846135515)) (node (lf 2089087) (lf 15838576700) (lf 2089087) (lf 2089087))) (node (node (lf 12416393353) (lf 109964048818240) (lf 12416393353) (lf 12416393353)) (node (lf 12416622761) (lf 98415686975500) (lf 12416622761) (lf 12416622761)) (node (lf 64328745918501) (lf 792718200033984526) (lf 64328745918501) (lf 64328745918501)) (node (lf 3490077) (lf 990899678751719492) (lf 3490077) (lf 3490077))) (node (node (lf 999903581619609750) (lf 131952670801960) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115691323553) (lf 2023504) (lf 106115691323553) (lf 106115691323553)) (node (lf 16846266603) (lf 6493992588950267789338) (lf 16846266603) (lf 16846266603)) (lf 3473751))) (node (node (node (lf 1122437) (lf 878287699444989976) (lf 1122437) (lf 1122437)) (node (lf 101716168319113) (lf 8486529180390187106332) (lf 101716168319113) (lf 101716168319113)) (node (lf 12544308438262509879364) (lf 720650715760164872) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443547829) (lf 129753378816036) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570256915) (lf 109962706640940) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607889) (lf 1117002671233892410) (lf 132504104607889) (lf 132504104607889)) (node (lf 139103053717661) (lf 738667308729532428) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658083961) (lf 14764703824) (lf 8658083961) (lf 8658083961))) (node (node (lf 8043618172539944263818) (lf 125357748478052) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026781) (lf 84670381785114) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 882795691481792526) (lf 16443547845) (lf 16443547845)) (node (lf 3211569) (lf 120954869743696) (lf 3211569) (lf 3211569))) (node (node (lf 106113677893785) (lf 131956697333860) (lf 106113677893785) (lf 106113677893785)) (node (lf 1459221259480481796) (lf 96762392371248) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127393965) (lf 8191147086930162090010) (lf 139104127393965) (lf 139104127393965)) (lf 3457383))) (node (node (node (lf 11208302727) (lf 864776899690758172) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 8412526032412612132894) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443482325) (lf 130851011411976) (lf 16443482325) (lf 16443482325)) (node (lf 2040053) (lf 8117450188125295378468) (lf 2040053) (lf 2040053))) (node (node (lf 954862087519273092) (lf 131953073414190) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11363716797751741530148) (lf 806221308240166920) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1144036915530088654) (lf 9396289548) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3514795) (lf 882802288686039088) (lf 3514795) (lf 3514795))) (node (node (lf 10805813403) (lf 1135024766928781398) (lf 10805813403) (lf 10805813403)) (node (lf 95509714830349899919622172) (lf 1071944680231256096) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16711999717) (lf 96761050169358) (lf 16711999717) (lf 16711999717)) (lf 3391803)) (node (node (lf 55528357404707) (lf 6862972505321892069400) (lf 55528357404707) (lf 55528357404707)) (node (lf 745551) (lf 107764152664132) (lf 745551) (lf 745551)) (node (lf 132507192058031) (lf 990876586591518746) (lf 132507192058031) (lf 132507192058031)) (lf 3506547)))) (node (node (node (node (lf 548871) (lf 107212585435160) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 8412426952121298173980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758931085) (lf 630578715562180616) (lf 13758931085) (lf 13758931085)) (node (lf 974947) (lf 10738466848) (lf 974947) (lf 974947))) (node (node (lf 1206980094170578948) (lf 1116999920575774750) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403519221927) (lf 9150422822457658785832) (lf 131403519221927) (lf 131403519221927)) (node (lf 1117010369560772760) (lf 999873890375827464) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889361469) (lf 11811733552) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1261038683667218440) (lf 1144021519816441908) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9076653869361316282518) (lf 16577036300) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7181475939) (lf 1071933684510752780) (lf 7181475939) (lf 7181475939)) (node (lf 3473683) (lf 990899676335603772) (lf 3473683) (lf 3473683))) (node (node (lf 52228882882575) (lf 139654084452478) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 98417297588260) (lf 17114325167) (lf 17114325167)) (node (lf 1117019166727536808) (lf 122052099489806) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3211601))) (node (node (node (lf 1335443) (lf 125353990381668) (lf 1335443) (lf 1335443)) (node (lf 31339370061833) (lf 6862999529118679597084) (lf 31339370061833) (lf 31339370061833)) (node (lf 15973728463) (lf 1062924286097997832) (lf 15973728463) (lf 15973728463)) (node (lf 8121131093) (lf 8191345248612301635616) (lf 8121131093) (lf 8121131093))) (node (node (lf 88520417976457) (lf 131954482937896) (lf 88520417976457) (lf 88520417976457)) (node (lf 106114751783081) (lf 9150620984139798331438) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070875) (lf 1071933684510212108) (lf 14967070875) (lf 14967070875)) (node (lf 115457101795695841518534718) (lf 13153992772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416458905) (lf 1026927930309902400) (lf 12416458905) (lf 12416458905)) (node (lf 12953526425) (lf 1466382) (lf 12953526425) (lf 12953526425)) (node (lf 13134604257418382426148) (lf 738678302235164686) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195173) (lf 129749620490310) (lf 3195173) (lf 3195173))) (node (node (lf 2214846493) (lf 1135001673762045996) (lf 2214846493) (lf 2214846493)) (node (lf 106115624272032) (lf 15838576691) (lf 106115624272032) (lf 106115624272032)) (node (lf 59930565189677) (lf 96767358402586) (lf 59930565189677) (lf 59930565189677)) (lf 3277149))) (node (node (node (lf 11074117765) (lf 864774700667502616) (lf 11074117765) (lf 11074117765)) (node (lf 11879653513) (lf 9298194926834138529820) (lf 11879653513) (lf 11879653513)) (node (lf 14832804051) (lf 738665111048454152) (lf 14832804051) (lf 14832804051)) (node (lf 1040503) (lf 792723699068698660) (lf 1040503) (lf 1040503))) (node (node (lf 1728659) (lf 131952939196460) (lf 1728659) (lf 1728659)) (node (lf 1466419) (lf 9298194943326812946490) (lf 1466419) (lf 1466419)) (node (lf 1135028616763637916) (lf 8117306059743079727116) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 70926889590849) (lf 1048656) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 18143888236557) (lf 16107765955) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860085) (lf 12013797408) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497435301) (lf 1062939679260966926) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375413) (lf 130850474541136) (lf 3375413) (lf 3375413))) (node (node (lf 725166411895472272) (lf 6198808653873847435288) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8412634141899923931268) (lf 990890336124108848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9298240007368015970476) (lf 84667093450778) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178861))) (node (node (node (lf 9740061028098481635332) (lf 1026927927893983260) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304007577741) (lf 8412553054010376405022) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134423) (lf 792708306576998408) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 1071946878650204196) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 1135002772938129454) (lf 5838675991) (lf 5838675991)) (node (lf 466967) (lf 720650710592782344) (lf 466967) (lf 466967)) (node (lf 1144036915261587614) (lf 8117360102938608271372) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3211529) (lf 8707746005082144538672) (lf 3211529) (lf 3211529))) (node (node (lf 14832345243) (lf 1117018061242564708) (lf 14832345243) (lf 14832345243)) (node (lf 4362592303) (lf 792723697793630244) (lf 4362592303) (lf 4362592303)) (node (lf 16175128777) (lf 990888681219162126) (lf 16175128777) (lf 16175128777)) (lf 3440961)) (node (node (lf 55528894341157) (lf 8486313005409049673752) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679555) (lf 5369282611) (lf 1679555) (lf 1679555)) (node (lf 140203773452463) (lf 90170691190816) (lf 140203773452463) (lf 140203773452463)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 107213659177000) (lf 1106053) (lf 1106053)) (node (lf 3154452519) (lf 6420223628153316507676) (lf 3154452519) (lf 3154452519)) (node (lf 1695823) (lf 630578719320277000) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 882793492458733600) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 95117487743109) (lf 774711504212951080) (lf 95117487743109) (lf 95117487743109)) (node (lf 130853696299174) (lf 7084333445201925619756) (lf 130853696299174) (lf 130853696299174)) (node (lf 6241869907) (lf 8191345235418162102280) (lf 6241869907) (lf 6241869907)) (node (lf 139105067180253) (lf 129754184122416) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268893321) (lf 131953878720570) (lf 10268893321) (lf 10268893321)) (node (lf 8120639541) (lf 98415686582284) (lf 8120639541) (lf 8120639541)) (node (lf 15369789603) (lf 8781641047976964751372) (lf 15369789603) (lf 15369789603)) (node (lf 3473689) (lf 1062971565098647612) (lf 3473689) (lf 3473689))) (node (node (lf 122606352326811) (lf 1144050657881211000) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222010417) (lf 974908) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449976939) (lf 8590589966) (lf 7449976939) (lf 7449976939)) (lf 3375445))) (node (node (node (lf 1089541) (lf 16107307147) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 1080962877084827676) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107619411) (lf 6051252706886319079432) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 1062937481580478496) (lf 7852564565) (lf 7852564565))) (node (node (lf 792721505079361672) (lf 1135014319756378152) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030849681) (lf 900822192135553076) (lf 132503030849681) (lf 132503030849681)) (node (lf 6241869909) (lf 693631313797922828) (lf 6241869909) (lf 6241869909)) (node (lf 1148555360443678942) (lf 130855037943876) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 32437673631771) (lf 131954483134528) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 16576462862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676963) (lf 87966299193358) (lf 15906676963) (lf 15906676963)) (node (lf 3424553) (lf 1062970465587003462) (lf 3424553) (lf 3424553))) (node (node (lf 2214830105) (lf 109963243552820) (lf 2214830105) (lf 2214830105)) (node (lf 1597507) (lf 1466496) (lf 1597507) (lf 1597507)) (node (lf 13429788191944845590572) (lf 10335420442) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 131954482806808) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 6641584558137745408030) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832804037) (lf 96766150443016) (lf 14832804037) (lf 14832804037)) (node (lf 2089207) (lf 882795691481989156) (lf 2089207) (lf 2089207))) (node (node (lf 14295474329) (lf 1135001673426501676) (lf 14295474329) (lf 14295474329)) (node (lf 417811) (lf 1144046259633373248) (lf 417811) (lf 417811)) (node (lf 8523604055) (lf 9395732492) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 14764998748) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069837) (lf 138551888470140) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977645) (lf 87968916668448) (lf 35738221977645) (lf 35738221977645)) (node (lf 61029808365639) (lf 13153894414) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522869) (lf 1071977666184069212) (lf 3522869) (lf 3522869))) (node (node (lf 1335331) (lf 8486204919017992585240) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 1062946276330856496) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076833839) (lf 882790194058133530) (lf 61030076833839) (lf 61030076833839)) (lf 3342701))) (node (node (node (lf 6198790635083801870468) (lf 1116999920441557020) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062946280693858444) (lf 8486529181489698734110) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711868629) (lf 990866690986704904) (lf 16711868629) (lf 16711868629)) (node (lf 17114833147) (lf 1062939679261327396) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671562903) (lf 878307492533633076) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123072213014) (lf 806241099449761800) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376103969) (lf 882782497476739084) (lf 6376103969) (lf 6376103969)) (node (lf 3195149) (lf 999895880608301104) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 1144039662764933220) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228341791) (lf 90167939924004) (lf 4228341791) (lf 4228341791)) (node (lf 16712081637) (lf 4698112014) (lf 16712081637) (lf 16712081637)) (lf 3195205)) (node (node (lf 88255274414894044227608580) (lf 8486340027006813945880) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1695939) (lf 8590909510) (lf 1695939) (lf 1695939)) (node (lf 8855513644349823500462) (lf 8117306070738196004896) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 107214464483380) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 8486258964412544385052) (lf 15503581351) (lf 15503581351)) (node (lf 5436465167) (lf 8781280757807751200776) (lf 5436465167) (lf 5436465167)) (node (lf 2056439) (lf 882793496485330976) (lf 2056439) (lf 2056439))) (node (node (lf 7526974222789667537028) (lf 878304193193394216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 9298023798844391161900) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 693631310173945868) (lf 6376087579) (lf 6376087579)) (node (lf 139105000128732) (lf 573500) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10268893321) (lf 1135009370007896122) (lf 10268893321) (lf 10268893321)) (node (lf 3825541145) (lf 999876089398845452) (lf 3825541145) (lf 3825541145)) (node (lf 59930162520133) (lf 8781713105571002810380) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195163) (lf 990899676335702084) (lf 3195163) (lf 3195163))) (node (node (lf 122608365592731) (lf 1134992877669023772) (lf 122608365592731) (lf 122608365592731)) (node (lf 70922862567457) (lf 1466438) (lf 70922862567457) (lf 70922862567457)) (node (lf 8255299691) (lf 87971265249306) (lf 8255299691) (lf 8255299691)) (lf 3539285))) (node (node (node (lf 2483134469) (lf 138548129915004) (lf 2483134469) (lf 2483134469)) (node (lf 11342766217) (lf 9297996768450533867548) (lf 11342766217) (lf 11342766217)) (node (lf 8043744303020015894674) (lf 720650712538939400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114357) (lf 11006427172) (lf 16712114357) (lf 16712114357))) (node (node (lf 96767761850504) (lf 878300894926897196) (lf 96767761850504) (lf 96767761850504)) (node (lf 132504104607917) (lf 9150422829054728552500) (lf 132504104607917) (lf 132504104607917)) (node (lf 8389369941) (lf 6493974566855176880140) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 14898937926) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 85232590957988797898440714) (lf 1135014321366990912) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004372998078618) (lf 12013748250) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 125909316706469) (lf 1071944679626637326) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440943) (lf 129750962896966) (lf 3440943) (lf 3440943))) (node (node (lf 88521357598865) (lf 131954281414720) (lf 88521357598865) (lf 88521357598865)) (node (lf 1728707) (lf 882802291974373424) (lf 1728707) (lf 1728707)) (node (lf 132507057823917) (lf 130852219371546) (lf 132507057823917) (lf 132507057823917)) (lf 3539301))) (node (node (node (lf 1543626759) (lf 878288799225069596) (lf 1543626759) (lf 1543626759)) (node (lf 59927477755949) (lf 6420241643651337650206) (lf 59927477755949) (lf 59927477755949)) (node (lf 1745093) (lf 9127460872) (lf 1745093) (lf 1745093)) (node (lf 1693423836756623476) (lf 1062939679261163556) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 954848893111255172) (lf 878304193596047406) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1466515) (lf 9298276032309361573990) (lf 1466515) (lf 1466515)) (node (lf 69825364451359) (lf 120955675049996) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326211) (lf 130857722298476) (lf 3326211) (lf 3326211))) (node (node (lf 51131384602653) (lf 1135023667417153620) (lf 51131384602653) (lf 51131384602653)) (node (lf 33538661785629) (lf 135800424103968) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911075) (lf 14898937870) (lf 16040911075) (lf 16040911075)) (lf 3473719)) (node (node (lf 1017911383462019235) (lf 6641584554839210524696) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1646789) (lf 120958292295740) (lf 1646789) (lf 1646789)) (node (lf 13503516619794991923246) (lf 84667764621338) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3482023))) (node (node (node (lf 7379454317793767399558) (lf 1144021518205829148) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1433647) (lf 9298275992726942973982) (lf 1433647) (lf 1433647)) (node (lf 16711868569) (lf 8117450172732132589576) (lf 16711868569) (lf 16711868569)) (node (lf 17114816747) (lf 8707854084876131860516) (lf 17114816747) (lf 17114816747))) (node (node (lf 14429708439) (lf 1035935128759353396) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 74774777298952) (lf 1515671) (lf 1515671)) (node (lf 8657805393) (lf 8781532961585907662860) (lf 8657805393) (lf 8657805393)) (node (lf 3162383) (lf 1062946276331094064) (lf 3162383) (lf 3162383))) (node (node (lf 18144022454287) (lf 1135033563021803622) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575611) (lf 98417297113124) (lf 12953575611) (lf 12953575611)) (node (lf 16711983273) (lf 107756837699598) (lf 16711983273) (lf 16711983273)) (lf 3342661)) (node (node (lf 95119098552453) (lf 9150611964845915668504) (lf 95119098552453) (lf 95119098552453)) (node (lf 1794243) (lf 129750358917200) (lf 1794243) (lf 1794243)) (node (lf 16175194349) (lf 10737909792) (lf 16175194349) (lf 16175194349)) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3309953) (lf 90119) (lf 90119)) (node (lf 6641602578041397330052) (lf 6420178592157042720796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8634058124478226382986) (lf 1062970466325332060) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 958563) (lf 122056528871456) (lf 958563) (lf 958563))) (node (node (lf 1155211) (lf 131951999672350) (lf 1155211) (lf 1155211)) (node (lf 61027123585039) (lf 8486313014205142695976) (lf 61027123585039) (lf 61027123585039)) (node (lf 136353804878024) (lf 1062924286098456584) (lf 136353804878024) (lf 136353804878024)) (node (lf 2072701) (lf 1071946879858491428) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345598984) (lf 1135006071473012788) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564839) (lf 135799081385996) (lf 1564839) (lf 1564839)) (node (lf 1585337443887480864) (lf 76974404452364) (lf 1585337443887480864) (lf 1585337443887480864)) (node (lf 3326223) (lf 8707863098672456384560) (lf 3326223) (lf 3326223))) (node (node (lf 17044242358287) (lf 138554572824700) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 990890335318802468) (lf 12819325087) (lf 12819325087)) (node (lf 16711753897) (lf 107760730013710) (lf 16711753897) (lf 16711753897)) (lf 3195211))) (node (node (node (lf 1204363) (lf 13423370384) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 6862972507520915324956) (lf 31339370061861) (lf 31339370061861)) (node (lf 6375989263) (lf 74772159512584) (lf 6375989263) (lf 6375989263)) (node (lf 2007157) (lf 999887084515360800) (lf 2007157) (lf 2007157))) (node (node (lf 9961593097067773902854) (lf 1026927928699289640) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1369129474381414440) (lf 9150422825756193669166) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832853147) (lf 990868890009583628) (lf 14832853147) (lf 14832853147)) (node (lf 70927023726687) (lf 15972810812) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1253513) (lf 109964250579008) (lf 1253513) (lf 1253513)) (node (lf 12416622745) (lf 76974404853772) (lf 12416622745) (lf 12416622745)) (node (lf 59930162274341) (lf 84666422083598) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440927) (lf 999906878006476868) (lf 3440927) (lf 3440927))) (node (node (lf 999903581552459926) (lf 864785696119324716) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288670369) (lf 14765416540) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040943843) (lf 738675005310926874) (lf 16040943843) (lf 16040943843)) (lf 3490135))) (node (node (node (lf 11074084997) (lf 878294296514854936) (lf 11074084997) (lf 11074084997)) (node (lf 11342749833) (lf 9150611967044938924060) (lf 11342749833) (lf 11342749833)) (node (lf 1531274456545771588) (lf 90169080578056) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16443416757) (lf 130852890460196) (lf 16443416757) (lf 16443416757))) (node (node (lf 10109185075051814371347) (lf 109964250415148) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 8855301943827497320616) (lf 8486529196882861523002) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1135028616763703500) (lf 7231862344203410636812) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 70927023808577) (lf 14898937936) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8043618171440365453450) (lf 125357748936804) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 84667093377050) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547813) (lf 90164651393038) (lf 16443547813) (lf 16443547813)) (node (lf 3260721) (lf 1062971565098647632) (lf 3260721) (lf 3260721))) (node (node (lf 106113677893777) (lf 136355549151352) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940565910645915652) (lf 98418102501424) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298240007368016167116) (lf 8707655920994969059354) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506535))) (node (node (node (lf 91269532549255) (lf 878307490923020316) (lf 91269532549255) (lf 91269532549255)) (node (lf 59927477723149) (lf 8486313008707584557086) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 9127854088) (lf 1761367) (lf 1761367)) (node (lf 2039993) (lf 90165322760228) (lf 2039993) (lf 2039993))) (node (node (lf 1237015) (lf 131954482987054) (lf 1237015) (lf 1237015)) (node (lf 12416622757) (lf 98415417606152) (lf 12416622757) (lf 12416622757)) (node (lf 1004422578034032798) (lf 7231916387398939181068) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3547567) (lf 882802289357127728) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397517) (lf 1144031966183538774) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714816837451367415836) (lf 135800424497184) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15504023753) (lf 882802288551657486) (lf 15504023753) (lf 15504023753)) (lf 3506491)) (node (node (lf 29140078370853) (lf 6862999526919656341528) (lf 29140078370853) (lf 29140078370853)) (node (lf 876623) (lf 990899676335603763) (lf 876623) (lf 876623)) (node (lf 140203907735759) (lf 999883785980477466) (lf 140203907735759) (lf 140203907735759)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 86871083409438) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 8486213928416270598172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906611405) (lf 76974940848136) (lf 15906611405) (lf 15906611405)) (node (lf 1007699) (lf 7231916398394055458848) (lf 1007699) (lf 1007699))) (node (node (lf 1206988890263601156) (lf 1134993976845107230) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458762415) (lf 8486529186987256873000) (lf 131404458762415) (lf 131404458762415)) (node (lf 136353804779672) (lf 1062924286098538504) (lf 136353804779672) (lf 136353804779672)) (node (lf 68726792364093) (lf 11811815472) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428900450345598984) (lf 864793392365174842) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515577) (lf 98415686418444) (lf 1515577) (lf 1515577)) (node (lf 6778806307) (lf 76974404534284) (lf 6778806307) (lf 6778806307)) (node (lf 3490067) (lf 1062957271447273532) (lf 3490067) (lf 3490067))) (node (node (lf 86441664369572614550798358) (lf 1135043454868357240) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 12013928496) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664419893416) (lf 8590508046) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3244369))) (node (node (node (lf 1597587) (lf 125357412974692) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 7896017197248293535772) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 22549241934) (lf 74775380738056) (lf 22549241934) (lf 22549241934)) (node (lf 8121131061) (lf 990879887542419488) (lf 8121131061) (lf 8121131061))) (node (node (lf 97316510998665) (lf 1116985075893731368) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524493969) (lf 9298194936729743179822) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698569883) (lf 76974403993612) (lf 14698569883) (lf 14698569883)) (node (lf 140204578824415) (lf 120959433146436) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12416393353) (lf 1035933476740448320) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 98418102239246) (lf 16711688377) (lf 16711688377)) (node (lf 13134568224772871192612) (lf 10737680398) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3309861) (lf 130849266335814) (lf 3309861) (lf 3309861))) (node (node (lf 35736342749209) (lf 864786795630952494) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115624206496) (lf 15839158380) (lf 106115624206496) (lf 106115624206496)) (node (lf 1639378441399517284) (lf 10335256602) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 878307490654584856) (lf 13221601413) (lf 13221601413)) (node (lf 12416524425) (lf 1117024659453181980) (lf 12416524425) (lf 12416524425)) (node (lf 14295916741) (lf 8117306057544056471560) (lf 14295916741) (lf 14295916741)) (node (lf 974951) (lf 792723699739787300) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 131954482970668) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 9298276008120105762874) (lf 434227) (lf 434227)) (node (lf 9298154428528259072156) (lf 8707601870102859120652) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8658067521) (lf 122060555403356) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537319477275) (lf 136352864755832) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064438813) (lf 10738393120) (lf 33539064438813) (lf 33539064438813)) (node (lf 134705543946405) (lf 90168543707150) (lf 134705543946405) (lf 134705543946405)) (node (lf 3391797) (lf 8707863122861712195676) (lf 3391797) (lf 3391797))) (node (node (lf 864779649745649816) (lf 6641530511643681980440) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8412670170696942895236) (lf 990888683031461936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298226494919463764140) (lf 990876586591354906) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195245))) (node (node (node (lf 1188963496369373188) (lf 1035935127148740636) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739076749) (lf 8486340030305348829214) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038103) (lf 8191147077034557440008) (lf 14967038103) (lf 14967038103)) (node (lf 8389615675) (lf 90168543985700) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080563219) (lf 1135014320159031342) (lf 2080563219) (lf 2080563219)) (node (lf 417815) (lf 806234502379896840) (lf 417815) (lf 417815)) (node (lf 9371950412022486253726) (lf 8707655913298387664908) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227913) (lf 8781532981377116962864) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230797) (lf 1117018065000661092) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 792723702357032996) (lf 4362592287) (lf 4362592287)) (node (lf 16175128745) (lf 999895880608120846) (lf 16175128745) (lf 16175128745)) (lf 3522881)) (node (node (lf 88255274414894044227608610) (lf 9297969744653746339864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1794253) (lf 12013142086) (lf 1794253) (lf 1794253)) (node (lf 131407143362735) (lf 738678303845810208) (lf 131407143362735) (lf 131407143362735)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 94567664803884) (lf 1138821) (lf 1138821)) (node (lf 6912548903) (lf 6641584557038233780252) (lf 6912548903) (lf 6912548903)) (node (lf 5436465223) (lf 630578719991365640) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 1062937480237908000) (lf 2056437) (lf 2056437))) (node (node (lf 95118293082253) (lf 878296496611885096) (lf 95118293082253) (lf 95118293082253)) (node (lf 130854635831471) (lf 1080962878158569516) (lf 130854635831471) (lf 130854635831471)) (node (lf 8255152219) (lf 990866693402886152) (lf 8255152219) (lf 8255152219)) (node (lf 139104664527069) (lf 130853695766576) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1253527) (lf 131954483085370) (lf 1253527) (lf 1253527)) (node (lf 4362543145) (lf 135799081926668) (lf 4362543145) (lf 4362543145)) (node (lf 15504007331) (lf 990868892426141708) (lf 15504007331) (lf 15504007331)) (node (lf 3490073) (lf 107757508804676) (lf 3490073) (lf 3490073))) (node (node (lf 122606352326807) (lf 1144052853146370172) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222010401) (lf 2023484) (lf 35738222010401) (lf 35738222010401)) (node (lf 7315742819) (lf 999920069864292366) (lf 7315742819) (lf 7315742819)) (lf 3391829))) (node (node (node (lf 872488965) (lf 16107724944) (lf 872488965) (lf 872488965)) (node (lf 11342766245) (lf 9150395794262824747036) (lf 11342766245) (lf 11342766245)) (node (lf 5839151123) (lf 87970057289736) (lf 5839151123) (lf 5839151123)) (node (lf 7852564533) (lf 96768029491236) (lf 7852564533) (lf 7852564533))) (node (node (lf 87970662154376) (lf 1144006673658003496) (lf 87970662154376) (lf 87970662154376)) (node (lf 106114751766697) (lf 8412553066105004310580) (lf 106114751766697) (lf 106114751766697)) (node (lf 8389369947) (lf 693631317019148300) (lf 8389369947) (lf 8389369947)) (node (lf 1148555360443678910) (lf 13154385988) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 50029859659795) (lf 1116998270033264704) (lf 50029859659795) (lf 50029859659795)) (node (lf 138001528610971) (lf 7986610190) (lf 138001528610971) (lf 138001528610971)) (node (lf 15369789637) (lf 990879885126008846) (lf 15369789637) (lf 15369789637)) (node (lf 3457321) (lf 120954869743686) (lf 3457321) (lf 3457321))) (node (node (lf 4362346525) (lf 131953476108340) (lf 4362346525) (lf 4362346525)) (node (lf 565315) (lf 2023552) (lf 565315) (lf 565315)) (node (lf 1639378441399468076) (lf 120956614574106) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3375461))) (node (node (node (lf 1105927) (lf 1116999920173121560) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 6862945487022662680606) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443482325) (lf 9127297032) (lf 16443482325) (lf 16443482325)) (node (lf 2023655) (lf 90164651589668) (lf 2023655) (lf 2023655))) (node (node (lf 14295670937) (lf 1135014320024813612) (lf 14295670937) (lf 14295670937)) (node (lf 1482931) (lf 9298185950421209350228) (lf 1482931) (lf 1482931)) (node (lf 6376054815) (lf 107761535320076) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 129757271130206) (lf 3195139) (lf 3195139))) (node (node (lf 51131384569883) (lf 139651399639166) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 87965628260384) (lf 68723839311925) (lf 68723839311925)) (node (lf 61029808136231) (lf 573454) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359031) (lf 1071978765695696990) (lf 3359031) (lf 3359031))) (node (node (lf 10699552943005363372067) (lf 9150287705672744402968) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12027736546106338197510) (lf 1062946277069520944) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324271) (lf 882790194729222170) (lf 69826438324271) (lf 69826438324271)) (lf 3162479))) (node (node (node (lf 7379382255801213173892) (lf 1134992877333479452) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129754184654988) (lf 9150611968144450551838) (lf 129754184654988) (lf 129754184654988)) (node (lf 14430150809) (lf 1062924286098374664) (lf 14430150809) (lf 14430150809)) (node (lf 16980599019) (lf 1071946878650286116) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671546515) (lf 109963243511860) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 98415418064904) (lf 1515699) (lf 1515699)) (node (lf 8657821777) (lf 882782498147827724) (lf 8657821777) (lf 8657821777)) (node (lf 3244301) (lf 1062946276331012144) (lf 3244301) (lf 3244301))) (node (node (lf 14832345229) (lf 131956831510630) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 882795691481915428) (lf 4228243487) (lf 4228243487)) (node (lf 16175112393) (lf 120952453562382) (lf 16175112393) (lf 16175112393)) (lf 3227973)) (node (node (lf 95119098552483) (lf 9150422813661565763608) (lf 95119098552483) (lf 95119098552483)) (node (lf 1794255) (lf 135804450734160) (lf 1794255) (lf 1794255)) (node (lf 9372026984762365821102) (lf 8781388857392947822624) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 107214867136570) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 9150341751067296202780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 630578723212591112) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 87966299504672) (lf 2056419) (lf 2056419))) (node (node (lf 7527046280383705464964) (lf 864783496760524840) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 131954818514988) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825608357357961242) (lf 9395355660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105000063196) (lf 655420) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10805780617) (lf 1135014320964337722) (lf 10805780617) (lf 10805780617)) (node (lf 8120639529) (lf 999876091076919308) (lf 8120639529) (lf 8120639529)) (node (lf 59930162520101) (lf 1062926486464200716) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244315) (lf 1062957271447371844) (lf 3244315) (lf 3244315))) (node (node (lf 855771900802187414) (lf 783713206245113886) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 70922862469153) (lf 655411) (lf 70922862469153) (lf 70922862469153)) (node (lf 13355992209000642732130) (lf 720660608143589402) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 138551552508028) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222821) (lf 1080969474154692636) (lf 101716705222821) (lf 101716705222821)) (node (lf 1744981) (lf 8117288043145546956808) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 11006509092) (lf 16980549861) (lf 16980549861))) (node (node (lf 792721505079361672) (lf 878304193461829676) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030833297) (lf 9297996781644673400884) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241820701) (lf 720652911562194956) (lf 6241820701) (lf 6241820701)) (node (lf 70927023841401) (lf 15838576710) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 102815008792731) (lf 1144019867797536832) (lf 102815008792731) (lf 102815008792731)) (node (lf 137451504287898) (lf 16577151002) (lf 137451504287898) (lf 137451504287898)) (node (lf 16443613413) (lf 87969520418830) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 999920069864292432) (lf 3457327) (lf 3457327))) (node (node (lf 106113677910169) (lf 1135012668878323776) (lf 106113677910169) (lf 106113677910169)) (node (lf 1859779) (lf 1112496871911751728) (lf 1859779) (lf 1859779)) (node (lf 139104396091565) (lf 10335813658) (lf 139104396091565) (lf 139104396091565)) (lf 3359079))) (node (node (node (lf 2617368583) (lf 878294296783290396) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416781) (lf 7084324430306089467934) (lf 59926672416781) (lf 59926672416781)) (node (lf 2007253) (lf 120955406614536) (lf 2007253) (lf 2007253)) (node (lf 13872528070710259515448) (lf 1071946878650122276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 954862087519273106) (lf 878307492130979886) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1482805) (lf 1144050660901109880) (lf 1482805) (lf 1482805)) (node (lf 140202699612375) (lf 122055186694156) (lf 140202699612375) (lf 140202699612375)) (node (lf 3416479) (lf 15838740588) (lf 3416479) (lf 3416479))) (node (node (lf 51131384569869) (lf 131955757768790) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 1062937480237834272) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911015) (lf 15838576654) (lf 16040911015) (lf 16040911015)) (lf 3506487)) (node (node (lf 1351717) (lf 6862945483724127797272) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 135804450734140) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538449985582) (lf 990876586591436826) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3359091))) (node (node (node (lf 7379454317793767399556) (lf 878296495940796446) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189316623) (lf 6641611585233067819048) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711852233) (lf 882780302345797640) (lf 16711852233) (lf 16711852233)) (node (lf 17114816731) (lf 990882086565675044) (lf 17114816731) (lf 17114816731))) (node (node (lf 14429642887) (lf 131953476067380) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 135798813491208) (lf 2023609) (lf 2023609)) (node (lf 6241787937) (lf 882782501369053196) (lf 6241787937) (lf 6241787937)) (node (lf 3211535) (lf 1071953475720052784) (lf 3211535) (lf 3211535))) (node (node (lf 52229017165851) (lf 1144040762276560998) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 90165322604580) (lf 12953575599) (lf 12953575599)) (node (lf 15369576617) (lf 107757508788238) (lf 15369576617) (lf 15369576617)) (lf 3162439)) (node (node (lf 125905692598437) (lf 9298185917435860516888) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925315) (lf 135805524607056) (lf 1925315) (lf 1925315)) (node (lf 132507192107185) (lf 107762877497376) (lf 132507192107185) (lf 132507192107185)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p25411 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55466248418112021c0bc81c71082021c0448179038e20f47e6c027002e19d434e86410c8603827e5c40507e6262c4c286a30cea172c440c63f0d3921360de865b08060fcc013801708b21324263848b02e603843218fcb109a0ebc19183ad07061b144c582c5108121361298029002e1b143688933113e213449f867510a21a6c44085bb0362082c4438dec9f970fcc20184c71f920ebc19183ad07062366362898b057a23627e4c0870052005c3688f631182190c31f8697041a09e2087c10f1f8f0e843f84fc58bd20a527e1c08912870b644a14fc18bfa1ada7dfc7370fba1fba7dac08713163ecc46c4f639ec624ea7d9c5bf04ed3d8e36286d1127e230449986750b7e1a6a4c7c5bb0d3525de6f68e0904ca32ea483c6cb120d257e18f864b059e18bc0f3895b8cc20b844abc8e10fd524ee36586d11275254e01380170347116407141a183420c240d148918caa2242428c38f10a1253e321869c8463190c118494587060ec24a1c37d0671214604480fd10a12496191864705ae00a400b82eb08b21a8c2dd85bf04151e963d287c58fba1f12472c8e5021523a63fc87128fbf1ba43ef861491cb1c4c470c7f90e9d231634086b8915f1ba43ab82f48f7f1ffc3df48a382160bd47b9871091230e0c33a80f30d71214e044887b112223644908135069e36ba3b6c62306191cee39b87dd0e291cd6013801f08de065c08040f388060fec044802b0052007c00b84e701e606fc0cf436d8caa0e3435c86bb0c460a3418642ab825601ea118c6750d3906f61558231080a0fec1b681bd0c0226042fa857112951b8611787310dd21cec14443a18dca1c5a1b6c8e911ca160447041bd85560a740448087037a22bc4c08215129e0f8c2bb896d10720afc16280b711a224dc0d481e9062e0db411787350dc21db41d083590686263c19f891890a3138c0d346e385b23d8a119c2d90caa1a0431241bd855606f42c088a3003e0aac0de8581002e0a7410a8853124a01ec62e8851063a08cc39b86e30e2a23142818475021e03b44a148c590a6005c00f8581124a01ec62e86650912231427b846b18c1249601586650806009c23e8483087a231247bc6750d3523160158405005215ac2ba85190b02194c46248538b0215ac0158405005215d428c86650cce194c201802710a6214423e8483087a23164628925058a3eca462c6cf0d92254c4ab86750d6e0c043124887925607a4460485380d2085414e80870052005c18e8825128a0afc16280b70416231449281a903d20db411787350dc21db41d0835511ee20c616b82ea837b22ac0de883108fe252a418c08700d220d405b81a912b6252c3298571090a11e44bb885312be193c07688310dd21e7c7b284d309ae1354443898b071e1aea418c31d105b1c4408541bd9156085414e882d053a20c423e8483102e100c1fd83f3010e317427e84f7106a02dc0de81c309ce132464a48319156085400f801710a601ec18e82330e6e1b8c38a8835010e02dc0d48110905b15c4242847f08f225dc429895b12be193c18e843101da08cc39887370dd21b8c3cf871508d213ec08742ab85563efa40bc01f002e204e093807a8bcb099c744433385a20cca15ac3e300f10aae043801f002e0aac4098fb485573f047da4231810e0ad42e982ab1f7e17f42f2823100d202e4412808700d202e42c08838846308c440b8fc11071205e043801f002e20e4409c0b907c601ea118c087003e005c2ba85811f8601ec05c8813105a20c432780870172085c0fe87bf0dd21cc4118831d101508c604380b90462077c0f48275102d3f0e4128fc1810e3f0c05c4fbf810e007c00b8fbf1f8201ec03c8fc3825602ea7e0c0871f753efe04383e31f753ef63df87ff0e213eee05c883485570ad42e98601115626044a5829d0ae215ec242897712d2214c3278217063a07f441a87bf05561ba446687311f7307a41174fb78f7e1ffc3984faf8d9224ca15ac2951f5e0ad47dac8391f6716044124faf852a26043298faf12660ac441a4fb18ffe1e7a7d7c6cf0d9226144c5838d052f19d435b4295852a0c1c14b4fad824605cc0e94fab894e050a7d4c1930322051c16c833b0c3a0c32351c6a30c2e1a7a19fc2d90cf60cfa1d9c2d906710ebe1d982f9075d3e9e0b98fa588c613227d1c3830d713e860b88f9f810e012c04e4f9d810e09bc209804d013d1f463e887778fce1dda7cdc30707553e66208804b02ee02727afc04f1ebd3e5e3f6875a9f2b021c027840d013d200e4c986c9126d1cfe134809e81eb200c3ee873e81e703d407984e7080600ca7c9c03d04ae023c7c8c2a31f1f1bd43fb87448db7023c37b86db0eee0f127c6c32307591eb63ec87ac9f170edc29383c49f130edc293804107891dee08f80da8e5f1dec3d7872e9f0f12a43124f8585063df27c1c68f0b69023e040808e9f0301047bfc22900b601c27bec08301513dee19683b09ef311a430a87a11eef1fe43f0477f8fea1dfa7bac2f50e9a3dce3ff87569ee30dfc14d4f6f80c202a27b6c24700f13dae3798f698fea1bf208cc11906191c6e3fa871a9ecf1f4c3d786f88f671ed43d94f65886211a27b1c3891ec31a0419e4f5f881a0f327aec6550bda3d6e10e85608497142c296423b849608ec1864f598c9e194456c41fd8a1615620fbc1f703fa00ca32ec64b0cb9) (q (ReplayFast.packedGroup 6 0x236610b81fc8fa71ebc3e948d5881a028a276c055079d13a627683f709d117862f385e1080d231632a838911891ae632a86b891a301241ef83ce86730b6419c48cd80de1bf637e87f50dd522de17e82f9034d22ce2af821e8f131e241f4483d8eea1e32412c6fb0ed61e4a19cc3870671203e197838307551bbe3f386ee90171bfc1fdc7f70f9d03ce74c80f303520fec05a883c87f7021c05d40f38352021c05d88cd01e6202c0d888b7101d03ce45988cd010e06a405d80f308f62092079c40307f603cc1c184e4916706a404481a11166203a466c087035202ec41086cf1d310cd61688135066923061688334833f0bf417c819e916f02241d847fd8ffe1ff2407c1a9010e203a459c089116637140be8d6e916702240bf81851a49203e05d880e915712740c58138913f071c1d7489190a6023a445c6ff0eeb1fdc3ba487b88aa0f2a1d8c38107620bf40cf48738e361bca432c08d0786214e37d876b0ef921063c187e70e011dbe3b787710ff520e609380768ec71ffc3b146638c96198a1c5c38b05211c5e32180e28dcb1fc4372871702151d560138017024603723a7c5350c491b7e4ab82e288ef23941714405859e06f21f9c2d106ea04d41f941bd8c5e06f21f9c64b064203ac47642eb8256073a15bc44d0c4906f6325831512b502d608682b70b060adc08680b50c8606f433a887b0d3a116423b41bd856e02d408682d7064a190c17581fb01120cfc0de82c3075e0eac091838107e6036423b43f387f6100c2758853080a1b141f944058d8a24621f9c08911a2222c439834f0e9d0ade08680b505ae0c9432186df05d502d608680b50b0e160c4a542ad871a17d205ac10d016a10141958029002e2604432838307560adc1f982ad041d10164c086d112650fce05a8089067e0fcc156c10d080a0fec4c086d110ca24cc32a867506560e0c35b83ab055a15a42fa43f391fe24544b48839119902d6044833f021a1d5433a8803016a0ae406a83f30da2005c014820f121e23cc49588c1107307b41a48e3887e7005c014820f1232240c49b896d11a20d040f68e3881ab18fc4c740b5821a03544488029002e02d418383f305f209442bc820e87e7021c7d940b58eaa19d432a80d508060fcc35b80b50992210205ac755021a200c06a8891016a11dc0e18838816b021c05a883990721b444104891804e005c09380e090070cac1c182c307551d5606a810d037a0b0c1d788b7038a11de2c28490837b235440140d5821a02240438029003e005c32081bd098a1a7435181790cea03543aa847711aa0cac0e388650b7616fc161820f07560c1c128858500ed2196362898a8eab043420283f3010e160c2be85cb0dbe09c415b8faf13151b7e043824704863eea23bc089067e100c1fd8029002e24644818993100606ec4c0888b09d616ec2df84d912da234410781ed0692396a0dec64108ee06f401380170dbe200c24180da8e9f136409a8dd08dbf0434013801701b6120c09183af0586260223bc64101120cfc20183fb004e005c36f80db08ee048c44884e5075e22cc0d086c510a51b7e46a81bd8cea254c34e410d811206f4325810d11562474368875511aa227c33a831f067e243c43d88f30c5e19843f586df0e9e236443288b7069619044af8f6291b318bc3688089067e243c168889f063e021c0bc8fc903ce0b9245bc027002e038a43dc40307e6190c34e80d301ae132242cc45909911d560de86c5123a04341968755125e262a3aac1bd0d8a24744558687021a100c1f980890eaa22dc485892501a60cfc1d784c9124221ec46c479f8c9618b47b2866110b21e7a485c089067e1b140148017065a0ebc1d68383116e262c485892111b214241a481e7040e38e2497c38307592476091810c920f08bc17a8f730e6123b60c782f51f2e1c9a46ac6c5125d22ce12988d891570434091810d037a24ec4b9875587060cb41d646e78dce1d52171c2cf05c5225632a86750d69223e3fc879690ef0afc13a48598ffe1fa23abc64b0ead2146076810a8e6f1f7439b484d85b23d823abc7e90cc11a7e19183aa8a13021c15e8277010e00a400b82bd0b7a0834138410d8a1221340de86cb0d8a1a7c3ab810d11b23ed44b947579166225445586e98b7e1a8a086c69f070606f436585090c96022418f898511aa21dc42c82bd120e23b410a8851111e258c08687110dd21d5c17a8373076624724b1c089059a0b4419c891c911f021c03480b91079214607680eb12c621444474985909a3f3249fc6410d3921062fe86a28d3f06f436886c50a12213449d88c1126624fc2df86750d3d14260de88410d8a1424497c6d1127d1426420884d0a11221e1aa895e8a1306f449d825301121b44499889f0a1223cc4af8349067e243a284c31f0cea1954325840307f60b5c32186990b5616ec443892b0c5619843f586df0f7214b4284850b0c4a24bc2f186b70d6a0e3c23584e69083213442081bc92e71b2c3628996920f0acc7e248778d962612420c6cb0d8a21044598fcd116d210612986cb0d8a3f2c7e18841123a24841c189729083094c36586c51f9600a400b884110f60e0c4b98877069e3f041d58323040e241c0f38da69f830b1441e4da78112021c6d349738caa1a8c33a8fc090f7094c04480870052005c43d8997069e1a8c2dd820b12e607a46d3ce591b4e) (ReplayFast.packedGroup 6 0xfc7bb81e90789405e2a1820aa02b180c2a185caa027012422e900aa0231e0437a808ca01f102c30185410b9503ee0268269013503de07b80fb00651c867b480a68e071c8438180a6a01b008403b500b87be0f2a801d0030789257e215895ea01304ac03e5007881a013c04e500580b23e12455c1db11553fee3d587c09ff305944c74ff58bf613a42a9846707b53f9624987889f9b126409d4fa980a60f422a7c16510c914f629e854f0c4906360c6876080231c6c24c813900221d627b7c3e100f93d96023824100e9263e0658142930b0e947fc4907806e0232474c40900a63fea46cc059014d048612f893a8227044c090830c915714e42ae85188edf01647be46918ede1a42432c0cb01b9201e25184a50a7a1892402c24700f51ffe340838906751eee14188d48013062c3dd8009014d1fe62ca82830bbd1fde250842b09d51fd611c824906191fb602c86f31ed23df23f3c037120d1f960448fa88fc7020443246db807e1b6a3f0c4171fc91f7620b842e8fb309747e643f383560fca3ebc3b71fe91f2e215898e8f77021445547b98c9e236239fc0870e7d07f632781fc8ab7193c2ad45598c9e15621e1c3b707850f1e1db83c6878b0edc1e244698ca211a23dac6511ec9197e325865e8cc3192c33046ab8c9a1aaa356c64d0d590f6e1dc83da827b021409e413b810a04ea1e9c3b907a50f661dc83d887af0ee41eb4139810a04e2055c08301550b8616782e085cb0b3c17240a581060292053c083014d0f561dc83d4811b0204046409181020242049c08101251dc616c89848ed7105c47447418ee21d0239cc7710e711c663b887188e1f1fb438746dd8ed61b72383c76b0e0d0fa63fb83e880271fdc009472d8fee1cb2385c7b50e151e9e3da87a68f371ed43cd47258f6a1c923d7c7dd0f751eae3fc87e083af1fe40eb46d78ff21b5a3c3c7f90f711d963fc8764818f1ffc06347858f5e201a3b4c7af0ed11e0e3ec88048db31f9c36c475f8fce1e0a3acc7f50eb11b563fa86d48ebb1fd43eb46158fca18523adc7e30c29167e3e5859e893f1eac24f43e98f0e0fa23acc78507d10bd63af82f48e571d7417a470f8eb60bd2384c75905e9075e39581d6818f1c24063470d8e1a031a385c70f018d1b5e38580c680271b5c00946dd8dba004a36cc6d900251b5636a801291ab108c0418f6e91a30eec4684735810e235214bc655052d13b61dd84ec8237046c39a4fa38caa3e8a7d5c0891f5505160448144828302240a041478112051a0a4c08902911ad632a86b48d7b195435e46b78caa1ada0a1c089028510f61de843c8143021c05040a3810e028a04dc08701350f2e1dd83ca8d77195435d4f5b8cae3d6a2b0c6570ac114661df851887930eec1e443d187760f421e7c3bb079d0f361dd83cc83bb0b6c0ee409f810e027a04ec087013911c632c847088c30eec23048ed877623b27ccc0871f313d663258f589ebf0eec7af50038eea1bb2230c055081211842a783d09faf12947eb4fa588123e92800c3eb07ee13223edc7af0fb53ffe29b85450c493ff62048ffb877611541e84feb823e3faa7fcc3a71fdd3f7605983e31fb93fde028820a8153018404183b90dda1bfc3c0806f00e2029c05483d501da0ddc10a89069feb00fc13285270db53fce04186ed0dfe01bc053810302f607327f7c0631fdd3fc62a9858a9fcb02047f24fe7815a3f9a7f7c06506193fae7f580dc9297021c05884111295241e490806f063a241a7f6c42b0942139a7f5c02100e93ede7db822e9fd31f442d84fe7810e10440ba804301393f8601f8fe09fcb00dc7f046f18ed61bc27f0cfe1085d3f8e233810309113f863c686f501193f7e1328e389fbb04ac03fc24d00fb01f400a807e9fb70eec204845500aa0f2a7bbc05b1241084617a86151eee1d62104c211003608221d4c3a906460cb406d4fd9864a036a7ebc4a30c493f561f180769ec3093c1864d9f9b3e05647b04d9f997e054c6cf476185ea1dc43b0471d8fee1c727e9cfd302ae05746cf4fd39c4a053c6f24fd1809a08327e7c6390d3521ee1dd840907c2012443d4fcd84be33525efc6ed0deb1fdc37a4bdd97ba2f7c1864fcb877a101a7e4c3bb00aa0f32788cf0d0d123c427e2c9410d8a24e27e1c68f0b653f067c782a49f7709dc5504fb5812e208a19ec2d906793ece3128e5b077e101a7d7c54904193e9e0b88f97824607323e1c7ed0f851d2e3b5874a9ee70b9c10347e18fc218524a9c95314813d8e011820a8e531ed43944f61829e32d23e7c7cf0fee1e323d1c7ed0f450cee16c833a9cb716a42d386249ba3005401182770415369e1dd804907be0f32474c41b08323ce23cbc8e90f2d265e0b984c89327040c06e498f8d6613aa4c5c4091f4d261633d833a9303101c4b9c3bf0c4925b623180dc8df71dac37d4969823e03724b1c4a109d5257e2088175094213ac26484cd0d5e190434d495b8776103402785490799255e04480cb1f55254e54e8097137d252e0ba809c927700dc047493787ce2452499c6590caa13ba495c3ef07d6249632c865509c9248601b8070923b105c20e8d7d1b1e102427e8d8a8e431f643904919809201ea48ac903011d243e22e80dc92170b7416d803292073d9c2d948ff8d0e16ca3a4c7af0e91219601f886491e7009c00c8413014523b6029840910f5))) (q (q (ReplayFast.packedGroup 6 0x23528a0cfef00f544fe00c8015020144f62ca841b0eb11c8602c87210de544ee12f85b2a27305ec2735137808602b403b5135892610641f451338dee1ddc1e1843f0995134603083d68997132c1f784d0a26300fc874509b8086426a897c0190139240e48180929f5705a47d5512d80c20f52815c119205544ae08f8045074a0e9c8268fef019240aa894c4131f3d449e01b80590ede029c490806f06ee03ac14f82150fcd40ae059902aa24b016c1ea418980760edc24c80850f1a1e2c3c7877507d23da437783c30b2e1664053806f00e2110c22087ab030e062418e82150e11448e41e83c2a243055488fc03f0119426e209909a8ba315d410545c98b920fc42e8511d81da0c4c08587110e263ec447084690c120b8a88dc4ad028919de33b8679080d446620881750991445e33a8698a22b18bc3305113871a17a414b51118c5a042c7e3865e87471b0c1b883a2a21f0f9c886c78f085d442e20e842f21aa3df2884c5a10b9942d633a86b89f6f020c0c5849d216a029a7c5c6f70dea1ddc7c58fb70789441e250842b080d436601e8265011d432686487dc89473a7c86c84a318ad441613480a2a20710f482750cd80c2029a251c4a31f7a4332880c77f0dde125a39fc04d0e7d43fe3e187a30ab2184423450f1809a09a48784fb780b61bb43c0806f00e20f5c18e8fb6a1fb1e3c3ee44a39f7a128a87dc6ef13251d467fd87b8892f016c24984968e6f1cdc3a8509da13a263a399c22f0e6614b280cc05b00760edc376878100de0f5408284f9036a02343f186f70f421ddc31a83c49f7b140c75444a39d12430474e84a31d422e4e27e8ea88a73042c7de87b88947116402d803b19aa2e5c5c98dfd02e6048c26484d101be354c25384a50942128c3218daf1d4618940c580a70dfe406437a8e39011e0144121853903b6094c10550f98802172a87bc16920d11cce3c38732a1eb100426450f3809643c60bb80a2a1df12b4876c16b131d43ae01b90e982b60232873c7210dd543960b28195131d40e62a19038a1c7194c2c4504f8ba2172c33b904ea1c31504474504b895a412a86fc24304d60b2a86ec6d90ded436e2a0901aa1b30f7474d50d78e421e2a86ac7070f25434e0588fa0a19b37f48668fa0a1a305f405350cf8de21e4a36bc6d70e11433674480b11bf9432e0608012a183107486050c98ebe1e3a863c0370b6243167b3808e904b209404750c389320fa2860c4171ae941ee83d84688e873da43a150bf9ed23de285ec02100f542ee25681a4840b081406f50b98eea0f0a85bc5a10bed42d63838788911700ec21188d911160f12854c6452151002e00580708d070cec34184069fab049c7ea433d8cf60cf2842c3dd21091cbe22e80e083e31cbc0f850b384420b22858c04b081a420a857c4ab080d3de60308423014d264e01d83c3132601ba24bc497092a00ec1ea806f01da3de24c9c43f13253de61e183c507aa0f5c221850b1ef142b61f1807ca15712840bb8858a1530814418508387ba420a476c3dd11d9429e14180aaa14b051c83381429f0b10a47c250a3882205bc04e50a1862a197a84fc4cd0992190433b862487131a041c486b6a13b0e1c0a3509b815e152e136809e8a7714ec2a58624a0a305f446c471f8ebe1c7a28bc04f081a11541ee83ca8437086c28b81dc9ec316542d84981847a3d82097c12f023a0c32226c4a1081e13242668457089a1a548288980a13310943ac509790a6024a84ac4a10991424e0b690918196051a847c6ed0dea241a0f9c3cb079a14dc09e400f8182003c07182df03e505fe0bf849d02711e6e1eb83d9083e11a230ac79b0c2942363d787989f6f085c7db87b88f4310c42348449111e1e82845c40b2025422631e86671061421e0a487ff09dd4216205908388ba0f2a840c49902fa1c0c09c507f824a3fba83ec0230419158e2fb85630bf541ee3b087a8a0f305ec0534813808a204a432c16d10c941de2138185014d41d6065804520e7116409380dca0e3180c2e5506f88d610f2836c061084605f40a6906b814e3dac0465069894e263c06584cf028e419e1c38770a0cb0164037506390a60232830c043015a027282fc41304de013405140a1882602c413680a0a0bb095c047505b828e13340c98770a0b3414c46a407f816601fa82bc0db0c8e037282ac3251061214e42983c4a0a71bfc37a808ea0a31694827c5a30c49413606d80dd0c8e20c2825c195028541261eb827d0aa617d2820c5fd0b42150c82050478a360f12822c4270edd243e029890e9f93102c7e4502d884e40b2821c02d04153f262a68fc8a06340c47bb484187ae039642088d481bf039400c80dea08322ac81e412d874e04b40e9503f84a6023a257c4af0c4940f620785c720771a5c7e5c6951fae3f2c312503984d6090c81bc051041600b406e5035881e14fc29a8fd7099a132434a82b6a03f1684135901ea067095c7c0903197be24ea817c6f51275406637f87010dea1dd43779019127540b60c580a69ffb01542a68ffca0571fd403a50298a820f747af46bd87121a0435e474f8a7e1d3a3adc52d0f5e1d6a813c3eb07f2172a395c7c50e554096029854120470f741e650218b42407e2ff85caa03b02b404f50058852401280dc5a10bfa172a807d00f0b4a168c09ec44f08b61892094c499027904660948118a033) (ReplayFast.packedGroup 6 0x48b622c9068a38710448e1522ba27a1e2a067c0cf029148a625384cea44f032c0b580dca41f02149075099895a426284fd09f080d424e2539092a0870064821423f847e0b9c104522582b2057c712522384c238fa910d09902f1487e1f784010b99486e90d8e46a43b13c427e8c98a43709847535219807e2096412842ea42f311427e8c3e9c43106c20b8e20a42b138c245521389e213f4718521188424492907c49d0eb1482e3018446a41313fc2818ed4896313fc2584b2b85ba0b640a344b189f2140c7a942ef85de2caa257c4b1095d46b600e8031040d20c63228830a2db196407e830ca1c7195c871514b8646472288ac6d50dd520f601f883d0fb907c602081f09207099c4814fb7884e3eda0f9c3dd03e542060a8908080230214008487382aa21ca888c3212221076e13581daa1e718ac33050df84ce452a866c25f0bc93f7e1338fde88070c0c20150ab8c06437a80ac26b2029031e16a80c68e170b54385470d85aa1c320ebc2d303ad134621184d0a10718bc8d6507580a6420a838c315222941be254906ea03f10448554fe99fd20f12455c41121e5169e2d388aa973710bc41ec83d0789076e207824d0c06011c2a1901f041607640ed83e323f50bbe1778b9a9fab05b483a4bdb8a3641c2305c37f05310bbe169803f01060edc16a806100261e0436c87010daa1dcc2118aeb05de182c86683c322da0f525abc24700f92d1e0228fd495db05940c991e306fa073a575caeb02be00fc1db8aed01060b5416987730daa01845ed4b018ee62bb625f913895d70edc0418b4721ba447c02c86f315f21c6c27884ff24162c0457690e515d52d1e9048b4709fe2fb25a3c3b70fc6447c21f86f30e36482c5a38b57241b011408f854ea4170b541688128a4130edc041806121bb0b54169803f21ba447a156c2ad0be1473602391cca40f0edc3f15205883a0edc04182d505a6016401d842f0dba1e4a39ac04f0e69255e0b68956a407016c8b55201882e467a8ffc4a1098d47f608f8f649f270a0c7c951fb8ac2162a8fcc12f00f541ce0939072a3ef09c480d4ff380b23fca8fac05920ed47ce3b8833b0b4a17328f8c40712e70ef44b951ef82d647b60658992a3d70f744ad51a3a3461f728f4c0390452433a859c27d2165124e1dc8493083e1d62811c0532045439625690e4879315041e45069882241a20f8c1f10789479e11491b6a133032c0a445f9884e029a2f9c49321310fe62fc83f90be5479620980a2a3c7032c0a051e188de139a8efc63705c5477626b8110a3b718ac8ecc31f0cbd475e74c825b1d51475610a822ea3a718cc17151d18646473e3218830a39b090410548c18cde23028e5c38d0d7546c61c285f68e431c8448345df8852177a439c499236221cc048496d802e009c4b6508f806e0164847807080bf017402f870ea3930e041d650498846412239ec70f0e7a0a223e7c7cf0b65471e00181389073011441c5073808a42f483951c582b60242151c2a3062e0a92787cf0f04b633ea8e1c16f0145470603b858500e9417601e905c8187030c07581389f3f05ac7cf51bfa00a0a0c3a151bd9ed2458a8bbc42722ed1d0e3a182a2a3770ffc2fd50cf80b6433c3ee45df8bbe3df2804c0b3201146663b7821500b2029c01b806f01d60ddc8cc51b980ba060405350e7824e01f27b1d0e700dd005600a8f628bbf1c143ed85dea36f107402c842f219f433c03851b58fba433c7bb51b3882205bc8c251b182aa04e248ec91d085d406620b9018a1f30fbc87c51af80920f3a8d6c31505c9240e3478595120546ae16883750ec1156e10b850b0ab546a60c188d8a34f108c896475b8b2a16743ad480190021aaa8d2c543082609bc80d504980c23da43bf90491ef9402e021840d2015468e3e785b0a34300ec1e15139807e0f0a7fdc50b0b323fec0fe512d8efe3da4030912d014e119c89c492180b2449c0f48920a33f016c1eb46098d0e16ba225c25f011d111e2a185c885db112c3048446822303c43da410982220bb4084506982de41a28cec41722c1443602c841d00de1bbc886519b80b2107437986f71ed21bbc7be80a700e245ac0758377042a466618e88a2a32f054c0045195824e12428c9c42107a946461178fbf9f7e19828c7c09704ed463616283aea31710c4224503f8dea40fa8c4c059083a236437e916aa30f0b041d747878cc21e1c3f55185808602728c1c01520f9460620d842ea2ff0aec1d7517d80a203848bdc02d041945e6211912ca2ef062c46c517584c2024a29ec40907910f4629e83d0936f26dc4de834113750f4602a83d0a2df099c8b7517380b2439c0384dbb9962099c6dd41a385ae0b740d1517184b6179474a516f84c239120dec2cf069606f28b6c4d70f41400e01d900322d51d063a087c8a2d700ec0375169807e023a8b3c41d1ef9233620e8059119a3df28b2c05900b62cca8b1c78b085d002638d8f69084e00228b0c6f50f1a10ba8afc5351fad418e01f906281f303e401940a580b202923d8c7fd0f614576022804b0171456e20e842ea2b320f4217515784be096412e8cc4a14318bc85051558dce1fea448c03f11220f0a8a9c40107ee454632b86550be1453e01c914d80b201c28a5c1530121452602880da8db70edc36d440387fa100c182914780ce242a8a2ca1314120d3450551439ed2)) (q (ReplayFast.packedGroup 6 0x36bc750830d094e4272947c26722b6354a81bc3c5206e0f0a8d4c2670b5a37f2743c7d703560f8c8d486011d0e3f7c0d5824d007e023c36d86f30a36399c6a4877f251d46a63eb8fdf1d0e00fc04786f90fa646a294ccd4909a2399a8d4ce771d3e4a8473c4e879fbe06ac126803f23521f5c04786db25061bcc28d877f0a063a1c30083e30b16154c73784d11a9d49f684480e0a4e30f8c0d5522985ba49f28d4cfdf2351163e32b86530b1d46a62d6803f0fae34b49458df2a2730b5c16d8206a0cf255c0bd8f789f170f147a6c777180b1e3c8ad4c018dea2fb63c6915a97c709946f64b8392ae424c83392288c9b016421491a90c9a3df2370c2d724e104ee828817d07ca04ec052821506e61b825adc08f0de63da420e8bdf16b306c446c445788ce0f620d5c1ab18ba06ac14e803f076e356402c87d725362f7c49d86db1122040c37c86f30dee148c3b48f690dde1ddc038822108ae2d64082907716b63d3489c8e9f05be05649528f3096b71bcc3bf8bdf053a02042e9859508522fb489287590f4212e46024b5992761f5c2d6829d007e2d645ad8e1f25323d325a7c383065e0eb222bc03f12761f5c14e8b7f17064a6460041ab807e06ac22b8be32515115e61181ab807e115c9458457083a1f5c2d6803f22b648143c5878f03563da43778b4f224d06ae20e878d0f161e3c37a8f690dde241c46c81ab20c9115e2d6829d007e3e2c22b52a78b5a380a952c68b073a0da222bd283011e115c69985031b1d40de28d843f206d4a8e0af81531bc94a86345923ea3230c7c8c84f638f2246023e8c7d11ec5431686285b6a53f1a2491f52939fba31927e1cfc30df148ae7ee8c46a3fb090400a90c1816647f27b2c9851ec93d8e2ca85ae99231a2c2db4b7180b23d8a49bc65507f11f9e91591808b5b24dc3f385ad0fae02cc6489293218210741338b7516e2456c3c5878f1ed24a76377912699231f9c2d68243253a4a7c129803f22b61e343c786f50eea1bbc04683c5078641940a5851b087e324294fc2670166315a94ec7e72537099c74f52878dda1bfc89350c18fae38fa648c103206d30067a68e668b5b24dc3f38fdd04ce3a7c2d68be28fcf300449b829d007e4a2c86087e71fba3242942c3a724af048c0b9845924ae132a600d0c11fba077c49b829d007e4a149458c00a50b43047ee8937007e4a2c74f868b007e4a2c6028c5c9e9b00fc7a650c18ba63f7449b829d007e4a2c0478c5d1e9a3ae26cdc1731fd501fe08f807e926f3e2c7ee8d59053a00fc6cd89372181366e01f8c2f1b36174c04784571b1d366e9418d9aa183430490c51498fca255a6bcd0e51af116b601f92870b592f8e1338c568b5b1074133826504a600fc942827d059218048ad92050f1a1e443c5878f0eea1f6c7b486ef078a449c2d685db17c53e2e1338d529923313408a8c908fcf00fc49d87d716fe2e0c3f38e769e9b108c7c54bdf92762f7c8324c0592761be43e991490b6530066498c01180a3d3494cc7e7127524de90c868b126d0f9e1f385b28fcf10a402c86f30dee3da437780a71efa1f9c03750c5807e431294bc0510a9d4a5613e82c6a5271f5c6235291887e448e891842ea51f162c2a984d0a51b00fc945c41d1049240e0af8902a513151c3218208a50f08848db528580b2442a85cc43f2171144e2c8858f0a26154293ac17b039d2fb602c86f70dde1bcc7b48bed17e23cbc21480a70ede1f9e07583770c9b0a143f34457807e49d215bc457056d176e326864f0bb5491633282e908be1922914c16d245144e601f83c52272146c922515988364562941c41b10494a0671485271be5132e22c84caa4ff048c0b984cb039e474406f525f8246116492f527d85ae038293dc5271c7d126e2ce849b0eb144fe237913ea4f318fc2a847b1844247e2282c6ab0f6214127c8cf91089549de0938459092149d620b8f8aa4e708b48c5c0ed02161e5c8c5527186460c3281fc03f107a1f7428d878d207e082a937d19d011d454e09388049edb011c7b64933a2a624ca907c425241d49b625087caa4d7048c934c17101b5499e22f82e901c117b62f485ed0b1149960b8809aa4c705c40e944e98cb2195427452619302046403e525f82e6037292ec71902151d6e02d803b0eb5476e07687b48eb7433c89283d7240603b48ed459b8b361d6a92dc37f07554966329848ea4af473c06f5255873638aa929cde902f6255a210c59508421d620f8c59508420fa2005c03b1f12149c12c82290efa07c4378800a82231e9c08852518f4e11a2927c3830d7549262289248a49b45647c4446b88d61892925c5b30d163832924c0cd20dd476e3da87a50f7123fe45591db04a623fa923c6352485491621f917ca48708941255235810a48d230ac4310c2a462a920c25d0d1e48fe2ca85b2a47b1abc34251db882205dc267509182d642423e2d1db0f8a1fba91dc7bf0ead48e621f8775234148de31a824b849607f43df87b6a29316547654125824a4522402c04707c6201291ac49922793f0e3e985b6822b149c7e140c9808a045406480dca4670f8c2c852318cda0842122c245046a0c321b1c39b0d160d8a917c6050b2145261739148a3f30f8c409510f87c647e27f4cf890082149c12c8777221e3fa27e1c5951fd13dce02382451ee505fe12e8fc2801f1c74396800f02fd) (ReplayFast.packedGroup 6 0x79473a81e30daa08fe21980e908921e5c08541e58de63da40f240a5912200fc49d86f70eee0f1431a8bdf0dde453418e86f31ed2016404983b7010218049458f4b1cea2ff4214822303c614843b780a70daa0a1c075843305ea1c2438587ab026e16743ac407f807e24ec5ef8891087e040c0d480930296037c03f80a5007e1bdc3bb83c50a361bbc8a682210de61dfc84485890aa6134479a815f15d62f848cd8e9e81df1dbc46a841d1e59029607780a483cb107489980a723a249d2077c08b04f1029637b843f0dde1bcc7b49285007e1c8c052407f807e2f7c49d86f70dde453418e8777078a1bcc7b4889100b2024c1db80810c024a2c7a58e7517fa2fe4214822303c61dbc05386d5050e03ac21981330dad01d603f80ef04a607941268b55049a180c1308253007e0edc6a0807502b21f8c831808d0c6a146c37986f51ed21dfc3c6829b047e103c8108e472302488a14dc4ff07c63fc494c423f9ce2107427c91b90f4245e4734407584a609843018ded049a01d4211841d1ccd07961c3824304a601fc2a1823f0c06022c14d81a903c90a6e12980ef00fe0e1c3f282430a86409c130829b0c06024c01f808b011a1bcc37b8f690dde240c05b8e03119a30da481c03f011a1bcc02882530a86082c0ea90f905de248462e841d1206317c2788c61225a316a490c03f011a1bdc37786f30efe418c1db87e30c6a020402c908f20ca1b5418e843301d2042c38887151f62031c3d780090a5a1ed4306917923363ae23f2c2430a8608fc301808b0296054c0af87e503cb02dc85581e505911f9602885430416076482190f9120636dc3f2898e9207014448148cd883a42ca1c3c0ef04c2094c03f829b05de00fc1c3808d0dea488c6238b6b083a4a1a1c3c60304c2094c0a9815f1b4639048498957081e0e1c8f9429b8c06022c46681a9016e350402882430a8644e485582c9204e438c105837f005207646ac829b208213fc6ad48cd8c06350402882430a8644e481390f921c6082c821823f005207646ac8d2f1846233448386f50f1a248459cce871ab5248682091811ac123360a5815302be348c8a48d5a80ff03bc1308253012600fc1db8921049a01fc0ac90670fc6418c04686350a361bcc7648f690efe107427f91b909f21e848bc8b531cd501fe049825304c22334126807f1d92382420e807480ff024c722807f23fa382203fc093007e146c2bb83c500fe1ddc6028e28919b09340228d3b16722cec6a680b3023e01fc8fe85771199248663b9067012600fc831808d0de61bdc7b486ef1d92318c5d68bb1083a248263bc0ef0126054c0af8d5f0126318c049808b00b23b247688dbb083a255c83f915a98eb032c61dc16501b506b687c910281df06b40774b9389fe3b425bac3e320e503be6a980ef04a6093474f841d16ea180c6fe8075808a00fc059811f059201d413e80571efa1bfc37a8775011a0f0c0a5843f1fd52dd60498fdd1c2d2d562a18b53802a454a466c075130a0b2a0f2c37f075903be07781ad9f7a3a7a089c1ad036a2dc2077ce9f04a6024c01f808b01de077c12181131a6202dc70b8c3b16a62d5420e8603250e0b240f286f504fa0f0c04688cd087e052c08190388227090c74f8b7518ee044c02882530a86410c74f925f172631d2089c24300a2094c74f8c770a86082c0ec860321c6107489c803f022635dc0a5808d0de61bdc7b486ef0ede42cc13e81c7058d35de12982ef03be3a7c01f8d79206d044e0898d77074a0b2a6bcc41d0eea2e549434d778206072494a88cc98ef024c7524b7596ea05cc5c98d7696eb090c0498d7b16ea35dc6bc843f024640e25bac05104a6240e2a1904324bd03be0778dfc83cb1dcc3be8f690de242ca077ce9f1aa6240c62b803f1f160bbc20e803f01de052c046908f0dea07a45ba928681df180c129851b21f20bbc20e803f010231dc6e981e503d2423c8b980ef02aa05ec4c78dae9ba7107401f8b751cb24a1c37a8775011a12fc1e14c778a36094c177841d007e103c810921b230246dc3c5878f03d23da43778b75224d240e049803f1cba31dc7c5841d007e0edc04081e503d2423c48180ef1ba643942788f149af30edc3f181551a4e13c46bc50b3a29a42cc3b7511598be435e27e8c66a0ff05ec86b40ef876e016407780710dda1dd400984330785409e3019026a0cf024c6af4e8789fa358a052c059014a01c413e8221058d2e5e92486248e4705ec93f40ef80b201c4376801322e6240c0778161018e1c8a481c05922e601c409991148f4b06147bc43d79ed2419a0d5c07920fe01f2088c4d122f23de446a821903fa1e948ee4093807e2e5c8d483d71d3e056404986f70eee0f141e186f30efe3da40d585d31206356403084d122f23de446a9077043207f408887c692070f5c75c41ab87ae3ae476581ab1d0e011c5cb803f112210fc1eb8e9f2352049c6ac906d1b6a240c4328ec4a4330e0c2fb51a987ae4a9a898c3e321cd0f5e5cb83d7007e49bc2819219083a363a1ebc1ab22623a1c30085ad172e093401f86db0a3649c42c58553251600fc04786f30efe34cc20b83d700ae454a898cb970b5a00fc941928b1a792e5e1338e9f172e1e349474b97a35206ac7438047049a094c89c8267007e1bd43ba9131011a0f141e1814b029a146c21f823f0416410c06481d9172e)))) (q (q (ReplayFast.packedGroup 6 0x884578803b13712d866108aef00762f045848b6124de2df2610c04115ef2f045958b6124de2bda5e0cb3d05ae0b74025926a97270b6c16b805104192cce8c090d520092bde57b8b93236e2cca3f1c0450fc52c6e2d0840f220d1f8e5d78bc1167a047c914843f05ba0b5c06d817302960edc3f18b1b09fa2c92605c12b180f0f8c2444bc1967a02b42098fa08e5f047c3974b9397262f02602c053210a2eba5fec19502912f8620590da96c32e3c12b8b688e2b00ec38a4b4d881615042e34b3d969a2e74596841d05b20b74030842f0f163da483b80a716c22cf25efc3e3104d281e1cc88c2933f281c04b899e9373433c5ce49b385b20b5c4d989b9069a26fa59ec0a702fa2cf25c9caf704522df2485c0870776013c4854b6b9ed6447a5adc03716b5044e20e80371802044c4834b6182f605242568baa8f2f09a4026879696570c0417b83050606143a0a0c301060a0b6416e814121762caa5afd0bf0de52d4e02780870776451a59bc2db05ae3eba397c2d705ba1cba575c16f15d52cd622c8045024e48a2586c5fd0d6d2bae2538b2a8b93103c82786970b91001e003800d227916d613385b48c13099c950453d881211548ff86090a792ba67a484f51e892b9e91f87d30f221f724cbc0371049248601b9282920748d43c548cd9ec2232628d83ce893f1d8424f48a38a7e457a41cc59523451f9613292828f3b15241e7c05308ba0f741e7479b881640922a6c54d0816408a3ccc52119c11e5e12191388f2b1bbc87e476d8c9e467a391c78d0f161e3c3ac877522011c6e2a488e88e17154c385471580b61e343c5878f0eea1dfc37783c5240201c428d855304421622304c51b0c111c3680783c88e170f742c543c988160f741e4454b8826152a109c68b04251c2618f822e8daf054c30e464d87be20e230ec03d22e9183671d826519ad167645e81eb1191163674d82611c7514868ac8f88822b010408a450f961a2c2c186450d849a42b2249c6590915115e2079094889b140479f44498c3a1db2098cfdf026110ce22980cd01b90dce207899684270e741b24131a2de3a92077d06f0c4901fe0f1821280eb03bc03f807506e503be0988075251a317494682ef007e2f7c49d86f30dee1dfc377914d086624ec3798f691d72108c7bc81b1063a01643b780a7042a03ba219c64f09a22fc21c3c6390d3906b682780cd035904c603f807502620dce01f808f11221bdc21f8777078a146c1268603008a0f8c09391f90b22008401180e1211209ac8e6429b8942265a098c07500fe04c41c38d59112200fc04786f70eee0f1431a86f50dde1bcc3bf837309e213fc01f808f0dee1ddc1e286f50f1a1bbc379877f053622421b9cc291b1640641b9438780ea224401f808f0dee1ddc1e286350dde1bcc3bf871b00fe04c417783b7010206a41c38c27166e36246c8805b1eee1104037831d0866364c20f8493224a467c28680ed042e042c38887bf0fbe126c0fe4433863a016c0d484d321ca34a424c81550186042c38887bf1f621e6c3da8217242207f21c3c03f011e1bd43c687dd1aad0dce6148d8b082e3ddc9019125063a462a098c4b3007e023c37a813106e60e1c2198d5909f2406461544339b1213e46c643879a6a34e427b8d3e86e712cc01f808f0dea1bdc3bb83c50f1a1bbc379877f1122134c14d8d5706e6309c2818c2e86e700fc04786f52032356214dcd35184234cc20b91810eb504c601f808f0dee1ddc1e2851b0dde1bcc3bf8891087e05cc098829b15d22b9c6138c2f0eaa400427b844d18550a6e0b98603007e016c7bb806f0442040c81c80df211216242a98457091504c60b9840f16662cd4091875520724004264927f24ae113425388b680ff01d403f813120cd04ee08f8f65225504c61268045012600fc04788910de61bdc21f81310efe1ddc1e2851b02762e4c1f191f92262049c010802301c23cb426885530b16163415f85d1211104ee049928d1fba38a2098c24d012600fc21f80c70276023c3798f69053604c4796429b807e023c37b8777078a18d4379877f1ed212cc049841d09f246e428187a122f23cf209dc03f251638a2098d06d24a63de2063c0450166366a03fc07f00ea419c063809318c5031e049829d00a200fc5ef8103112210fc1db808112761bcc02c81df0dee1bbc8a68777078a0c7431a82130daa030406e814b01d210cc38d8f690116031c22484b302761c54386810b026206a40bc413b876e020401f893b0de6016437b86ef229a1ddc1e28bdf063a224431a82130daa0b543d7852d0c1a079476440c781d20b5418e87950f321e7406387af0e3214b4085860d0c9a04ea109c2130a1e1cca0f2c93b007e2d6c8cd40ef81d602961bb88a280ff419c03a8093007e022c03f80b7014a323c620808f083a13fc37986f7112213e47b4877f0eee46e41e286350f4245e464340a5812600fc045893b0de61bdc7b486ef0eee45341e2822103ca2d6c5fc80a501de09f413c82c883cb2d7c9408b61233501fe049807f251a323a03fc1a9012600fc1db808117be24ec02c86f30dee22447b4871b0dde1ddc8a683c5063a01fc86e81e501de085414d8e7517fa3d040f184410daa03a40858711115e031c1b983771f990a6e0d4919b180e13f460541e58dee1ddc1e28635063a10fc379810303520edc259817301be) (q (ReplayFast.packedGroup 6 0x147c3c682170456078c885910d07f607c4009828701d248fc33684390421106e5888c2916f10dc659e8fdd0c410b6616c8bb281570a0c214874280bf106c2ca87cd0eba176c3ea874b1ed20a0c3fc8f8501560a941518371000e137402f867110011dee0308d9285bb0b5c16e877a92b7018421182830e85188616c86050c3716ac271c7e317410b6630085fd09c6186c5fd8ba10c420b644ad8b2d15e200ec7f482db05ae10748db842f04421e343ba83c516d2146c7e8495b89c6186c5d0895b0c4126ce181830516a5256e57886010bfa2fec16c8303060a256c5a98b3092b71074217878f0dde3ebc5cc8b69166e16144ad42d986060c145978af505b22d4c5dd42d9883a2cf416c8b4115c60b340c4842f179a1e3491c90248c432eac27b8bb48c372e84181830105ee0c142878af112761bd43c687dd1739138e2fe860109c6186c1238b3717422e74181830105ee0c145cc8ff10a1d186e12386230c361a6c31080ad167a2e82310c2f706020eac8568b3d178e300c4d98e9e89c717f4300862109c526ce1cd89b28c432fec5d08b3d1fce02b4311861b0d322ed45d3868904e626b2271cba116562e747f8872f173103f6271838f01fa188435c4fb98076016420e842f221644348db878b042a0c747b490031f71457e885910d219e1e2c10a831d1ed208bc801c0a70e6236ee1bb80eb115d2f8e02c90028c4318842384ad78d0a25ca32ec62d0cb9292612b8e40948719fc7c34235808e08d2447c04301351fbe74882591c811ebe5f18e08888b1fbc3f587af111e14c43088444897b2b5c25e49c39b76344c12c8ccc846b08d40ec499b802a3db2435c9c3133519ae1f683ff0b9d12f652484bd1485141633584d906f6141219ac375066921a6434886b006545661fa91ba9f53102c7d4514f853e3efa8a4c4130b8d2b5e25f84c115ad270e0a584c11385451e1a99138a27f0fac1f784eaa2773aa475184f71d3d44e63658ea883b307641054fbf842a4642384c2150e120c7c3168fbe8c1b18347594d9f9b3e3a7a899c4f709f23832791c5430b213c467918f111d493c8e346868b1e4544b61338eb2a25719541c186e09337270c25e899a9387267425f89c29e1f3c3c12e825f19e1441601d8427211e0234881c6f70dde1bcc7b49198a203055486d4f6f82563dba856c12b2159403e1f585f49fb301f472e8fd9201d0a4e2f48292a1fb20c407041ab930206aa87dc26f0415414e01f905320ed43d62ba8490a1db00ec429893a908301842118840a1d3061479e50978ee63da43bf8f7909ae45e2804c1fb214d26161a591de8d6b19f435a47f5848e44c228ac45d2329092601f815f212d08e616982d50db907d60959009049208e40fa8199032e45b492c87f483eb402409580b309d207444c283a500ee44fc3fa41ef87e243d2002c1f5000a07ba0eec51503b9185e30b861f0aa1437618382f904a11a0e25690ed21220674341418980b2107421781892215436e20b90c981023f822dcc6950b721a5c8f8429b88b20a6a808c0372022134285fc77521f5396e0b98e5aa177122c04b908901bd301e22c8173019210cc2388c069cb7048c6028fad039a0c8c0f9c3810755013e0278f8b081a10ac0f94d299cb634a2859d1a7215f100482444ef88de13ba0f9c3bb215e07ca7c5c3f11f153ee610a829f1f71429e19291cea13b0b5c192830c99ab07ec8444131826233527bfc0391efd40368b8900ca12b095c69950858a8e491283fc05124cd41f622c927ea0e713fc90947f988521fe2833c0cb21392cde02a8b369b2310446c85061833249b2499c42b1265132e0b984caa09f09ac9054bfb8fc62fea054c42301513fd62158ff49ff7148c7fd4fe388aa3f8a81cc053024611742a750378246498a812c4a1223104467b4877f0221408e01f906ca033135c75148418bee17c413e85531081403e03e8e5d209a07ec06d442187721082008c155085205f400886f321d200040019080a01b43347525007a1ca372a7f8c03f24dd3fae0958fdf87c62d5a7dec727031d3ebe114914e9f1716a40f940fb82e203ea7bbc26f0b95202e7b0880b0f753d9e15682909ecb0e7c7544f4b8b2a44ea79ec429214d3c563448e878d1e3aa272ec0192019396601e808e9c2f1bd4225438d8bd20e3435b4dd38032008403c4dbb84ae097c73e4db784ca097c72547438e863df26d7c16720c1368e7d68173180a47442654d9ba442446a6c9cf691f0936460ba809c9b133d9c8e24d7b80760f126bcc155120d35de0be8f789a7f05c4056900685c70b8c0b087250ea51d46327850b0ea134d669a825b04ae395269acee304c2392a699c2611d1134c62d185189a530eec20491069a47011c83e807a990f05c48304c7782e202f2620c155011930ee02691048bf301642fc4c2fa1924802615c37d0d0930a659e87e30b5a309c5cc4c2198422cf43f185ad17322da4613c05504862cda610c7e304ca00f49458b2c8e5f2cf4029872e980b05cc0918b7c82731c7409c4b93808a2e4a5fec40d1f412e4e16b82dd023e30ea3f1cc050fc62e623bdc0450ef52df622c80de8fc72ebc3f1807516f90b6625682d905ba2ff25becb0b167a2d860b880a095ef09ac1218543041126e616b82dd009649a23f1c7e3175e26e457b8c2115dd2bde4dc803b15ed26e62a18b611726) (ReplayFast.packedGroup 6 0x170426f840709c20a6436f87470d72280488e8ad88dbf299c4f68a868d731d1c36f44df90de25ec4be88fd06a61b7a1f3c5e30ac10b8e2e08604837b0b141c1869f1006227c8bf81c903821ffc1d5830f0352203c1c986b9071a1adc26985e307ce143c0de851b01aa137c3d48ac1149629e456e84c10e8e18cc09a82e28f531ea489c8353069a28ca3d4ca4d14f62abc4fa8a028e8f0d2c1a68a4c89bf2a1c5498a0513a90f9e16283830d3e200c44f850922fe07240e087ff071a1adc3c186b907560c3c0d4880f07ce137c06a85770c222b143a38ab4821f043c33047478e8e27443abc7a913f11d1e075864b8dca41c2308ca6314e2282c53983610dbd137e2e9861109be298c5388a6d0bc31ee40f587c111c2420a26fc2170c9e174c26f8ac9157a27dc55387b9059e03ac2f044df8ba6137c55b87b90c5648ea26fc5d3059e192c26f45e186ee1caa26fc2170c9e174c4f989e510961ee41bb85e10f92137c3b080f113e1192e16782170c9e41c43f487bf1b761ee455246118c9e295c4ef8a8d150a2a0431782cf043236ec3ab45478082448a1f3c383161a0e4c16286a507061a7c4078803113e45fc0d481c907560c3c1c686b70d72134c28481c10ffe174c32583e70f06195401a827704e602544af86a30b4e18442f0803112e6151c577461183be085c1ba82d10c9e134c32a84df14861d1c31385470c22262c07588af0e9a0b924c5c9ff13a627f43d4c6cb06c23aa2308c9eb06ea0b4432780eb0ec20bd43e487a90e5215640c78611026a11a45174747842e193c3dc87c9235603ac078874713d11e0e04c85c104ed1d1e3dc87bf0fd21f0447081eb0c6e0b841a5907113ad0f9e1ba82d10c9e094c3c1874707ce287c54189e3043203ac7ba898487cf0dd4168864f07ce273450a80eb043226ca1f3c34b1d523a2415385fd0e8a1d247528e9f07f61e4421786cb07cd1e0e50b89dd1512282453f474784a628147548e89054e1d1c4ea8783143e1b4c09a84c11315282610c83f2940b0d2c1a68a2101aa286a4eac2531d523a2436582a70e8a0fec2db8ea50b7e16f4548464b8c96281452d89e114a9192e32589d5141229dc50885bd01aa0d2c53e84c123a61d4c3928163011609da504c9e1141a03544fdca13228a44e24f0c34b0dbf18bc36f907093ab29a45328a0901aa23968a38a6a8c971ee43e087bf11c21fa432590f314d1192e31b81eb05c20d2c8388a10837b1adc2f186b92236134c1c6850f0c9629e452c8a67141e29d40f581bc8c97192c50e8a8713c22a3c4c280eb11c9192e4f6864b15b627ec55589f51489192e1ba82d10c962ab45258a01042a0d2c09a898501d62d147ba464b83d6192c0de89d48c97192c1ba82d101d606f45708a2a93db2a8c5608a3313da27d610a83f28a1f29bc55c89f515962a2c075862f0a1e042c3658713159a238433a80d505ca07ac5634a6f8ffe29ba4c5c63306c20b8a10ec5f1043a17da303c03d04c2023a299c5a10bfa17c2235c49109121994235446588a611947d9452f8a5e181c299480785063ad2267c65924b11186474898b08c2201a252c4a50cee133a584c5fd221100367b485950eb200347c24b059fae427a57acf6b1f092bc62ff910895df0c8c195820c86af0d5c4804ae5845200e43104ae38826012c0b58f9f0fda02f2570c21513671d843f9907085430854150822e92170e6c12a82a49003093489847ed84da479207dc0b101f51f56256814283eb0f7c0fa47d188561dcc85787428f2f097c7b087cd0faa3da437d8f850002112a0b6c16d094e255c83381a48f130964744474b84b219be11491be866b19bc19a44ed8a920f74276413982721bfa3a1d1a70ee51cf612d8dfc8e5f1eec69746fd84de22aa348c4b71e95188602c914d0dfa3e1202fc2830f9a1f5402f875d0e961fe436482a48c370f847ed4525a36e442c217910d044608ac3c58f69014e0ddc075873c8a0b1b04282450f82163f1c85043a3836e130434883a2887318b421887aa86733fdc844413f8956139207fc13f067103e607f80f880f301e4032806324c101e603b8079047a046220dc305040e2e62182c30509c50dc62ca84290f110c165d08b8f167a16b45e08b0a85b71cbc5d0420797422e3c61082068423071c569420797422cf458580b117f901361ee89c0806b013401a8b8e809b186c0268211175e09645b4404d8c3608441b8821104a60c0c18082f705b60c1416b82070af2013410742078422094c181830105ee0b6c18282d7040e0136026850e86e3097c5d740358c062fec01a821106e22f045d0437186e209941338b7286e32c241318b0e806b084412982db05ae18043018797184e090c5fd8207041200d428d837116422c445928b0f078a1a2c3e8437181262e6216cc7ed127508465d08bc10fc60b641088f61059b1f4c7b1421184220b643f185950c420b342938b1117d600f448a868b17b10b363f18b3d06060c0417b8305083616b4287421186e20b643f185950c4208446138b8d15de26cc58490c7006e245428d868911d22e1a108c2d90fc6084472c86f90fa63d8428d88e90fc6396437c87d3007a165448a830306020bdc18282cd18121a2c5ee42cd8fc64a7c5da421186e20b643f18303059a0c14033890b15ca2c145708b13107200e48b287dd185e020c1dc90cf0a4a))) (q (q (ReplayFast.packedGroup 6 0x208a310c3ed003a027c15e88368bcf06cc40845b987da007404e80ff103e0d1c1a0883f103a152e35191cf02de067a178c1770d4504260618e0d053a042417886050ba63aa414e80c307320ebc49385770b0a15b42c0892d114224c449c87c50f710bc6904810901860a741d78ea90732208c59e83fd07da00ac1fa82f1012e152c5db85b88a97249c1ff83ed0aee173a178c3fd07da007405185bf099904260618e0d053a030c75483af073224d2073c3ff07da150c7bb40e59c1a030e6b180e519ca030c0568c671d86042476682f101ce3a64283c03b031b46dc112822d00763d341e183c500c210743ee9205185e442c3c5878f0c9e1ee41408f690efe1bbc3ad87c9031a2362178c0e71d32042406185d305060bc4034803b15ca401405c86211ed208843c591811cf2141c302829511cd141e018801d0a8643ea178c42901ce3a6407280c305e21eec7b4878b085e324c0568d0e81cf039406180b119c9039608480751d9a039c0728d630212007401784390a0e052c21f80dc8a0f108c01f91228873108c86440e78116030c09580b881cb022c06180b90256039404580c30172009440240e59e623a6473782570c65030e1dd8eb701ce3a641ff83ed003a01d4072854b202a32bc6688041018610e41e140c381ce3a6420d80e50c0601d400e854b087e030c68b8b2907fe0ff41f683bf00560fd481e853f1f96131a061c43f1d9a039c74c8075003a03942a58caf083a341c1ff83ed202a06a401781230a9e3f7407080dd196e307c844814b093220ec406911101da030c38f912481cb0fb47d080e71d323b3403a841b1a3e3f7474c80751a0e32bc0308b290062007460f803b104e10e41e18f89078a0394668851b0cd2090c10689730a0e205221ccd0707fa0fd484b87431a35039674c852719a2090c40a851d01ca197c41d40e596462c9c32e87090fd610e407245078c8e18f4414883b0e12442a11cc3fd0bcd039e1f680e704723e84687423987da3e8411c43b582560f8c89b423981ce08e40128b47183d0bc61f68d07190e322211cc0e707da08e47d08d068473042401d882710120ed420b805b106e2e6c3ee90cf185e448c2c0878b0f1e1e4c116864f0a1618d441d877f0dde08e48ec912522d61fa43f580ed0f7e10e43cf849b0f7104261dd8eb681cf2f7c283882703520074017925f02462034178881501ce0c740848c970e221c647d887f30cc620ec23c847f105620a427891da85e3161441b40e7901a209c40a822d0452039c7378e7f05e203b408587110e323ec43f98663107611fc41484f10f690bc620b882710564494239878110521bd425f890681cf20341de802f20fe197c41d86630fd21fac3f887fd11c20e8484188510216207441580e705e203ac16b865908e611c4408897309a6485433486ab1085141e5ef829d03523cc464988270246141c11091d72061141e40683bd102a08b432f883b0cc61fc41d087b310a2042c283882b01ce134c238465f8b0220da1f9c025003a0fcc017811f21824132319c3bb1d6e00fc9378ec286a7219c4888353127918be12e8e8e840707e410180328c23065488d45e7881e1a5426643c78dfe1dd41e345c1898e036426641918f7643548c040cf8322033a2dec2b720dd143e7778487900e3612072ccaf1a0e03948bc40ab8ca6121a000c25f01560a0c0008f908a13067c8e444e18cea3f3a26fc32b0586251223bc67b0d410fce17c82fb05ee0bfc17e902a87cf23bc36688ea86df03ac1b788ae86eb0c7487942f3857a0eba14cc63303ce0b8439b829885c7042c39d822e82c30dd409a816085a30c4c319836108ed0b3e0228fd885330a7c8ea429387be24620ded1610121058646081610e4a1d9a0b1c31323a5051642f886103d621b2083c1c91ef501ae16283830d3e094c1c9917f0756203c401889f035207240e082fb061e1ffc0de86690cea0f9c0a2806b0c22193c0838a2d147a274450c82cf0c5e1b2c10b865f0fd236ec1498a26820f041c3ab89e6820f03ac3258abf0c521b94330406b8c9e2af44fb8a8d14e228ec56782cf042e03ac31984c106c2474c744874d0ea61b9c6dd83a10e4a1fec152810702c61a4c3a2806b1c2d05161f381bd0cfa19fc16283830d3e200c44f850922fe07240e087ff07560c3c4078299028a137c92741458cfe19d433486af0c9e051430285ab0b7a170426682d1143e28445238a3713ae085c0f5850b0c6e0fcc3de852c85a30b441a9834b15850b467548e9f0a1e13f409a8a7714d229f431b898522aa1a4a14cc3e7058a0e0c401869f0a120eac17d81bd0cfe19d444f917f0392070418784e1249e0b8c26987ff028a06a42668605053216f416882f30bce3aa435c86cb13b51ae609a850e8bcf0d4c1a589ee8a1f3aa474f84fd1b9d0bce4e689d313b2273c0f5834d08090b46168864f05e627ec1ba80eb0a1e22bc3f4866120e218ac518450f842e086450a43f381d646aa179c2f307e6278447242f385e6085c10c864b14fd138633e867f09bf179c3c18407005e007406d43e7858a0e0c401869f0a120eac17d81bd0c3e19fc33e83e70cea227c8bf81c903821ffc18781a9101e143c27085e70f06137c20344e1858a0e0c34f880f1006227c8bf81a9039207041d5830f0a121ffc17d81bd0c3e19fc33e83e70a1e19d492784d30c0a) (ReplayFast.packedGroup 6 0x91c17c84868cbb0e6c745439f8b723b8c1cf8e148b730e6c1ce8e0e85f3091c2c280b9104d039e11c80bf07fe0ff41f683bd05f20cac07383ab06160c041c1837d0d0a1d3c2e385850b0616e2310c3ff07da17342bc866a81cf0be4195823901ce0eaa1dac3ff07da160c2be85ca81cf08e4183837f07060ebc31083b501ce091c243c0b9106d0ed611c832b060e0e0c1d7837f004a18842438251076a09c2243c3ff07da172c2a18487119d18861dd85fd0b7e15bc31088cb11b622ec2ec850e8c430cac24382470c42071c82f80b88c430eec40d88330ace210a243c3ed07760074128901d0bcd0be611c83bf077600c400e862105f222b42fe85bf0b76225c453820b23a2226c0f68e4b07560c1c2b084868c671f8c5f242f98c4202fc17c832f116222b42fe82970d8a22e2310c0bf116a188436588b08c4308e445685fd077615ac19788a90756496c4078487113222e42ec8eee890f22a41dd837f0706226445c91590bb2121a30ec2fb1f3517c632a867512e5179e69a8cf119ce095466345b992a2255435f895886af0d5c45a45678bb23ad21abc8a10d9a22c21a1c92712a21b344aa42398c0602fc11c86530caa0bc64c686c5130508e611c860307fe0fb480a80bf07760d0c1368cf105e20d5c2a5c2bb106d0d5e4c383f3126a42241ab4353915a07ac4804343853a106c30183ff07da40541de85cb0b9a1d3c33d8353119e245c1a18349126a47444804353853a0fb41dd8cf12136128c4a6423984720ad61dd8e9a84730eec14e841b0c060ffc1f69015017e08e47318b7b16ee39841a985cd0b8e094c6a2850918920ad441f80b3057637c41ce893c856b0eec14e8b7b16ee398412980bf1a8a1424624868d056a3992284c03712761bd4054435387fe0fb480a83bb077e00ac1fa903b09fa399211cc2390c060d4a15ac0bf07fa0fb400e8025049a0ad41f9857b00f6120c26342b5849a007401282bb05690fce4c389830d9a24d21a9c08b06a602dc41b43598af625321a9c025049a47e211cc29d0836180c1ff83ed202a02fc1de82f10b8e1d3c11c83510af642244898955069a23e21a8c9870d96260a1a2c3fd07da133211cc1a904c200f41fe83bb068a052c0af815304723c745f48f1917ce376420b83f31ff231f40bd8d8122e6440c0474345868a1da437c861c868b02fc30187ff01860cc413083650d1a132c1dd8eae85e30eec1fa83ed053a106c1df83ff005640ec05f8eaf09fa3ab2118c98d0d8e260a0dbc6c91219030e4c686c3130d02fe1dd8eb7017e030c1788231036e38d2118c2f1007e08c4301834484630bc401f823107fe0fb42e5851b10a60bc41a8803f23ae023a1a8c07505e10d160618ec323ae0d149378e2a817f0eec75b82f1012602fa072c18520d502fe0728ce51d320d4411880e50186097c05f881886a33b0c0728ce507760d4475b4345a3ae0d121a8c3531d52056404083511d990d4e75480e5018633041a981531b42057c7ea8e2e86a703940618cc101023b341dd8e1d06a3105c7f043459d3208c40618ea9075e281a157c06120a508c676180e50462094c15783fd07ea00bc20b83451fe210bc657878b09f23da43bf8d1b1aee3de48bc8cb702f6119c84343458462105c0728253055e3aa41dd8cff02b206f2193c64304190bc60728ce4855f039406183bb198238749468d2e8463039468783bb1e42030c71581b7836e01d474c41b79d520394061829d07320ebc05d8822833f08c485b40e581ca3b32084cfb51222219c1a9834b201223d207fc6ff217e1c02072c0c30776042474c80e504da03fc70e88ab033d03fe0848e9901ca09b484d80ff036e13fc4558d98836f042474c80e5213609b407f841d055e322401d81b70ee61df47b486f111b206c483242af82123a64072909b04da03fc15781b7007622ac27f8c96855f13e41fe83f50ee61df43a18f690de232647bc81b1240506de0848e9901ca09b41ff83ed036d03fe06183ff07da3114697803b01fe06de5ed83c481ff030c71183fd07ea425c3a18e3081cb042474c83ed0776039407f8c3b036e05dc0cf41b782123a641f680ff0e7e02bc13480e5055e13fc0db42af82123a641f690f101fd06de1fe8031003a0fd479b8d99192e00ec27c8f5304861d0c823820a833f13fc79240ff81ca0fb41dd801d033e06dc05182af09f23c9c1fe83f50ffe03fc27542af9d52179c0848e990a120fb400e81b70146067c07283fd07ea1ffc07f887f055e353c0c284eb1d050abe46383ff07ea0bc430085f70be20abc1588567112e230c2ce81af01a62122178c2f11dbd06de28481091d320afc04b887101ca042474c8509057e0aec0db893485e31484770419f9d5214240848e9901ca030c1fe802f0b720bc404b814706a2067c433814f1b7d067e1a28347068221e443091cf033e0c9c42e81af10890d4648881b710c50bc61f6801d01460d4445f891106b20bc448f435187da0074051864701a618840d886330a960d441a1834711ad0d4646183511279191e32388c3069223d2323c343068222f2319c87f0686220a310c84f068621222dcc0c322fe0b141f6801d01460bc448b8ea90b72235c2f3cedf04c639222dcc351119d142606183ed003a027475485e701fe16e440f88232296142440e90a3069a1a8c41f45e782123a6407286210bce)) (q (ReplayFast.packedGroup 6 0x1ef4373873905c20e6c117431585da1b3c05f429985da027c07380bf071a0a641ab831506850d5e1f983570af225c4366896e871b0efc1dd838d24f21b444b7438d862a1b24270897485330bb405f829906871b3c4b8429985da0c5c087809f01ce02fc1dd8617062a0fcc75983431322197c482868b071a0f9c14c88d30a9620ea1a1c0bf01ce0bb418a810f0d9a24242b0888711ad0bb604f80e7017e0efc1dd82ed088a154431f8342888b0bb409a84b3021e027c07380bf125a16ec2dc893d098a24a431a8621114215bc2c1893112721b144a0911311be18ec10c88f520e21fa422287bf03da07f446185d305721812310c09f125a0bb404f85b9127a18ec47a81eb0c4118ee04f80e7017e190c844869b127219d4319c6c5128116e604f80bf090e027c07383bb0b763acc05f868b05da16e42c188a08b730eec72a908903d623d2176c09f017e0bb449e8487013e0be42dd42ed8b7204d4259810f013e13144948935013e24b431a81df01ce02fc17689390d8a2504222867520e21a6c32188f485db24b431a81df0ad624c42858531211a0bb22dcc09f01ce02fc2dc863f0d3619d44a086c5126a15d449c45b9813e0d0c05f4135813e039c09a85b90d4624f22ddc09f126904d609a85b9877602fc0738f10826b039c3518135076a02fa2b3c3bf0776079c0f4890912e219142a84561817e027c1f980e7107e152e04b8876826b04d41bf4315877e0eec18a437f930e0db62c08954868b160c4c343158c76154209ac0e70d45043e04f80e7017e219c087813510ea1b3c364887910fa18e488b4135821e027c43380e7017e1b343518878821f027c43380bf021e1b4443a410f813e219c1a280e7017e1b24270887c813f027c08780e7017e0eec3518f11130d027e04f817302690c3e44488551306240407583150c950ac632a83fd006200941fa802f09ce04041b6830d047622ca09ac10f106e027c08780e7017e0ff41dd801d005e07040e48ff901ba250c4388917111204d46ed8dcb0d16261c22c86a2847302fc00e802f01b6038c2418350813f0ebc08780e707da0efc1dd801d0a96233c15888e70472027c16088ad06fe0c8c1d6830707060c3c4c685610ace25e21bfc8cf07760dfc48081e71c750ac608783af056220da2a5c3af021e152a193c031003a18fc193437f848646b2187c3ff07ea0bce1bf9218813b0fb400e809d0576028a087c10f061e4634179430f821e039c1d783bb057a0c3a179c3ed003a0bcc04f410f81ce043c197856b0b720af4407925b22b218122dcc10f0b02039c1dd852f0472231a087c5b90a5e039c1dd810f061f0b14187410f8b7214bc0d480e7017e0eec11c88d3103207040e480b910fe2124034832101d61b14365810f11b6235c31388f68a5f0fb400e852e8b730af407386050b721a8c2dd81c1039201ac3fb8273057a039c30283bd0c660c241bf847122b215b424746338c3a0ffc018801d07ea0eac148856315dd16ee15e80e70b721a8c00e8d9104ed16e615e80e7017e0fb4118806b1f4209da187c8190473335c8968e9a846308c436286cb133108c64c886c11329039e18785fd0472039c31980bf07760a5415a88ef0d9623aa073c30f0462039c11085bf0b7616e48e8859d0c4118ce18780e704420eec01885750c6616fc2dc83390b3a38ea319c30f0ca600d4319866512e518ce11882390cc10c3e2d583bb0c660ffc1f6830f0b8e14fc32e82310ca608e44b98661865e0ffc1fe880f18560eaa32ec30f0bcf0d4405f430f8462039c110823907da0eec00e830f0b72233c1d785e70a5f028c0e3809e861f08c411c83ff07760fd4187832f101e496c2fb82b511cd0c3e11c82310c3a039c11085c30b560efc1fa85890cba158485b837f24b61a7c187890112d607ac31b852f0f7a1b9c172465d81ce08842e190e3046208e41ff83ed077e007401583f5005e0e0c33a869f07560bdc196903b127e0382310c3bb1c7516e6018801d202d0be62c08926846308c449a8231047217f414a82f88b3b16740f381e911f50d0e49383430af60fca295c34306b20fca1a1c5770aea0d0a1dac6cf0da22642118c0bf04720eec32e8e9a821300c400e85430419039e05f8109076a039c118852b0b06161c4a6452b8d9222b488988b88463039c1da8109017e08c4889831b8da2260a118c23101ce04242d580bf077e16e42fe8f5b063622c42c2895086370c6c363897512fe18ac28587870a5516e61ff83ed0b9616e44c1423181ce0ed405f85bb04620ed42d583bb077a195433a86330e9d039e07388a1126a161449343b581ce02fc1da86208cbf265436189908c43039c05f8357115a160445241098472042444c83bb115a17f415a45b98d9a1b1c4cc85bf13190e3e1c782968a1f02fc49e84878d9624e2084c0e7017e04241dac3b507e616141a143b587fe0fb42c1857d0b8d0be61dd88df056b35544038e8a821302fc11c80e705f20ed41f683bb02121ffc3b8833f21ba36bc15a85b9126a237c4a085fd0ade143c2ec893082130be405f823901ce0ed485383bb090e3a6c08483bb0cb9121e1dd84871d36191c488835511e1121e1dd88bb117e191c4678ee31ae617f440343b5877609c42f383b50c42230c46990a70d8e236c3ff88bf0c8e3a6a17cc24704720fb400e82f904de027c63b80a285f3) (ReplayFast.packedGroup 6 0x221216bc9810b210af60db80be841b0efc1de82d6820318fc2f84025929a00d4012820d02020af40694101804a249c0808950841b249c4ac86c9017d009606a82f9060200941c18107129a00d42f886410c721242012c30105f20efc018801d077a00bc4ac894d006a02fc36289510ca6160c19785750c7215ac312867b004a0ce41d7925f0dd100964898947114a00c400e88f9041a07ac4a4895901aa00c400e8025005e227c92d886911c645641a585d91cbd0c4605180ba86030354162894c85f302744aa42d785ae190c31242ed86aa22fa16ec65309250b0e33a838682031b4405f40d5817e040406a82c3104506de18d893481ab035431c81b685a3097470441b78202208c06a86c9106e06dc42142c38da220ea15ec6390be10ae632085f085673ec43da41018566035408081ed106e174c06a86750caa0efc1de80350bc61894419863f0c72190c417883b0bc22072080c843017e1b1441d8101106d0ace40a88370b0a209a158c4b707d10aa674782831ab1034e069809d1279039e04e80e713310a8626b89668533077c2b3413b85ba04ea14bc317054108e61ef851484630c84428421f807e0f120f8c04b244d07b61c18296813b1a1c04e41c587ca125a054c037015106fe01d919a834716547fd413b816604ea0b1c03d0fc90586212849a81fb0ee40f840d5907e02760b180d5013a039c0d1816102c603f406a809d075e137c14e82bd058a0acc41d8815103620642bb86291f7e07a441741a3875e0b14421416381ce263406a809d07060eb40d180d5013a0cb41918855120241c43f588e102c60d7c467917f106d068e07e898282c3253406a809d231a209a098c59d114e226c0f6889681fb03f404e80d501ce2d3c4c641018b02209a07ec0d5065e03f42c080e712b103f606a809d125d038e0c58d9c81ab034c05f848701a60bb204ec0d301fa0bb407e80e707fa0ef41fa809d06120c041c1838106fa068c491889309d618f4238890d12ce0d3480c409d813a03f419783aa813b03f419780e7013e0ff41fa829d074a0c14071898d01aa02740e281bb129a11e40b040d581ce038c4c6809f053a0c141d280fd065e194c08086b70d7606fc11d844901aa00c401282a90262087a0dfc3fd07ea065c8f0410181fa038c0df80e301ab040406a41bf87fe0fd415485f5026315c44a6410181fa00c412183591fed03561ff83ed01c6173404f829d060a0e9407e832f01ce0ff41fa9089026204040e281bb01aa11d40b0c4e70562493a080c0e301fa422411c40e3813e0a7418283a501fa0cbc3298031003a00940178575057a0acc161820b0672038c0b081bb0ad6087c186810108ea0382098c8db121a0d7c0984161803a00bc82640e381fa15d401882bd05860ce416281bf038a03f400e802f01c6073207ec0bf0d96039c0698939132a0e0c07e83230756034c49c80bf05320d4207ec90501a624e407e8361046103f648280fd02c2058c42b423190ea071c41d416181a624e4073899503520ff401781bf038a22340a18875098208c40b0891a84630e0c42640fd81a624e4073899507060ff4017874d0ec603f442b81bf038a22340a18875066a213448d40fd81ce265411880eb01da223407e89608463034c49c8905035220ec0e382d110e9039e05f86a501ce08c214cc2c51075068e1ff83fd06160df456b40e7817e039c360898681cf16044aa86c1017d035600e802f01c1034e05f82990769030e1888934813f039c04f86a301a6052c1fe83ed10b1027e15c80bf0346027c06a836d01850ae605f86cf013f068c04f80bf12821b0449e41a381aa027c0d182b905db0be449a41a381aa034c0a580e7003a18e433a85f103461a62071c48301c50ae606a8299857202fa09ac3431f89035604f80d50a1e02fc1da80d581aa04d404f80bf05ae190c2f8863305ae190c2f88342826b034c0a5801d005e038c22c8134836f195433a803512e504d6069814b003a00bc0718641013e039c05f86990cea0d0c31940d581a6027c05f80d51271043e00e802f01c503560a5801d005e0d0c32a8675063600d44b986410e2d034e07380bf07fa0eec018801d021e04d417681b701a60a641da84c50686195433a831b006a25cc06a8327041e090c1cf911904ed0a6607380d305320bb2069c1b7026a043c07380bf077600c400e8025062a0d0475985d104a615d410680d3068a20140b9817709c20dfc3458e9f1ae631cc70a8b5b19e10d1601881b7062a00741a085d105da04d408780bf077605cc1cf82bf0d92210a1a0c2ed01ce02fc1a084e106210d0618a81b7013e02fc018801d068214ac1064341826a0ff41f685c0862b02fc2c182ed062a0ae6367837e836f06dc84481b705da039c14cc0bf076a02fc32188f7068506de0db8299017e0ed41764299836e0bb405f831b017e0bb40db810f026a131414c80e707761b44482834103d607b417088d3057209ec0ba839e86830d0c1f683bb1caa0e741a08df1123643dc37143438da21b244ca42e18da222c20dbc2ed01ce02fc17081b709c20c542c186c911710c5607384e105da02fc188c6c9131906de170863905320bb407380bf036e188c34d41b78c72194c1dd897309c219ec0db81eb1caa0d04364892285c30a6417680bf062a24241888637068a22d40f589870ad625f410b850b0a62))))) (q (q (q (ReplayFast.packedGroup 6 0x73c10681b5021e1804700854904861c2c61741b5836a380402d84170772382c8c08c2f0f161e3c3278f690dde32ec0408037124203548938d2e841b06d40e7810f053a38045a48b4b197234b42848253041a37dc5f08976841b06d465c8e0116962d24087829d1a5a00dc102c05b082e457c8c041b5836a073e70081cf021d07b607881ed031d073e14e81cf1bfd07b639387a308d1073e20b87dd0f161dfc892878f0dde30bc01d9203219e0c74076821705c5072620b8b9b22461f7461790cf0a1618d43c782170dde1ccc18e9202838722ac2318177040a23a20dbc1610c2904c62448581091504865cd92372245043e700810f026204820a2c265104904860908cbd1c2600dc2f2926e824338243ee878d0dea048465d41319c0205147008131036b47ac6f64131826237ea0c6c417077246042ca8722831314e45cd41318262105c3ee878b0efe449402d878f0dde01bc0768f69219e08b46178dff1736042c38887bf0e5e1ee2087c79b021d05d627e8e98821f380408781458072433c1148dfa826b00ec084410f821e04c601d8dfe821f37fc70085ab0213105c3ee90cf1736448c617878b0f1e18d4285877f0dde14b489292030f7a03b418e925c8203105c3ee8b9b224630bc3c5878f0c6a142c10b877f0dde14b4125921124061edc07682b281cf016420e80390a490396237813e81b305948f140d585a60b5436a40d38316109c0aa906a800701842119081000641b2061c87b1c7502fe3a0828881570c94100883081471874305409f86320dbc416409d81021a4489e407384c61e2202fc59500be16c2035c417234e458a01ac15b01c900ae32c80aa803b027c015801d01a500c61ad83a2805f00ec88640258f161f7200ec09d003a00ac017899108fe0092017c02b003a00940178585090222d442d857712e20dd43f587f111c20e8401880d910f211cc0da823112c900c601588b512e218ac18f890903d60b92017c65b0056179a00ec01d005600bc2f3401d806200745a7402f806200ac06a806b058a02741b6809d00560ffc1f68025132216142bb85cf0c0a17a401a401d81aa071c017801d0392037201ac8b512ba23bc46b82990c5a453a018c0e7005700940158031006a02fa018c07301aa028c0ba8030814701cc06a81c7230d00c603980d5038e0ebc06a802b004a00c400e802f057602fc178847f090a15ec19c80e080e701cc0158025003a00bc05f82f108fe121406e4073804a1604039802b01aa0fb400e80bf026a45fc162831080e700ac01283ed003a01cc05180c308f204242df82f1017d030e01280d50056040406182a0820300ac01280d50202030e0e080c30b020be2080c131021e0ff401583f509ca040401280d500e602b405883ed003a028c343802f028606dc2c0856d1eb205145e88188828b0fb400e80a304a603540568c61007605147a78f331b2e2b9c0c641b787fa00ac1fa84e504a61a1c1ff81451e9e3ccc6cb884115ce3d420c4cf071b8a31bc78081891add04c608783fd00560fd4272810101aa01cc05880ad07da007405185bf04de030c15081b7038604c474941c3828a39ea0dbd21d192904c60988d97028b13f405f413187fe0fd45728faf0dd63af48248ed8821f0ff401583f509ca01cc1f6801d014604242df80c305423b1a061c0d50382030c05f410982021a8a083c2ff06160eaa080c01d005e497a039c02b004a035405f80730392121409a4073817e00ac012801d005e01cc178847f01b901ce0128327005601cc0e780d5058a02e2039c0bf01aa070401ac0c30b0204d2015c035020e195433a820d004a03541f6801d005601cc2c38101053a02e405e80a30352070c0dc830e8203007408386550cea08340188025005615fc10780d500e60fb40848e89017202f486e80a302ce14bc19e81008213035403983ed05821ffc25181018c8e244417688f08057043c3138107077e00d401584e10caa19d410691ad021216247ae87ff0262233c080898312020d2446e914f1139043e01588f682130efc1dd92788203195433a820d235a2dcc0808108806b041c01586550cea083401280d507fa0fb401a85850aee16048898973057246b405f81310c4e1a8c3ff84c902ea05140874175858a227a0a2c1b70c8e237448d914f117d043e0a58e571d3e140c86d8def02ea3312083c02b020e035415f8145021d06de17088a0821f195433a820d006a0ae40874145a31e0352083c02b09c200941f1802b020e19d406a80bd01720af40e081ed1f46257c3514109930624041a08404820f02fc08480d48057195406a83ff07da0efc01583f5020e0a743018305020240ec16185cb017e042615d81b6820f009408485850b0e05140838334828b0094084858507fe0fb42bf85cb04a6035403985ab087e0ae444882f706061f8c58a826f04a10426012834507c6009424085ab05721f8c5f786550cea08340848321060a0efc1de86410466035457d834308fe40cc1148131162a227444d88471162025c18989e102890d1601283fd07ea0cd4242847b020e17f444a838f09cd041e06a80bf036e0e0c08343438b56138c080434186a625aa19ac02f0caa19d4106801d01c10c9e1f1802486431f8c5c0431b9fa63a7a18bc283062b00fc82c430180c2097c82942f9826a02fa150c2f90542224a17cc4d909aa) (q (ReplayFast.packedGroup 6 0x1f745cd91230f1e078c21f854f01ba030436c808501063492084c1091c762b946aa410980760dd47bf810886ff022c1ac8123009605c48f291290fda417c74b8eb506ea3dfc7234375882e1bb437587750efe4684892843f08ce42ea1b7ccef032232aa1b6c5d31d5e3a442838c5e86c312ac2d4830286bf110c92143579a3a0d5c60e41218076105c867821702410d6e204845507ba23a41e585450032005c8378d2886b307b4021850319c90d5e8458cfc86ab32ac8708ca283df10ac25089250822021c18585a902ee11940f7435388ca23fa1a8c45907c6049c0648b7d086611c4844848c820300ec08090ce840b06442ca841723021e443ed85db0a4200ec9028204869b0cf4021434191da3bba088c4170a8e1f7408882c083db0d040f642c1882e0b021a2c2bd1d320e7474443438d86272a1a0d01f0086140c27c8eda867b140c75b405f999a0b1467c8b191386232402f412f827a234421585f50ac6157c2b286b3025e124219cc0af10010cd675785211da50c9e327865107a50c868588eec85770aec73f42ff8ebe45e217cc01921790ab6215830f0559072601d81c885af157469842bd87323d92156c42b22a23e1c1814279809a33e2101d049004907b6904804283d306446ad41b589fe010a0d6c0852185043e2cd83e8809f16842159249216e17d435786b30aba1d3c312866505ad010e70081e90f3a013c08781e9036a0af40218b3d009218041f0824d0b1e3e2c84587af0c020f84126804920261174093881307d600840318065121e03840a580910de63da469788d504fa17dc8958279058d043e0f4879d021e07a40da887b057a38146f682ff1c1505160308083082e0ee48c082e1221613c43c6878b050e03f47b4877f092a3de40f683d4813b05ec13e8ff4809f07a44768043017602740f4804f242e01241ee907508ba0f3c093864d22620fac1f88e5d00c601942bc856901c24544156909c813b37ec15e81451c1607a4027809d10f606b41ef85ab008602ec17c8b57048e15242768483245d06b682e82ff0de61dec69b414583d2013c0a281ad1871051615e8043017607a40278145186e1cf48458d3b12b608848984145828a310a00ec01d04050c7e00e84a48633007458240f7803a03da07cc01d01f10c4e00e86828623007458d430f803a19da185c01d220d0c0e00e840683ef00740fb4033803a00ca17fc595010200f413290d9122a1bcc25b842085f321ec6fa84fd1bf102761dc809d0f3a30d204ec73d20ba1be437987d31ec2027428d88e9187d043e08781e885ef0f7c7e442f1a0e638ba176c2531fe10b963c687dc85c71dd410f42d5848e02ec89842d180463dca164c24104d6180c2a190ab059208d47b841e99bfe07a403a82bd808632ea0f4c043082e32ec6fd8dff007e1cf44124043809e0af4021887b186d010e15e804303d2013c70084110e7e30dc84d8e0905c637fa0f4ce01057a0b540f48d2f0b5637f41688dfa85ab0af42088043036a46140a591b31b3a07a469782d51c260b4475242d5803a021c58d82d485c70b146f642e192064602021c043015e06d2021c0431bf50b4e141910a80870af405e887b1c020af40f48d2f008637f4168c411010e0b443ee83d70f150b466ce801d05a201843ee878d0f1638241fd8f69205a381c88385932495010e05e80431bfe00740438b1b05a609bc82f91c30296367416ac7dd0f16002470342d39bda010420b85d30fba151c5cd811182221e2a162c41724990b060208b9a857f049c0f842bd9c0a13f470642b98e063f320f4ce211a5e382c7008dfb237a1eea0dac04f186d06b68458e12828b422c719410f809e30dc8458e08809f38040da81ad0072105c0a28cbb021e07a40278e01036a06b428b82b885771a2c3e787dc8573180469782b91bfd013e08781e9035a06d40278e00846300e402d83b90461013e02782ba84631e2c06a878b04621dfc3279200809f38142788e07167a13f40438b67009d0aee3008d2f0572386c27e8e1c85733e243e890971c0d0ace32b89368533149c5cd41e9835a06d401c810f1c02016c20b83b903d20a648c08ae71072433c617878d0f161e3c318851f044608ac327877f0dde449403780ed1a5e020c88580fd01aa0a1c21a923085330a745b18b6501ce34f20f4c03900b6105c1dc8e0b0b2a46048678c2f0f1a1e2c3c78223045607a40f0864f07f63da43bf86ef0b5e449403780ed1a5e020c8858f7901fa004c06a8287086a04dc26d866d041e127a131c77f0dde449403783dd1fc506b670481ad0532043c0da8e0100d202dc697826304a632ec150d02f17d9098e2a0860304c50a660d6810f19760a2603a8dfe84c700e486789ab03d22712128c26d115508ce26b9124841f020c01c841707721e343c58f690efe23547bc9201224a433c14285d5050e03c411583e90be6083a0e2c083082e0ee43c6878b0f1e1dd47b4877f0dde235490081c50baa1d62118c0830072016c20b83b90f1a1e2c3c78f690efe1bbc46a8f7924024494038821906ee03c4115870f0ec21c9c3e485590a220fa489a8499031d06b6700810f036a00e40d6420d84da2f820d6c20d0359083e38784991f7908368148e08835b1f7420b878b0efe44942338b3d1c1237fc5a8826d0826180c5cd91230e2a146c21f86650359073e1c190b4836b) (ReplayFast.packedGroup 6 0x3ebc01c82290dda1bac8b984f11ed21dfc1908f7d233e44940c381ad04fe144416685590c1e49443e343a186b206a404185d3000a1f741188ccf198e17f4026414382860e8488a43a3827a11aa1d0c14b0fc20e820a1c0050172050c62c8417074636dc01b83a592762d6c37a8ff300850e8e0028cc723d2339a0a1c0050172050c1d1804309fe317a1d1c00501720e8c1d290d90de63da47bc817b1f2d0e9662784fd18a50e8e60c84fd183d0dfe0028c0e8287105c0a181a906b213fc5ad8037071e09947284143882e010c0a183a1006e0e3c1bf8e5116de2db46d2839f1af10e86002839d000a47a466684fd19a1050e065907507de050c0bd8f791ed21e2c48e437f86fe43621cfc6f501510e760ba8cec871f097c412437f8dea3fca1a9c4fd18fd0c867b4877f03dd078600981e103c620e20ffc0ad1f2a0f7c7b781ff1ebd0ad605682b4859b3da43bf88d509a209fc28885590f86167a15ac2731f2907be7bc88d509a245e41bb821901e2063c87f872683db02b47ce41c389ee3b5203ccfdd18bd001603c922d000901fe4ab80cb094e05dc208905a804b4394021400583da01e40f78025000a106c025894b1d162e442304025800a012c03c894b1aa207bc03f80790386001420d804b1296081415a9097004a46845a18dc9087e169c602911905d23f5a15ac07f038601e410281ef000a106c025894b0822301414d845905d22f4c78491190b4e3f5a012d1771ed200920f7c079010b10440e5407f83da070c002837f00f2012c4a58dc7064202140258079000a0dfc4a58d7100b6105c1dc803b203e3c1c0c59177212e2dc48b986ff23420f1418e925f0c6a01fc86541c383da01e40258fe712963154002c079245a022c1ac81ef000a1f743c683fb23d20ad41a980791156094c16681c31aa90b366a288e90a3616dc34384ca800b07b43f182b503de0d4c1bf80791156094c6c18b3b11d2146c2308069053a353416682290dda1cb400282df18090ad60f7805b00d20d4c14e80791f32105c05e87dd22161e2c7b4877f1ef244940bd846720fa070c6d882b522ee3fb475841c38246070a1a9c07909660d4c7cc829d00d202f40d483878076016c20b87dd219e448c5cd878b0f1e08b431a877f0dde44948c5916a86a701e40bb841103de129c06590a5099907be03c83871fce010c0f784f9203e35720f7c07908223f9c59e804306fe021c0c884f903de1f743c6878b07f63da46bb8b3f1b7a36e4185842b014212842c9835283df01e476e81ef1dad0e1e03c8f99053a05dc20880bd070e129c065905b12ad0e1e03c8c23186201840c88c650fba1e2c7b4877f1ef240b48bc817b18c2119c7f6437f80f205dc82f922d0822072c0f6437586223baa0e5c29b20fa22dc92b417f82ce412a084c03b219e08a409a409b84b20954752407981160d640848c8708260fc41f580ad023e05fc04d81710096072c59d87e303a607341c083e300f10db627b8e9886c3253c06f43358c4a026405042cd9ae230b47bf8d4c8407028434e417f81160d640848fdd02fe022c1ac8171021202b4643809b00960fc41f581cb823e105c217878b1ed21dfc8248f7911aa13448e0817b04fa154c010806300ca072c2fd912b01b505fe0bf808b06b204240568d511fd23fac6a0417f81160d640848d3f1aa9042604d808b06b204243008b3921a60fc41f582028213042404583592162026c0ba90d70352174c0bf818989fa3ada0bfc417085e1e2c3bf9125185e1e3c377803b2406433c076822d03110426858809b06da356a050c42b06c1026e0458359013602840848c8708263b72084c0a1013604241ba8c9a8143026c084808b06b205c40bf80a103d33f74631417f81160d640bf8c870826026c0f481911d2907a664384131abd05fe04d810906ea31c40c88c2c813705fc045835901360424949417f8136358474b808b06b205c404d8109082e10bc3c8878b0e923da47bc817b18ca047c056888f0396094c1c982a7044242b204dc08b06b205c402590b102fe03ec058809b04a607a416685951ec216cc3478e390a4e3a6a0f4c17f01160d6407d90b1066905fe0bf808b06b207a415dc1a9028907a66a891810f1a0fec9208d5282ff05fc8c0878b1ed21eec748417f83d235b2084c08b06b205c4025810906fe42c40bf80fb0162026c12982bb02e202c420b8eb5007635841c38f89071b1dd47f9438781f6391a15dcae7057613f474342bb95ce16541c38521057638e21c3cf111e490cd619a8e4082ff0dfc858817f1d2e35842838eb482ff46043c786ef0f1a1dd402d808b06b205c40d4804b07720e1c170814502fe34948f68d6682ff0ee417091810f1e1bbc3c6877507f6165402d804b02fe35cc4c980cb1a4d0e1e20b91810f161dfc892878f0dde1e343ba83871ada360401d83c3078a480c867863524e50e1e8c0878b1ed240141028ee886ff0424858837f01160d640d48387071a03ec6af8e451da22ec45d6820f23010e367818eed17ae2f546b881c523010e1e8c0878b0f1e3da437787bb1efe04d46c1437f9dba04262d5810886eb012c045835902e21fb40848c6518aa06446114109a052012c045835902e2479489487ed20be06a4091837f02123a2c04583590246012c0b891e522521fb482f83751c6e016c01d8071024600ec02d84170772))) (q (q (ReplayFast.packedGroup 6 0x134c01c805b082e0ee43ca806f00e208ac11187dd185e1e343c5864f1ed21dfc06a88d51ef2449414385d501d60fa421a907a80f30134018802b000a027403c8005053a106c5838ca306b632b204ec02b013a035e0028078813b0134015800506aa328c2ca918107ba1e341fd853c809b00ac1ac81a900920274078804d082e035c01c9097078a468431a808300b60ee4375920300e213c4094c22b03c60b9411f801281e30274015800501e204a468884fd1a3503c6078809d01cf0124018829d010600e402d83b9185e1f74327878b01aa039a097c3dd092103c6015800501e2337c00290e109ee33fa078c09d0106012401c805b00560d640d48005082e0ee40978d19163a2c7c3f39181221646dc3c6878b050e0a141158f690efe3de489280f105ea1ca40c7813703c104be04e81298092044e20b87dd0f16035e7b4877f04663de204ec02b018501e665784fd194d01360028cde809300c40158359000a3f74607402b806201d401584ff009238ec4768e408057012402680d700620a7420d8043013a48ac0158129082e00c414e812f0542094c03c81131af21e6c0a1412f806e018404083b90de61bd43bf80d5233e193c054411397161c34740409d808600c414e841b022600ac01b8129013a094c94541299c8205141d0411391da3f742788c4e81af01246a0409d89e201e65c4870d1cf900ae01b802a809b38ec024c031013a035c02684170092044c09e826500f204bc217407984a60a7410381291da1012604e8031009a0124129826500f2010c27f826518be422c7684079853a081c7ee81e915e61c32024c09d0062035c026807909fe01248458c5e8093317c01e808f0de63da47bc817b11aa09f414e820702c6079c30089330091079e769803d011e1be43e988cd1da1058e01e808f0de63da43d28ece80f300c402680790062010c7ee90d680f301e4021412f80c200f4040841707721e2c118877f01aa1db4107412997521c3206bc04d1671012621580491f160f74097404d91da0d3402690e1013b163409e404d8062013409e803d053a106c1328409013a00ac631409d8166093402483e1134601f41e581e701ae26d2026c03d000a105c30688248057016c20b88e908aa0f742a2853700563f5c7d2814b120e1bcc13186f680630014026803106b202741ce410b8e26042a04ec00519421f74094878a80630134018809d1a8610e47448e9902b2054c0218da521ca13dc729409d809a00c404e8d33251902766a8804d82c6013404e41638062058c02680050222327a0b1c04d00bf0644061404d8062105c01f882504ae096c71c40318062089c018804d00be058c0ba8f0482c700c4026834100bf00c40f7805f02ea394202fc03103de017c0b1879b02ea3c0a0f7c8ed00bf3a2c018c05f0062095c09ec417007a2092018c0311c7503f67ea840f039500c602f804d1c8e00c447680fd027a422c73e84fd1d0903f6166879b1a9900c647680310356352a018c59504be020403087bb0506202c37f87050bbe1bd41fd80fd0e92024491f8671054a0a8c36086310061017e0c388ed00be061e0028cd680bf0274026800500be061c68a8d13194e1eec845870118321bbc7bf4187813a0d640d4804d000a07bc002818723d230320c3c06105a600140c3835680bf00142d582811a2a017c6534281800a327c20b82590772020c03081c30b2a3e1437f83fb056216ca0e1c00519c501360e1804d1aa909e627e8d86838723b40268b38835713f46a74143a1ca36aa09ec79b18a1047620b8037071d030e0028c9e813b0014661404d813a013443d8e8b009a027443d834d023a013404e80c320ba1bcc094cf691ef205ec83e411d809a0274002887b19ad0276026809d023a23b46348e4b177a2ee42e980e6823b23b41668c58813b01341ac80050172368a026c29302520134757908b013a3c0c72890d90de6105c5c7836d1e023a64281813d0256010a04ece4120ba1bcc7b48417174e3de40bd83e1009200140e184e91f1604f404e811d025602ec35981aa827b3da47bc817b09d210ac0308f7d04fa01247c5809d04f21acc357844f028604f47ff91e10501070e0e18ece84f30f848d790f504f10a4e1498174825f17dc2fa86af0aba04ba149c04d025213c40c483e1082e13fc021812b09fa133c0248e4920ba1bcc7b48f7902f63b6c5da842b1f16027435986af02860e8c8f085370503157428c898100460a4a13cc3e1009246bc1e584910aca403a094c129044f00146694129800a33740268129000a335c0f7d08b19c102760308f690efe3df404e8f7882870fbc2548fff1b4d04a620b842f0f163da47bc877f22f203c4268864f02f61e443a4878d0e3a0184885828104fe0d640d4804d0ba600141dc8cc304b213c40f781ad0b2e16642ac87c10f8e1f243b287a708d2184c21b8761044e0a9c1c98395066604a40a582ea809b050c13c804d18d21e6c638404d84f201348ad878d0dea4174623404d84f2050c0028c1b000a304c2fe80b9009909e613c83a502961f821d2c279006e050c00280b9082e0eb41668f031dd22f8412983a4875b0b340ba43a189fe00dc0308083082e0ee43ee8c2f104a1e2c3c782310c9e3da406a929c859b00dc20b91b50fba20943c5829f228509e60a1800501720e8468985fd04f1061e03084170772) (ReplayFast.packedGroup 6 0x1462e40a980c2001483b8d771bcd024e03080051ed2412483b842b1a1501e682f8c771f3901be0be82b880bf095c71f40338112032c01940559ece17d2015ce9f068a4954708402382e6048c02a840908c610cc4b682dd20020c7c1e8400581ce46740118005082e10bc02f893b006e016c040802b03be105c1dc878b0f1e3da43bf80d50dde0c9c89340239aaa0014011806f040a02a2037c023000a017c049811d1aa1008e002805f004612cc1778100800b0424037805f00ea018400280790153017c01f802b03be105c3ee9123107a1e2c31a8f690efe23547bc84d106ee086412581fd071e02fa03cc2d318a901be02f8075000a309402f80051fe2096c62b402380de008c0618eaf00f2017c03a802b03be2f3c5e5928d01523ee41714079859a017a037c05f0046030c087806f09fe010c278812880df105c02f84ff006e018404083b90872440403c81130efe0354193810d031a3ee403783208187030c011800518b2017c21c815f000a315a089cb0100bd008e0118eaf004609e2084c00518b1008e011807500bd008e002805f082e008c0848ee91e1a31f412d89968213008c02f810902be35ca084c109021f1f8402f41098046001463e800506a5008e02f8417007e04dc084838f00450426084805f05de0404086c02b03be13fc09a4109826e017c0028c5f02be315a080c05b00be00fc040802b03be105c1dc842f224620f4617878b0c6a193c090850b0efe04040db91928187001462f4079897e2242002c02b0f3a0014061800500be01e4049833c804735b40af8d64800b01e42d5802b008e00141238109023e008c1f085491ba201ea011c02b023e091c1f182f9008e497c01141098056001416a40d787be1174487810d11a2080417c407981ce01e2061cfdd008501e602f80c30286030c015805f01ae186c03c8eed027a35c206bc02b0f3a042203cc0c300f206446af40c38056046c087802b1d12035c7fe8e8b00be105c01f813702a6056402192910185043e06b807900563ff48c0878b1ed21eec6aa805f1fe2096c6a940d781ae042603c805f022604c402f82ef02123a240af8e908213017c01f80810056077c20b83b9085e2094891883d0f1a096c0848443097611045ca810e8227017c20b813702263a2a098c1311d5d04de86d805e80f3039c03c805f026e050e03a8eb2826f00ac08dc26b04822d52063c459018d01e60738078821b117409380de81af0bdc0154079821a3acc086802300561f8c207854302363bbc5df85fd0b42169c2e386950d2e1894015804701ae01e4021411b82363ad2088c07d1ba6044208dc02b00be001408d8137035213e40ac82bd01760ebc7518821062104e61d789bc821b017c0868139027b403494641399abe0436011802b021a3a642818136821b017c09c810d1fe104e602f802b0a86103c176901a826f03c4021402380460624757413182be3a6a094c15f02aa401c751411b80be105c089ce9b04b606f2088c47d090610f2011c05f0056091c0239153004640fa086c25b1d4d042612d8ea081af03cc27c8374818748346d6406fa12e087a035c5bd0c49017e02f81a906b1017e061806f01ae017c0028cdf0856128403540d78212035c02d800501861f743c58f691ef240b40bd89571961042600284f119b9035e021806f01861f743c5877f22f2119c0028c0f08b2302a03cc0cd08a605cc4b440718d5e2102037c00519ba001427e8ce480bf0014671806f0086017c0388079082e16548c087910fb6176c3c786ef0f161e343ba829d0056001438d8fdd06fe035c1028cd681af1dfc20b912508ce30bc2ab85550056077c00283b91606328c01d91a124062e6c867843f0c6a10c4081831d01da04c411787311f621f7c45787b50cd21aa41b581610d6e262203cc00500561c6c67d829d03be3f740e48c1a80e301bc02f80790b2a010c0028fdd01ce4604038878d0f161e3c3ba86ef0212035c0868ca7040a33e2086c043000a0ee40a282e121ca3272084c02b000a0ee4089920f1946327490191a1020610fc94b40e78f3a00aa06bc005195205146884071800a30640a28c0c80bf01bc021805f01ce035c038802b01e3091c023812b07c60be492f4071800a01c40788ca1040a339a078c005096601c402d82d3070e328a02fc00501ce017c67682bb1941039e002836e80e300140388c0c81af1c6c0154079800a3382037c1c3005616ac02181df00de035c03c829d0392061a03cc04301ae016c002806f0b5601e40028ca30212328206bc02b01ae0dfc05982c881af0014061806100f30b4c669407183223042037c54d0055013600c917a8093103c22c8b83039500c609c8f7880570014018802b198500c6024802b06b200c4026806f01ce01c408880d7000a0a7420d8caf160e01e4656407189a603c402d82c100721e5403881e3240614a40418417077246042a39205185e1e343c5864f00261dfc0e280e90f424492078c0e701ae105c2508547087e0dca073c00501ce0b1468984fd1a3d039e073803900b606a400283b9096603c404182c51a3a18043e8809d23420f143758635240604a403840f1800a0b1465540e7800a1e6200dc54108160f741e6801b002e0f2422d85a105ae0ab45a64079a0c20c4408d823b021901be03780e700f1027621590b280df01e402680490106)) (q (ReplayFast.packedGroup 6 0xcc0508251010e0c440378ebd06da02fc114803922e6062c6d940a18066024c00d80870622028475e40bf89ee363a050c4f900fe010a049c09301c600cc75d801b01fa028401c8033017e479c0ba40a188261684043842b060602842ff826d01cd03f60198ebb006613c475e40ed8ffe46c419d40e78b96220490f40a99f2a1cd40b380bc813f06bc04f401b818601dc019801b0152332462580e721c23982073cd47083a00dc03a80e7104902a605480e3806601dc62d40a98066336400d80330152438475540a98072103c03a909512761bdc3bb80e28037006c049c0331c79009629d8fa8803701dc019801b004a417437b86ef0126320c7d78d8a8127417437b86ef00ee00cc0498faf017d024e27e8c88804b329460a8229007246da00dc07700663364012809301523bcc799801b00ea3c6200dc5ff0b561f8c00d40a980ee00cc66c802501520bbc03a8c6b1ad22f0c6e080ed037e35e2054c0770066336401280930b561f8c05480fd1dca3bd42fe801a81fb16ac3f185ff01fa35f400d8d8c81fb03f46008d7881fb17fc2d587e31baa006c6f040a98b561f8c6428c7918d617fc00d4093883200cc01e84f11906362c6ef8059031641ac0a98f12804b00cc04980a900ea3bcc77a84ff004902a6019807509e23bca049c0330f363aaa01ac059006901de06185ab0fc601dc0548413010e16842158311060612a40938092815300cc05491331d7901de0198e3d006603f403b80a9017609c42fe89aa81fb00cc05480fd00860f8c1268101102e0c42080c50309f23cea07ec0a9006606d475d40f390f63aea03bc07719b103b627f8ef2815303f405440e7a12a393412d8e5681c70f1428d91f6815302a4061c0331d7102a601980a91d7502fe27e8d8e815313f4761407784ae3a32037c419083a3632019c07700de00cc106800501863ab4019806f21362b8c0378413006609b457880870bfe408431f829d0836168429a82ad0a36426c05486ff0eea35ec05f40c380de104c869803281533de402d80050152389a037c0c30f3600cc00280751d59013e211806100dd00ce01991a5009d0256207829a80c7055c65a4033800a3a3c031810d009e00cc07180e7012a00142808ecc81cf104c2d0808708560c0c2fe915101424924025812302e2100c3a79149127e0d82019c063009e038c2fe810d0066018c08680051d8e13d404ac0051c0500ce3cd8005009605c40198d59012a0402019c123019604c406d82fd05f6199c19280670066077410d8588812b001474f810902ae38fc00486eb012a3ab2071c00500c6013c09380e324922e84049c0870b42104c21585fd22a20f8c04940e3809e018c002810d1d8e00142098c8709ea380a027c04f0185024e2fe85a101421d3c07385c680c7018c03bc0051ab1018e0028e8f00c6038c03b8ae315d605bc253840f000a44642668695214a00b447985c305ae2e9415b407781c643842fe8063009e00142d08b171996305c58a8cf700ee3e0465f80930dd5038e7ea806280ef103c0b4903523ed018e027807700c643840028ec7000a3ab40308005021240b438086ef1c7e001404acf8118b901de20780050b420c2c0438cda80c7001407e80631d3e09546f98e7309f639e2031c0fd000a01dc7138de702fa018a03bc0fd000a016c031c1a100560ebc4d08a5f0176025404b835080b70614071404f80b6018c03b80f1009d018e002806300be016c027807707c604ac26785fd081e022c5d080ed1d3e09c480d8b090a6a14fc81a8695056e1894248857d0222071c766839b153503b620788a323ed01de03180050bfa380c04580bb000a3a7c1cc813880c7016c027800500c621ec7734063800a016c02780631c2201dc0788e4e80ef001402d804f1ad6018421180631c223a7c130860711221bcc21f877f07aa119c6054063881e1684079830b1df6018c7278543203635ac12982ae80c7168420780f306163bec6b5806120a6098474f405b800a3a3c002805b00c6043a02dc00518ba043c03b805b000a16ac2e98e9f04b645a481890ed11221bcc37b82250c6a1dfc377824b24060f648cf80ed083e1e82087c077021a00148708eac81a7481c847906306be404203bc00518ba01dc2e9879b021e00142d58d591d3e057c12d8249211e481c923901080ef1e6c0028ead000a018e8198c5c809f00147478077021a00140698063009e04a612d8e9e809f17f40028135026e1bcc7b488d504fa2e8415986f31ed2235413e83e30bfa013c09441378122057c74f4129800a04a209ac3e3024e422c0028d7f1a9245a42a182471a461be46ca8e9f05be1da41cd868d0237057c1b440d3823601de086905d0de63da401e81df01a601da098c0cb02ca4132069c3e30bfa16840028d59174a2e8403088d51ef209f40bd80d300c6013c094cecd024313cc76340d397422e946ac804523f208f40908ec701a636d47fc803307ee086c02a4077a0ba1bcc7b483e3008a049c04580bb00ee018c08685fd000a35645d28ba11c06235427a827d009e3b1a090d24908560f8c093823d00aa15742b98491091e117c2378625130212ac08ec1990f95046e00291531c7d044e0028e8e821f0014756410d800a3b12084c0051b6904060028ec681cf1a7449f861908d5033e0a48147019e06e40c989812159030e0028cda817f) (ReplayFast.packedGroup 6 0xa600281ae803b3a7c0028e9c80373d5c2788f54802f001476640159e4e13c47924009803a002400d85430b4200542079015075e00cc83083110756005c0148aee8067168400d8015081e405400483af01e200cc2fe801b0a86168400a840f202a171c00491a5039e02e4761804d00ab271c36289ca809b073c197925b07f215c44e040158bfa1684050842b22a20024179801b234a00cc02a85ab033e169c2a180e30d5e05d440783ab06560c8c1968015127e45f200ac04d230620140338015031e224421f864901dd029e1f18f22814300cc0dc404f82a2013a049c25d06c5006600c80f88113049c06b407b8b5203f2006c083001901de32781a280df020c1b8406b81120c4a02ac0090036150c2fe826b209e2bdc121902721f24a2403b90e300a207643708f8d0d3a06ec0cb867509dd0026004801d8a9a006a004c01b003a00242a185fd048e48cc00d85a70b5600cc0cf85430bfa091c87185a1081e171c34b86950c4a3f5c0ed91a501e20f8c05d8110803f091c02391411fde046405d8f6c8013006c2a185fd003a091c0049232802b3c5c6be8cf51e16061c20e81bc8013006c2a185a10bfa16ac019819f003a007c16185c707de469400a824721c6011c1f1866705aa04ac00486b322810026333866507c61ffc0ba8247008e169c09582f92282033c3588eab0c4a114406e814b19b245a4379800900aa363c0378f3a80133ccc6ef80091b1501562798ebc803f006c00e8015048e150c8d280550c720f8c0c8801f00d61714101406b80aa006c2d58033033e007431c869d0cf619e400a85430bfa091c8718047234a0f8c0c886670b16171400f830f082a17bc3fa83e302ea02ec095807b05f2450402b80cf07223aac0bd913b19b245a403586f31b1e3cec049806f8012378a035d1690de63da40538d8b09e6363200fc247003e47e202ac01b003a005412385430bfa16842e383eb043a42dc299827d071615c489f90e7003600748d28015017600cc00d91a5048e011c095807b00ae3aac761817519b245a43798ebb037e034200ac5ab0066067c00e801b0a86091c1358015046a17f48718047204e01bc887401d8036169c2a185fd0b5600cc0cf85a1003a10ac8a88055081e0c442e3802700d5015600e801b234a028405c80330bfa015405f817502de3cc46838d8f1e3632245fa8bf303c902fe35785fd0b4210ac8a8801b0b4e16ac019819f0cca2e5a02ac01b234a028405c80330bfa015409a80679e62341c6c78f1b19122fd45f991d703c9015600e842b0bfa42dc2d0821d0036469405080b90a860e2c89f85c70c7220d4101401d8036469405080b90066169c2a185fd0b56067c2d0801d00aa103c80d85c70d2e1a547618135216a02fc32a8309060e189403380b5019a07da05fc01b0a8616842fe840f0b8e16ac019819f21c6162405a85eb2081015602a8033003646940508109003a02e42fe80bf026a231433a894f136d03462798f2a80ab00cc00d91a50142007405c85fd021e02fa00ec01b234a028405c85430bfa1684072801d046e15cc02a83eb0b8e034405c81fb01ed03460db8770803b006c01991a5014202e407282530b4e150c2fe85ab033e199433380ed01ce04f400e8e231a0e363c78d8c891e760164829401d8036169c2d58033033e194c33286950c4a0adc7eb85430bfa02d4820900101a210f423c847d08da162c8be855f00ce007209ec01b234a02e47d640f7936e44ea073c69d017e19ec05a80390212194c05c8051024626dc07380b903f204040e880d101ee04e400e830700cd03b600d8033234a028405c85430bfa16842e3840f021216842fe85430b8e0fac07640e782ca039a076c66701da04f209cc0f7034d04260b18e9e81db04e4084830901d9039600d91a50bfa00cc0ba89aa817f3cc479b84f11e750286019801b234a168480a840f038609ac2fe8243058e02842a180e50bda06ec89f8195017e064c0a48d0700ea3c6a0ddc01b006646942d09015081e0622072c033003646942d09015081e09ac2fe8243058e0a342a1902700de438c57b904f0b56067c333830d0586253c07281888327064c0af81ba83873c6403a8d0283133aac03a8188837f3da48b38d568377055c65940d181a201320dccec3035e3ae20dbc8c5070a0fe20d7c4fd09ee3cca0cfc7e317dd064e6798dcd02aa3c4a0c8c0471336005415580ba831f340427e8d02831b010c70f418b8652047c8a041899a0a34042788d02830f33d40af8f1882eb3a74746825b19b103e621d80f882c73c4c2788ea281f303e42384161838e1332035c6970d2a01aa071c2f301c500e601c816102c61134713416f938e1b444de403980722ba4715416389f613cc71241618a0641cc27b8e2c8293293c3688a3e828b051427984fd1df5051678084f71df1050e4d289ab053e26c209ec9bd13760d1c4e441398ffe038a09bc9bd0686272209ac9bd138e1b1c4e5410f9392271c36689bc81db03b43408337021b087422441098ffe46c41d94101839a07cc0e940fd895648f2073c0cb095e051a071c21d052217da061c0631d3d024e06180931a2d030e0af81531bd502fe0dc81bb0595018e95180631a11028605b82ca8127055c65b40778bfe0a3c0cf406f8bfe0a3c85b8383058d00e625882f08037030c0198e3d00ee00cc62d80930036)))) (q (q (ReplayFast.packedGroup 6 0x146c0bd820b208608240ea8fab05be1b546da813306d1007e00f805f80663ab200fc01f00363f9c05a801f0093006c7f38cda803f006c7f38015003e00140ba805f0092181202fc03f011e1be43e98005001238f474e8ebf00ca3b0a00fc05f1d3e0224765801f05520334766408980123b3402f803f011e1be43e98ec91c7e01962938c908093012400d4063800a355a000c25f0002023a00dc0630036015627e805480c703bc00d405d8fb24034670401b80c63ab466d8ec500ba3b340048ecb0552006c090405d9d8a01747668ec902560f8c123803f04be1a2404790c50df2146c3b48d2305be3a7c1cd811a80bb3b147668ec90d12017493d90c480031be400086f280bb017412b8e74803f399c6a483171ced006e74f81110736096c7e08090802b006c845801b002e005400f8089012a0192044ce8f003f006c845801b002e005404a8017003e001427e8eba803f356400d801f03da336c00d80a71d5a00a675c8129062d007e00f801b001202b414a8d591d960a0c4d8401f99b6356400d8017002a439400f86f31ed2029c14188d51f0a399c02b87b11f25007e089905d0231006e00d887b002e00a400f800509fa3cd2014cec9003f006c00f81ff003621ec00b808900520192044ce8f005300a400b800501121a2475d40898d461f647dd4029803e04ac7ef8017003e006c3518e9f0d160e6c569889f0111007e00d82b5003621ec00b8029003e019600284fd1de500a6747801f8036007c00b84fd000a03ca00fc05d00360f7c071401b8052006c7f38017015a007c00286a3026a27243458f128037007c00d81070036019400f8017025620140108047000a13f492f8ef280cb006c03280a3003d019600f801b017e007c00b801b000a39341328527218a1a2c744401b803600a6073801e8037007c00280651e1604ac00f800500ca005c1cd868b0036011c402802124be1a8c0c380288037005c345839b00ca3c3c13d801b15423f543514065803e019412e90cd000a33ca032c01f00ca02d200dc27b01e22a8454d91d1067e227c00d406587c6005c002928d1aea45a437c87850e921f4c01f839b0d16182415382a5218a245411082150a36166427b85910cb61b4c1bc828b01ea1ab200fce8f003e018e1f180fc803f356400f8ec8805301944e4401f803e439402280171d3e0e6c12e868b00c62cd414d84cb180a0fac49586430d3619d409f896303321a7c0148a9b19aa11e40c54063802e3a7c1cd86a301860194031401f803e035c7a0809301af01140958c068127011400f812b002e342478e8f291e7e00fc22580610df21bcc3b48f69205a3de46f2817b18ea036416f8e9f0662024a00fcec9003e005c34484b300c71a8c4e4401f802e007c74f839b0d1a12cc351806300cb0844528401f8256483406581651726117c1f180d7100a091c09280650b1e2bb400f40d7808a31d4098908901ad04d678a89c8823f055c4ce41199ce205546d44113a23e41747314111a1ca030a072c3b901c9043e5af809082133bf4083c0051ded04060028e8c81fb02b40b8811f059e223a000c7490fb63da400040f9a32e1bcc86f40f7807646da078c27b22ae26aa064c98f20ce03240d240ef800a3aea037c3b700de43a2072c06f0f750036072800c806b109c01a40ed9d9a039e0028ebe806b00dc01a40e58ff2137479e400f829e003a071c275153d0066016801880bb096412f8cca8003097c2ca828308521e5c0008f850ff21eec79e82a30bba085c2ad805d06f61caa06bc24f0a2501be383806e81a300fc12f8fc30895033e01d8b9a817f001467440b5800a3362051c0051dc900ce0028eaa802b00547638015006602d405f86a70552002474f839b019e472c0518ad4819f2acc9278aa8819b181c7c7890a817f00cc00a8e8e816b0054053c0091d95005627b8d5d016a0024019801509ee029c14180bf015a0a544d840bfa3021e2c7b4900518c102d601984f71d25029e0028f38814300240028ec0802b13dc66f80330b561f8c00a84f700123b647498d5d0506390c82e86f90e92242c89d4067800a39b2019cb6100660a7420d8049002b00540b8905e80ab0014761401b8036288c54b834b1531006e00d835d069e2aea00dca39069228d200ac015048e006c0b98b75002900a601486d10d922b7a014cad50d8a2b4200dc0150052006c31c869d0c3e00242a1824722a60f8c03291fa8037091c0534015802a02e400d8173180a048c173810080370054014806700120a5405c801b0172002444a80550b8a002431c869d016a10b41874067802a002414a80b90052006c05c8009112a01540048067052a02e405f40678b0e019c00280a0817f050c0a240a1817205d44d4401584d6150c12190e3002a17241358543081e43e40b98453099100562a680331d9a005468b84f11a35005603a8014806700cc033c1211d8900ce00281888053005c00485430052103c2e386b50b4616942008447209e09bc0198247003a013403381612159019e1cd8ad30d822b52026c1131d1900ce0198107056e131a019c0b9026d00a6004904f0066005c00e8295009a00a476582a9136101369278295035207040148ecb05522ac45598a610d1a141200dce991d9a006c4d882831ac500ce82780090066005e00b8ec28067007414a8145073600a476582a91551) (q (ReplayFast.packedGroup 6 0x69c0388423009e35dc445803103f245cc04f8701018a06ac339875f0a521d448cf40ad81fe407c0568d9d026a12640c681b50c020a741829249085601c40f081f90ee63e2405340ad8206180401d901f053a0c14924842b09a6108c03881050362222c8b9851b0a4e0884871850103f202b20d8c601036207c20fcc2690b4e090c312928921090416211803b023605f46bb888b16e21bfc3808523020a1dd40fc40ffa1de05ec065816b009607ec07f81a683f743bc0bd80cb02d6012c0fd80ff031907ee300816b203e07ec00e815d0d1e1a8c52840ff80b203fc7bc41fb8c0212b484890ef033a407c21580e300e20cea0f9c1f3012507e61e187a105fd05de07e810109f6005a007d1f50dfe012c01d845902ee22ac1298269014a149c007812a83ef0edc7f241f3867204420f8c42b240642cc37541ef89e6005a0f6c075009907a621584a1234d0196084819f003a0e640c5806501d9030e00e86a3075e07944a940678186019a0f3c29d002a04420f2c68b0d1e06220f1c2771359078621183b901061d642c9904883bf005406741dd876e3eda023c04b0196011c0b583a8804f0a7413b8027134d01c62d4807083b710ac03541cf806e41b2003c399000d00060de803f000100363ae800c829f02f47cc80d6818705f406140eba0da04ba04fc1ad0dfe4342006c42900190176075809e804f0a7402e4019804e0062066c15f0039000606780cd039e00040d7405b82f6255c02d40498166029a003c1a902fa053c00383b10091030e0c28120800b0014061402b800a00aa0ecc0050551075e002831a83ab001431741d3800a367a0e8c0052449073e0028af8839b001457d41cb800a2bfa0e4c00517fd071e0028bf6838b001468641c3800a2fc20e0c00517f106fe0028b7e837b001460b41bb800a32fa0dcc005196906de0028d0e836b00145ae41af800a323a0d5c0051ce9069e0028f2c834b001476441a3800a3d1a0cfc0051c5106660028efe832f001477c4193800a2f220c8c0051789063e0028d08831700147a04189800a3d120c3c0051e7d05d60028d0a82e700147a4416f800a32320b1c00518f505860028f1e8293001478b4145800a3c720a1c0051e4104fe0028e18827b00147a14139800a3bea09bc0051c2104d60028e24826700145d2412f800a375a095c0051b6904a60028de8824b00146d44121800a379a08dc0051bc904660028c32822b00146ee4113800a370a088c00518b9042e0028b9e820f00147624103800a3ae2080c0051d8d03f60028e0281ef00146ac40f5800a3b2a079c005174503c60028f2e81df001479540e9800a3202073c0051ccd038e0028f2881bb001477840d7800a322a068c0051879033e0028c6c819b001457e40c7800a398a05fc0051ce502d60028e4e815b001473c40a9800a3132053c0051be502960028e3e814700145c240a1800a33da04bc00519d5025612080c68127001466d4043802a0b52003c99f14b90016003800500850196346806480c705f483540438a063b0a019c0151bf5007e744801f1d31001e02180071fba0052006cf69001900be13980a8800f00cc0028c5b00c6001c20e802f085e1e2c7b488d90362010a009c5011d85001e00380631e9a468401d83c500b210740418013053a039c7f4838f2216147407b802f085e09fc116878b0f263da446c817b01d602d47d38103035210fc01d83b722ba05c406e80c10dba075c085402d82e63eb422c81231b4601443aa80dd039a2194016838102710226010805720f21f52009c00518b6028400380051666355a003c0051d1a018c049800704a2004c04980070066022427c8ed7115609a400280951c79022604980070112010a033c05b1c0d004e003901f0125001e0318067000e024c01981b5001202c40b8803b00260f0c21f86a310d5019e00380930066356c002809700ce010c27c8f32812f025c0338043000a377c20e91bd20a1025e20e803b21de05ec8c488d902061bfc85c81f0812b10742938f8917c61dcc7b48b5880cf001400480b101f605c40098f35000a3e247344013883a00ec1c6400781de024c0198013012a35840038b6109e213fc69c40078ed6025c6af803b076e0b8489180071a5613d46ce4007a3021e3c377878d0eea1e2c03384b5000d025e07d8d5f0a4206aa04acd61012a13fc6974095876e2d8402a80fb21ca094c6af811505c23482033c04b23dd004e019809301de06d407d806700262d840028e6a8027019c5b081a9083a2eb45d8801280cf025404b80fb00cd025e20e803b0531025620e808300760edc2ca91810fce448c06792050f1a1e4425c83fb0fb648fc2ed8fb8812700cc03a80b480270164041803b076e10bc5cd80f7005e1e343c5822b0446078c7b4801311b2459c07480a4811f199c09740898822434a02ac04b01624992019c03300aa23b407740818d1e1a8c4ce4065875e1a8c4a94049952a28a404b89ae808f0df41c09098803712b46cd4015803600541e78575047100a60518ee6803f1a2c3468f028037006c0808e8f0037006c0198ead0037007c00d80291fce02d2014c049003f007c031801f003600147f381752519007e6ac801f00523b2a00fcd590012007c023801b1fce091c766803f1d92112c3798f690df21da412f8081076e09dc74f839b0d163ae406880611ef2) (ReplayFast.packedGroup 6 0x1404580bb168e015c00d80e701e2037457a905c803700540098021008601341e0800501ea006c18b805302b62922021c015011602ec010812707c6397403340218116010a009c05f002a022c05d864d008a049c1ef845d004201f400988d0806b01440528101022200d48bb86ff0dea1b5c00e4035806a04aa032d0df02a6447c0b04051806a04ac080811122ee1bfc37a8047003a437c0d240478a9a00740a9911f00bd00d60808111003e10a401a806508b2016c02385f900a21bfc37a801d0e42181c0ac80a680cb05a425390930996419c3b84035820e044401a801d01fa044400f842902be1c840bd8037011a1bcc7b4900509e63a6482286fb0ba6020c81c816501b2050c35e85ad03ee03b42eb860314a5014e39e831680731f4c2da40318b2a099c7c1402b820641b409540278c9e19441ed81c2803f000c07a401b96d61eea005c01d034a099c049400380060014005845d02460b74029922907ba023c7c5848908de1174029812324520b74924842b07ba41d41e7849107de3ffc2ba811d0d5e043200cc01505b607d2005c003000a0064091845d00a60f3c005808f21f900663ce8004802702ac070400b824611741ee80190911002608981cf019d000e07e80270116001400f8009001600740e98013096605e4001801b034a022c259817903a602dc00e80090101006e0d3811504ce05f443980c1024e243a001c027003e002c00e808b03a6000c009c0050012004c13380910de6040c7b48d7703d2046a001c0030255004e094818b10f606bc0e781a68017002c009801f003a009c005800900ca056c259808b04ce1a3c8e2810f0df205ec3b480390035002e013801f0012007401580310316035c133893b0df21bcc3b48f69001605ec7bc80e280170074004818b04ce022c0054031800a102422a8b828057009c002801f003a0564045800910f6038c0c582670122043c37c817b0ed2002e00d81890662002a013c0052162024a00fc0fd004e007c015816f006e00c4090906d01dd00e619881b306c900c600f800500a6117402381870a0205ca015c00510f600e200fc027011600140c2801f0056074c004801d034a109c07c8721023100ae22e8053008e00ac0e8801c8057061421384f50e42035a00fc0270056001443d84f5030a046c24e801f01c500ae002901307de117446883df024e009c029800901960324070801d029602ac409805720ee1bfc37a809104ce0692013c0052162009c0ba818f09ea06ea013c0050a2e024a00fcf790dfe1c74836814d238d001602f80050205002e0ac8212800b007c00580050012022c2e98601002a02e401390e51cb600c401581af031604a4819815501a500c60c981910212077c0cb81130fae0e7c89040278016022c0028601003e005400480b90ba600b4013807300570184211803f076e020c12f844b11221b6c18a86f30c6a147413f877f01aa0c9c8bc84d1086207f403b87c1122a1d6433687aa804f0014300800b0116005405c802d0352064c0c8813903be065c0669104803f0014004800b0c0200c4215800b000a00243008031011602ec03586a300560ebc4df8027003d01ae0d284a1234e1bcc8669168806300e40308423007e11640d2807100a200c4023c865022e05b2002c00900be002c045804700d6005405c807b1cb64394002911f0de6021c04e81a6810f1a8c00e808b017243340f281e280f7002c045804700d6005405c802d002e1a8c03d81a309e6062a03dc01d03ca2722035c04700d6002a038c7d7016a029c0738301017d01ae04580bb075e00ac4de4067824e011422c927d24ed011e005807500bd00c6045806703a641aa005c031001201ac0238093034a01c400a800b00bd01c603d90e502e2407c09189b9003a00240ea81070d1e04cc095815700e21a8c2d380872492421419a899c80e31a8c512406b8062024c038806b024626e40b8804b010e301422c8411010a10cc174900105ba169c18c407b80120692005c111009a002c05240738346062c27980ec80e3012c065925f00d7041c027c1ef0201011e00480310126012c0b880b1129600743518047034a0794083811f0255011e02580b1024605c407d812d026100c602f800902ee00c404981a5009e01a405e801d203e01ac00e901f02d6032c87784ad008e051c0ce8771005607944df404fa03e013c0c5819f00cb1404076404f80ca013c80f81d700e200ac0614071803a01cc12e80b4809f013c038819e809f169c80f92490222049c1f1824700e20be4094818b034e07245fd907f009e189419886a300f501c680f801d00d7075c01581d5018501960b590ef028206740cd806b00ca03440cf81b5031a029c15f89810846149c020843f23f20f1c0444065a03e01c4084818b0356007404d815d00c901c608884ad019605ac0a3804b203e049c82b80db008e00740ed847720aa0794898802b1482026454e815d0fdd01ae877819b033a05ac0a0842b00d602b404f80d1036a01c2056c1af039201c63fa83e3013201c204fc16b02820444215806b21de066c0ce84ad019605ac0a3901f024e1fd41f1907f008e007404c807108ee07940e3802b02ba2902038c12700a2091440982d1228100c60bb809303e603fc056819f0252407c0c58151093205f40e081c90076016414e8305249210ac1db85d30c02))) (q (q (ReplayFast.packedGroup 5 0x36003800304ba03d4003923f001a1f32017c59503b900ae0008027837613ec0db4025893a01ba00cc4fb1d31001e0088019000e0692010c005020d001e0028107003a000c07a8251009a001c7f382550cde0442003c0fd245a094400e8003052a03d40ec804d025609540034019814a069400880050dfa041a009c28314c1002e7db8d9c800b013c01580010126004c0268003000a04ac00e80b1206e007c214800b0966020c1d38019087e048c07d817100aa2d8406f86a3215212f40d28527014900660ab8499076e00641e1803b008203ec0b880a9014604ea00cc7730ef21d643d6859509861a345b080ec800b02c40ca81670c2200141c4913e80270a7400a80030016044402c80f508524014380875f004e1bfc3ba803b076e2b941e283c30886110400990050dfe0fec14e8079003a49040d24013837e43942cd81ad0249002e02f800b0022103486991eb0026007c00c80e70e96037200cc0190026007c2d58021016a039424c802f024900863a5804c8027004481481a480230004049400b80be0064088400980b20a0c2ef400582ce44bc0bf40018002007c2148005006a002c924800901ae072c0e684a1081e11641b991ff01d22e0c068869500c20464008801302c5002601080370002007c0028035004a103c22c829b08ae2e0c0a5808d0de63da480280dd001204da012c00b020d008600580010f36008403a8144804300043cd8059000a00d400f8429081e116414d8b8301fa04ac009805e80170014005811080231174012400b8002002c03a879b00bd002e0268037003e10a400280350506401416c86ff0dea3104875873d21ca04aa000c0110002002c084807511da0582009c14d002500460028111003e004400280350016165401b805f08b2128420488e91f4a47fc28d814b0d0e023400e80390df100460f68001834a007c214828304be0b643cb851b053a0014005808b11d200040b1400b820e001408881a50016001401a801f006e020c87280110de604ac24c842102050046620812a8017007c2ca803700b210a40028035011603f4079810b02b643ac00887210df21bcc37b812b02f606040c187691ed21bbc84c876f06620a1400e800b00621a3c1b28367072e0174457806d0e6207ac14b4005800a3f74010802b020d00c61338d89006100ae07e8501002d00867ea80050036008401e803f005603f201ec01d000a006c7ea887b029204bc09f8d770dfe1bd402380648043001400d887b0512001403a887b1faa0084021803d01d60522021c0050092031c073902302490086093850d0009006e05980951b45004e01f8062800b008400a80130782) (ReplayFast.packedGroup 3 0x2e008802100260164003800308b241a40058029033200bc089400b800603d400e80070b2a002c858805e8017012c4a5845920d2004c02c8007076e003c005401380260054002801901ae0ce40cb4019802a004c7cc8111015e0064019401580260014000818f037a025c00d802680270014000829d002600540c7887b0379005622e80052016035c0a781cd004601fc042401380260a740038003000a00040e2818f037a02847ea8015037200940dd4013853a001400981e7029d004e14e8005002a004c0c2805b0269004e0098fd50041004e14e801509a6068414e8007000616ac30282950026007a014c5170051)) (q (ReplayFast.packedGroup 1 0x4c0348003000a001c09e8f99017a132c00e86870019001e003800b0026165400486a7002d0006009800b053a01a426980050002063c05c802d0055) (ReplayFast.packedGroup 0 0x3dc00180010201000e008901f00410006000800b053a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25411 : (runProg 6 (evenMask 217) (s25411,get4 s25411 0) p25411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h48 h52 h56 h71 h74 h85 h94 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,Z5048,Z924,Z924⟩,⟨(R u101 Z1901 101),(R (R Z6625 u104 104) u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 Z2892 116),(R (R (R Z7414 u21 21) u85 85) u99 99),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4210,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1156,Z5328,Z1156,Z1156⟩,⟨(R u108 Z2264 108),(R (R Z6848 u99 99) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3144 121),Z7558,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z560,(R Z4456 u56 56),Z560,Z560⟩,⟨(R u91 Z1383 91),Z6009,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u48 Z2451 48),(R (R Z7001 u99 99) u104 104),(R u48 Z2451 48),(R u48 Z2451 48)⟩,⟨Z3385,Z7673,Z3385,Z3385⟩⟩,⟨⟨Z729,(R Z4710 u56 56),Z729,Z729⟩,⟨(R u91 Z1585 91),(R Z6370 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2690 116),(R Z7131 u71 71),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4006 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5086,Z989,Z989⟩,⟨(R u37 Z1970 37),(R Z6733 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2940 121),(R Z7459 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z297,Z4272,Z297,Z297⟩,⟨Z1206,(R Z5504 u56 56),Z1206,Z1206⟩,⟨(R u101 Z2304 101),(R Z6889 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3209 u94 94),(R (R (R Z7582 u21 21) u85 85) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u74 Z603 74),Z4510,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1404 27),Z6094,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2551,(R Z7054 u71 71),Z2551,Z2551⟩,⟨Z3446,(R (R Z7747 u104 104) u128 128),Z3446,Z3446⟩⟩,⟨⟨(R Z772 u71 71),(R Z4773 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1627,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1627,Z1627⟩,⟨(R u101 Z2729 101),(R Z7306 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4046 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,Z5146,Z1027,Z1027⟩,⟨Z2122,Z6790,Z2122,Z2122⟩,⟨(R u121 Z2978 121),(R (R Z7495 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z406,Z4326,Z406,Z406⟩,⟨Z1244,Z5644,Z1244,Z1244⟩,⟨(R u48 Z2345 48),(R Z6945 u128 128),(R u48 Z2345 48),(R u48 Z2345 48)⟩,⟨(R u48 Z3267 48),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩,⟨⟨Z665,Z4552,Z665,Z665⟩,⟨Z1501,Z6246,Z1501,Z1501⟩,⟨(R u116 Z2579 116),(R (R (R Z7082 u21 21) u71 71) u85 85),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3543,(R Z7805 u104 104),Z3543,Z3543⟩⟩,⟨⟨Z811,(R (R (R Z4864 u8 8) u36 36) u56 56),Z811,Z811⟩,⟨Z1712,(R Z6458 u99 99),Z1712,Z1712⟩,⟨Z2795,(R Z7334 u99 99),Z2795,Z2795⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4140,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1112,(R Z5231 u56 56),Z1112,Z1112⟩,⟨Z2160,(R (R Z6813 u21 21) u85 85),Z2160,Z2160⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7522 u99 99),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4382 u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1329,Z5879,Z1329,Z1329⟩,⟨Z2425,(R (R Z6968 u21 21) u85 85),Z2425,Z2425⟩,⟨Z3333,(R (R (R Z7632 u21 21) u85 85) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R Z694 u10 10),Z4640,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1519,Z6339,Z1519,Z1519⟩,⟨(R Z2646 u99 99),(R (R (R Z7105 u21 21) u71 71) u85 85),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3579⟩,⟨⟨Z884,Z4947,Z884,Z884⟩,⟨(R u116 Z1860 116),(R Z6523 u94 94),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2834,(R Z7365 u99 99),Z2834,Z2834⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3894 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z931,Z5060,Z931,Z931⟩,⟨(R u101 Z1936 101),(R Z6670 u128 128),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2917 57),(R (R Z7420 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4240 u56 56),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1170 u21 21),Z5349,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z6855 u99 99) u128 128),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3172,(R (R (R Z7567 u21 21) u85 85) u94 94),Z3172,Z3172⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4464,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1388 91),Z6046,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2488,(R Z7010 u104 104),Z2488,Z2488⟩,⟨Z3401,Z7680,Z3401,Z3401⟩⟩,⟨⟨Z738,(R Z4717 u56 56),Z738,Z738⟩,⟨(R u91 Z1592 91),Z6380,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2695 116),(R (R (R Z7137 u71 71) u99 99) u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4016 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1001,Z5104,Z1001,Z1001⟩,⟨(R u37 Z1974 37),(R Z6742 u71 71),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2947 57),(R Z7465 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z323 u8 8),Z4296,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1229,(R Z5538 u56 56),Z1229,Z1229⟩,⟨(R u101 Z2313 101),(R Z6896 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3225,(R (R (R (R Z7587 u21 21) u85 85) u94 94) u128 128),Z3225,Z3225⟩⟩,⟨⟨Z608,Z4520,Z608,Z608⟩,⟨(R u91 Z1424 91),(R Z6100 u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2561,(R (R Z7060 u71 71) u104 104),Z2561,Z2561⟩,⟨Z3465,(R (R Z7770 u99 99) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z777,(R (R Z4803 u8 8) u36 36),Z777,Z777⟩,⟨(R Z1653 u94 94),(R (R Z6428 u21 21) u85 85),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u101 Z2740 101),(R Z7312 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,Z5181,Z1032,Z1032⟩,⟨(R (R Z2140 u10 10) u44 44),Z6796,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2998,(R (R (R Z7500 u21 21) u85 85) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4348,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1250,Z5695,Z1250,Z1250⟩,⟨(R Z2377 u112 112),(R Z6950 u99 99),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨(R u48 Z3274 48),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩,⟨⟨Z670,(R Z4572 u36 36),Z670,Z670⟩,⟨Z1505,Z6293,Z1505,Z1505⟩,⟨(R u116 Z2583 116),(R (R Z7087 u71 71) u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3550,(R (R Z7811 u104 104) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z820,(R (R Z4899 u8 8) u56 56),Z820,Z820⟩,⟨Z1759,(R Z6463 u104 104),Z1759,Z1759⟩,⟨Z2801,Z7341,Z2801,Z2801⟩,Z3792⟩⟩,⟨⟨⟨Z141,(R Z4150 u36 36),Z141,Z141⟩,⟨Z1133,Z5244,Z1133,Z1133⟩,⟨(R Z2193 u44 44),Z6819,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3105,(R Z7533 u99 99),Z3105,Z3105⟩⟩,⟨⟨(R u27 Z515 27),Z4410,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u74 Z1353 74),(R Z5960 u71 71),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2431 u112 112),(R Z6973 u99 99),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3341,Z7646,Z3341,Z3341⟩⟩,⟨⟨Z701,(R Z4678 u56 56),Z701,Z701⟩,⟨Z1526,(R (R Z6350 u21 21) u85 85),Z1526,Z1526⟩,⟨(R u116 Z2677 116),(R (R Z7109 u71 71) u99 99),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3603⟩,⟨⟨Z896,Z4983,Z896,Z896⟩,⟨(R (R u37 Z1888 37) u38 38),Z6547,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2841,(R Z7374 u104 104),Z2841,Z2841⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3984 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z5070,Z935,Z935⟩,⟨(R u101 Z1940 101),Z6719,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2926 57),(R Z7426 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4250,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5406,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z6861 u104 104),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3181,(R (R Z7572 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4472,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1395 27),Z6062,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2499 57),Z7022,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3432,(R (R Z7696 u94 94) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z751,Z4724,Z751,Z751⟩,⟨Z1603,(R (R Z6404 u21 21) u85 85),Z1603,Z1603⟩,⟨(R u116 Z2699 116),(R (R Z7146 u71 71) u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4030 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1013 u52 52),Z5121,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u57 Z2067 57),(R (R Z6766 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2951 57),(R Z7482 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z393,Z4304,Z393,Z393⟩,⟨Z1235,(R Z5582 u56 56),Z1235,Z1235⟩,⟨(R u101 Z2322 101),(R (R Z6919 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3252,(R (R Z7592 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z618,Z4536,Z618,Z618⟩,⟨Z1447,(R Z6130 u71 71),Z1447,Z1447⟩,⟨(R Z2565 u52 52),(R (R Z7071 u71 71) u94 94),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3508,(R (R (R Z7775 u99 99) u104 104) u128 128),Z3508,Z3508⟩⟩,⟨⟨(R u48 Z784 48),(R (R Z4822 u8 8) u56 56),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R Z1657 u128 128),(R (R Z6439 u21 21) u85 85),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7322 u21 21) u85 85),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3758⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4082 u36 36),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1036,(R Z5188 u56 56),Z1036,Z1036⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6803,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7506,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4358,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5747 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2381 u112 112),(R Z6958 u128 128),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨(R u48 Z3283 48),(R (R Z7620 u21 21) u85 85),(R u48 Z3283 48),(R u48 Z3283 48)⟩⟩,⟨⟨Z675,(R Z4580 u36 36),Z675,Z675⟩,⟨Z1509,(R (R Z6300 u21 21) u85 85),Z1509,Z1509⟩,⟨Z2592,(R (R (R Z7095 u21 21) u71 71) u85 85),Z2592,Z2592⟩,⟨Z3568,Z7835,Z3568,Z3568⟩⟩,⟨⟨(R Z828 u112 112),Z4909,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1763,Z6473,Z1763,Z1763⟩,⟨Z2805,(R Z7348 u94 94),Z2805,Z2805⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4176 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5255,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R Z2222 u99 99),Z6826,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 Z3117 57),(R Z7540 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4424,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1372 27),(R (R Z5978 u21 21) u85 85),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u48 Z2437 48),(R Z6982 u94 94),(R u48 Z2437 48),(R u48 Z2437 48)⟩,⟨Z3359,(R (R Z7652 u99 99) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u74 Z708 74),Z4688,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1560 27),(R Z6357 u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2681 116),(R Z7115 u71 71),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3620⟩,⟨⟨Z906,Z4994,Z906,Z906⟩,⟨(R u101 Z1892 101),(R (R Z6571 u99 99) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,Z7401,Z2853,Z2853⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3992 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z5076,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1960 37),Z6725,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2932 121),(R Z7445 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z289,Z4260,Z289,Z289⟩,⟨(R Z1199 u71 71),(R Z5450 u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z2285 37),(R Z6877 u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3205 u128 128),(R (R (R Z7577 u21 21) u85 85) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z596,Z4502,Z596,Z596⟩,⟨(R u27 Z1400 27),Z6077,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2537,Z7028,Z2537,Z2537⟩,⟨Z3439,(R Z7735 u99 99),Z3439,Z3439⟩⟩,⟨⟨Z760,Z4732,Z760,Z760⟩,⟨Z1620,(R (R Z6410 u21 21) u85 85),Z1620,Z1620⟩,⟨(R u37 Z2708 37),(R (R Z7162 u71 71) u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4038 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1021,(R Z5134 u56 56),Z1021,Z1021⟩,⟨(R u57 Z2083 57),Z6781,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2973 121),(R (R (R Z7490 u21 21) u85 85) u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4312,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1240,Z5593,Z1240,Z1240⟩,⟨Z2335,Z6932,Z2335,Z2335⟩,⟨(R Z3260 u128 128),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z640,Z4544,Z640,Z640⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6158 u71 71),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u116 Z2571 116),(R Z7077 u71 71),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3515,(R Z7789 u99 99),Z3515,Z3515⟩⟩,⟨⟨Z805,(R Z4838 u8 8),Z805,Z805⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6453,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2781,(R (R Z7327 u21 21) u85 85),Z2781,Z2781⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4114,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,Z5203,Z1108,Z1108⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6808 u21 21) u85 85),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7516 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4366,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5829,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u48 Z2392 48),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u48 Z2392 48),(R u48 Z2392 48)⟩,⟨Z3321,(R (R Z7625 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z685,(R Z4588 u36 36),Z685,Z685⟩,⟨Z1515,(R Z6317 u104 104),Z1515,Z1515⟩,⟨(R Z2616 u52 52),(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3574⟩,⟨⟨(R u65 Z859 65),Z4919,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1789 u36 36),(R Z6494 u94 94),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2824,Z7356,Z2824,Z2824⟩,Z3823⟩⟩,⟨⟨⟨Z190,Z4184,Z190,Z190⟩,⟨(R (R Z1146 u85 85) u94 94),Z5304,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u108 Z2257 108),(R Z6839 u99 99),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3137 121),(R (R Z7545 u104 104) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4432 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),(R Z5997 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u48 Z2444 48),Z6995,(R u48 Z2444 48),(R u48 Z2444 48)⟩,⟨Z3378,(R Z7661 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z721 u94 94),(R Z4696 u56 56),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1571 27),Z6362,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2686 116),(R (R Z7123 u71 71) u94 94),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3637⟩,⟨⟨Z914,Z5000,Z914,Z914⟩,⟨(R u101 Z1896 101),(R Z6617 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2857,(R Z7410 u128 128),Z2857,Z2857⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5049,Z926,Z926⟩,⟨(R u101 Z1902 101),(R (R Z6626 u104 104) u128 128),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u116 Z2898 116),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4212,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1158,Z5337,Z1158,Z1158⟩,⟨(R u108 Z2265 108),(R Z6850 u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3149 121),(R Z7560 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z565,Z4458,Z565,Z565⟩,⟨(R u91 Z1384 91),(R Z6029 u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2455 48),(R Z7003 u99 99),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3386,Z7675,Z3386,Z3386⟩⟩,⟨⟨Z732,(R Z4712 u56 56),Z732,Z732⟩,⟨(R u91 Z1586 91),(R Z6371 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2691 116),(R Z7134 u71 71),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4008 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R Z5098 u56 56),Z992,Z992⟩,⟨(R u37 Z1971 37),(R (R (R Z6735 u21 21) u71 71) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2941 121),(R (R Z7460 u99 99) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z298,(R Z4274 u36 36),Z298,Z298⟩,⟨(R (R Z1224 u8 8) u56 56),Z5516,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),(R Z6891 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R (R Z7583 u21 21) u85 85) u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4512,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1421 91),(R Z6097 u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2558,(R (R (R Z7055 u21 21) u71 71) u85 85),Z2558,Z2558⟩,⟨Z3451,Z7756,Z3451,Z3451⟩⟩,⟨⟨(R Z774 u71 71),(R (R Z4789 u8 8) u36 36),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1629,(R (R (R Z6419 u21 21) u85 85) u104 104),Z1629,Z1629⟩,⟨(R u101 Z2732 101),(R (R Z7307 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4048 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1028 116),Z5159,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2134,Z6791,Z2134,Z2134⟩,⟨(R u121 Z2979 121),(R (R Z7496 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4328,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1245,Z5650,Z1245,Z1245⟩,⟨(R Z2354 u38 38),(R (R Z6946 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3268,(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),Z3268,Z3268⟩⟩,⟨⟨Z666,(R Z4558 u36 36),Z666,Z666⟩,⟨Z1502,Z6248,Z1502,Z1502⟩,⟨(R u116 Z2580 116),(R Z7083 u71 71),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3545,(R Z7806 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z814,(R Z4874 u8 8),Z814,Z814⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6459 u99 99),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2797,(R Z7335 u104 104),Z2797,Z2797⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4144,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1113,Z5235,Z1113,Z1113⟩,⟨(R u74 Z2161 74),(R (R Z6815 u21 21) u85 85),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7523 u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4384 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1330 u10 10),Z5907,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2427,(R (R Z6969 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3335,(R Z7633 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R Z697 u10 10),Z4642,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1522,Z6341,Z1522,Z1522⟩,⟨(R u116 Z2674 116),(R (R (R (R Z7106 u21 21) u71 71) u85 85) u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3589⟩,⟨⟨Z887,Z4949,Z887,Z887⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6527 u94 94),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2837,(R (R Z7369 u99 99) u128 128),Z2837,Z2837⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3974 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,Z5061,Z932,Z932⟩,⟨(R u101 Z1937 101),(R Z6707 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2918 57),(R (R Z7421 u21 21) u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z247,Z4242,Z247,Z247⟩,⟨(R Z1174 u21 21),Z5358,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z6857 u104 104),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3173,(R (R Z7568 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4466,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1389 91),(R (R Z6050 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2490 57),(R Z7011 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3403,(R (R Z7688 u94 94) u99 99),Z3403,Z3403⟩⟩,⟨⟨Z739,(R Z4718 u56 56),Z739,Z739⟩,⟨(R u91 Z1596 91),Z6384,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2696 116),(R (R Z7139 u71 71) u99 99),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4020 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,Z5110,Z1003,Z1003⟩,⟨(R u101 Z1998 101),(R Z6743 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2948 57),(R (R Z7467 u104 104) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4298 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1230,Z5572,Z1230,Z1230⟩,⟨(R u101 Z2316 101),(R Z6898 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3234,(R (R (R Z7588 u21 21) u85 85) u99 99),Z3234,Z3234⟩⟩,⟨⟨(R u108 Z609 108),Z4530,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1425 91),(R (R (R Z6117 u21 21) u71 71) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2562 u52 52),(R Z7063 u71 71),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3479,(R (R Z7771 u99 99) u104 104),Z3479,Z3479⟩⟩,⟨⟨Z778,(R (R Z4809 u8 8) u56 56),Z778,Z778⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z6430 u21 21) u85 85),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2753,Z7317,Z2753,Z2753⟩,Z3741⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4076,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u116 Z1033 116),Z5184,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z6797 u99 99),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7502,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4352,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1253,Z5699,Z1253,Z1253⟩,⟨(R Z2378 u112 112),(R Z6951 u104 104),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨(R u48 Z3276 48),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩,⟨⟨Z671,(R (R Z4574 u36 36) u56 56),Z671,Z671⟩,⟨Z1506,Z6295,Z1506,Z1506⟩,⟨Z2584,(R Z7089 u71 71),Z2584,Z2584⟩,⟨Z3551,(R Z7815 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z824,(R (R Z4900 u8 8) u56 56),Z824,Z824⟩,⟨Z1760,Z6469,Z1760,Z1760⟩,⟨Z2802,(R Z7343 u94 94),Z2802,Z2802⟩,Z3805⟩⟩,⟨⟨⟨Z155,(R Z4152 u36 36),Z155,Z155⟩,⟨Z1134,Z5245,Z1134,Z1134⟩,⟨(R u108 Z2197 108),(R Z6820 u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3106 57),(R Z7536 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4412,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1355 u94 94),Z5965,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2432 u112 112),(R Z6974 u104 104),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3351,Z7647,Z3351,Z3351⟩⟩,⟨⟨(R u74 Z702 74),(R Z4680 u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1553,(R (R Z6351 u21 21) u85 85),Z1553,Z1553⟩,⟨(R u116 Z2678 116),(R (R Z7110 u71 71) u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3613⟩,⟨⟨Z898,Z4985,Z898,Z898⟩,⟨(R u101 Z1889 101),(R Z6566 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2849,(R Z7387 u128 128),Z2849,Z2849⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3986 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z938 27),Z5071,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1941 101),Z6721,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2928 57),Z7431,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z272 u38 38),Z4252,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1196 u85 85),Z5409,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z6862 u104 104) u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3183,(R (R Z7573 u21 21) u85 85),Z3183,Z3183⟩⟩,⟨⟨(R u74 Z592 74),(R Z4476 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1397 27),(R Z6066 u99 99),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2516 121),Z7024,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3433,(R (R Z7699 u94 94) u99 99),Z3433,Z3433⟩⟩,⟨⟨Z753,Z4726,Z753,Z753⟩,⟨Z1606,(R (R (R Z6406 u21 21) u85 85) u94 94),Z1606,Z1606⟩,⟨Z2700,(R (R Z7147 u71 71) u104 104),Z2700,Z2700⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4032 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1014 u52 52),Z5122,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u57 Z2074 57),(R Z6771 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2953 57),Z7486,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z396,Z4306,Z396,Z396⟩,⟨Z1236,(R Z5583 u56 56),Z1236,Z1236⟩,⟨Z2329,(R Z6923 u99 99),Z2329,Z2329⟩,⟨Z3257,(R (R Z7594 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z619,(R Z4538 u56 56),Z619,Z619⟩,⟨(R Z1469 u21 21),(R (R Z6134 u71 71) u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2567 u52 52),(R (R Z7073 u71 71) u99 99),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3509,(R Z7782 u99 99),Z3509,Z3509⟩⟩,⟨⟨(R u48 Z787 48),(R Z4827 u8 8),(R u48 Z787 48),(R u48 Z787 48)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z6442 u21 21) u85 85),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7323 u21 21) u85 85) u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3762⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4106 u56 56),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1095,(R Z5189 u56 56),Z1095,Z1095⟩,⟨(R u74 Z2150 74),(R Z6805 u128 128),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7507,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4360,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5748 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2382,(R (R Z6959 u21 21) u85 85),Z2382,Z2382⟩,⟨(R Z3286 u56 56),(R (R Z7621 u21 21) u85 85),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z679,(R Z4582 u36 36),Z679,Z679⟩,⟨Z1510,(R Z6305 u94 94),Z1510,Z1510⟩,⟨Z2594,(R (R (R (R Z7096 u21 21) u71 71) u85 85) u94 94),Z2594,Z2594⟩,⟨Z3569,(R Z7836 u128 128),Z3569,Z3569⟩⟩,⟨⟨(R Z829 u112 112),Z4915,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R Z1786 u36 36),Z6476,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,(R Z7350 u94 94),Z2806,Z2806⟩,Z3816⟩⟩,⟨⟨⟨Z186,Z4178,Z186,Z186⟩,⟨(R (R Z1143 u85 85) u94 94),Z5256,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 Z2251 108),(R Z6829 u94 94),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3123 57),(R Z7541 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4426,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1374 27),(R (R Z5980 u21 21) u85 85),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u48 Z2438 48),(R (R Z6983 u94 94) u99 99),(R u48 Z2438 48),(R u48 Z2438 48)⟩,⟨Z3372,(R Z7654 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u74 Z710 74),Z4690,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1564 27),(R Z6358 u94 94),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2682 116),(R (R Z7118 u71 71) u94 94),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3632⟩,⟨⟨Z908,Z4996,Z908,Z908⟩,⟨(R u101 Z1893 101),(R (R Z6597 u99 99) u128 128),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2854,(R Z7403 u104 104),Z2854,Z2854⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3996 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z5082,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1961 37),Z6728,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2934 121),Z7447,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z294,Z4264,Z294,Z294⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z5460 u56 56),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z2290 37),Z6881,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R (R Z7578 u21 21) u85 85) u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u108 Z598 108),Z4504,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1401 27),Z6078,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2541,(R Z7030 u128 128),Z2541,Z2541⟩,⟨Z3441,(R (R Z7740 u99 99) u128 128),Z3441,Z3441⟩⟩,⟨⟨Z763,(R Z4759 u8 8),Z763,Z763⟩,⟨Z1621,(R (R (R Z6413 u21 21) u85 85) u99 99),Z1621,Z1621⟩,⟨(R u37 Z2712 37),(R (R Z7172 u71 71) u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4040 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1022 116),Z5135,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u121 Z2106 121),(R Z6782 u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2974 121),(R (R Z7491 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4316,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1241,(R Z5594 u56 56),Z1241,Z1241⟩,⟨Z2336,(R (R Z6933 u21 21) u85 85),Z2336,Z2336⟩,⟨(R Z3262 u128 128),(R (R (R Z7599 u21 21) u85 85) u99 99),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z642,Z4546,Z642,Z642⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6160 u71 71),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2573,(R Z7079 u71 71),Z2573,Z2573⟩,⟨Z3536,(R (R Z7790 u99 99) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z806,(R (R Z4845 u8 8) u56 56),Z806,Z806⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6454,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2790,(R (R Z7329 u21 21) u85 85),Z2790,Z2790⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1109,Z5205,Z1109,Z1109⟩,⟨(R u108 Z2157 108),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3052,(R Z7517 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z506 74),Z4368,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5854,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2395,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2395,Z2395⟩,⟨Z3322,(R (R (R Z7626 u21 21) u85 85) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z686,(R Z4606 u56 56),Z686,Z686⟩,⟨Z1516,(R Z6319 u104 104),Z1516,Z1516⟩,⟨(R Z2618 u52 52),(R (R (R Z7101 u21 21) u71 71) u85 85),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3575⟩,⟨⟨(R u65 Z866 65),Z4935,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1791,(R (R Z6497 u94 94) u99 99),Z1791,Z1791⟩,⟨(R Z2827 u56 56),Z7359,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3824⟩⟩,⟨⟨⟨Z191,Z4186,Z191,Z191⟩,⟨(R Z1147 u94 94),Z5305,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2258 108),(R Z6840 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3138 121),Z7552,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4448,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),(R Z5998 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u48 Z2445 48),Z6998,(R u48 Z2445 48),(R u48 Z2445 48)⟩,⟨Z3380,(R Z7662 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z724,Z4700,Z724,Z724⟩,⟨(R u27 Z1572 27),Z6363,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2687 116),(R (R Z7125 u71 71) u94 94),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3639⟩,⟨⟨Z920,Z5042,Z920,Z920⟩,⟨(R u101 Z1897 101),(R Z6618 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2858,(R (R Z7411 u21 21) u85 85),Z2858,Z2858⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3890,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,Z5057,Z927,Z927⟩,⟨(R u101 Z1903 101),(R (R Z6627 u104 104) u128 128),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z7417 u21 21) u85 85),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4224,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1167,Z5340,Z1167,Z1167⟩,⟨(R u108 Z2269 108),(R Z6851 u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3155,(R Z7565 u128 128),Z3155,Z3155⟩⟩,⟨⟨Z570,Z4460,Z570,Z570⟩,⟨(R u91 Z1385 91),(R Z6030 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u48 (R Z2458 u44 44) 48),(R Z7004 u99 99),(R u48 (R Z2458 u44 44) 48),(R u48 (R Z2458 u44 44) 48)⟩,⟨Z3388,Z7676,Z3388,Z3388⟩⟩,⟨⟨Z733,(R Z4714 u56 56),Z733,Z733⟩,⟨(R u91 Z1590 91),(R Z6372 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2692 116),(R Z7135 u71 71),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4010 u8 8) u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,Z5100,Z995,Z995⟩,⟨(R u37 Z1972 37),(R Z6736 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2945 121),(R Z7462 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4276 u36 36),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5526,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2310 101),(R (R Z6892 u71 71) u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3211,(R (R (R Z7585 u21 21) u85 85) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u74 Z605 74),(R Z4514 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1422 91),(R Z6098 u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2559,(R Z7056 u71 71),Z2559,Z2559⟩,⟨Z3456,(R Z7758 u128 128),Z3456,Z3456⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4795 u8 8) u56 56),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1640,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1640,Z1640⟩,⟨(R u101 Z2734 101),Z7308,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3721⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4052,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1029,Z5178,Z1029,Z1029⟩,⟨(R Z2138 u44 44),(R Z6792 u128 128),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2981 121),(R (R Z7498 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4330 u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1247,(R Z5669 u36 36),Z1247,Z1247⟩,⟨Z2374,(R Z6948 u94 94),Z2374,Z2374⟩,⟨(R u48 Z3270 48),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩,⟨⟨Z668,(R Z4566 u36 36),Z668,Z668⟩,⟨Z1503,(R Z6251 u94 94),Z1503,Z1503⟩,⟨(R u116 Z2581 116),(R Z7085 u71 71),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3546,(R (R Z7807 u104 104) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z815,(R (R Z4890 u8 8) u56 56),Z815,Z815⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6461 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2799,Z7338,Z2799,Z2799⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z5241,Z1114,Z1114⟩,⟨(R u74 Z2162 74),(R (R Z6816 u21 21) u85 85),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7525,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4406 u56 56),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1331 u10 10),Z5954,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2429 u112 112),(R (R (R Z6970 u21 21) u85 85) u128 128),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3337,(R Z7643 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u74 Z698 74),Z4644,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1524,Z6343,Z1524,Z1524⟩,⟨(R u116 Z2675 116),(R (R Z7107 u71 71) u94 94),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3591⟩,⟨⟨Z890,Z4967,Z890,Z890⟩,⟨(R u37 Z1879 37),(R Z6538 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2839,(R Z7371 u104 104),Z2839,Z2839⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3976 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z933,Z5067,Z933,Z933⟩,⟨(R u101 Z1938 101),(R Z6713 u71 71),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2920 57),(R (R (R Z7422 u21 21) u85 85) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4244,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1181,Z5360,Z1181,Z1181⟩,⟨(R u108 Z2273 108),(R Z6858 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3174,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3174,Z3174⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4468,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1393 91),(R (R Z6052 u21 21) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2493 57),(R Z7014 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3407,(R Z7691 u94 94),Z3407,Z3407⟩⟩,⟨⟨Z742,(R Z4720 u56 56),Z742,Z742⟩,⟨(R u91 Z1597 91),(R Z6398 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2697 116),(R (R Z7140 u71 71) u99 99),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4026 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1006,Z5115,Z1006,Z1006⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),(R Z6745 u71 71),(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,⟨(R u57 Z2949 57),Z7474,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z390,(R Z4300 u56 56),Z390,Z390⟩,⟨Z1232,Z5578,Z1232,Z1232⟩,⟨(R u101 Z2317 101),(R Z6899 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3237,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u108 Z610 108),Z4532,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1426 91),(R (R (R Z6118 u21 21) u71 71) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2563 u52 52),(R Z7068 u71 71),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3489,(R (R Z7773 u99 99) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u48 Z781 48),(R Z4811 u8 8),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z6437 u21 21) u85 85),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2760,(R (R Z7320 u21 21) u85 85),Z2760,Z2760⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1034 116),Z5185,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z2144 108),(R Z6798 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7503 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4354 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1254,Z5700,Z1254,Z1254⟩,⟨(R Z2379 u112 112),Z6953,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3277,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z3277,Z3277⟩⟩,⟨⟨Z673,(R (R Z4576 u36 36) u56 56),Z673,Z673⟩,⟨Z1507,(R (R Z6298 u21 21) u85 85),Z1507,Z1507⟩,⟨Z2586,(R Z7092 u71 71),Z2586,Z2586⟩,⟨Z3563,(R (R Z7817 u104 104) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R Z825 u112 112),Z4905,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1761,Z6470,Z1761,Z1761⟩,⟨Z2803,(R (R Z7344 u94 94) u99 99),Z2803,Z2803⟩,Z3810⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4168,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1137,Z5252,Z1137,Z1137⟩,⟨(R u108 Z2200 108),(R Z6821 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z3111 57),(R Z7537 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4414,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1365 27),Z5969,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2433 u112 112),Z6976,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3352,Z7649,Z3352,Z3352⟩⟩,⟨⟨(R u74 Z704 74),Z4682,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1558 27),Z6353,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2679 116),(R Z7112 u71 71),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3616⟩,⟨⟨Z901,Z4986,Z901,Z901⟩,⟨(R u101 Z1890 101),(R (R Z6569 u99 99) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2850,(R (R Z7398 u21 21) u85 85),Z2850,Z2850⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3988 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z5074,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1958,(R Z6722 u99 99),Z1958,Z1958⟩,⟨(R u57 Z2929 57),(R Z7434 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z285,Z4254,Z285,Z285⟩,⟨(R (R Z1197 u71 71) u85 85),Z5420,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 Z2281 37),Z6869,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3192,(R (R Z7575 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u74 Z593 74),(R Z4498 u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1398 27),(R Z6070 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2523 121),Z7025,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3436,(R Z7724 u94 94),Z3436,Z3436⟩⟩,⟨⟨Z754,Z4728,Z754,Z754⟩,⟨Z1617,(R (R (R Z6407 u21 21) u85 85) u94 94),Z1617,Z1617⟩,⟨(R u37 Z2703 37),(R (R (R Z7151 u71 71) u104 104) u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3707⟩⟩,⟨⟨⟨Z35,(R (R Z4034 u8 8) u56 56),Z35,Z35⟩,⟨Z1018,(R Z5123 u56 56),Z1018,Z1018⟩,⟨(R u57 Z2076 57),Z6779,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2954 57),(R Z7487 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z400 u71 71),Z4308,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1237,(R Z5588 u36 36),Z1237,Z1237⟩,⟨(R u48 Z2330 48),(R Z6924 u104 104),(R u48 Z2330 48),(R u48 Z2330 48)⟩,⟨(R Z3258 u128 128),(R (R Z7595 u21 21) u85 85),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z621,(R Z4540 u56 56),Z621,Z621⟩,⟨Z1470,(R (R Z6136 u71 71) u99 99),Z1470,Z1470⟩,⟨(R u116 Z2568 116),(R (R Z7074 u71 71) u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3510,(R Z7784 u99 99),Z3510,Z3510⟩⟩,⟨⟨(R u48 Z790 48),(R (R Z4828 u8 8) u36 36),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨Z1659,(R (R (R Z6446 u21 21) u85 85) u128 128),Z1659,Z1659⟩,⟨(R Z2778 u38 38),(R (R (R Z7324 u21 21) u85 85) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4108 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,Z5195,Z1106,Z1106⟩,⟨(R u108 Z2154 108),(R (R Z6806 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7512 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4362,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5749 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u48 Z2388 48),(R (R (R Z6960 u21 21) u85 85) u94 94),(R u48 Z2388 48),(R u48 Z2388 48)⟩,⟨Z3317,(R (R (R Z7622 u21 21) u85 85) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z680,(R Z4584 u36 36),Z680,Z680⟩,⟨Z1511,(R Z6307 u94 94),Z1511,Z1511⟩,⟨Z2606,(R (R (R Z7097 u21 21) u71 71) u85 85),Z2606,Z2606⟩,⟨Z3570,(R Z7842 u128 128),Z3570,Z3570⟩⟩,⟨⟨Z830,Z4916,Z830,Z830⟩,⟨(R Z1787 u36 36),Z6481,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2819,(R Z7353 u99 99),Z2819,Z2819⟩,Z3817⟩⟩,⟨⟨⟨Z188,Z4180,Z188,Z188⟩,⟨(R Z1144 u85 85),Z5298,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2252 108),(R Z6833 u94 94),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3132 121),(R Z7543 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4428,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1377 27),Z5982,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u48 Z2439 48),(R Z6992 u99 99),(R u48 Z2439 48),(R u48 Z2439 48)⟩,⟨Z3373,(R Z7655 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z712,Z4692,Z712,Z712⟩,⟨(R u27 Z1565 27),(R Z6359 u94 94),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2684 116),(R (R (R Z7119 u71 71) u94 94) u99 99),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3633⟩,⟨⟨Z909,Z4997,Z909,Z909⟩,⟨(R u101 Z1894 101),(R (R Z6599 u99 99) u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2855,Z7405,Z2855,Z2855⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4000 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),Z5083,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1962 37),Z6729,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2935 121),(R Z7452 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z295,Z4268,Z295,Z295⟩,⟨Z1201,Z5462,Z1201,Z1201⟩,⟨(R u37 Z2291 37),(R Z6885 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u108 Z600 108),Z4506,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1402 27),Z6081,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2547,Z7034,Z2547,Z2547⟩,⟨Z3443,(R Z7742 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z766,(R Z4766 u8 8),Z766,Z766⟩,⟨Z1622,(R (R (R Z6414 u21 21) u85 85) u99 99),Z1622,Z1622⟩,⟨(R u37 Z2714 37),(R (R Z7294 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4042 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1025 116),Z5136,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2112,(R Z6785 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2976 121),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4320,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1242,Z5595,Z1242,Z1242⟩,⟨(R u48 Z2341 48),Z6934,(R u48 Z2341 48),(R u48 Z2341 48)⟩,⟨Z3263,(R (R (R Z7600 u21 21) u85 85) u99 99),Z3263,Z3263⟩⟩,⟨⟨Z643,Z4548,Z643,Z643⟩,⟨(R Z1496 u94 94),(R (R Z6242 u21 21) u85 85),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2577,(R Z7080 u71 71),Z2577,Z2577⟩,⟨Z3539,(R (R Z7795 u99 99) u128 128),Z3539,Z3539⟩⟩,⟨⟨Z808,(R (R Z4855 u8 8) u56 56),Z808,Z808⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6455,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2792,(R (R Z7330 u21 21) u85 85),Z2792,Z2792⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4124,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1110,Z5208,Z1110,Z1110⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7519 u94 94),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u74 Z507 74),Z4376,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5866,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2398,(R (R Z6965 u21 21) u85 85),Z2398,Z2398⟩,⟨Z3327,(R (R Z7630 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z687,Z4616,Z687,Z687⟩,⟨Z1517,(R Z6320 u104 104),Z1517,Z1517⟩,⟨(R u116 Z2621 116),(R (R (R Z7102 u21 21) u71 71) u85 85),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3577⟩,⟨⟨(R Z878 u85 85),Z4939,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6510 u94 94),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2829 u56 56),(R (R Z7362 u99 99) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨Z192,Z4188,Z192,Z192⟩,⟨Z1148,Z5310,Z1148,Z1148⟩,⟨(R u108 Z2259 108),Z6842,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3142 121),Z7554,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4452,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),(R Z5999 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 Z2449 48),Z6999,(R u48 Z2449 48),(R u48 Z2449 48)⟩,⟨Z3382,(R Z7664 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z726,Z4704,Z726,Z726⟩,⟨(R u91 Z1580 91),(R Z6366 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2688 116),(R (R Z7128 u71 71) u99 99),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3641⟩,⟨⟨Z921,Z5044,Z921,Z921⟩,⟨(R u101 Z1898 101),(R Z6619 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u116 Z2886 116),(R (R (R Z7412 u21 21) u85 85) u94 94),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3891,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z930,Z5059,Z930,Z930⟩,⟨(R u101 Z1904 101),Z6663,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2916 57),(R (R Z7418 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4238 u56 56),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1168,Z5347,Z1168,Z1168⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z6853 u99 99),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3158,(R Z7566 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z586 u10 10),Z4462,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1387 91),(R Z6032 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u48 (R Z2460 u44 44) 48),(R (R Z7008 u99 99) u128 128),(R u48 (R Z2460 u44 44) 48),(R u48 (R Z2460 u44 44) 48)⟩,⟨Z3390,Z7679,Z3390,Z3390⟩⟩,⟨⟨Z735,(R Z4716 u56 56),Z735,Z735⟩,⟨(R u91 Z1591 91),Z6378,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2693 116),(R (R Z7136 u71 71) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4012 u8 8) u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1000,Z5103,Z1000,Z1000⟩,⟨(R u37 Z1973 37),(R (R Z6740 u71 71) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2946,(R Z7463 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z322 u8 8),Z4292,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5529,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2311 101),(R Z6895 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3219,(R (R (R Z7586 u21 21) u85 85) u94 94),Z3219,Z3219⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4516 u36 36),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1423 91),(R Z6099 u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2560,(R (R Z7057 u71 71) u94 94),Z2560,Z2560⟩,⟨Z3463,(R Z7762 u128 128),Z3463,Z3463⟩⟩,⟨⟨(R Z776 u71 71),(R Z4802 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1649,(R (R Z6426 u21 21) u85 85),Z1649,Z1649⟩,⟨(R u101 Z2738 101),(R Z7309 u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1031 116),Z5180,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2139 u10 10) u44 44),(R (R Z6793 u21 21) u85 85),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2982 121),(R (R Z7499 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4332 u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1249,Z5693,Z1249,Z1249⟩,⟨(R Z2376 u112 112),Z6949,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3271,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3271,Z3271⟩⟩,⟨⟨Z669,(R Z4568 u36 36),Z669,Z669⟩,⟨Z1504,(R Z6257 u99 99),Z1504,Z1504⟩,⟨(R u116 Z2582 116),(R (R Z7086 u71 71) u99 99),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3548,(R Z7809 u104 104),Z3548,Z3548⟩⟩,⟨⟨Z817,(R (R Z4898 u8 8) u56 56),Z817,Z817⟩,⟨(R Z1737 u38 38),(R Z6462 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2800,Z7340,Z2800,Z2800⟩,Z3791⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z4148,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨Z1115,Z5242,Z1115,Z1115⟩,⟨Z2170,(R (R (R Z6817 u21 21) u85 85) u128 128),Z2170,Z2170⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7531 u99 99) u104 104),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z512,(R Z4408 u56 56),Z512,Z512⟩,⟨(R u74 Z1347 74),(R Z5958 u71 71),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2430 u112 112),Z6972,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3339,(R Z7644 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z699,Z4648,Z699,Z699⟩,⟨Z1525,(R Z6348 u128 128),Z1525,Z1525⟩,⟨(R u116 Z2676 116),(R Z7108 u71 71),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3595⟩,⟨⟨Z894,Z4979,Z894,Z894⟩,⟨(R u37 Z1880 37),Z6545,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2840,(R Z7372 u104 104),Z2840,Z2840⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3982 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,Z5068,Z934,Z934⟩,⟨(R u101 Z1939 101),(R (R Z6718 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2924 57),Z7424,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4246,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1183,Z5403,Z1183,Z1183⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z6860 u104 104),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3178,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3178,Z3178⟩⟩,⟨⟨(R Z590 u44 44),Z4470,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1394,(R Z6058 u94 94),Z1394,Z1394⟩,⟨(R u57 Z2497 57),(R (R Z7015 u104 104) u128 128),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3408,(R Z7694 u94 94),Z3408,Z3408⟩⟩,⟨⟨Z747,Z4722,Z747,Z747⟩,⟨(R u91 Z1598 91),(R (R Z6402 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2698 116),(R (R (R Z7144 u71 71) u99 99) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4028 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1011 u52 52),Z5119,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6747 u71 71) u128 128),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2950 57),(R Z7478 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z391,Z4302,Z391,Z391⟩,⟨Z1233,Z5579,Z1233,Z1233⟩,⟨(R u101 Z2320 101),(R (R Z6900 u71 71) u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3251,(R (R Z7591 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u108 Z611 108),Z4534,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1427 91),(R Z6122 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2564 u52 52),(R (R (R Z7069 u21 21) u71 71) u85 85),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3495,(R (R Z7774 u99 99) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z783,(R Z4815 u8 8),Z783,Z783⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z6438 u21 21) u85 85),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7321 u21 21) u85 85) u94 94),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1035 116),(R Z5187 u56 56),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z2145 108),Z6800,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7504 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4356 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5705,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2380,Z6956,Z2380,Z2380⟩,⟨(R u48 Z3280 48),(R (R Z7618 u21 21) u85 85),(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩,⟨⟨Z674,(R Z4578 u36 36),Z674,Z674⟩,⟨Z1508,(R (R Z6299 u21 21) u85 85),Z1508,Z1508⟩,⟨Z2587,(R (R Z7094 u71 71) u128 128),Z2587,Z2587⟩,⟨Z3564,Z7834,Z3564,Z3564⟩⟩,⟨⟨(R Z826 u112 112),Z4908,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1762,Z6471,Z1762,Z1762⟩,⟨Z2804,(R Z7347 u94 94),Z2804,Z2804⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4172,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1140,Z5253,Z1140,Z1140⟩,⟨(R u108 Z2203 108),Z6824,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3112 57),(R (R Z7538 u99 99) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4416,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1369 27),Z5974,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2434,Z6979,Z2434,Z2434⟩,⟨Z3353,Z7650,Z3353,Z3353⟩⟩,⟨⟨Z706,Z4684,Z706,Z706⟩,⟨(R u27 Z1559 27),Z6355,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2680 116),(R Z7113 u71 71),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3619⟩,⟨⟨Z905,Z4989,Z905,Z905⟩,⟨(R u101 Z1891 101),(R (R Z6570 u99 99) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2851,(R Z7400 u94 94),Z2851,Z2851⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3990 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z945 27),Z5075,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1959 37),(R Z6723 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2931 121),(R Z7441 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z287,Z4256,Z287,Z287⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z5439 u56 56),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z2284 37),(R Z6873 u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3201,(R (R Z7576 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4500 u56 56),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1399 27),(R Z6072 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2529 121),(R Z7026 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3437,(R (R Z7733 u99 99) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z757,Z4730,Z757,Z757⟩,⟨Z1618,(R (R (R Z6408 u21 21) u85 85) u94 94),Z1618,Z1618⟩,⟨(R u37 Z2706 37),(R Z7158 u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4036 u8 8) u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1019 116),Z5124,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u57 Z2080 57),(R (R Z6780 u21 21) u85 85),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2955 57),(R (R Z7489 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4310,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1238,Z5592,Z1238,Z1238⟩,⟨(R u48 Z2332 48),(R Z6931 u128 128),(R u48 Z2332 48),(R u48 Z2332 48)⟩,⟨(R Z3259 u128 128),(R (R (R Z7596 u21 21) u85 85) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z631,Z4542,Z631,Z631⟩,⟨Z1489,(R (R Z6139 u71 71) u104 104),Z1489,Z1489⟩,⟨(R u116 Z2570 116),(R Z7076 u71 71),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3512,(R (R Z7786 u99 99) u128 128),Z3512,Z3512⟩⟩,⟨⟨(R u48 Z793 48),(R (R Z4834 u8 8) u56 56),(R u48 Z793 48),(R u48 Z793 48)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6448 u21 21) u85 85) u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7326 u21 21) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3775⟩⟩,⟨⟨⟨Z88,Z4112,Z88,Z88⟩,⟨Z1107,Z5196,Z1107,Z1107⟩,⟨(R u108 Z2155 108),(R (R (R Z6807 u21 21) u85 85) u94 94),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7513 u94 94) u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4364,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5805,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u48 Z2389 48),(R (R Z6961 u21 21) u85 85),(R u48 Z2389 48),(R u48 Z2389 48)⟩,⟨Z3319,(R (R Z7624 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z681,(R Z4586 u36 36),Z681,Z681⟩,⟨Z1513,(R Z6313 u99 99),Z1513,Z1513⟩,⟨Z2613,(R (R (R (R Z7098 u21 21) u71 71) u85 85) u99 99),Z2613,Z2613⟩,⟨Z3572,(R Z7848 u128 128),Z3572,Z3572⟩⟩,⟨⟨(R Z852 u21 21),Z4918,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R Z1788 u36 36),Z6483,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2821,(R Z7354 u104 104),Z2821,Z2821⟩,Z3818⟩⟩,⟨⟨⟨Z189,Z4182,Z189,Z189⟩,⟨(R (R Z1145 u85 85) u94 94),Z5300,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u108 Z2253 108),(R Z6836 u94 94),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3136 121),(R Z7544 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4430 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),(R Z5994 u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u48 Z2443 48),(R Z6993 u104 104),(R u48 Z2443 48),(R u48 Z2443 48)⟩,⟨Z3375,(R Z7657 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u74 Z715 74),(R Z4694 u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1570 27),Z6361,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2685 116),(R (R Z7122 u71 71) u94 94),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3635⟩,⟨⟨Z910,Z4999,Z910,Z910⟩,⟨(R u101 Z1895 101),(R Z6608 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2856,Z7409,Z2856,Z2856⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4004 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,Z5085,Z985,Z985⟩,⟨(R u37 Z1969 37),(R Z6730 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2939 121),(R (R Z7453 u99 99) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z296,Z4270,Z296,Z296⟩,⟨Z1202,(R (R Z5469 u36 36) u56 56),Z1202,Z1202⟩,⟨Z2299,(R (R (R Z6888 u21 21) u71 71) u85 85),Z2299,Z2299⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u74 Z602 74),Z4508,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1403 27),Z6083,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2548,(R Z7035 u128 128),Z2548,Z2548⟩,⟨Z3445,(R Z7745 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z771 u71 71),(R Z4770 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1626,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1626,Z1626⟩,⟨(R Z2722 u21 21),(R Z7299 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4044 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1026,(R Z5144 u56 56),Z1026,Z1026⟩,⟨Z2117,Z6787,Z2117,Z2117⟩,⟨(R u121 Z2977 121),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z405 u104 104),Z4324,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1243,Z5596,Z1243,Z1243⟩,⟨(R u48 Z2342 48),(R Z6938 u104 104),(R u48 Z2342 48),(R u48 Z2342 48)⟩,⟨Z3265,(R (R (R Z7602 u21 21) u85 85) u99 99),Z3265,Z3265⟩⟩,⟨⟨Z647,Z4550,Z647,Z647⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z6244 u21 21) u85 85),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u116 Z2578 116),(R (R Z7081 u71 71) u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3540,(R Z7803 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z809,(R Z4857 u8 8),Z809,Z809⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6456,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2794,(R (R (R Z7331 u21 21) u85 85) u128 128),Z2794,Z2794⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4128,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1111,Z5211,Z1111,Z1111⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6812 u21 21) u85 85),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R Z3074 u52 52),(R Z7520 u94 94),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u74 Z508 74),Z4380,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1307,(R Z5870 u56 56),Z1307,Z1307⟩,⟨Z2420,(R (R Z6966 u21 21) u85 85),Z2420,Z2420⟩,⟨Z3331,(R (R (R Z7631 u21 21) u85 85) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z691,(R Z4634 u56 56),Z691,Z691⟩,⟨Z1518,Z6337,Z1518,Z1518⟩,⟨(R u116 Z2627 116),(R (R (R Z7104 u21 21) u71 71) u85 85),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3578⟩,⟨⟨Z883,Z4940,Z883,Z883⟩,⟨(R u108 Z1859 108),(R Z6512 u94 94),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2830 u56 56),(R Z7364 u99 99),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3833⟩⟩,⟨⟨⟨Z193,Z4196,Z193,Z193⟩,⟨Z1154,Z5327,Z1154,Z1154⟩,⟨(R u108 Z2263 108),(R Z6847 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3143 121),(R Z7556 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4454 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),(R Z6000 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u48 Z2450 48),(R Z7000 u128 128),(R u48 Z2450 48),(R u48 Z2450 48)⟩,⟨Z3384,(R Z7665 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z728,Z4708,Z728,Z728⟩,⟨(R u91 Z1584 91),(R Z6369 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2689 116),(R (R Z7129 u71 71) u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3642⟩,⟨⟨Z922,Z5045,Z922,Z922⟩,⟨(R u101 Z1899 101),(R Z6620 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2889,(R (R Z7413 u21 21) u85 85),Z2889,Z2889⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25411 ok25411)
