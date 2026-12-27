import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s19601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 999873892053663752) (lf 57349) (lf 57349)) (node (lf 1369155862459154472) (lf 8560181040999756775438) (lf 1369155862459154472) (lf 1369155862459154472)) (lf 59930430971973) (lf 3244381)) (node (node (lf 11611119757) (lf 98417028988960) (lf 11611119757) (lf 11611119757)) (node (lf 68723570860085) (lf 17180917868) (lf 68723570860085) (lf 68723570860085)) (lf 62129856946281) (lf 711652311524687896)) (node (node (lf 121508719763613) (lf 7305757404690416893960) (lf 121508719763613) (lf 121508719763613)) (node (lf 125908377182341) (lf 8560280149878373056580) (lf 125908377182341) (lf 125908377182341)) (lf 114852675792889672658288700) (lf 810733702350274588)) (node (node (lf 8412526040113556504708) (lf 738667311950757900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8120967255) (lf 3260685) (lf 9150593972437638709312))) (node (node (node (lf 1089541) (lf 999897532962947084) (lf 1089541) (lf 1089541)) (node (lf 134702859460773) (lf 120957017227296) (lf 134702859460773) (lf 134702859460773)) (lf 61029942616135) (lf 3195245)) (node (node (lf 1319049) (lf 1044943973187911750) (lf 1319049) (lf 1319049)) (node (lf 139101174472885) (lf 8560027928508030550048) (lf 139101174472885) (lf 139101174472885)) (lf 2007219) (lf 9150359763266782461976)) (node (node (lf 122606218076303) (lf 990866692060708872) (lf 122606218076303) (lf 122606218076303)) (node (lf 13490512069) (lf 999920070938050652) (lf 13490512069) (lf 13490512069)) (lf 140754603131070) (lf 9371954881531346681884)) (node (node (lf 89464347826474012186542088) (lf 8117459182130410602508) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12839492374438441861204) (lf 3277089) (lf 1144037464077221984))) (node (node (node (lf 2617319431) (lf 10738393120) (lf 2617319431) (lf 2617319431)) (node (lf 1564823) (lf 120958896275516) (lf 1564823) (lf 1564823)) (lf 62129454227497) (lf 3375481)) (node (node (lf 1677910025) (lf 78074452492296) (lf 1677910025) (lf 1677910025)) (node (lf 12953575611) (lf 8191345248612301635616) (lf 12953575611) (lf 12953575611)) (lf 16980549813) (lf 1008916277895102488)) (node (node (lf 35736342732825) (lf 639588120148426764) (lf 35736342732825) (lf 35736342732825)) (lf 6375989263) (lf 70926889590849) (lf 9150593959243499175976)) (node (node (lf 102266259734690) (lf 1044912086746726412) (lf 102266259734690) (lf 102266259734690)) (lf 105784551419033653416149022) (lf 3473719) (lf 1144031961552912470))) (node (node (node (lf 9740061028098481635332) (lf 806234503587856410) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16711688377) (lf 13288439878) (lf 16711688377) (lf 16711688377)) (lf 9150634525732254580904) (lf 5829873772398985314328)) (node (node (lf 102265051635858) (lf 122054918258696) (lf 102265051635858) (lf 102265051635858)) (node (lf 141300197728441) (lf 882795694166409252) (lf 141300197728441) (lf 141300197728441)) (lf 1153058410315284712) (lf 9371954879332323426328)) (node (node (lf 1351717) (lf 8559982881516640485388) (lf 1351717) (lf 1351717)) (lf 134155184283858) (lf 1157564758855778496) (lf 1116987273641852972)) (node (node (lf 7449600047) (lf 140747018862606) (lf 7449600047) (lf 7449600047)) (lf 70925010313249) (lf 3227975) (lf 1112466082901360648)))) (node (node (node (node (lf 155655) (lf 98415418392584) (lf 155655) (lf 155655)) (node (lf 434227) (lf 87971265249306) (lf 434227) (lf 434227)) (lf 59930162274341) (lf 3211615)) (node (node (lf 9961593105863866925062) (lf 882795694904606756) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 68723839311917) (lf 7231862351899992031258) (lf 68723839311917) (lf 68723839311917)) (lf 7584211049) (lf 8264898033328603856920)) (node (node (lf 8117414157133615939724) (lf 7305793433487435923464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125358554259588) (lf 1044942873072304196) (lf 125358554259588) (lf 125358554259588)) (lf 141304224719037) (lf 864776897878818844)) (node (node (lf 11745435815) (lf 7305757406889440149516) (lf 11745435815) (lf 11745435815)) (lf 6510256153) (lf 3211535) (lf 1135012667536048192))) (node (node (node (lf 2483134469) (lf 98415686828044) (lf 2483134469) (lf 2483134469)) (node (lf 1098979476296319140) (lf 10738319392) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 135255501365446) (lf 3342701)) (node (node (lf 945853788618670227) (lf 127550597431347) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103915996946589) (lf 8560136014899087638560) (lf 103915996946589) (lf 103915996946589)) (lf 135256306499762) (lf 810731503327019032)) (node (node (lf 7010483411371519295630) (lf 9445732839631948070920) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13490512009) (lf 1153042459476738140) (lf 13490512009) (lf 13490512009)) (lf 70927023841401) (lf 900815594260381736)) (node (node (lf 128105521160357) (lf 891789699415851020) (lf 128105521160357) (lf 128105521160357)) (lf 12839492374438441811996) (lf 3227941) (lf 136352864600176))) (node (node (node (lf 4764852231) (lf 13154803780) (lf 4764852231) (lf 4764852231)) (node (lf 2023575) (lf 12617367612) (lf 2023575) (lf 2023575)) (lf 13282196226605860028456) (lf 3187075)) (node (node (lf 87971199107208) (lf 7231763262812585050120) (lf 87971199107208) (lf 87971199107208)) (node (lf 12819325087) (lf 9445723845626832846880) (lf 12819325087) (lf 12819325087)) (lf 991351) (lf 1144024266716463128)) (node (node (lf 10625612834976808796184) (lf 103363488743436) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 5839167571) (lf 70926621089889) (lf 1035920280788975656)) (node (node (lf 7315234853) (lf 1152998479011627020) (lf 7315234853) (lf 7315234853)) (lf 123160269340830) (lf 3309885) (lf 1144037459111051360))) (node (node (node (lf 1188972293469052932) (lf 738678307805233184) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1531963) (lf 127558113624156) (lf 1531963) (lf 1531963)) (lf 68726792429613) (lf 7084252369413516525592)) (node (node (lf 33537319477275) (lf 140746616209416) (lf 33537319477275) (lf 33537319477275)) (node (lf 1153027620231119008) (lf 990882085357715492) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1153058410315186360) (lf 7084261378811794538524)) (node (node (lf 125905424130211) (lf 7231844329804901122060) (lf 125905424130211) (lf 125905424130211)) (lf 6376054855) (lf 3318163) (lf 1008916279371497518)) (node (node (lf 104465350049934) (lf 7231844330904412749838) (lf 104465350049934) (lf 104465350049934)) (lf 123710025212065) (lf 3162443) (lf 9127780360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 806229005090111500) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482931) (lf 127553684439066) (lf 1482931) (lf 1482931)) (lf 128108474179749) (lf 3457381)) (node (node (lf 11745222791) (lf 891820490371940420) (lf 11745222791) (lf 11745222791)) (node (lf 95509714830349899516968988) (lf 7305793443383040573466) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 8657969261) (lf 6641602569237720039448)) (node (node (lf 52229017165851) (lf 8117459179931387346952) (lf 52229017165851) (lf 52229017165851)) (node (lf 12027736546106338197510) (lf 990900777055387718) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140754468896956) (lf 1144024266984898588)) (node (node (lf 11745419399) (lf 846753703142064140) (lf 11745419399) (lf 11745419399)) (lf 1549304248285167640) (lf 3326223) (lf 9372081002112122585152))) (node (node (node (lf 11074084997) (lf 846775145766289422) (lf 11074084997) (lf 11074084997)) (node (lf 1564857) (lf 108862657576996) (lf 1564857) (lf 1564857)) (lf 1908841) (lf 3285391)) (node (node (lf 10268893319) (lf 6936606350433440595976) (lf 10268893319) (lf 10268893319)) (node (lf 9298023808194401697948) (lf 8191237162221244547104) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8121131061) (lf 9150422813661565763608)) (node (node (lf 8191210140627843072142) (lf 74774173548552) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 15638012041) (lf 70927023808625) (lf 1035937876733116456)) (node (node (lf 1044936279962468488) (lf 990868891083964428) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 138553499295956) (lf 3178801) (lf 1144052857240010876))) (node (node (node (lf 13355786375) (lf 16577691740) (lf 13355786375) (lf 13355786375)) (node (lf 4362543129) (lf 122058944790596) (lf 4362543129) (lf 4362543129)) (lf 136904835915945) (lf 3416479)) (node (node (lf 101165808427144) (lf 639585921125171208) (lf 101165808427144) (lf 101165808427144)) (node (lf 17114325151) (lf 1044923081728786464) (lf 17114325151) (lf 17114325151)) (lf 2040055) (lf 954846691403137048)) (node (node (lf 10625756967207516209176) (lf 122055186694156) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 117661972979858) (lf 116061638510497148122693696) (lf 9150449846254446313516)) (node (node (lf 59926403915789) (lf 103363622961166) (lf 59926403915789) (lf 59926403915789)) (lf 1843297) (lf 3178821) (lf 1035953266137808996))) (node (node (node (lf 106507) (lf 882793495881351200) (lf 106507) (lf 106507)) (node (lf 12819341499) (lf 127558247841886) (lf 12819341499) (lf 12819341499)) (lf 1639378441399468076) (lf 8264843990133075312664)) (node (node (lf 33537319477261) (lf 9445453616455050592264) (lf 33537319477261) (lf 33537319477261)) (node (lf 680003) (lf 1153011673151143972) (lf 680003) (lf 680003)) (lf 2072701) (lf 8264898035527627112476)) (node (node (lf 125906229469349) (lf 720652913441243148) (lf 125906229469349) (lf 125906229469349)) (lf 122609976533143) (lf 3211529) (lf 1144024268595511348)) (node (node (lf 4362461225) (lf 8117306060842591354894) (lf 4362461225) (lf 4362461225)) (lf 17248821469) (lf 3293515) (lf 882780298319126536)))) (node (node (node (node (lf 1204359) (lf 846775145632071692) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 90170691190816) (lf 1482805) (lf 1482805)) (lf 127558718357668) (lf 3457383)) (node (node (lf 1171593) (lf 990900775847247923) (lf 1171593) (lf 1171593)) (node (lf 139101174472891) (lf 891797395997245466) (lf 139101174472891) (lf 139101174472891)) (lf 811059) (lf 8264916047727113371672)) (node (node (lf 86441664369572614550765582) (lf 891787500392595464) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661167575174) (lf 999907976310145094) (lf 117661167575174) (lf 117661167575174)) (lf 70927023726687) (lf 8486511165991677591580)) (node (node (lf 2751766537) (lf 8560172032700990390284) (lf 2751766537) (lf 2751766537)) (lf 6241869851) (lf 3440927) (lf 1144031966519083094))) (node (node (node (lf 13221798021) (lf 98415821029390) (lf 13221798021) (lf 13221798021)) (node (lf 1564851) (lf 11006738468) (lf 1564851) (lf 1564851)) (lf 66528037642343) (lf 3359091)) (node (node (lf 10671546503) (lf 8559919828922833928200) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 9445615759235775758368) (lf 4362592287) (lf 4362592287)) (lf 16712114389) (lf 9150449835259330035736)) (node (node (lf 53328528793629) (lf 6051171644292049518604) (lf 53328528793629) (lf 53328528793629)) (lf 6375989319) (lf 70927023743041) (lf 7896161319033439420456)) (node (node (lf 1532077) (lf 999876090338721804) (lf 1532077) (lf 1532077)) (lf 1135030266232471708) (lf 3326257) (lf 9150593983432754987092))) (node (node (node (lf 13355901063) (lf 1466476) (lf 13355901063) (lf 13355901063)) (node (lf 12416622761) (lf 140750642741316) (lf 12416622761) (lf 12416622761)) (lf 136904835670185) (lf 3408255)) (node (node (lf 102815008792731) (lf 103363220307976) (lf 102815008792731) (lf 102815008792731)) (node (lf 70922862567457) (lf 1153009474127904800) (lf 70922862567457) (lf 70922862567457)) (lf 8658034793) (lf 8412724187497681911832)) (node (node (lf 12953329821) (lf 140746884644876) (lf 12953329821) (lf 12953329821)) (lf 7852433477) (lf 1157564759124410592) (lf 9150539918246993887276)) (node (node (lf 12684992653) (lf 122055320911886) (lf 12684992653) (lf 12684992653)) (lf 6510338081) (lf 3293509) (lf 1135043453861691504))) (node (node (node (lf 1206980094170578948) (lf 999897534305124384) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1548349) (lf 15570141288) (lf 1548349) (lf 1548349)) (lf 13503584177088541540430) (lf 9297861658262689251352)) (node (node (lf 103914654638235) (lf 8117306057544056471560) (lf 103914654638235) (lf 103914654638235)) (node (lf 1459221259480481796) (lf 8560181066288524214332) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 70926889492541) (lf 7822203199355556839452)) (node (node (lf 6641602578041397330052) (lf 7231862344203410636812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1108007568553853078) (lf 3326217) (lf 1117002671636545600)) (node (node (lf 7583670313) (lf 8560136005003482988558) (lf 7583670313) (lf 7583670313)) (lf 1153045214564941984) (lf 3227993) (lf 1112497968739041288))))) (node (node (node (node (node (lf 90117) (lf 1044933528968298504) (lf 90117) (lf 90117)) (node (lf 1369155863667130412) (lf 8560280120191559106574) (lf 1369155863667130412) (lf 1369155863667130412)) (lf 59930430971941) (lf 3277149)) (node (node (lf 94568470126724) (lf 98417029005344) (lf 94568470126724) (lf 94568470126724)) (node (lf 35738221977629) (lf 17180917870) (lf 35738221977629) (lf 35738221977629)) (lf 70926084202605) (lf 900812294651707416)) (node (node (lf 121508719730829) (lf 8117414143935113560072) (lf 121508719730829) (lf 121508719730829)) (node (lf 125358554284229) (lf 990899677409542212) (lf 125358554284229) (lf 125358554284229)) (lf 114852675792889672121417788) (lf 837755300114546716)) (node (node (lf 8412526040113757855876) (lf 738667312084975628) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6510272537) (lf 3293453) (lf 9298167925027583557696))) (node (node (node (lf 872488965) (lf 1044933529236733964) (lf 872488965) (lf 872488965)) (node (lf 846777897163571364) (lf 122056528871456) (lf 846777897163571364) (lf 846777897163571364)) (lf 108203214782563847118798886) (lf 3244397)) (node (node (lf 87970460827784) (lf 108858899480627) (lf 87970460827784) (lf 87970460827784)) (node (lf 106115557073053) (lf 738678307067035680) (lf 106115557073053) (lf 106115557073053)) (lf 2023635) (lf 9297933715856727310360)) (node (node (lf 122608365592731) (lf 8560289124092278980616) (lf 122608365592731) (lf 122608365592731)) (node (lf 128106595147973) (lf 1044956067077619804) (lf 128106595147973) (lf 128106595147973)) (lf 1153061708849987774) (lf 9372062967922403770396)) (node (node (lf 92919941079177) (lf 8191246158425383026700) (lf 92919941079177) (lf 92919941079177)) (lf 12839366271999406669852) (lf 3293473) (lf 1144039663100477540))) (node (node (node (lf 4764803079) (lf 11006271524) (lf 4764803079) (lf 4764803079)) (node (lf 2023615) (lf 122058407919676) (lf 2023615) (lf 2023615)) (lf 66527500738601) (lf 3408249)) (node (node (lf 2214797321) (lf 5903597689503081414664) (lf 2214797321) (lf 2214797321)) (node (lf 12953575599) (lf 8560280130087163756576) (lf 12953575599) (lf 12953575599)) (lf 16443547861) (lf 109961364242456)) (node (node (lf 53328528777241) (lf 84671790792716) (lf 53328528777241) (lf 53328528777241)) (lf 7449731087) (lf 70926889525345) (lf 8486529186987256873000)) (node (node (lf 1417261) (lf 9445777877827245113356) (lf 1417261) (lf 1417261)) (lf 123710025162911) (lf 3359035) (lf 1035951067114553440))) (node (node (node (lf 1188963496369373188) (lf 1112479278249050138) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416524441) (lf 13288456262) (lf 12416524441) (lf 12416524441)) (lf 1117020816129196200) (lf 6198808653873847435288)) (node (node (lf 102265185853586) (lf 127552476479496) (lf 102265185853586) (lf 102265185853586)) (node (lf 141300197728417) (lf 8117459195324550135844) (lf 141300197728417) (lf 141300197728417)) (lf 9445854497302812360888) (lf 1035911484695953432)) (node (node (lf 29140078370853) (lf 693631315676971020) (lf 29140078370853) (lf 29140078370853)) (lf 134154714497220) (lf 1157563659344150720) (lf 1144008871808729132)) (node (node (lf 7449468943) (lf 8559982882616152113166) (lf 7449468943) (lf 7449468943)) (lf 8657838113) (lf 3260743) (lf 1112467182413004808)))) (node (node (node (node (lf 286727) (lf 806222408020246540) (lf 286727) (lf 286727)) (node (lf 483379) (lf 107762474844186) (lf 483379) (lf 483379)) (lf 107598678076773038304280612) (lf 3277151)) (node (node (lf 9961593105864873598986) (lf 990882084149420068) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 68723839311901) (lf 7231970438291049119770) (lf 68723839311901) (lf 68723839311901)) (lf 8657969263) (lf 8486258962213521129496)) (node (node (lf 990895282853224588) (lf 8117450172732132589576) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1630279) (lf 8191345269503022563398) (lf 1630279) (lf 1630279)) (lf 141304224522429) (lf 9150449837458353291292)) (node (node (lf 11342766215) (lf 8117414146134136815628) (lf 11342766215) (lf 11342766215)) (lf 8120868889) (lf 3244303) (lf 1144019866925006912))) (node (node (node (lf 4630618117) (lf 135799082172428) (lf 4630618117) (lf 4630618117)) (node (lf 1098981675319574692) (lf 140748226822176) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 135255501365414) (lf 3162479)) (node (node (lf 2080579607) (lf 76974940848136) (lf 2080579607) (lf 2080579607)) (node (lf 139100905971885) (lf 846764698124124192) (lf 139100905971885) (lf 139100905971885)) (lf 2007157) (lf 7896044216647034552344)) (node (node (lf 8191075032088930599054) (lf 1044909887589253128) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595147913) (lf 1044957166589247582) (lf 128106595147913) (lf 128106595147913)) (lf 70927023841393) (lf 900825489865179176)) (node (node (lf 128104447385737) (lf 9445624755439914237964) (lf 128104447385737) (lf 128104447385737)) (lf 139103322218709) (lf 3309861) (lf 138551887888496))) (node (node (node (lf 9597689991) (lf 13154312260) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361316282518) (lf 140750105870396) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 136904835916005) (lf 3219847)) (node (node (lf 101165808427158) (lf 7305550239107557474312) (lf 101165808427158) (lf 101165808427158)) (node (lf 17114325179) (lf 8560289137286418513952) (lf 17114325179) (lf 17114325179)) (lf 1040503) (lf 7896161310237346398232)) (node (node (lf 10625756950164884652056) (lf 107761535320076) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 14430150867) (lf 70926621089857) (lf 9150620980841263448104)) (node (node (lf 4094009357) (lf 84671925010446) (lf 4094009357) (lf 4094009357)) (lf 139653010940062) (lf 3350935) (lf 9298276029010826690656))) (node (node (node (lf 11342651529) (lf 1112492472791433248) (lf 11342651529) (lf 11342651529)) (node (lf 11585104751533025091634) (lf 14764834908) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1639378441600868452) (lf 900805697581842456)) (node (node (lf 51129505521691) (lf 7231817306008113594376) (lf 51129505521691) (lf 51129505521691)) (node (lf 1153027620096901280) (lf 9445723847825856102436) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 8523849851) (lf 8264852999531353325596)) (node (node (lf 99517413499043) (lf 7305631306099873546252) (lf 99517413499043) (lf 99517413499043)) (lf 103367511432038389123694614) (lf 3547567) (lf 109962840637486)) (node (node (lf 3154485289) (lf 8560009904213916385294) (lf 3154485289) (lf 3154485289)) (lf 17248821471) (lf 3195211) (lf 16577003528)))) (node (node (node (node (lf 1106053) (lf 806232303625043980) (lf 1106053) (lf 1106053)) (node (lf 1532083) (lf 10335649818) (lf 1532083) (lf 1532083)) (lf 134705543946405) (lf 3359079)) (node (node (lf 11745353871) (lf 999906881429028932) (lf 11745353871) (lf 11745353871)) (node (lf 106115557187765) (lf 8117450182627737239578) (lf 106115557187765) (lf 106115557187765)) (lf 8657969257) (lf 6862963498122637312024)) (node (node (lf 18144022421519) (lf 8191246156226359771144) (lf 18144022421519) (lf 18144022421519)) (node (lf 127008023060679) (lf 9445723866517553774662) (lf 127008023060679) (lf 127008023060679)) (lf 140754468700348) (lf 8265096193911231774748)) (node (node (lf 15503581351) (lf 7305793435686459179020) (lf 15503581351) (lf 15503581351)) (lf 1549304248956272664) (lf 3162395) (lf 116561655234644))) (node (node (node (lf 13221568645) (lf 1112492471583473678) (lf 13221568645) (lf 13221568645)) (node (lf 1515687) (lf 120957285662756) (lf 1515687) (lf 1515687)) (lf 62129454243941) (lf 3309935)) (node (node (lf 14429659287) (lf 7231754255613330292744) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 8560172043696106668064) (lf 1564735) (lf 1564735)) (lf 8389566517) (lf 900825488791437336)) (node (node (lf 1318945) (lf 1152996279988355080) (lf 1318945) (lf 1318945)) (lf 1044945627757707400) (lf 70927023808609) (lf 109962437984296)) (node (node (lf 1044936279962452104) (lf 990868891218182156) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 123160135106716) (lf 3211569) (lf 8265105231896812109908))) (node (node (node (lf 10134610055) (lf 15570108467) (lf 10134610055) (lf 10134610055)) (node (lf 8120705081) (lf 127556503011396) (lf 8120705081) (lf 8120705081)) (lf 136904835899593) (lf 3539325)) (node (node (lf 1269787) (lf 84671522357256) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1044923081863004192) (lf 1581121) (lf 1581121)) (lf 2089207) (lf 9150539907251877609496)) (node (node (lf 88521357631641) (lf 127552744914956) (lf 88521357631641) (lf 88521357631641)) (lf 1744981) (lf 141304359002361) (lf 109962706419756)) (node (node (lf 59927477723149) (lf 107761669537806) (lf 59927477723149) (lf 59927477723149)) (lf 6510338141) (lf 3195205) (lf 9150621013826612281444))) (node (node (node (lf 122891) (lf 891811143248035872) (lf 122891) (lf 122891)) (node (lf 12685107355) (lf 14899052638) (lf 12685107355) (lf 12685107355)) (lf 13429788193594314358828) (lf 8412417942723020161048)) (node (node (lf 51129505521677) (lf 6936714436824497684488) (lf 51129505521677) (lf 51129505521677)) (node (lf 811075) (lf 8117450201319434911804) (lf 811075) (lf 811075)) (lf 68727732019293) (lf 756690506821730332)) (node (node (lf 125905424130181) (lf 720652913575460876) (lf 125905424130181) (lf 125905424130181)) (lf 1108007568553951430) (lf 3227913) (lf 1144024268998164538)) (node (node (lf 7583686697) (lf 7231970431693979353102) (lf 7583686697) (lf 7583686697)) (lf 15101304993) (lf 3342667) (lf 882780301741817864)))) (node (node (node (node (lf 1335431) (lf 882803942651101196) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337380) (lf 103364830920736) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1099005867796758692) (lf 3309929)) (node (node (lf 1319055) (lf 990900777659367494) (lf 1319055) (lf 1319055)) (node (lf 103916399665325) (lf 999883787054333978) (lf 103916399665325) (lf 103916399665325)) (lf 111830139851395718072385586) (lf 8412490000317058220056)) (node (node (lf 122606352326811) (lf 9445624753240890982408) (lf 122606352326811) (lf 122606352326811)) (node (lf 126457260597382) (lf 1044943972449714246) (lf 126457260597382) (lf 126457260597382)) (lf 115457138711704186634616894) (lf 1008892085954936860)) (node (node (lf 7046766629) (lf 882782500026875916) (lf 7046766629) (lf 7046766629)) (lf 6376087579) (lf 3178785) (lf 123158725001312))) (node (node (node (lf 882795696314450053) (lf 1153019920428040206) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1466535) (lf 11006754852) (lf 1466535) (lf 1466535)) (lf 62129454243881) (lf 3391859)) (node (node (lf 14429708439) (lf 630578721870413832) (lf 14429708439) (lf 14429708439)) (node (lf 8523358271) (lf 8117459193125526880288) (lf 8523358271) (lf 8523358271)) (lf 16712114357) (lf 9371810764144247308312)) (node (node (lf 35736342749209) (lf 7231763265011608305676) (lf 35736342749209) (lf 35736342749209)) (lf 7449731143) (lf 70927023611969) (lf 954855487496159272)) (node (node (lf 1433763) (lf 999876090472939532) (lf 1433763) (lf 1433763)) (lf 1826911) (lf 3391797) (lf 9150593984532266614870))) (node (node (node (lf 13356032135) (lf 2023532) (lf 13356032135) (lf 13356032135)) (node (lf 12416622745) (lf 120959567364166) (lf 12416622745) (lf 12416622745)) (lf 1117020816129425608) (lf 3441023)) (node (node (lf 102815008776339) (lf 107761266884616) (lf 102815008776339) (lf 102815008776339)) (node (lf 8657575969) (lf 7231970443788607258660) (lf 8657575969) (lf 8657575969)) (lf 113643749955258445950943288) (lf 8486511163792654336024)) (node (node (lf 11208532131) (lf 6051225687487578062860) (lf 11208532131) (lf 11208532131)) (lf 121510330785989) (lf 1157564759124410560) (lf 1008900882047959084)) (node (node (lf 103915460010125) (lf 127552879132686) (lf 103915460010125) (lf 103915460010125)) (lf 70925010329633) (lf 3342661) (lf 1144050653250650224))) (node (node (node (lf 1206988890263601156) (lf 1044923081459916832) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35738222026805) (lf 15570157672) (lf 35738222026805) (lf 35738222026805)) (lf 13503521126143398363182) (lf 6346391613663047041048)) (node (node (lf 103914386186381) (lf 8191093033839028895752) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940565910645915652) (lf 990895279363031100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68727329366109) (lf 8264925057125391384604)) (node (node (lf 8412526040113757855906) (lf 7305649320498383061004) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 6510272597) (lf 3178765) (lf 1135017070146060352)) (node (node (lf 7583834157) (lf 8560172033800502018062) (lf 7583834157) (lf 7583834157)) (lf 6913040483) (lf 3277145) (lf 990866690986631176))))) (node (node (node (node (node (lf 155653) (lf 1112516660436992008) (lf 155653) (lf 155653)) (node (lf 1369155863667130408) (lf 8560289127390813863950) (lf 1369155863667130408) (lf 1369155863667130408)) (lf 57731139018789) (lf 3342685)) (node (node (lf 1171471) (lf 1153019921635999776) (lf 1171471) (lf 1171471)) (node (lf 68723839311925) (lf 8560009910810986151962) (lf 68723839311925) (lf 68723839311925)) (lf 7584211053) (lf 7822176175558769311768)) (node (node (lf 846764701413228684) (lf 8560136001704948105224) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 116561655931012) (lf 990899677543759940) (lf 116561655931012) (lf 116561655931012)) (lf 114852675792886373586534460) (lf 7896071240443822080028)) (node (node (lf 6912548903) (lf 9445471633052583362572) (lf 6912548903) (lf 6912548903)) (lf 8120885273) (lf 3326221) (lf 9371954901322555981888))) (node (node (node (lf 2483101701) (lf 98415686811660) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759972) (lf 127554087092256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 108203214755541699262988326) (lf 3260781)) (node (node (lf 10403111059) (lf 1153030368271532102) (lf 10403111059) (lf 10403111059)) (node (lf 139101174472877) (lf 738678307201253408) (lf 139101174472877) (lf 139101174472877)) (lf 2023603) (lf 900815593186639896)) (node (node (lf 122606218043535) (lf 999873891315466248) (lf 122606218043535) (lf 122606218043535)) (node (lf 110514274869385) (lf 1044956067211837532) (lf 110514274869385) (lf 110514274869385)) (lf 140204243140798) (lf 8265006123018195828766)) (node (node (lf 128104447402149) (lf 8560181039900245147660) (lf 128104447402149) (lf 128104447402149)) (lf 12839492374438441861148) (lf 3326241) (lf 126457259884646))) (node (node (node (lf 1543626759) (lf 11006828580) (lf 1543626759) (lf 1543626759)) (node (lf 1368215) (lf 127555966140476) (lf 1368215) (lf 1368215)) (lf 66528037642281) (lf 3449251)) (node (node (lf 3825475609) (lf 6051171642093026263048) (lf 3825475609) (lf 3825475609)) (node (lf 12953575583) (lf 990879886200242208) (lf 12953575583) (lf 12953575583)) (lf 16443547829) (lf 1117002668952191000)) (node (node (lf 53330676293661) (lf 87970325725196) (lf 53330676293661) (lf 53330676293661)) (lf 1843401) (lf 70926889525313) (lf 1026913081534218280)) (node (node (lf 4094009381) (lf 76973196804108) (lf 4094009381) (lf 4094009381)) (lf 140202699579551) (lf 3391803) (lf 1117015860944175200))) (node (node (node (lf 1188972292462395396) (lf 882803943590625306) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16711622825) (lf 140750776959046) (lf 16711622825) (lf 16711622825)) (lf 1117020815994978472) (lf 6346382606463792283672)) (node (node (lf 1286173) (lf 9127690248) (lf 1286173) (lf 1286173)) (node (lf 869299194305118368) (lf 8191345250811324891172) (lf 869299194305118368) (lf 869299194305118368)) (lf 1153058410315284664) (lf 9150620972045170425880)) (node (node (lf 88253503491431971867082756) (lf 6051252709085342334988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 134155184283844) (lf 3227907) (lf 9372062976718496792620)) (node (node (lf 11745419407) (lf 9445426598155821203470) (lf 11745419407) (lf 11745419407)) (lf 15101321437) (lf 3293511) (lf 9127223304)))) (node (node (node (node (lf 548871) (lf 1112467182681440268) (lf 548871) (lf 548871)) (node (lf 417827) (lf 108861986488346) (lf 417827) (lf 417827)) (lf 134705812644037) (lf 3318163)) (node (node (lf 81605370723245044522893318) (lf 990882085961695268) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 95507501207548606221221916) (lf 8560136011600552755226) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 70926084186217) (lf 756688307798474776)) (node (node (lf 1302559) (lf 8560172030501967134728) (lf 1302559) (lf 1302559)) (node (lf 12027736550504854511682) (lf 8560280150977884684358) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 139104664395965) (lf 9371810766343270563868)) (node (node (lf 15503532199) (lf 8560136003903971360780) (lf 15503532199) (lf 15503532199)) (lf 8120967193) (lf 3260687) (lf 9298276011418640646208))) (node (node (node (lf 4630814725) (lf 1153019920293822476) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123072213014) (lf 103365099356196) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1108013067185733798) (lf 3211631)) (node (node (lf 10268893331) (lf 5903588682303826657288) (lf 10268893331) (lf 10268893331)) (node (lf 139100905971869) (lf 7305793446681575456800) (lf 139100905971869) (lf 139100905971869)) (lf 8389599349) (lf 8264979098121896673304)) (node (node (lf 8191210140627843104918) (lf 1044909887723470856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15638012101) (lf 1044957166723465310) (lf 15638012101) (lf 15638012101)) (lf 70927023841377) (lf 1008916278968844328)) (node (node (lf 828755251310133384) (lf 8191345237617185357836) (lf 828755251310133384) (lf 828755251310133384)) (lf 139103322218653) (lf 3326245) (lf 139651399532656))) (node (node (node (lf 10134560903) (lf 13289021510) (lf 10134560903) (lf 10134560903)) (node (lf 8120639541) (lf 108864805060676) (lf 8120639541) (lf 8120639541)) (lf 128108608659625) (lf 3375485)) (node (node (lf 101165338640520) (lf 8190993954647226564616) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819226783) (lf 999887085454999584) (lf 12819226783) (lf 12819226783)) (lf 974951) (lf 8265096191712208519192)) (node (node (lf 10625756967207516225564) (lf 108861046964236) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 14295916691) (lf 70926620958785) (lf 1116985074618597416)) (node (node (lf 7315365933) (lf 87970459942926) (lf 7315365933) (lf 7315365933)) (lf 1144037465621446814) (lf 3375425) (lf 9372063005305799114848))) (node (node (node (lf 13490266249) (lf 882793492458659872) (lf 13490266249) (lf 13490266249)) (node (lf 94905178124558541550665754) (lf 14764851292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1639371844329701420) (lf 7822122132363240767512)) (node (node (lf 33537051025421) (lf 7305604282303086018568) (lf 33537051025421) (lf 33537051025421)) (node (lf 565315) (lf 999889284478255140) (lf 565315) (lf 565315)) (lf 8389615675) (lf 6420223628153316507676)) (node (node (lf 99517413531813) (lf 8117288045344570212364) (lf 99517413531813) (lf 99517413531813)) (lf 122609976631495) (lf 3383707) (lf 1144024268192858158)) (node (node (lf 4362461229) (lf 7231862345302922264590) (lf 4362461229) (lf 4362461229)) (lf 15101321377) (lf 3244363) (lf 738665109102297096)))) (node (node (node (node (lf 1204357) (lf 806234502648332300) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 10335666202) (lf 1466531) (lf 1466531)) (lf 134155989721284) (lf 3408231)) (node (node (lf 95668115988614) (lf 1044942877702815812) (lf 95668115988614) (lf 95668115988614)) (node (lf 106115557187757) (lf 8560172040397571784730) (lf 106115557187757) (lf 106115557187757)) (lf 1007733) (lf 900814493674995736)) (node (node (lf 34636831121423) (lf 8560181037701221892104) (lf 34636831121423) (lf 34636831121423)) (node (lf 127008023044231) (lf 8560289158177139441734) (lf 127008023044231) (lf 127008023044231)) (lf 139104597278908) (lf 8265105201110486532124)) (node (node (lf 8486285992611741450374) (lf 8117450174931155845132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1549304248956256280) (lf 3195163) (lf 1144030867007455316))) (node (node (node (lf 11074117765) (lf 891811142040076302) (lf 11074117765) (lf 11074117765)) (node (lf 1515671) (lf 122056797306916) (lf 1515671) (lf 1515671)) (lf 66527500755045) (lf 3342703)) (node (node (lf 10671546515) (lf 7305541231908302716936) (lf 10671546515) (lf 10671546515)) (node (lf 4362592315) (lf 882793495143153696) (lf 4362592315) (lf 4362592315)) (lf 16980582645) (lf 8265006119719660945432)) (node (node (lf 18144022470681) (lf 1152996279988371464) (lf 18144022470681) (lf 18144022470681)) (lf 745551) (lf 70927023808577) (lf 1117002670025932840)) (node (node (lf 12550791341) (lf 9445723834631716569100) (lf 12550791341) (lf 12550791341)) (lf 138553499295900) (lf 3244337) (lf 9150548947436481200212))) (node (node (node (lf 11208351879) (lf 15570722920) (lf 11208351879) (lf 11208351879)) (node (lf 8120639529) (lf 13154222148) (lf 8120639529) (lf 8120639529)) (lf 136904835899561) (lf 3359103)) (node (node (lf 85232590831888008332066826) (lf 87970057289736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362575905) (lf 87968313081888) (lf 4362575905) (lf 4362575905)) (lf 2023655) (lf 8265105198911463276568)) (node (node (lf 10805829785) (lf 9396125708) (lf 10805829785) (lf 10805829785)) (lf 5704933445) (lf 141304359002305) (lf 1144024268058640428)) (node (node (lf 12684992677) (lf 108861181181966) (lf 12684992677) (lf 12684992677)) (lf 53332690051105) (lf 3227973) (lf 1117018059967430756))) (node (node (node (lf 221195) (lf 990879885126164512) (lf 221195) (lf 221195)) (node (lf 12819325083) (lf 14899069022) (lf 12819325083) (lf 12819325083)) (lf 69826572574767) (lf 702645112269930520)) (node (node (lf 51131384602653) (lf 7231862342004387381256) (lf 51131384602653) (lf 51131384602653)) (node (lf 1613893) (lf 8560172059089269456956) (lf 1613893) (lf 1613893)) (lf 68727732019261) (lf 7822194192156302082076)) (node (node (lf 99517413499013) (lf 9445453618654073847820) (lf 99517413499013) (lf 99517413499013)) (lf 1108007568553951382) (lf 3260681) (lf 1008916280579457088)) (node (node (lf 7583834159) (lf 7305757407988951777294) (lf 7583834159) (lf 7583834159)) (lf 141302345474209) (lf 3424599) (lf 891787497708085256)))) (node (node (node (node (lf 1335443) (lf 891811141905858572) (lf 1335443) (lf 1335443)) (node (lf 103916265447589) (lf 107762877497376) (lf 103916265447589) (lf 103916265447589)) (lf 134155788124324) (lf 3342697)) (node (node (lf 1155209) (lf 1112510067527876678) (lf 1155209) (lf 1155209)) (node (lf 103916399665309) (lf 7231862355198526914592) (lf 103916399665309) (lf 103916399665309)) (lf 2023669) (lf 8486276976612030644248)) (node (node (lf 87421577519247) (lf 8191345235418162102280) (lf 87421577519247) (lf 87421577519247)) (node (lf 1035945575462789254) (lf 1044943972583931974) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 141304358756543) (lf 9150593952646429409308)) (node (node (lf 57727112224777) (lf 882782500161093644) (lf 57727112224777) (lf 57727112224777)) (lf 1810525) (lf 3211553) (lf 1117015866312949856))) (node (node (node (lf 1105927) (lf 10737836064) (lf 1105927) (lf 1105927)) (node (lf 1466519) (lf 107764756545596) (lf 1466519) (lf 1466519)) (lf 66527500754985) (lf 3473779)) (node (node (lf 14429642887) (lf 630578722004631560) (lf 14429642887) (lf 14429642887)) (node (lf 4228341791) (lf 8191246169420499304480) (lf 4228341791) (lf 4228341791)) (lf 16980549861) (lf 954873082366558232)) (node (node (lf 53328528793625) (lf 7305550241306580729868) (lf 53328528793625) (lf 53328528793625)) (lf 5302181903) (lf 70926889590897) (lf 8265105207707556298792)) (node (node (lf 1532079) (lf 9445732841830971326476) (lf 1532079) (lf 1532079)) (lf 69825364451359) (lf 3522869) (lf 1035945569556414550))) (node (node (node (lf 7305658333200028598407) (lf 1466478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16711622837) (lf 122059079008326) (lf 16711622837) (lf 16711622837)) (lf 1117020816129425576) (lf 3277185)) (node (node (lf 86871888846994) (lf 108860778528776) (lf 86871888846994) (lf 86871888846994)) (node (lf 96718788228421268288241696) (lf 846766897147379748) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 141303956283625) (lf 1008889886931681304)) (node (node (lf 1351843) (lf 7231817308207136849932) (lf 1351843) (lf 1351843)) (lf 134705007206597) (lf 9482770506747171569856) (lf 9150593961442522431532)) (node (node (lf 103365704188044) (lf 9530343438) (lf 103365704188044) (lf 103365704188044)) (lf 8657838173) (lf 3162439) (lf 1144052852273938544))) (node (node (node (lf 1206988891270258698) (lf 1044933530578911264) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35738222026781) (lf 140753058660456) (lf 35738222026781) (lf 35738222026781)) (lf 13503584177088541343790) (lf 7084261376612771282968)) (node (node (lf 121506572230797) (lf 738665112927502344) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377215173) (lf 8117459212916736180292) (lf 125908377215173) (lf 125908377215173)) (lf 68726792364093) (lf 783712104586002460)) (node (node (lf 8412490009117514285188) (lf 8117306059743079727116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8120885333) (lf 3195149) (lf 1144024269400817728)) (node (node (lf 7583834153) (lf 8117459183229922230286) (lf 7583834153) (lf 7583834153)) (lf 1876069) (lf 3178845) (lf 990866692798906376))))) (node (node (node (node (node (lf 548869) (lf 98415418376200) (lf 548869) (lf 548869)) (node (lf 1369155863667114024) (lf 1044913186124136462) (lf 1369155863667114024) (lf 1369155863667114024)) (lf 64328745918533) (lf 3162463)) (node (node (lf 9961593097067773902854) (lf 882795691481915428) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35738221912093) (lf 720660610022637594) (lf 35738221912093) (lf 35738221912093)) (lf 70926084202601) (lf 7895963151853741735960)) (node (node (lf 990879889489084556) (lf 846751504118808584) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125357748953220) (lf 9445723865418042146884) (lf 125357748953220) (lf 125357748953220)) (lf 141304224719069) (lf 8265006121918684200988)) (node (node (lf 11342766243) (lf 7231970430594467725324) (lf 11342766243) (lf 11342766243)) (lf 8120967253) (lf 3162383) (lf 1116998268758130752))) (node (node (node (lf 4630585349) (lf 135799082156044) (lf 4630585349) (lf 4630585349)) (node (lf 1098981675520925874) (lf 10738303008) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 128108608413863) (lf 3309933)) (node (node (lf 14161240211) (lf 122053039210547) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472861) (lf 9445471644047699640352) (lf 139101174472861) (lf 139101174472861)) (lf 1728691) (lf 900818891721572376)) (node (node (lf 122608365592719) (lf 999873891449683976) (lf 122608365592719) (lf 122608365592719)) (node (lf 15638012103) (lf 120953661915228) (lf 15638012103) (lf 15638012103)) (lf 2105473) (lf 1144024267119116318)) (node (node (lf 101716168319113) (lf 891789699281633292) (lf 101716168319113) (lf 101716168319113)) (lf 12839492372788973043740) (lf 3195173) (lf 1117019164847833190))) (node (node (node (lf 2617368583) (lf 13153894451) (lf 2617368583) (lf 2617368583)) (node (lf 2023591) (lf 12617351228) (lf 2023591) (lf 2023591)) (lf 13282160193960349040680) (lf 3539321)) (node (node (lf 3825410057) (lf 6936615357632695353352) (lf 3825410057) (lf 3825410057)) (node (lf 17114341567) (lf 990879886334459936) (lf 17114341567) (lf 17114341567)) (lf 16443416757) (lf 1135017067461705752)) (node (node (lf 53330676293657) (lf 90169349013516) (lf 53330676293657) (lf 53330676293657)) (lf 1835208) (lf 70926889394241) (lf 9150611973642008690728)) (node (node (lf 3020201997) (lf 1152998479011610636) (lf 3020201997) (lf 3020201997)) (lf 139653010940118) (lf 3195197) (lf 1135030259722092640))) (node (node (node (lf 1188972293469052934) (lf 738678303241830432) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16711622809) (lf 122060555403356) (lf 16711622809) (lf 16711622809)) (lf 68727060930661) (lf 6641530511643681980440)) (node (node (lf 18143888236557) (lf 9127706632) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231151776) (lf 990882085223497764) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1121531563521933496) (lf 1116976278525575192)) (node (node (lf 88255274378863047984037892) (lf 6936696424625011425292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1761367) (lf 3252619) (lf 900825490267832366)) (node (node (lf 12819226767) (lf 6936696425724523053070) (lf 12819226767) (lf 12819226767)) (lf 141302345490653) (lf 3342663) (lf 12013600776)))) (node (node (node (node (lf 548883) (lf 12013633548) (lf 548883) (lf 548883)) (node (lf 417811) (lf 120956614574106) (lf 417811) (lf 417811)) (lf 134705812644005) (lf 3342687)) (node (node (lf 10671480967) (lf 891820483057057843) (lf 10671480967) (lf 10671480967)) (node (lf 95509714830349899919622172) (lf 846761399589240858) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 7584194665) (lf 9150341748868272947224)) (node (node (lf 18144022454287) (lf 882780301003620360) (lf 18144022454287) (lf 18144022454287)) (node (lf 12027664488512300269574) (lf 990900776921169990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 140754468896988) (lf 1035937875927810076)) (node (node (lf 15503515811) (lf 846753703007846412) (lf 15503515811) (lf 15503515811)) (lf 1549291054145634328) (lf 3293455) (lf 9372062987713613070400))) (node (node (node (lf 9463472261) (lf 1153057303689166860) (lf 9463472261) (lf 9463472261)) (node (lf 1515699) (lf 107763145932836) (lf 1515699) (lf 1515699)) (lf 135255433986214) (lf 3260783)) (node (node (lf 10671562903) (lf 6051162634893771505672) (lf 10671562903) (lf 10671562903)) (node (lf 139100905906333) (lf 8117450185926272122912) (lf 139100905906333) (lf 139100905906333)) (lf 8121131109) (lf 837753101091291160)) (node (node (lf 8191210140627843104910) (lf 9445777875628221857800) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490495625) (lf 122053173543006) (lf 13490495625) (lf 13490495625)) (lf 70927023841345) (lf 1026930677478359080)) (node (node (lf 1044928033423917192) (lf 8560280119092047478796) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 139103053717661) (lf 3375401) (lf 1144050658216755320))) (node (node (node (lf 11208302727) (lf 14765416540) (lf 11208302727) (lf 11208302727)) (node (lf 4362543145) (lf 120959433146436) (lf 4362543145) (lf 4362543145)) (lf 136904835915977) (lf 3391869)) (node (node (lf 828750302635278472) (lf 8559928836122088685576) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114325167) (lf 999887085589217312) (lf 17114325167) (lf 17114325167)) (lf 974935) (lf 8412670144302153367576)) (node (node (lf 10625756967207516225560) (lf 120955675049996) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 14430134419) (lf 70926084087873) (lf 9372080988917983051816)) (node (node (lf 7315234829) (lf 90169483231246) (lf 7315234829) (lf 7315234829)) (lf 139652943757470) (lf 3522881) (lf 9372081019704308629600))) (node (node (node (lf 7379454317793297612932) (lf 882803943993278496) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11585104751532957909018) (lf 140752253354076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1639378441600868396) (lf 7895909108658213191704)) (node (node (lf 51129237069837) (lf 6936696422425988169736) (lf 51129237069837) (lf 51129237069837)) (node (lf 581699) (lf 90167336337444) (lf 581699) (lf 581699)) (lf 8523833435) (lf 7084306414808068325404)) (node (node (lf 125905692598437) (lf 8560009903114404757516) (lf 125905692598437) (lf 125905692598437)) (lf 122609976631447) (lf 3178761) (lf 109963243290676)) (node (node (lf 7583686701) (lf 7305649321597894688782) (lf 7583686701) (lf 7583686701)) (lf 141302345490593) (lf 3260747) (lf 738665113665699848)))) (node (node (node (node (lf 1335429) (lf 1112479277309526028) (lf 1335429) (lf 1335429)) (node (lf 1466515) (lf 140747824168986) (lf 1466515) (lf 1466515)) (lf 134155989721252) (lf 3424615)) (node (node (lf 1171597) (lf 1153029268759904324) (lf 1171597) (lf 1171597)) (node (lf 106115557187741) (lf 882790196608270362) (lf 106115557187741) (lf 106115557187741)) (lf 811091) (lf 7822194189957278826520)) (node (node (lf 52229017165839) (lf 891787500258377736) (lf 52229017165839) (lf 52229017165839)) (node (lf 126458200129735) (lf 999907976175927366) (lf 126458200129735) (lf 126458200129735)) (lf 2089087) (lf 8412724189696705167388)) (node (node (lf 1384489) (lf 8191237151226128269324) (lf 1384489) (lf 1384489)) (lf 6376104027) (lf 3277083) (lf 1035945575461994582))) (node (node (node (lf 13221601413) (lf 1112497969141694478) (lf 13221601413) (lf 13221601413)) (node (lf 2023609) (lf 127554355527716) (lf 2023609) (lf 2023609)) (lf 57731273498665) (lf 3482023)) (node (node (lf 14429642899) (lf 8190984947447971807240) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 882793495277371424) (lf 4362592303) (lf 4362592303)) (lf 16712114405) (lf 864774698855563288)) (node (node (lf 35736342749213) (lf 78074720927756) (lf 35736342749213) (lf 35736342749213)) (lf 1486237360290545674) (lf 70927023743073) (lf 1144024267790204968)) (node (node (lf 1433773) (lf 8560289126291302236172) (lf 1433773) (lf 1433773)) (lf 138553297895580) (lf 3309873) (lf 1008922872280514644))) (node (node (node (lf 13355835527) (lf 15570231400) (lf 13355835527) (lf 13355835527)) (node (lf 12953526453) (lf 13154238532) (lf 12953526453) (lf 12953526453)) (lf 128108474212521) (lf 3383707)) (node (node (lf 85232590957988797898440714) (lf 90169080578056) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8657575997) (lf 1153009474127888416) (lf 8657575997) (lf 8657575997)) (lf 2023639) (lf 9150548914451132366872)) (node (node (lf 12953329823) (lf 9396142092) (lf 12953329823) (lf 12953329823)) (lf 6241820741) (lf 141304358969537) (lf 8265096202707324796972)) (node (node (lf 11611185293) (lf 120955809267726) (lf 11611185293) (lf 11611185293)) (lf 8657838175) (lf 3260741) (lf 1117019159479058534))) (node (node (node (lf 1155085) (lf 990879886938439712) (lf 1155085) (lf 1155085)) (node (lf 855787295844221082) (lf 140752387571806) (lf 855787295844221082) (lf 855787295844221082)) (lf 69826438291503) (lf 9150287705672744402968)) (node (node (lf 51131384569869) (lf 7305649318299359805448) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459212463387459588) (lf 882808888305942588) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 70926889492573) (lf 7084333436405832597532)) (node (node (lf 125906229502117) (lf 6936714439023520940044) (lf 125906229502117) (lf 125906229502117)) (lf 1108003719927611542) (lf 3293449) (lf 109964048597056)) (node (node (lf 4362444841) (lf 8117414147233648443406) (lf 4362444841) (lf 4362444841)) (lf 17248821409) (lf 3211609) (lf 891787500996575240)))) (node (node (node (node (lf 89070240841860) (lf 1112497969007476748) (lf 89070240841860) (lf 89070240841860)) (node (lf 134702591025317) (lf 108862389141536) (lf 134702591025317) (lf 134702591025317)) (lf 1892455) (lf 3178861)) (node (node (lf 1319053) (lf 1044943972181000243) (lf 1319053) (lf 1319053)) (node (lf 139100906021045) (lf 8117306070738196004896) (lf 139100906021045) (lf 139100906021045)) (lf 2007251) (lf 774702706307989528)) (node (node (lf 105014032031887) (lf 8560280116893024223240) (lf 105014032031887) (lf 105014032031887)) (node (lf 126458200121478) (lf 8560289170271767347292) (lf 126458200121478) (lf 126458200121478)) (lf 140754603131102) (lf 9298167905236374257692)) (node (node (lf 7046766601) (lf 9445615748240659480588) (lf 7046766601) (lf 7046766601)) (lf 68725987057693) (lf 3244321) (lf 1135030264822464608))) (node (node (node (lf 1006706695) (lf 12013797408) (lf 1006706695) (lf 1006706695)) (node (lf 1564839) (lf 108864268189756) (lf 1564839) (lf 1564839)) (lf 66528037642341) (lf 3252619)) (node (node (lf 1253401) (lf 9445363544462503018504) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 891800694397911072) (lf 8523341855) (lf 8523341855)) (lf 16980549845) (lf 963880281621315608)) (node (node (lf 53330676293663) (lf 8559928838321111941132) (lf 53330676293663) (lf 53330676293663)) (lf 7449862223) (lf 70926889590881) (lf 1008898683024703528)) (node (node (lf 1532067) (lf 1044912086612508684) (lf 1532067) (lf 1532067)) (lf 105785658228184424664186958) (lf 3424567) (lf 1117010363386036310))) (node (node (node (lf 1122313) (lf 2023534) (lf 1122313) (lf 1122313)) (node (lf 12953526441) (lf 127556637229126) (lf 12953526441) (lf 12953526441)) (lf 1049465172316979368) (lf 3309953)) (node (node (lf 102265185861787) (lf 120955406614536) (lf 102265185861787) (lf 102265185861787)) (node (lf 141300197744829) (lf 8117450188125295378468) (lf 141300197744829) (lf 141300197744829)) (lf 141303956185273) (lf 9150593950447406153752)) (node (node (lf 1368227) (lf 7305604284502109274124) (lf 1368227) (lf 1368227)) (lf 120960574963908) (lf 1157564759124213952) (lf 9371954890327439704108)) (node (node (lf 1433647) (lf 9530359822) (lf 1433647) (lf 1433647)) (lf 6510321697) (lf 3211591) (lf 9372081032898448162936))) (node (node (node (lf 9887652997285959254020) (lf 1044923082466983968) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 68723839311931) (lf 901228) (lf 68723839311931) (lf 68723839311931)) (lf 110621361578709332299202606) (lf 8264852997332330070040)) (node (node (lf 121508719730843) (lf 738665113061720072) (lf 121508719730843) (lf 121508719730843)) (node (lf 125907571875973) (lf 8191345268403510935620) (lf 125907571875973) (lf 125907571875973)) (lf 114852675792889672658419772) (lf 8264952078723155656732)) (node (node (lf 8412526037914533249156) (lf 8191093036038052151308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5839167513) (lf 3244301) (lf 1008911877164236864)) (node (node (lf 1369129474180087848) (lf 8191246159524894654478) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 59930162520133) (lf 3195229) (lf 999873890375589896))))))
set_option maxRecDepth 524288 in
private def p19601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbde17682f685f30bb417d426f85da0be2105c20b04dd0dae267836a8993132426d451b8996146a06bc07501ad0c36177830c86230bbc18840d580ea0352045c0730115086e104821a811b01cc046408780e6021a187c2ef061d01e6038807880fb01c403e407f80e201fa2b2c6450ac916b62e585ac8b23172c2c845e98c9617a22d3c64b0b4d184631b86108c57194431d460d8ca2193a2e2c6510b89181e306865e8b9318342e445fb8c6219722fcc6310bf5004631f80108be318fc2fc45e18c7e17822dfc6490b7d17be324862a8bdb1924303449b8c7a126a19bc5ef066d17ae2f683368bd317ac19b45c18be20cda2dfc5e9066d08b62e0822c8acb16fc11640118aca004259dc33d00e62cea5d4c033060d2e361a78b8c96c313445b04b6589a22d9236bc4d10dad2d8e26a8b628a4b134c292452189a61482273c4d109cd138626884e08153085c05444e589a21392113c211044d1d2e26a874a885f1354217442989aa10a2598c4d5166110ae26a842a885b1354216437389ae0dca1bac4d706e90de626b8378894b12945d442eb88aa0baa618c353076518be317860b8c62182a600c5d30ae115f603d857d0c963002617c5190fb52eae0188baa8c6718343194c2d881a12a2615c51908f9159e01581d10812159a614c2f916ce11b2613c37f00c515e62e58578984b13f41d24c2380862e92610c0c307be054260fc04317f1060e0d4824a82f7060c00b817a983b04741254c1b8056159a5f8c00b00c1165632585948b432fc42d04c1984be0b9260bc24b00aa079404a4c15885e118a609c19f00cd30462b88c0f8c9615f20b7c16f035d303616d8a4a981700e41834bf580462fd2301c6030c62175a604c4fd08dd301e011819f00f62d6c10345938046164a602cb5b0405300e0f3824a980315c4031427784260b2413b4bff842609da1bbc4d706ed2ff65df814897f70b541014bf98186018a30bc6450c2d16e62e585b897ef0d2c2544bf5833e2d0a31dc63b09352ef604a801901c51c161c287048c4318843258bbc97e70ff42364bf18c6215d25f7c02b0802159a5f6c3df07452fae16d8be9868a1dda5f3c19f17cb030c0334be382222f861ec85738186052a034c63f0ae6019e034800100cd2f7e196834697bb0d5c5bc4bdb84820b925ecc20717af15cc31f85b497ab16045df815097a300e45e84bd3878e135c05d83768beb19142fa4bd182ba05fa2d2c5cb0b492dee26b8b7a979f0b540a64bc1806a2f025e6c15d03812f2e1ec80c302a12f260ae8178978f16cc2e3c64b0b8d2f1600a80e0977300d40ae8bb8978707340e589a68b0b172c2c24bc183ae020a5dfc6310b412ef62d982028bff192c2ff4bbb8c2e191432d4bb983ae05e25dbc3e707952ed625f85109767008c03d4bb189ae134c1e74baf89ae134c1e34bad824e0b3c04a4bab82ba007a5d4c23b08552e9e30d82f88b2701e42bd857d0c92192c2c9857101aa00240324ba5804601925d1c27301bd165e31885968a1314242544ba183362d7a5cfc6c9071a1eba5cec1d5173705740be4b99972601ea5cbc4fd03a603dc2378b3300f92e5610b8215003d2e4e599846e82cb06640b24b9185c2092a2dbc60d0b6d108e0c284228c4f18343134b8f84c6033a5c6c0b706e9148e26985229717084412d82268b0f161c324856e8be717cc19b436589a20d925c4c63f0ae513a626884e8970f16245a0c64b0c41195e2688b4084db082c13646558b9a195c32a4b8584820ba25c1cb7700f52e062c485d38c96174a5bfc5dd0c3d2df659a857a96f30bb40158b7900f10d9622c836496f70d2c1bb4b7985ee2dde2c285cb0bb52dd62f0863f0b15170e32b85c296e728744a580e7141516f64ab80e71429138e26884e28b330b14174451f845a147c2cc456b8ad616f2115c2110455095e1088257044d04be2dd8642825704ac120812e8c7315f4325859c8b9f15ac2e746198c6e18622b6c56d0c72126a2ddc6510b75138e25a84e28d4303cc504461381de039c510422584220892114c211045109ae276820b04d516be30986570b5d033613180cc8d2f1a841c38696819b02cc0664b7186960d8a111c21104452dbe26b80b306960dd2175c4d1096e1b5a068c4d5031e10aa064c0d1046a0322173c2eb04620b9a5b6c7850f92152c3e64b6b8f0e1f6429787da8c37176422385698ad2186a5b4cb5516ae2d9e31185d58c7e17525b2c26109d117de2e9864b0bed1b7e01b83068a3f19142df436584ca13a21afc35f093e0d920d9c4d30a3d06be0d7823303651b5e13284e68da72d9436986d706f61b7a5b2c6cb0daa0df436646cb87020e1c3654b63832610aa5b0c4b709c12d7e01481c700f62d761008b5b8afa192c2d94b59891e2d525abc2ed0802009c17c456780f615fc2b385d505f12d56200846c96a716045a8c6310c052d3e1768409005a0be25a6c4bd09512d2e2ec85ab8c1a16aa5a4c049168f078c04447d780521f5c03dc07100f52d1601681991687010c0324b41896a1392044c0730111177632485dc967f12142364b3d802e0c1a59dc04901112ce62bd8b378c92161a59ac6490b252cce313860d0b051f5e0b3857f0b5318fc2d4474d89aa0634125417382d205cc00f474b832610ba220c74d0fae11043a5474d886610dc3a64b31831a10aa211c3fb0845) (ReplayFast.packedGroup 6 0x35244ab8d4d1a960c1452b4d4d8642295c6a5c3570f6935263678a7f013a239c6a48327064229ec52b8b5706ae175c2fc8d4a9a930c1452b809f06ae3522367ca7f1a9a0f441f683eb14522a0c27b8d5312ae00bc01b803511ce032452b8a3b01860d5c2048d490d9e0c9c20c4d5380420cd40798d51874a31c663886049a9b35341ab8a571a9f0c841a34d4d94fe35340178037006a353c193809f1a91353e53f8a3b14ae33842eb85f914f6352e04f8d4a9a9b255c6a68a3b00721ed452b4d4d82c20d1c194832100752d4e53f8a6d06a60d7c1908d4d06320db41b084c3060e1b7c010803912ae28ec0e8834707a20fb45a98a289a9b0d7c1908a7f14da0144473834707da0fac51480c915060eac06184f70d8d352e4738a2901920f7c06186cd072a0fac26c8a829a9328a447380c901861af25a9c33501e62d4a6a3c3eb068d2d4e5a9807e9a8b2d4c03e4d4381fa0eca5c7c06b171d350609080e29a7f146423c4d3d833e29e269dc037061134e619d830e9a6f1d741c587568d97009c3654d3587c60542699c0e71a2934c602b8318816300fc0584d2f86ce0cf431f4d2d80d215fa1d5c3ab097e143a695c10301051e9e18d83768e6b0dd41c2473180720c222bec7a70e6a10e439840b1804615f2056c0b1015a007a694c02700c5349e015807a99af066c3a24c75807e012445a4add816e007a4c7c4c704511eee4c787bb0396071c56e498f8f76263c0e28980970712e4273408d80920cf404647bb839e07240e689768d371a8c34f84670d351ee64a98a530f6b073c3d946538962335a2b5c56b0ca519362e1864c8f4f111421d87a68f6700ac5c182f680b3016418d46d3804e31d2212c20319de2cea1c2c6d3070a10941c1837f0f7110963da83890f750e161c58425070a1eca630c03f18c215ea692c1cf090a11ba691c10d0791337666e85808c93192406a4c6598ca15fa690c0ef073203525a9cb530745330e0f18cc29a3f039c0e7807c9a3b00ac67f4d1b86d20e3a5c9cb9300fd34662c1858f00f600040434d1780860c3a68ac02b00f11b5e13980e088b3116436b4d138026006c0c04d118052100c67b4c1b85da306a687c52f05760b7215cc2b905b9343624e84a306c50ab61568b8a9a17074403d4d0988061f5a67cc2ef19f1341e16885249a0b16fc30f846e9a070f241e382d10a4134060118cff81e601e267ecc610add0e8619b8b51074133266288397199133ee1ae835b095133e62f58c1c99ef11b467acb3300f533ce1cc85e899e304dc1014cef966e16c2614c2ed0802123c6144c3f804e30fa676c5910be533ae61d85c099d3002c0324ce7891e2da25f6c1c917d9338e0128c4897db338c65c4b4b9696059a301c02706ae2fb430182f699cb15e40324ce38c4e1702670c02d08120be266fc049067a021a2f5c5e10bd533765a88bec99b716446504cd983c6022a5a3c343168d335e12684c899ab0ed41d984bf0951334e1a982f699a30b2c2904ccf83922cfa666c5f90bc5332e1a583608b4316840a54cc996a20cda663c58916822cfa662cc73194216443024cc3821e0d0c0458cc188f632fe319858e997b0dec187437d86fa1a3a65dc10f174d2fb61ab8bec9973102459f4cb786d20f0265ac58500fd17de17b85f7071d32ce25e841699630cfc2df4c0383ca300a657c37f029532b60928127049532ae1a7837698e70f546394ca99952307a624cc1f00860ce46244ca98ae2303c5ee4ca7846204b261ac11107360352029c05300aa092a60ec33b1869047e08f8c1c98bf0e640878c5f01a932966088c1e99472efc2c64ca18682045c0434c9f810e2ce403c46cb81861b2a64ec58700c9326e0e3807a84bb12ec12e4c8f991e2cea64cc3691925325e1b484210f2d32560e181c099270cec210830c991b00ac0e38c8c99232ddc1374c8f8b12303c03d4c2f89b230ba646cb8318d918062f08600991716dc1004c8984821482643cc47190b161c030425d84ba139263dcc7b1845320e12e82269903071c0cc8bb318222e9263fcc7b17e931f66088078968b071c5a28c7b98222eca63cc259098e089a30cc03f00c91846292856089370b2c292440b8816184424d422d8c3208b263bc34b06e9311e1a18c4698eb067c0328c0105ed035e1cc80d698e70e5c1d14c51872e3142638c58500f131be17b85dd0ba131b6202826e98d70f0430585e298d317742b74c67804e31962ea8c3e98c711b431185d504dd02e612580b50172007a630cb37010d317e2cb858d010d31762d3816698b713dc248847298b3130c20e4c578806111a62ac30518a7130c20b4c5187a60e8a627c4f7092211ba626c02503320192625cc0104dd31261b4856f0bba0c3a623c03f168d31161cb85f29887015c0ef8094988300ac61fc35705ed30f620984a8889712dc2258416987718cc23d4c37966a0e6461b80d498730e5c2f44c37801e16fa61ac421062130ce188847b17df18cc2f24bdd804601e25d5c02b05ed2e9e01f808696f3073c5d946cb807e018a32fc03f0111197602b80948ca30124327c369061d192e0f18b3a8c930024043464583c611f231fc049061d18f601f857b166e022231dc051175518de30a860d0a0118c61768ba68b9701c45ee456785da2fba26dc07116f1133e1768566884713342114425871a1b2a17dc4cd0849)) (q (ReplayFast.packedGroup 6 0x17a25a5c027169e10240e481990bb62d2c2bc8ce89a0b073427e8d049bdf0b1c2914ded8ba630fa6f5c5db0af22f926f4c4df08b9379e0618de69bc70b6c28c8550851f09a41474b9b9afe2362315c1970c2b00d40eb8b9a884718ac30a8422843b05740ea821d030130ee2428de28bb30cec2108401090a09bc63186310bb207ac61d4aa1881210045504de786ae17da6f2c0a5003d378e01684090392318a0bfc211042a05fa111c16d04b20aa41114de1847e04b26efc0af04952fee0e68bfa81b7177460e40b5816a036a6edc1111bb5310e101810d1885377600e81789bb703a45e74c09839a302262dcb8d003d0e8e1cc83a2978b124416d8bc518b534162428d049bb316ac6d2cb891b49375e5e284729bab03f45e043a381d60e8a5f6c2ed17d9374e16d83db029937460ae8dd0830706940c14dd184e6373e0ea81c0978b3734103408383b209cc07d8bc5010537365a085b29b9714643c5439b80ea0e6a31dc409039211b2164cb8d0c75036e16480db0259283e2f7861e8d43012c02b83328c27184c3508a0e874b0e6407783a49b93135426b8057063d371e0788a409b8b288407b8a1a96ef01fc5bb82f698e703cc6394d178676345a1cdc39b0b7d358610b821301c135362108d60872b13641ca4d2389ae02ec1254c2b867e30aa5a5c02d169531ae0e98d4c98bf03ac62f4c3780ea30da06ac0ef01a9179e19c8c6a867b0cf42f34d1183a23442636c02717f119162428644972f01c45cb4165804a0592097c24d025d194619e865098c30094636415b8062056a15dc2bb18c110de21b8d22884710dc2114dc3806e0c124c7c25b131d0ab626082ac971b135c5c64221895208840c04dc185b6080a6dfc2c303d13476242847a87830e5c1e04cdd81e6337468e40118022162a262c4c508292cc62268b3087d30fa41d94d5b9756356c68a4dbd806e020a6ddc325175136e61978ba89b6f0fc41a34165841a08240b24db5891e11b2694c0431a5132e60e48cb89b0f03fc1db4b4980920cf46c38b489b6712dc217845e861f309c1874c6798ce15fa6d8c3670725328601f8ca09b5f0e5c1d24dad839e159a6d5cd6d0afd36a62bc8c1e9b4f12e42704da580c2002c0b34c11865a10446054bf580462fd46088d549b470bbc1cb83390b7d3686021864e9b3f010c2bd85dd0c9d3676019832506092d2e5a5826e99cb33942ed4d9b86960dca658c39719613666240846c9717071c03f412f9b3204bc329464f8672193a280c0b3019513262768500895f131c5c54255895e110c12a84c89b3312c410d4225898208926cbc1011b25365625a84e09acb0b3c2914c618a5e146e275851a97bb31845ee4d0b868635925bec02b1a162ddc67040d5873203545be807c9b27142c1da4d91898e2dc2114c259098a05c41144565808a011c2b24257898e095a6c7cb8900c136362a986569b17081c5ad807c9b13064c0f44d8796ea3072317c47f0c5e0efa307c5910c1d36160458cef040532de1cb8cb69b0703cc03e41a7806208740d38178849f0804127820295ef2bdc0e5899a9a5707646954d81838a2fea6bfc10303b535f607e8082993700a464d4d7b8a1a12a264ecc9d188d35e607f8ba29807092c6018271038135de0cc81c7040d35d61f283ca9ae7311c0f18d7199de08020edc03503b535be16a8c2083b7076c0414d6d97122f926b5c245035935966b280889ad3012460e4cfd99fa018a6b3c2d3029935962c7863308f9358e00d80d10635358619d8d4896870ca4028831a8347010c5a18c691839056e0d1815b02f1035607780d49a9b13f45c94d23830a336e1fd82fa810f0cf404345e78ca2012466d85e698d7010c1b48c6b061d18fe1908302810f177459b80490c7e021c1b38d229a93010c18845d78bae352404d80a1013e35344ef88e712ae15fc01f833d1712298c5d28327033e29ea2ebc5d71a92354e1f983469a9b352405088e7013e255c011807b039e29fa6a4c5d71a92354c473832f068e0f946a64d538bae354c1f88a831aae175c6a98a2907ca29d46a4833914c60c840618d5f80be357606486c29aab073c03d4d539a92354c4ab8347064235526a9cd491452008c6a980790afe2e241a38321183e298a6acc2db1a69354e6a485d710ba217c07283b306b633526a4ca290bae295c6a98a63067229d41f28d5912ae00ac6a488e700862fe42b88c0f0ba601e417b8d5b81ca30c26a4cd5314c60cf46a44d599aa63556531833d012e277a6a9ca291aa6239c0618a570192175c6aa8327068e1b0c1f88a831aaf124453f4d55818629ec0cf80670ae2174c5ab8a7e9aa7026419485d713be0d0453a8ca987ca0d1a2ebca6d0bae298c19e89df0132025c04d88e712ae28a4367c02301e632a22ebc6cf0bae353653a83411a9302644ef45d78d9e29d41a089df0bae35325f8c34b01760dd22ebc5d711ce1b3c53a834113be29b40118d4918e20d4c3678a7518a229b22ebc6cf14ea29b44738a7f1aa600841a089df0bae295c1908303006e00e41fe8957147607441a38d4900fe160c2bf85810c4e2e245df847108da13dc54183f71452308406181fd17e21f5a2ebc3410bae277a6a9c34113be2d4c52b85d78bae353604b89568baf0d5c1a089df00460bdc2eb8b5118a23526079809b14512d4e19083048d9f29b453f8b530d9e) (ReplayFast.packedGroup 6 0x57c0c881c0950b3a1c4d881c912f91f560af801e8e9b11943a6845a8bf717ec55740cf80be033a21fc43f148d1f4e0af81c0887f2a3c21f44418882393c4b0444188822a340788a84888303b40738aa8887f258c0748970886b10d422087d5087e1f4a57bc31306ed1d1e57b81cd039e261a0c5c18b0e8d32461318b8f00d635aa167c3cf07920b3c1f5852098c339d43024bd587d62f7a1d2c3dd09ee0e92550c02718911f460138c9117651d2668080f317a9089608b8cd882db05b41124747830e007a3a1c02b196a2d52326c64d156511c65a084708bd70bd4550864d15a1110e19c85ea887f10ec3a34435887e110c3a284350e91110e221843d0fa110fe2228439087e1d0a326c64d1546101455a464d8802100c54e4315971a007c18a80bd06f1188e11f8231035914163118b3e8a07008c62444ff897e2dc2276c34d01c109b630c85710ba6318212cc4ed09fe1934136422584b2089224ac503092a14123e7c5390f9d2dae71e8b6b1cfa1e2a2d0c0c30b4139fe019832500a201ba729c199033e28da71ec5171cfd19161a18644843f06a410f4cab8056394a05bc0b71955164e03a85928c5f0cfc317479f9c7a1e7a74fc57b1a293a762c48c0f19353a6e0cf80689b1f066401187d799361f5c2bf800b1b1d3a660be8c7903013a5e1ef8d449d2b0cfc68e4ce985de33a2749c1c902cd37b66238ded0b112e8624481e3174139860e884831cc13a462c38c1299b30d0c66c4d3585b6030c69a4bfd97fa1632747c31700b231da746c9c7090a27225f7cd6917de1204210833b08f531960158c649d170b3c2904e89897a1072743c1c7039e2b9a742c1cf14a93946728894a9d07129c1bb4e819cfa2dac3efce7d0fbd39fe7408b6b1cfa39fa740c5310a7214ac3c647df8a8a1f7a73ec54b0a6a39f273fc5310a521e2273ec5410fb939ee11e84a706e939e652a81c912f135c66b880889c47388c2c54e778afe17546204cc598e603cc6628605000239d62c28cfe9ce70b546c24e7187fa34ea16cc2d902a134be685858b0a2e178469783c69cdf042c06f4e6d966e2d1a02dc05b085539ae2428c089cd312145fd4e6782420f2a71bcc3f004e00fc71b85da989f073c6c185830c4e313a732cdcd1b81398e6dd8c531b39376e0118ca5994a3552665c581177e0f646ed41db804601fa07dc0fb03b5063e0c7842c897312e46654653888a194a211c4cd07f6108a3e6ce631cca1e0429c87cc9ccb14dc2a7878e9cc7152c2a485310f09398627b8b9899fb289453480f312a5317e0778078869f00fc0878c5f000a33f2054c34f016e02a272fc4b909c9397602b831a9897312c22e441183322d7a0bcc23b045e085410881c30392205401c818102f210440d845258a4a156209ec23b0472085410981e9038104d672e813d026a1c1a72ec6b5027219a2677ccef17f5396e07e8d6098b703fc6b040818102042a61ac0571869003e073800e986b34c46b18c5a8b431684033400f966a0e6c0078c34875303d41d44e598ac6157c26f851d0495395e2788b989b63074c70a4625883e10f46d8831e843f087c207817a81b738645aa800101b6187a2fdc0e71525154627c8e150aa217ec312460b824202522f1c12107910efe2f1860b077d395609080dc99f30cec67c4cb5996a18a22f5c2ef072e17ac6d0446b89ee11aa5bfcc1d16fe11b230ec27302150ea627e83a88bcf0e5c2f345ad888e16b430e4c37986e17f2729c029145d346e4dd8d1b135139461ab894e9c9f2634074896e9c9b039c5094dc781e6371a725c0f314cd0f0e1e183749c93142c7014dfb943e039c506457d8afa1ea43d2843d0e65106e261841a951f37ec54780f1150d391e0798a6a9ab70d5c5354bf9944e03c45234087810e0f942bd85d11ab52bee5fc8a2695572aac07880f715892aae55580f315f539161ab8a68852f0a5c0714e4380a20ca418c4a4181e62902720c0c3144d38fe0868d78810f0f940434e3d8f3615143ba4e3b87ca0eca71cc0f30b95312e1fe8c4a9c6f15e45fc4e3580ca37b42b84cdf822e337a231c4d509a2118a719c211042a05e2718c0f111b11b5e07f86d69c5f0d4c700490381e203cc4814e2d87e2157a715cdb709ca1192714c65709ca12e41db4e27864e36da712c57f1c472e246364e2187ca387e19383469c3b345c2ee857a9c3718e403c4e19880212046314e1789e2382270ac4f9174533d667a84729c2713dc5d143a7866e2d441d3431d80a20c72235c48308d533f601f8cfc9c230d5c52d4c6598ca01fa5d1c48308dd046e26884d30ac103e608d80f9174533d60158cf49c1f145c2af4e0d8b161784328408d821a02325bbc02b06ae03dc5bb4c6b81ee31aa705c3570f65374e60785d31ab5044607381111ba5382601583b1076a0d4c0728b769c0f0d5c5104e058996133423c4e0381fe0ed2187c043061d22766e4889c9c030f941d84dff87fa06ac5ce4c2797661ecc2bd857f0bba2e246134de9833234b464d4c279a2e010c6134caf86f632ba6d7c3d51b5d060e0c18de89bfb071c51c4dfb81da039c5554b5589022d520d1c19f0345047e08f865c9bf30f6c16d814e9b8312446e04b5d96ba35526fbc3fd183537d60738a2687370cfc1cd4df3839a13f42394991839a26426f8c5550a4132f665e815099d30cec2df4b4f8676))) (q (q (ReplayFast.packedGroup 6 0x1db43e5854b0f051db62a285430a7a1e0229bc54f0a6e1e423b2c52b0a861e123aec2d10a4519263e68b6d0f8a14d43bf42ad9c7a39d45b582ad0a7a1e3a30cc00b189917b62bf8b890c31164e07783990b250d062c08b51177e15ec2f680f3022e0d043ae8c728b2b16742cd8595166e19223b1c009193d1d8608b8bce8ebf045c6c2475d995e30aa3acc0bd06f11d5673b8c9a8e830b6c1f0877e8e6f03cc74b472789b21f141a287a88dab0da436a4711845e08ec0d88e328da7009c672826e8d2f03bc46946538396236230ec0f11491103e4558da112a10f36690810d0799089e6348d1683d31874071415b82ba075c01781ab02fa2ee4207822702b608c40f48bff1799191e05380e282eb009c0ba44af833e12ba1d4cc8b0aed09266a083a881eb03d46b740fb91a603ec46c41298492090c0948bb0867b0cf44db46439512020c56d4641872e33b466f460d91a6020c46c45f38c96078c67745cf85aa303226ac07519e5118626a84d108c1170e0148a188b7707545e64297852e03722d2c35d081a34ea2bec19b18ad15ae0138a1c8abb008c01389688aaf03dc612442d831a1134216413b98aa2ea209bc70d1a4d04d609a813f027604dc338455389862fda288ce43168636e41548b3116de39fa271c52707f113262428cc0896310b42be44af8336235a18bc3e5175e335202dc3210632016c18b42a399f638ea0acc48f180d02060ac82a3010112b62568b2309122c9a256c485091e2c9224ac23517b5118e733810487eb03a450a43c3845e08e4174439f83c60e360158c8e871733845b3863a86c7073451342b99256241427e891e856f017c19942b582020fd2159c3e71b2d0ab629c87de855709842ab42a9865e3a0214fc2c71be1046e08d8e588537118c60a4179839e05e2145c2ef169d038607087d4851312fc1b142878b4a17ca142ce851cf10a0e0778a8a84ff097c161427d873233a2136c18d085d09ae0cf8c9c84c70e241c58740833b12f420a4175833a09b20b5c16b02ea007a12dc23517090956666838e84a7127c288415b8466089c0ad4155807e1b4a06cc15501b203c407a894e845327546a689de8447088c114875f0a621d72114c5370a921d92111c7610ec614cc3ad421b8aa6138c1188520834f12140e78aa903c600045ae4177867630ca0b6c4b50aa614420b1c15d03aa069a0aacdc51289054e34b8389071a1d6206cc0d914823a1c4c540d99b8a259a026c04d1bc9033624a856b043502be05d83c280d71df4057877101b2054c3aa806b019a1ec4145827f0e221dcc111873703e23a82066c2ad02da1c4439b827d1d4501ae0a98755015e1dc406c87af0f4201ac15584af019901ae0a987550f5e02bc3b8806b0c8618343be87a10a9a1ec42ae84ad14960a6c15487730e220e7c264415381b21ebc057877100d6191c2e786430c1a19042e1877d0f421534129815302aa1ec42ae8a4b02c61c4414e8773056a09aa0b1c39f092a07dc234873704521e8a0aac15304b608441568711028a320c16e8727056e0ad40fb876d0ee61cdc56e829f02aa21aa0a9c289050e1ec4156871081b32e7c3d0406b8f423aa43be87a10a9a01ac39b817703ee1d52035c38100d61e62066c3870f2902be3d787a10efa153405783810f320e3436480d90e6e01ae03580cc81b31ebc32987ac815f1ebc3be87a1071a1b2412a84b10a9a094c32186470b76173c10d80d90e22051464182dd0e4e0adc15a876d0ee602bc0aa8b8f0e6e058c75240d98f5e094c12a86470b9e0e34364854d01b204cc131873703fa1eb206cc2b905ba1c9c15982b7056a054c057876d0ee60364049812884ab0a0c14287110f620e1c3ca8381075e12fc7534177870e09543ca87a302ee263a0b6c2ab02d93aa61c686c89d4f0d841a587989d4b06d43aa4ea383e21dcc750c1b50ed91ab6534894f11be2fd452d405380a60252355c6ad07021aaa743c0f51291330662381e3068633022c3c5870c31362e16a80f11b153a06019830495bb062456e4e7d805635522a0c7c50f8e15043bf43f587ea364a2dfcb370b7e00345a3479788521e5a318c4050c6139c626b84d5062d377e2788d24980330046094d8f838e363a60dc70d1835188e3118c188e4706640128c9c86570b14098421d839e2cfc30f8629166e16145a380011aa901be028832b00dd032e0e481990195062e6088039173a08743988db9069a062c0d84221807230f4110471d96922afa386c1cf144d1c1e38e870b0e1a14cc383471d9bbe1c8c29d871c9bbf14d42a687209acb1dac6b287ac9ae70d040f1851908fd327601f8c9c819712146b940ad815a032a5bfc48116fd34462408d109aa30cb41834c9189fa3542641c137057102e616680b895bb0b346ef426384c632440358b8f02c209140978431036112ee25d8c82817b02f456e47a786961e9a6a0c3531ce11efe1948346842f084c10b8d40891b136424683690f7d39d671e8e810f21393e0118b988c7b18f45d94e198046068a709c02b1c3130ae1ea83c0941f30ac5078e129c9b0c8472e4d6b97662ccc59f4aa983c60d0c6b84a8f809239b236fc3210dbd2a3601c817e950f0bf41af49439c9a2a1a161c2c305d117ee2fd89948aaf0b1c2ab82e88fab184c3ea894e8947128c1b047d5928a03ac4a14191949e03cc50e415f8faa) (ReplayFast.packedGroup 6 0x26920bec15d179213140be463189e238ba192c40f02660c940514591946e2d244bd442587ca353a192c40f126e18c419281e306860cc47218b430f9e36dc738841f084a16444e3848b0c7626e41128cbf0e1518ee1a1882503c60f941b68cd508f6330c31a89630b7203fc6c08a468b230724242847b0c5a18d45a085b90c7637044cf442583c60d0c4c0848508f623cc31a85b90b222fec66c8e3f12ed0c960f18631066204cc406880b07ca36dc40a8425138e0b6c1f187750ed20c94161442583c6072421289931356399465c481592f61f244c0480b902a202c4d387cd1371202e0e484251346264c204880a884b12140e481e300922cec2f984251a16162416982db0a2e2d0431d8987133e142c716481592f61f344bf480d8c620cc41548db9081a0d6c1fe8db7101a20542458485138d20561988815104e209425448159b6e078c0e4880b1952268c4de82db084920361548817102a33ea405ccc7044918c609986311272250449f880b127a014461d893a90170724406880b01b624ec477ccfb05510c760cd848903920c740008aa88c6323bc47889530912251c0cd894d1686107c4a5802d0c6123ce661895a91e323bc099805112990c760cd81e30912072418e48ef9692254a44dc3e5076922664db8bef137121ae01f8c47018600940cc8c848fb7311c0618e9080d301a42c5440f85ae103c51047638e46237a207c09f081d15ae2458762881f253c16bc56b081e251416b87da903f0f9471d8bb507690b5e4e683271b6e02744358d7f05ae122c2428ad685af289c0f182d7188e16245a086219456286c1b18e1485af23c4477836305ae188470a438b890a0e2a3edc9cd103e32a43ed481f8fb60d1440f486b8fbe235240fca1f0f92289a3efc72314311f6e50f87cd14451f3e1968ca90a21103e04f856b014224dc1f988ab0f9e387c20747cf87e6387c4a687c912a91f36706864a8f9312140f180491a5e192a207c94d081e2dd4623456b8ad628842b5809f129d1bf65a489d68ad71bf451287cd0f92251405e89cd11aa067c2b58c9c817b00dc02d832116a6358c1ad80bd19520dd23e6ca25139a1f2e5a48a1e8f9302744a24051968636ec59880511cfd1bf604f80a112a624dc3e4894b0dfa22aa3e4c7c907e6353a37ec6fd04d51f264a987c5926e1ef65a4894c863b2aa4100800b063a16ca243c487185d1ebe36f805b006e135c5a9461b880a066c30d82f88f2f078c5f789548993260449c84c9115d1e46154832f1b361e5a280cdc9103d0c961198dbe863b169c3b9415b948a020c508402f805e075c6be815a800b043c0024051864a00cc6b1831d0a0202cc119842b00a10c763c8831c815302a461a4791885608cc05641e7824e079c32e469781f21a5a1decb370779197e482840311e5192646381e3120d02a672e80a90c332d8c30541678c32059a0fbc1c303ee36f40728c208c5f1e145bc44af895e238a2f4c0c31451161e16a864889df34cc0878790899b039c46944cb883e18ba205cc43029107e60c4805283df07bc0fc85870cbd0fee23f85e908fa11ec27783fb081511fe26584cd08fd1abe0138de6843f05740ea821f18051aa61ad8323864639c425443e982020fa2352c6a90d6e09ec35742559b420da412a4597848a378223cc0c3128911d636486a508ea1b0a1e6cbaf19f50cde177839900e20cdc2cb828b0c5a177c2108cf9192611e400483670a2e0f3226ac4d50bbd087e10f84a88f4f32e45c38cd88f47121473581e30c5216e45fd45f3890a17ca3d0c19b0806375a022c04513f901461928051063a1e9c6ce479d8b06189c604479b8396073c523479986960ec2022cb0f1aaa15ec59b85830c6616dc44c8045161d1e560e7878500f51e4659c8cd88f1f2f0c52381cf13111e162c187850af51d8e28c8d6481ab075451d404591360112002c0ef01aa00143b14045808a2c42054c3191ac602a2327ca8f0ba101be018806e8c0335c4100800b18ba16ca2acc42106d21ef2141c029171503b61418af301da2a4a141c0f7050507fe5ad81fe8a4b156429245578c9e18042ab478d9ca61cca3c2c5b70c662cdc02247838392073c4bc4781891e081a037c1ab00dd017611e823b00ba2e522b1c02d06ae31bc32845598ac60b1c2ac43bd877a12ca3b2c48f0ec9128e24e84a2877b19141de8cd88ee7066c2018e928ee3127c20b47658806335a058c0c30161183e1cb873684db116c13684648783367c5bc42bf8c1e0f02116c3d90f3506160e7819b1a1101160e7848503c60d0c10e81a7168e19143258cd9049e11ec0c28437008a0afc11645538aa61f3c3c1469985ce173c3bf464983963014693415382a61a62299c7cd0c9214cc2a6853b0fb514ce32487cd0f1614cc3c345bf8eee151c3d5411f9b92047a258c431096114de2a185368aa715143b244d789ae154a259c0730b7d033625980cc8edb072c6c5470b891635ca384cbcd082d19362f5864c8e0b08dc12381b080d71e743ba853500d51c0e6c883b08d3334dc34c470182420a5a294c7c50a521f1a2a4c5430a911bf6013802b11551bde3e487c70a5e1dfa379c0151bb914a629487c88ddf1c24381827b0e0102a6054801e8ddb19a4382870a8a9315242a7878c8a97152c38486f303e21bf22a5c54b03ea07cc377454b8dda07f437b45418a82)) (q (ReplayFast.packedGroup 6 0x10140aa8289064a0c740508755063a37b4105431d83c60d0c050831d0052071c31e85c2863b23d4011831c864b0c9401487230142185a192c1e315ca1f3457183271c3e0fdc2b58aea8513078c0aa806d051202841928ded116e0efc70f832707ee15ac45f428992f237b405088ae82ab0d0c03980a102aa0e3c144835907ba1c8c5d0839717da24aa144c289041623d21c7c62f071e1c8c646891e880b0c6c0e283ed080a028420d84c90ac637b43aa820b8056082a2b1c601038e1c8c1cf8e1f122113260f18343145e071c64d863d0af62cdc70f864b1211106e036841b06ae37b4457802d1c3e31d417b8b81168d106e1928978880b0c6c05081550b220f743918c8d11c50f760e381e306862e8431e890c871f0a244854155835e01b40aa83250e460d5c45c819b0912101439d841b0e8905564bc835702a90c9639188b282ab25e451b8155115d0c6e0e2807307ba0c6c26480a1064a0e3c2b18c9b0af62cdc5a3800d1961158e0508762871f071c0f18343193618f43ff88010f0a2492192c32500460e3a265c5f5162d13261ee831b0686078c0508591038e2e842b14359838e078c1a18ba10c7a248a18dc06d09920c6c05081e306b2132c39188bb117e07242428a0e89971c8c45b435987ee2f7a18dc4c900da02840d78723116e22e41cb83d303c6066c244873f07ee22fc28c8359116a0c8402d831b06ce132a264c97f014222bc623858b0bc236844bd83210992107c18d43dd87da2f7c1ee4325841623f4010832504390f76050865907ba196c39180a107da2e8464d857b166e192c6a789148cb702842c8c28911ad0f7605083ed07ba1c8c05083ed0b22353c45a4591969222e21eec1af115e394c2c883211a8e1cb41ee89848cb30714036862f0e462e8448f462f851223e230bc9210ffa1fec3ca460195ce2234445862f11f1158e31e88e287f724445f78920877f22d42b188b286b30d0c6b48369077d0d561aa835907f517d674e864a8b8b245c3fb87f50f29170e3f887f30f2a243a2b2c87f10f61e5456844f590e221b43ca8ab487232d2448b41c5873a0b5c0e2839109ea15943918cab071d159646b88d511b60fcc0f181c7071a387c46e44f5872207141ce82d709ea1c8c50c83f317bd13d646b87e90fca00a43ca88e48933029c6bd449789e22e8a1c8c39d05ae02842e18841107a1e54513438f94722114421879486d70874551431d9112221c3ca8ae0838b071418e8a370e46238a18ec1c5073a0b5c1448ba111ad0a260118e531939082e47e87ef0fda1e520e2c1c504160284512839d05ae323418e8ab4841707140508a25073a0b5c01483431b720ff40f1848903361c3430041c58142286209cc34b1a05044e207806d00d2027406281c5022621ac08980fd11b604e4086811701ba238405383e51c760a241da41c5813a044c43588d311b6043c09cc7a711c9044e46b84c5145d032e012803f0332321a062c0c51cb6044c1968dc306b60d4c01b8d5107fa16942188d2b0272032c52341398112216c2544113806e03141968dc306b635f407e8e5b1a560c5c51681e303860d0c16a8a39146a12143af40c5865a370c01b8d510b4a10c401b8d2b018a291c51680cb81962362062c35b06a60ff406281c502260224509411385aa078c1a1810f0f7a3614061848511c9031606287bd10c2218c25440c58186235a044c2d503c60d0c24281cd0be6080c6c285b30b6216d408b810f022a044c5a085c7166e17bc2f8847301121914702847b09f213d428d80470cb2196c2e286170bea082c17d849709320dac2b280c507220e3c1268139051901a634e80688d3f12240e68b688d3b1dac4ed876b013a12246bf81330ed21a744ee81cd13a108a6099876b1afe027411488cf13f2030c5038485039a1a760eb80c90d3d08a604e81330ed602f46bf81d7085203243b4869d033e019c2b785dd04511a7646588c711a210840e6869c8ed71dd404e876b0f92131447147c99afe243457a80c30f7a375454a47bd85aa043c07487bc8ed702743ba8dd51afe1dac0f184c511b21f24472476b8686078c24487db11d623643b588e48f9312240e68bfb1b9a2d523decbfd19b11dd604e8775017a078c3de8c470b1e16dc3e48d7f15f239a458d47c99afe29e42f98a448f7b35fc48289150be624aa3bac09d017a12240f183431afe2d243ed8dd5122e23b4480876b839a043c739406980d2276c04e81af139e12240cd813301921a343b4c0c3118101a604e876b0ed206bc20c8775063a12240cd8069121e10143a2477591ae01a60618e5300d2311a3b4c09d017a1da43b5ca3710d6238a3b4c76916921c8c46e4769969228c2262c03f098901b6036894e86370c6c747801316a50c961fe8d5080db103c192806d0ecf04cc051439587c60e52394c3210072016c5a9870b869618ee1ba8059848a10ac02c44c59c46311a19ec9ab189226f2164c899134501b6036893682fb1dac39481fd0ecd01b6036817d1c860cc465482c882fb01b4198817c86530fc4724417d995225343e6895080db01b449b40d1865232a2036c03100da390c5a1832901a232a418a406d867a01b4385894c80db00c41f28ca9098a01b45a489a7132618ec0e1817c867b0cbc654833c8e172d243e689b6867b25343de833c8c7730a45ac80011cda187a262c9bf0f92) (q (ReplayFast.packedGroup 6 0x13241548db909860214112806d073a0d841a58e4304160ff46088bd512aa0214036894d0c9616245a08b3f08d607244c2413b865e00cc09d4225899208946dc83fd043a216442d88ef14d508966dc83fd043a0aa4261839d06c20d2c7218224841713246dc83fd010a1444105806d043a0896530864b0b12303c18d8c11193628e2105c4c90a2236e41fe81e307be089410582c9057e0da44a6420b899236e41fe8511044a0d0c60883a3129a192c105858912fe2d0466743a387be26e44d38369057d0896112821d09962c5c5768b4918222caa112c0f307be045c1128cc5057e16345df8cae857f0d0c08b82bf04490d3e31686350c66303c2dc8d1919e201f20fbc1cf090a078c1a18d830b0615ec3198b3708fe34743258785083e2d0c447415b86a638ea065c15b019600441a1808503c637b41d1840e82b71314065c0110196287404283f70196103c1ce801102b6304409e847c82b7032c00887de8197311c2c785b703c607dc0ad80cb069e295452784851afe2fec51e434f82b6030c02f801107be032452a8485041d032e06180cb03ee056c1fb834315c212cc56f87a3069e190a1d0c3a10d9907de0ad83f71295056e27a81f718221dd43ed8a69188e030c2c68bbf0fb60d0c1a780f502b507de27a803701860fdc25987db188e032c2c4858b0b1a28dc5a08b89177e354403383fd147228cc0fb8b3e89eb017c264c0850022028a259c085073a044a23ec7cb14490fde02f808500220fa603b80a2877b0b6c1aa43a38e1a18f21d0c3450d790d5606183df0e910cde1968d51060a10341b0834d01c50c765918d4d161d0c1e03e82e3966636620e9c0f103a613e45c942bb96c6070215ac32116a6135c183426f987a302a135c0c9041f1b0c1a286dc841b19ac1a2867084170bbc0398640838b03ac0878c3707450556210870e827b30441058728811731c46284011813e071413780a1002237b4472401184de04cc042815502c207141768073081e00ac045803f027a311c106820f0021022e0e28133010a05540b0826f0142103c04582b50f9a0aec13583271aa62482135c1c5026602140aa816104de0284207802b11ca04f413588a8857700ac2e288a302790ad649288a7027909be0e282ed011601cc05082b5057600ac1378cb10af6355215dc1c501420ad41ab82ed01160d0c03982bb072e0f4c65885c10742174431984f109ee13f461f88bf11620fdc1718e0f0c890aee6f688b6856b07140998085081e00ac15a8d550b0615ec31983bc856b0214099840f011609be1a181e3039e18f447041c5813e07120f7c1e3090a1914237824f0406343c32a82ba8117027c045413d80560bb40f1834300e6311c135863d03de16242c785d30c6609bc1aa8baa811707140458ded0266021419b80a11c161e6c34b85ca811704cc0428337038a078c0508343011604f4623863d0b12073c60785d31a2a2eac07283531c7629aa09ec02b0c2e0fb4042831d03861e6c09e810107d20ad409cc139062d0c76015839f1c3e1712045c133010a0cdc0e2802b03c60d0c18e8133010a0cdc0e2802b0142185c0998085066e071401583ed0142022c6aa8d151a4e24ac40380e50f362d2418b82b50b8a110e1b68d028117078c1a185830af618cc59b808b021a0f2c28b864508fa122449541c58266021419b81c50142236c62380230b12303c6aa8a54877b0d0c1de441b83921e82202c1330d310fee0148e6087bb390447243bf867232da1c8c3db07210eae1fe84348723122c6f1438f868612ca1b5c64f18810d66015821d039e10041cf889f11421e5219bc1c500da02844a58ded11550a264df8797134d0716016828903890c96240833685130a240508c110e520c941ac802314f2215c429879486b30c9446e87cd12450c965a488dd004609aa18dcb4914f10a2660880a105120e74105831b00460d0c0f1831d993a18f40cf81cf14f10c6e46e8b4911c50a2605083ed00720a246a7805c85130fb4608803905120c74605830509ae0f3402d831a863b0a2401183ed18220c8418d83cd0e620ff464e821d1a790c6e01180450dfa29a2144c0a1182200e41448c0b060a0ff426b805b06350a260508c1106420a2439883fd063708741c8892a85130a2448f880519f50a260f18b4907f61fe467d41c5805a3044036839d038a0a24394894c85132534105cc1100720c8402d8b5318160db42098360838b254c18587c4805b082c0e28155051207140aa802d0416288418d851101450c6e50c831b144601cc46a8443143d0c6e6dc831b0bea2afa18dc3fd0439082e0aa8944805b05540e2802d04160a2618d802909ea0a2443a88770f2a2b1218dca9d10d2219c551802b0f29082e0aa8965005a25a40368357071625c2016c1c502aa00b418d820b17aa288451380291cc228aa105cbd5065a2a7c553820b15450c6e0168155038a01b45ea8975065a25c4105c48309ee0d1c3d5850f07561034181417589da09cc06c402d838a055401681751432082c5d08ab305131c34705420b958632345574175805a05540518db907fa05d410e8ba115a105d66dc83fd06d500b60aa806d12ca25bc105896906ae00b417b85d10bba35a44b5828902ea22b2144c96f12d200b45a1841f0912186a105c96503c6082c39188ac841725bc4b88e6317de25aa0aac1c50636) (ReplayFast.packedGroup 6 0x2f5452b41159c760f9424a8555078e32a4037832116f5013e042801101aa0b5453a804f11cd03661c0867681ab00440188a48810b0274002408380222922002c085000a028a027c0c307b2045c6508ca3029d0016041804f000902f61978ca8810700c4008804f12ae1e6c53f80d900fa160c2c085c9177e292404183df14d9020e16a80d9179e29b408684fd051e39ba027c01114fe0044018804f12ae00443cd83e5175e292442e88ef14ae00ac2b38a7b00922a0c02ec49103a5013e008804f00620044022879b0c3a01f42c08a4914ea2efc3b0404f87b229d2018c04f002200c40028a6d0bae28541ef810f073203ac2ca814b013a00b2002c01114da175c53f8957142a073c002403181060174027801114da29fc4ab83df189e073c6c18a830b060fac31380bd17aa00c453d8db9091e2fca05eca6d06be295c1ab8b7d01aa1d5a02ec083009e0172056c3d907be2c8202ec01114da29fc4ab8a75039e02b2027c11502060274042813b009e0f9444d8e3b0252142c2868d0306962dc40988037017a1b7c02e8c2c809f04ec08a809d0192004401680850256048c0278a831aae1a02027c01107e2013c53a413b81060452098c3e51a0601b46448b7a817f02fc0a380b8822b004408a82d30276217442f85d7026229fa09dc115065204ec09cc32901fe316c1f281391c7504f61a58cd48277096c042832b1af104560088a7f0022045409d82db10ba217c2eb8a1512ae2a0c08780e7039e2f74473804911de29ec2b38a5682770454008885d10be175c098ca1512ae043c0738d1f17ba16044738bbf02920534477838909b6295a091c10f022e2a6a08ac01101fe316c42f82730dae029c2548d7b076e131c1584113839e073445840fb8bfe13f412484708197123c20d40b98cfe1c940a086ea81630f8c03940ad8682360a046c3e3041d022631c8d5880e71244107405d884a0172037ce3b09fe226a036c3e517a635d2028cbbf1ab1013e1ec81170cfd013600888e6808f030c45540458022255a019c015066d00c600880b111cd00be0088a74805b17a44734011810a00bc018840f002200cc50e802b0e1a00b42b28e13144d00b6042802f0062103c00880770066287409b857b166e2d1c02385830c6616dc0f1870d071a00b40658161068610c45138485043a069c68e824f034216bc66d40338022032c01780850062103c03b88d5005a36e460883fd00a2087438e8ad0806300cc04e803080670044065802f11a900c60178085005a0e74008834300e600c450481070faa0e64019835f143a0d5c0228a1b03aa1bd43868944808b0bb41b18d0500d900ce008839d00621f54083802f1412032c46a8085005a0cbc09e8c11009a10a44b7815512d500c600880cb005e2354042802d073a00cc1af8a1d06ae0114018897106d62afa018c011005e021401680cb11aa0e74019835f143a0d5c022804f1436251401883591bfe0872027c35703c60e74017801104f20d8c08580d90df21bd40da804f00db2ddc4b8404f83c61214735879d0c3e04dc06f8b37011a25aa022c03103c605740428b431c860c540228a1b03aa09cc0b180ad00d9011613c83630216036437a86f9036a36240918e6e806700bc042802d0022032c46a803102ba0e746dc82a9027a30441fe841309460d84253834d003e00f40278045006609cc0b18dd10172038a019c03312cd0116017801104f20d8c0198971008a25aa036c15d168601bc15d404d87321c34077807d071e15ea022cb7f12dd00ce1ce834300e61c345a385890b1e303c5a085b70c6601f403d80f71556001c61c81ee805f00bc04e8032805f00bc06588e4806700bc01980cb00220214022839d00da13bc47288591426022451c803102ba013407d86d71af203fc6e880a7059a0c5c09840fb83c6291c3cd8587073e122c53087bf07e22a02044c0cb11ca078c1a18c8d038e326c53c839f0b0629843198b430092107c540848b08f501160178a6b005e02244aa402f810a011403b80fb073a01a40898d7f005e00cc022808501f60e740348431022a032c03b8b9b0225045624281e306860b540e685f317f636142d985b1022e04545a08b370bde11bc70a8b3f168e347432283ff008e146c5dd82fa81f7011404e80fb0196237a07dc0450066032c1a183df06ae1e8c0e2838b013a03ec46b4045806612140f18343010a01141ce806d005639f410e81cf034e161c5cc839f069e160c2038d1d0c8a16dc21b84eb1b8218da022c033090a078c0658343010a04ec036802b039e0e7c1a780450c2d04ee01982f506be12141ef83570f6e0d143c94045808a347420f8b42811338e4019c0890066032c04e88da818b0cc41a3408980660214044839d00da211c52a884b043a1e143ca81cf034e0ff40108cab00fa065c0788b9d147902260198a4f0066032c46d8a5503ee252a024c3311b6d00ce019809d0066012406588e30fce2d243d788dc809300cc0658c11018a237c019832d1b8600dc6a8835307fa10c41ef80cb0686239404481c50c1900ce04284c91b720aa401984c306a6082c112806d073a128c1b084a706960d3472182bf02760a24042806d07be078c1a184850f46071416480491692342c4c689610a2e05740ea816304e637440af83ce859326244af82731ba205740ea816301c6057e0af80b8857f))))) (q (q (q (ReplayFast.packedGroup 6 0x2de2114c09d08d508965858b1f1c3226b2105c4810ab108261778339199107ae0f581ed812e0ac20f5c4cd11550766244820e8343026c158419b86d2082a0bbccfb05463804072847c82c30f94704412f89161042054c32100ae00e405440db8266032206ac39d00ee0682034c48503ae04cc0bb8034806f30045ab4035813a0ac403b840f03a201a401b803501861214099809d1ab900de6088343018635fc099809d006e0c9c6db82e70b9e032435940379afe00dc0e683fe806f12140138d7f006e0cac60f8c490ae202fc5214037806e0fd205fcb410ba611bc31882f6806f009c2428c6307fa18ac0974035806a036c01b8321065e0e8c12481c9080602fc2824037806a00dc1c5809d06d62d5c0cf8dea806f00d42188419013a035201ac077006a0cb40cd4035806e121451b81611ca607240128321057600d41d48c1e806f00dc1b5828f18760cb41714037865e0cc40b04035806e00d40cdc36318760d0a0b0c289187628da01bc46b006e036c1a0414f88d606841a54037890a00d40a7846b006e3544196830b02c209e40cd813305aa1ccc3bb842d18321e9416384770f59066e13c846b006e3544206832d090a103c27e85150f5505862428035029e11ac19681610336075e04f8406833712140998177813a0324002c3df000a083a0b0c46b045a07141fb840f0392017c061809f03b2128a0a7c46b006e35441968dc3073a34ac04f835b081e053c11284711859053e16a87330eee188c17383f1041100d623580db006a02742428c11013e0a3c127822901860d2c1ef826a825f010c01382d517b2019201ac46b006a077c06d833b090a075c0ae8bc1013a2f340728269025e05841fe818104320a740bb8043004e01942b8856f0aea2d042e385d30bba2efc17b8d170336027c17d814f0086030c65e414f83da0dec0a7419b81ca0734735828d05aa103a0bbc649013e07341ac82d502ed058604e82b100861b4a097c1d7006a077c5e68bc102ba05842428289013e0d3c0cd8bc90302113422a84570f4a1d4c3d4876f08ee073409787ad0a4e33420cdc26901ca086414e831b05aa07340bbc28d178e081a06dc4850842066c60e81770bca077c2b4826f01b607ac1fe8343006a34ec0eb815d178218545e68181053a31e20f5c421090a066c0bb8c1d0bca15a42ef8b41088e07ac59f40db8842121406d840103d6111a137c4850842066c60e85e50ad215f41b1419b884210c41858485007a000402185d904de066c04e836a83370004005819b080616b43b9426f806a2e54242815d0852007c137809d05c6027c1a283590f8608a41ef81c484df0274171838d1b860d341374319804e0f7c18c4415893e10521bcc37306f2127c11a84e6895f36546d38e008947032434a43e183922f1218ccc3f06ae030c2ed85f70af20d9c636803d06310a9e27b83e109221d0438d82a70f8d12566308c7288ff3584254447d89e20552002c0050ed111ee002883888e30014419446b800a24da21bc00513c904660028118884700144f0441b800a2762209c0051395101e00289cc87ff00144e843fb800a278a1fbc00513ed0fd600289d487b7001441a43a3800a232a1cfc005106d0e3e00288c6871b00143f1438b800a27b21b5c00511890d8e00289ce86b30014461434f800a27a21a5c00514050d0e00289d2868300144ed4337800a277a195c00513e90c6e00289f285f700144f342e3800a2322166c00513fd0b260028a04857f001446642bb800a2802158c00511810a3e00288ce851300144fd424f800a27aa124c00513dd08b600289f0844b00144184221800a20ea065cd010b022efc065421d80e201fc6d1857a841706cc3e0420984120e7402f81ef045908260028ca913b105560e7815483df07140f7834683ef00144ee41ef891600141f889e0834f0b6c0d341e389be11920e8c00513ad071600288df0132275a0dac133081d069e1ed84910efd0686034840e807f04cc1ce803e83170f1466880de82cf128c54380878316021a0b1c39719d5057e6a689a682b7122c6e5415580fa2ccc692414f8ea60d143ad4147924a247447d83fb1251045e0148116827703dc648411783a2100c171807e81970f7c2b940bf833200945c485a902cd021e0ae81d50441020e0e68780809b0b5427e80ca808b0bb4622403f8a260b9c2e78a4b005f13dc2488788802304140ad4005822e004453f8005009a30440228011005e00fc6408a3a809b02fc022804d0022020c53d402f817e0132002c1170022295c0af8045027601140a780050022057c0aa802f010e298a002c00502be354c193814682bf004453f413b802204ea0aac0111cfa15ec2ee865114c5053e0088a56828f00446d68a7a828336b4496413b9a9629b2098ce53095d04ae011802b11b504a61a28384824708242114117813e0012087c015056a02da07ec49f0a1d03ee7298ba481eb127c20e40d5835e1d9205fc0a1000b00440028a28810b1c3463f408380462de40cf85ec809f381c50e4031826a198405f86e8800b021406a8031000a00445368a7f11ce0f7c0e68e3701ea295c07d859c806300c4027808300220fd4042804f0062020c16a8011005a013450a85d7021e2ff465d404f810a0014018801101fa013c1f2889b103e00b40648115026a239c2eb8ba70b162e2460986cb14f6) (ReplayFast.packedGroup 6 0x26c46a80f311ca000c04a810d01ee008401c82ff00f206bc20b83470b02065425b83d1177e12c40a682db125d03de726809b11aa001c01f8305003e0d145c6807d96c2066c1538a76802f3934472805d000e00fc00d801702ba02541828771082e32cc6838345096e0dcc292819b028e249a001c05d00fa03e447288d90ca6237c0bb848509fa31ac23780030c3d0006000800312462dfc489407d91ca0174003803f03da01f446d81c5124e241c45e839701ee0c14010813b07aa061207bc1ed117a03dc0e6803f124e0e5c1908919043a0f4c000855680fb017417a803f03da07144938907117a0e5c07b812b0441017604d81e500fa00fc0f688d503d60f441f881b30b9e0b9c0e9805d117622f445f88b10226121428c855080bb0fc40e9812b02b6241c498805d1269056e2e7820b02b624ca105c48517d1074e01f81ed116e2494521892714ee04ac24281d283d7001c1d884f10766039407c88e702aa23920f2c21907e6235403e88db000e00fc0f28d8703d6234c473820b11c10796473803f11c2143410c83ad07e601f446d828f11a61b5c05381e4851f235406981eb0415086600383b3007e238407f88d301ca01f446d88e7041707b445582ed07363a7a03ec8e5041603e403e818511a6236401f88e11996347a105c0f900fa001c01f88e111a6026c46a8d1f0b022efc08888e902f30fc428583b080fb07b4472820b02f2086403e88aa8433001c62d8d870dae1fac24c407d8136235400382190c521614718807c843311b423783fd09e20c0c1a283b082f307b40bc81cf000e07b43f081131b0e126436b420b890a12442478935125a0fc45ef41b5800e00fc4938b3f07fa1cc418188fb065a045c491400781f20d4c00381b511b5001e003835b06ba1f9c3f584a883cb1fac23f41b58f6a2392003c1ed036a22aa001c003000e32c20dac1b50343071407981a0836b06d447281cf038a235401f83530c1e23820dac8e7038a06d446d8353007e07944928c510bfa18142ee8585050623f460887291256326448b41e5839e07141a981e500fe16045a88c51007e026c15f41e591ce0714038803f000e23841a9833f199106d617a835e834b0e5c19f807105da00ac0228cb1074e16142e8807f08d20be20bbc03f11c1059e090864682332d8c726403f807e03e202ac15d00aa06940f28194807f23940e782b10016235401f8119065a236c3d98353064e03240b383e51c7638040bb8e670bc6048407f816d031702dc07181b902a5059e0b388de82ef002c01f8119065a236c3d98353025623940f68e3b1c020414278850b17321244474416781e6319208ccd470231050607180191759046665488e911be23940058c4f11a901362488b98807f239c00588d511ca238c01f84cd060e0ff43a188db11a601340e283e5175e23943f38176809b002c46a88e51a220e6439b88d706a61cc201fc8e511c63444242803f009a160c313846f09e205044728b5511b611b41fe88d70fce04640b3873082830f94701404d801623546c1807d038a03941f283290562178c0c58e66807f00fc026411991ca11b45aa83fd1816236a01fc00b11aa23941f283eb038a06d45cb803e809b002c46a88e5041607144818d830b0615ec31385dd009a055459f8e6b05720ff4200838f0cbe236c60583211202046464988d306ce178a026c00b11aa07146c185830b92189c48188e5125a0504483848f11b601343b682d509fa0a446f988ff032e08641fe8bd0841723941058e011c7613c4072815500fa24b42c1848f0c4e11ba105c3530f66236c00588d5068e0c84718835d11ca0f34214822f0476200c40484e703620eac183419b8336246c48c84871229066e0cd8935091a24b20cdc19b041624ba0cdc5190906066a110c3d3192106860d088d4836b06d44978489126906d624584931259061604d88d482af124c39340f983da22aa06bc48b0119031e18f83671a0215fc2f88b8907be030c5f283930c4a11143e14047873a0f7c0238e510d9903066f58c3e815725741ef86ae80db002c71c84068083002c05140098046317c2bf8b890af62cd4077819f18262e942c980c70182002402080d7057a147c055400b813607dc03280f901360d0c0058c3f0bb616145bc806c81f3026c03681b501360cdc032800b0136055c2428b9701f20ffa0abc3ed1a9e026c1fa800b004612140e78b9909ee2de42bd80710136068c674839907f62f5421b411986760c9204fc33700d207da005c09b001601b604f846a8017002c032c09b01420ac2005c1b5001601b404d806517aa0d02032cb790b06189c147806d05661e6c1f7809b06860a8c19b400b80460a3c03682b30f36026c0cf81b516f22fd42b385830afe189c5c48065001606141a1828f00da0acc3cd809b07ea0d8c1908c0b07fa366419b40ab8156046209ecbaf027a38ea080c1cf1c2e2e62036c09b07da0a3c14e810100da08bc11c84a104421394290853302ae35d2036c1b5053a0fb4681809b00da01bc1a183ed01ca00ac0e7807f0b06189c151cddf1c1106d604d81f68203026c0da406d87da340c5d782a3020210941258377191201b214ec09b066d0a3e04d81d08497094c3cc422786ce089a0fcc1f904950a361138c22851338745bc4279896a143a137c0c31455092668a8e9b0afd08b661f85db0b0a)) (q (ReplayFast.packedGroup 6 0x381c2c08a6f00a3030c0284089800a048406f80e50016287406180a116062c1c0448b7881430d5416d8a58813f001409085e3079e0b3c1f58cd11779027600280570c323972023c0051ca20d7c04c800b0192000404e8345008e25b44d980c30da212144d8409d88f21af2023c0471289021e05b808383d2395203ec0c30001017602e8353001601f41f28d43128901f60058e0680bb0d4c0058e07000a01dc04c8001004e048400583e51c0238ec6ba83c909e2039407f816d019201fc2bf85d519522d5c0c5832700b9011616f8b90806b01a4008c00b00222514005870c802300d46548327016a0004013800b008a004456a8c27157d00461f280451c1213c405a8001004e002c0088883090a2e62008c3e5008a382427880b50002009c00580111a0604f40728b93090a124456c401187ca0114704800b0a1600443d94045800a02d4000802707ca2ebc005897312e2204c4b58485017e30ec63180430676177c4b283fd1a720c441b3841f0792340c02a8127024a060c6564035806a001417a83e500160d1c04c83330002011402480e500fa38041a984db128901f61f28baf0a16110c6bd4045910221f440981cf19cd00d600282f507ca002c082806f0792026401a809304ee00040ae81c103860112036c00507ca1a841a34035800a0bd4005864d0132000401a80270f7625c4614896e80d3025c002405d95a605544b7404987ca226c037850b1a0501165128ce7144d00d60058c1a8063026c002402d839e35aa014c1990181003601881350172050c0a2867c800b00a4006800b080e00d40028001005a0034022832f055236e41a384c307d6138403e8422808b00140228000806b00b41a04005805a0d04006805f00160324002848f03ed00b601a8001005a01161a1809d08d601b4006402d801a002c5ea842303ee00b4114403581060036006809f08d500360068035000200a461f85db0b0a2de40fb4035801a00a420d839719ba0284203402980520742006c02903a2106c1a181f7066e0f4c1cb800d055200a46dc84c306c20d34288806908d601c401a80e501de0fd4209828b01ba182408683be806b01a42358071001a0aa41a9851104120fd2016cc4f080d00a6024802906420cdc1ce802d08d6035401a8dc30b4a11ec354402d809200b40148511010e0fa2014c087080e00a40008337010e00b402e84310186032406a846b0046011416680d187b2076202ec02900020cdc043802d073a034402e814e81a300a404380c90002012419683f501860124016841b06d2140c23586bf1b36370a014c3f5009200b41548d9b065e0cdc01484310852325c20d4029809236e41fe832f00be0cdc1ce834118220d8c0f781f7039201a4235802919ed021e04383f30092353c1fa4087866e021c2108431061604cc024802d073a0b5c20d83691c321e440004087805a106c1ce833702660b5c0248369014200041468341033230441b140498686012404381f7080e0cdc1f980bd8056028e2428100810f11ac0eb8049868604cc04f80a303ee027c23580491b5a0d02024c09f08d600ac016841b039e01ec2c1857b0c66177402483f506d20ce4267830d06c6107c6fb81ab0662117a024c33100be00b420d839d1686012420f833708460cfc0f78d3e805b00b405e8343010e11ac04e802c818b334c71d4087866e021c1fa8083005603141a085d903ed031600080b587ca0312043c08301a20002041c05f005901f61f1815680f312d4273406183e21cca02ec2bb0592140c12740459a9a31a460f4041865a32a2006c09f001a1d9c203800b083500fe07980ca801b07dc19b809f08d600045bc8071067e1614022834303ee0cdc242809f08d6073c0008b790b06189c23683fd00e215ec65882f1001a0bcc19f86331c0a15fc5c4839719d216ac2db8023173213dc27984fb172e0eec01f80fb0e520f6c1cf8087065500fe608832d06060d4c3078363004605946bb81990ada018410085cd04a2078416e402d813e010200bc19f18262f5c0414007881233d2000c0010561000e5258111148500060f688ab002e01740e2800111b623944738357007e0694470400191ca01740e28003002e239c0e7800700020cb4181830507fa008465a8b3e800312140e781df00e2001c01f8119005a01e439883fd167e187c3148585000201fa03cc03f11ee23ec51b82ef067210840b1402d80e200fc14181170af624546d18922802f01740d0400380ba23940038003065a0c0c18283fd0026008404a81a10136043403c88d50b0616043138bbf068e0f440a581cf167e00b2001c05d038a23940018007002e0c24181863f0342004c010809501360d1403c88d50b0615ec2c08627177e2d440868071007e073c15381b51b5e0f54278814d1a0e0b4c2af8da31235005e003803f002e10a45a983211a62016401c877106e9005e02e81c5013623540798003000e00fc726801700fa03e404a810d1a0e02d41828021007201e420b8cb30b0212dc5df83470ab60f446b340b59a0e0d1417f80f7003e12dc05a8dcf082d03e600c8013060a0d143ac835101f2149407b8cb3093616ea07cc4d1096e139c11784a881ef14942b084bd05320a94384407d802e393402e81c50136235407988e50006001c01f81b301ee004c18283450eb201f207bc03f0366005c726805d038a) (q (ReplayFast.packedGroup 6 0x1cc40098db902610026002809b1b720324009800100121cc40d78e530d0a1cec08e84890bd100260028087001202141f28baf013636e406480130002022c05681af19f608f411784a51d062e0c0a08435023902b61f28baf002636e401c811719f5022e5d7819702622a3467d4087800a002404283e5175e004c1908e5d0c7e129467d4085800a004c04283211cba04d4122842a810b001404d8db90192004c04b8001010a021c52e8a1f010e0f6452f80c3041e122453140878046021c0458c1f0ade17742b88c0f1aaa031a045cacb03462b3a043cc49144a068c51440858192000423c894500b6269409389b680b72f9c2b785dd0082268c06889a8808336846a689ba8013001404d8db90192004c04b80010012016c0208479128a04fc60980870aea083c2fc84891a35010600280970012016c009809b1b720004011804119fa032c0428a1e808300146dc80010046025c004805b0026026c02080870116067c512408787b202b41ef8224808300146dc80010046025c004805b01360324009804118161cc421483451b36021c06186db041e1b6421980ef0171021e011808b033e049452f86d5159501060028db90002008c04b800900b6004c04d80411ca6022a02dc0130642016c385863e808300146dc80010186004c0d7809b019201041a281310d1101060028013013636e400080c3035e032409886828027001404d80971b7200041968c111aa20c0c009802106a604ec04a810d00822f545ef8db717e20f44698826d09ba137c1b0808708be065c0d68597018205342d0808b8e1a01fc2bf8b8918462af40458aba819703cc7258c4914b503060008951129e179c4a64087800a0d845f88d31021a0d4c20f842f0b2e053400080870186052c2ce859f181e2e2460f894d03b6032c0e78b0e810f251406081cf00f615ec2ee8086829b03940ba4087829a021c560414d9a8a022c19a8d4915790106002832d06063544009813b012a01046dc8097013630440a7835d06b6053459e8155042633ea0aac1c10952077411e823918b604b20a6c2470299053e0028041028b026c19683f9068d010600280970082002209dc005065a024c0a28db70276051e7458d748277051c19681451b6e0c0c3a5813a829b08dc0d68460828f00141968303028a0d741ad8d311cf60c8a0a2c005065a0c0c608809b1b72020c5ef83f9028a1d2c0c98d31026a12e411a81ad08c9051622f845b0312137c0d6413b88be116c1328e5e81df04ec36780ef162904ee09d822482870e241c1873882831a1c34783810d11045e11d8116827f26bc4b789b7134a0f7c06182548277312458640338d0a00cc3444135800a0c8431f8c771a6104ae119823f05d1049e1ec8254824b067c08ec0c314490466339867508ce19e208bc22f036205fa089c70d12d1043e1f182d8818f031c595410b87ca340a080c31d164d03ee11a8ca681f300140908cd10282148207bc5410a9203dc2a3853f0f0d03de2a487890a9a1f62077c0230929037e2a986f681ab001411a8241023a014a063cb2f1a9a2c5a060cabf159a179c56240b9965a27045698503163902de1eb83e3144502d60618abe81430264373868d087a1b8a04cc0990d1610e43474099887611143724087804601fc2bd85810bba2efc6d08be11575020e0028097001100ce1bd8686801b1a3c1c38688801300140058033020e1f5400480990002032423c80870cea19ac1968083001a26ca043c35f1ca219b2041c0050016026406480870ce20f7c4a24033800a00240058121042e027c0348083008d003624489ae801300140048077013e085c090800b01060034019800b143900260048089814a0002004c00b00662824309800d01422874510800b107a21041dd870d0012076c512858117aa2d44044826e8143002c0198a21001600cc5048613001a002c38681db0afe16045c48b511826289450e8bd5145602261d28a26806701dc00580a10066041c05280890001029604c8004811303cc1ef800b00be030c064820c810f0d143354033800a01dc0058121013e021c00280a10132000404f8077001a015c019834506420c4c19380c714a500ce00281210cba02741a381bd000a0fac09080e300660222050c00d014202d40524083821e020a05ac005013e085c00580e50322043c72a40a5800a002c03b80a10132000406180a50216032404f8217024202d405b80b9017e1acc0878296817f07ec0fe8d2d03b502e619684ac816f001404f8121041e1b0c1908681016e04fc38086b6816b001400580a10132000406180c9001a0d7c58280b5041e1b0c00280990002030c090800b068a399c3688681027e0e1c35b82ab0dcd02d62428b02814b001404f8217001a395400a80b7056a293a050c0050016003452780990192000403b81070c26030c3358321065a1ab4535400d800a003404c8000801b0034015800b1c0e0bdc2ed8585026d0036005805f0192030c71c80b5109e21440508a6f14da027c1f58de906ce28cc00680b9068d00360028e670a3a04840728dc701ba037c00680a5052a0a4c17081f90de502e626d8d15049215ec72285dd064e345c70840b5818600ac03b8613020e136c68a866b0afe2e2460f8be71c220c9c72240a187c6083c2458a6c8113001402380990016000409080df01ca02242e584db1a2a) (ReplayFast.packedGroup 6 0x3040438057095211e41a68011019a08ac0b58bcc80230024005801112d103364a482690d4a03342de8485087d0336376827b0ccd0306108881310322044412882901d21214377407980160166082889a800b04840418269019a001472f86571c01001603c83e5175e36dc193844f00fe2dec7008d8d176e0164060800503b901e603c8b831c01033604181210012022405d800b022a03bc066881b10322094414869f104503be1f28baf1b6e158419383c50a3a01fc077411587ca00241258377024a148471081148243020c005822f019b041406641158a66267c52589c9138e1a7c4e14101801603e606480888177002c041810500160b9c1f38115076902a604780a8808f002409c804680bf05740ea8057017607046e8811704e20db4096403b80be00ea064c05f0191036e02f81b081ab017c0d6404b80be06ba000c04b000103466d9829a8093002402440cd87ca04f2037c00900dd02a60058e6e814b08f406a409d81f206ca042c0a5000200c40348085150a00a44a3408592e207244b2407d92ba25a407585fa80b727144ce8b4b1305016602b87d3018101567208479039e159c020c0c3143900e635986c90a6a1b12009cbbf17c500360138bb30f6615ec2bf85dd17120c3a004c0a5002601a40048001001a00e402080550266032402d4039801a0096052807c801300340528001018600240128039064202e4063804118a6021402a844b00b101fe11e8e82808301540348025014a000401c8e53035e003409980410186019c2b785dd01921a34247807e808301a401280a5000200e472981af001a04cc0048321013a32cc6298e010faa041c06480c30cc500e60528001001a04cc061803907be0104135407f814a0004009807e810b003405280da8083015403480130912123c4e2403980d20034052800101860154609856f0bba15dc2b4819f0012004c1fe80391362123c223841f01a226846a689b280730034052800101860154609856f0bba00e40098041104a209c67d8b5300ff057c4e24041801a029400080c300aa304c2b785dd0aee15a42b88b41033e00241fe848f088e112420f84d901a201fc04280a5000200340618c130ade17740218c1d00120ff40cf85770ad2123c22484d90ae22d040098041139220ac4148cfb1c0213c4285899108e50216004801307fa04844d5881d19f60ec4278850b0f1e11ca03fc013014a00041f883e514ee36844d5405580d200944a9801380260294000819f00fe00340528001004a01540118a79194a297a03fc025002602940984055804a02a2009c013001a02940008023004a2f942b88c0f1aaa29e2009c085073a00940068133014a000400480c900aa01fc1a982fd06020d6c7208be50aea1a0c00985f90e0a06bc0b8816f05d6071c3cd81cb072a1a9c38886c51af6093406686c680ff015400680a50002008c09981010f362fe403f4101810a05e40808055001a04cc05280011c820324012800916c2016409a803902520c1209ac1330002390406481af0d0e0df43424059804a002409a877106e60dd41908058826b0094004803916a61d640b4818f0141040602a800d026602940008e41010a008c71d80e518fa019a03fcdab00fd021602a800d014a000401281331c82021401983210172003409980a5019200940048083171a1a0c0b981ae810b008c5f285710ade303c2ee8cff02010156052800116f215fc5c48be5001900960048c11001a029400083fd004a030c6c78a39014a000400483fd010a0092002c0550009049e0b38004815302a4002412583ce0012090c5010009047e3058004823b102c0024117843e0012079c11f000903be60b800480a7014c00240d7842e0012068ce4d0009032e2f18004818f397400240c1995a001205ccd31000902c644e8004815b3724002409b8cba001204bcbad00090256601800481270254002409181220012025c04b0009023e0908004810f023c002405781260012019c05700090096012839d01060014012839d028a00141968033010e39745ea800d014a0004034894d19c62542043c009089a0cb40528001033200340528001018604cc0648682806701a46088946804b01a4608832d001a04cc0528001010e00944c0897d018636dc06480b11309009604b808700d2253c00680a50002030c09980c9065a36dc0e48069004a12447464025865a36dc00483fd014a00040cc809b004a01a4206800d040e0b6c417882d139233ec2548305006600544d58351044e307a04dc0250b6616d42d38da4812f021c045c06912a9021e04380a50002008c03480091822003409983fd07ba025c5428ae71c8e01fc0cc808a812f0294006813307ba0324608832d1b6e025c57780d715e1025e0528009001a04cc1ee800100460ff40cc81c70fad022e2c18dd90afd021e052800100120ff4042c02d1822003409985e91b1e28ea006c00501360032019c00500123974226868c801b00140528001001a025c4a2400d80620032009c05f0192390434a816f0d050036513800907fa00b40068aa50bd2363a006cc1100120ff4016870d15a6008c00483fd00f6160c3138db480130014009809b012e36e4064800906a61cc4181863f035e0d14042800d010e0de4019814306fe1cf2043c0050106380471d84af0436142c231400d84c60032042c00906a6)))) (q (q (ReplayFast.packedGroup 6 0x303c2e9813705ee0d4c71d8c4914e5007e020805b0062022400f803b064e02f40608b45016a37a2060ca39017b007c1a2805b008202960e78c310f6500ee02d804100620224729803b1a4e1f442bf8d6d0bd500ee05e805a803f0d1c01880f90082007c044804b001210640188e530d061cbc06185ea803f007c1f88021001200ec12382331c52030201dc021001200ec11b80a504ca03061368c5901ea2d341db40a5885e034420e845e80770fc404480d51c520a6a00fc3e500d20024044803301722e3406080a50076007a052c3f1014a06ec1db809b04a602ba060c0c701720f940348009011200ec18a80b9018e109c05283e5171a1b5c0568021001200c404481bb076e026c6bd850d01f603d406a8e2a814b0f945f881bb0135021e1f183d91b6e29da02dc0a500620224034894501860104064805b018a021c060895107b2083c33886c10b7a10fc4a68481064e1102043c031011201a44a280410186032402d80c5014a009c00483b5076603341a984bf176a029c27680dd04ea06e40df8087003e00ec1a380cf0c220b9412b825f02f60ff420a82f91c4e176c2bc8d291299033e25d845902f6114c20a40c580620fc41a282e70b9e1aca02dc031011203240528069128a030c00480c5065235e436b81b300ae029c6e8805b019a0d1423a40cd804200241d98d0d19a9031604480690062251406180c9014a25441ec820f018a06cc74680cf068a19ac06686c8819f19c437080cd8a3216f2062c3f11b25029603480c4808301a402080a5018b012400240a580d20024020899b133a12140188089128a030c4cb83d90192083a020c0410a4e0294037810a814b002452880a5008202240118009018a03345bc8a54819b029402080090112160c2c085b7177e033407880c30a0637e408680cf152e2a440e78dc103be026a067cd791479033669a8088818b039c70d8110814b00c403cc00914390106044802300d20024018804102262ad455c83f1076a029472b404180d2002401880890192010406780cd16e601e433883e507e229da03cc3d1019a033c1da80790a16012453b4079811200c4004804100d22dcc06483d107660ed425f8b710cde1d1c0ed8581177e031403c80d8819b0224018800900820324034802101ae03341e883b31a1a335405384ed0dae06e43a38664819f022401880090082032406780d707b2033206bc00901e229641948a3c819b002406640cf80d200c40048b7307b20224018800900820324066ca5907e219c2062c00900622874044800914162f8c52840c18112009c60f8c490ae2174c06289508143002401880891c8217a450e802b814200aa05ec1cf1bf901de004894a805701dc01a8031159a00c405e802b01462b3a05ec03107ca288a050c031026e160c313870d090a11bc27887b306a615ec176839b017a28241f88d870c410266018805d0e1a1ecc02e40919c8a299c1938da11c2101fe6ad84da80bb00c44a24035801600d44a24047808e001201ac03500161c343d9800b00ba289a01ccc67026d00d601a80828043002406080310122035c010803510dd008604880d7018208bc018823d00720224067834700d2002404c832700fe0f2402b8087172a0084050880f0042374c2b880ee81430854109881b1122219460f80e70ae2303c64a81da8133030c250823b045e129c11e80db09ce0adc04c8895033e028457b8140813302640cf8854813308ec11780db018605043468be5062602642b88dd3104502461178031007202241a380690942002406684e708b2114c19380e9012204040824091842a084c10881c3038205ec048803b17290416449881b0a062242080c02702022084624881c8203009c693857f171203be60f884c81d321bc43c881310e60ce4006c70d0019033600480c1006200e40348089019a08bc11c80e905ca142c29240e9801200c401c80690112033411c8610819b08bc11e80cf094208e4253852309ca0ba429980cd110a29dc416873501860f641a986dd0d6a034e0fd87b280730224018883f0012030401883f104720f9429180cd004e08bc11e80cf05d212842728e7b018600e453b8c49114a0d1405c4039868a00e2066c22f047a033c11c82e909421394437889701860b6c35d86b70a621ae2060c031001201a4407883f109e38e442440bb89222faa059c39901d6180c04440a98166099c06740a5956a121455b406d80da1e7a04fc0830039023e6118aac80b3114402c406182fa023c0308776811f07cc0fa872a80db16fc2a785430ef501660c6826501b5014e1a28532803b04cc044801d01860224004835f1ca203241d0401d87be0f644d640119b5a391a002c089000a023c5d880d701a6002c00880a901c6049c6ba80c908f2005400c801d012e148404f811f00a6141c25440538a4e0f940048e010e062dc426b81b709563a643dd86930cf61a4435182bd05021a6c12c401181060014004808f1762035c0058d7507ca032423c82cb19a2027c0dc81bd0136014c04980a516f608cc036842f09be054c3a387bb0f1e009c69481a918950016041808907ca001400580c9020a11e41da806f00f20f2413b86ab0d610016041800b0022001411e836f020a0c5a008c0830016004402c807987ca05b41e3401181060f941e48101175e022405d826900160e1403c83af097e) (ReplayFast.packedGroup 6 0x61c0c481c0801f00c42938017002604ac173800f04be096c1e1808900a2035200bc04900d2005c0448009005e266c013800f032e00644d380431c6900be01c82db005e005a024c01701120ef401cc089003201a40188009001e065c4a2870d176615fc5c4808f002e00c404480690072251200bc003011200640348031001e065c00b89450e1a31ec55d40198112003c293803300320ab4020c1b3012e148200cc05906ca031a00bc00f0a4e0b6c00b836500060b6c03687770176122c593401781ee0d145f4877b0a7a1de2007c031001e005c156852700320d1474580608033003c07b8017803e005c248848b14fd005e00185271bde003c1fc80b70a51003e0018527006201a4024825d003e02dc02d81b3001e04ac130804105860b042728e5f0126026c24f84ab096e006400d8373085e070404080170df61c8438a87190de21c7c37f87170e2613ac1a484770245003e293801f03660124007405b8062007c024852700b61d74007405b84c21662028c15d03aa0252007c05b001d0126293804909d22d94028404980060d14018852707f2021c020852100e601242a285390f61021e11f8231024a03442724051846214840398051009101ce007834500921eac29787ac80cf022403480090926122c51b8b0913822d1458e405b8a6e037a028c54503fa14e43a74049868a2fa43bd852b0ef9010613082e8807b002401a8ab6804b000c24e850e803f000c0414017800603940704013846e090c174400f801e037c2a3853b0fb9003e06f878b0a5a1e22001c0310112000c00f80c90206003c00b80e50186004c1f18d35041e167424880408027000c00f81030026256404480170006007c07f800f0026009c0728d150b022a0450b8bbf17c629dc1f280a31505007e00780890026005c00180e50b9e030c00f8d150afe16045c48bbf18da34d45e58149007a29dc08681470125007e00f800f0112004c00b802700d20014012808707c60c9c19e4025801e004c034803105ce012401289548093004c4ac4025892202ec202401f801e004c018802505ce0124034801f137e00144e180bb034e26da00fc00f0112004c02480170006039400f4049801e022400b800301ca012406182488093003c0448013002e000c07280c3182601a401b857500a2271a012c089002e000c07280090062040c012819f00aa019c01b80410ae100960018103001e0224009801701ca254c00fcd150b02014453e40138112005c00f8069001e000c0728009004a389c024803700b603fc28587b912a628441a98d151c0216040098a7080b7003c04480170092007c01b80251c4e016c16a8a4480b7005c0078089000603940398d150b022efc02481cf00b60094713801f006e2f2c53840738112005c024801f006e0094713806912a501260128e270112007c0348017000603940208571182629e2012c00f011201a400b80270006039401280410ae2307c5304041981e34544aa4025801e022403480170006039401280410f1e012468a8581177e016c52e8a3f05aa2f2a02dc017001e022400180e51a2a15fc5c48c6d007a16045df84db06a6007c1f880271c0213c45c980bf02a205241c3810d01260f2c0db816d053e1d42024c025008201a44a64041801e022400180e5002e01a40138c1f189215c46078d15000a2542012c00f0112000c072801700d2009c2858025183e31242b88c0f0ba6345417b8e2f12a10096285800301fe003c04480e5002e01a4506894d1a66073c2c08161177e2f8c52e401f804a003a00bc01f0006002400b81031295005e0078089003e000c0728009002e01a44cd80c3001200144c3899f132e043c27c85a30c0e0e444ce4017801e0224061801f00060394004803b00d200144c3899705aa2f2c00b859b133217747138da1132500ee0048a54803f002400f8a548057073c0ac401f81122de42c08bbf0afe2e24011800f000603940048c1f1a6a2f9c5268a591c4e294a007c031001228740188a270062003c018802a801f01a44a240038062010402d803b005600c404480c90076000c2f4801f001e0f440398a82803f00ec02d801f0081000e01d805b0082000c00fc3f10149000e04480c3000600c4064800f07ca0d140d980c508ea015c6bc400f80060ed41d980cd176a029c36b400380620224064803b014202d40018a150186285c241808c800702d400f80a100620224064803b00b60104073800303aa012400785e9039e1992007cd330af6039c0078a770906030c33a4003808202d402d8d330b022efc2c1862701ce02840188089019200ec40f82e70006173c334826f1b6217a205ac04100b600c401d802b805628a2050c0a11c4e0fc401d805b008202240e78e7d0f66160c2bf83530c4e17541dc8b5709e2349453d40a18076016c0208069006202240e78e7d0b0615fc2c0862717122efc05083f10f660d4c71d83b909e234942f48a291a5216f458c8be31531028602d803b0082022473e8581177e15fc5c4803100de02d40218d2918da028205acdfb1a6a287a037c26f1a52299201dc03b017a02e403780b4817b00ec1938345017a022402d804114f22f9c6e98570817b00c451340b5811200c472080c90076016c05c866b171a2fe46fa86d7128500ee0448041004e00c45308043007615c457d403b8082016c04480270062)) (q (ReplayFast.packedGroup 6 0x172002c01b001a16746078b790b3e2e242e9800500d2002461f8be7004900360068005801202540348327015a0024002831900450036007806900120214075800c801f0254004400d80360064061804712c200dc027400980d20034007801d00ba030c004400f8022003400d802b039e025c3d9400d803e01a400d8031001a003c01d8945039e001c03f400f801e003402a400f803e01a4006808d0036014c00281cf000d001619380c7084e02e400c800f0009001e00d8485064e031c21380b916f200b4727858307fa13c42db80490096065c0ef81e30136022c16882c5000e157a00fc06900620034046801b007e01b403c832716f2073c06380b900ee160c2c08427090a16dc5df8087009600cc0ef809b0042020407880c301250046034800d0082015c046801b00f600ac5bc81cf00b6160c19386270b6e00c406380b900e6016421384851a4a00b40438049009613c41fe8039032e077c0f184650136023c05480210122020c0618118801b006c006801100c2002c03480591bb601ea008c01b001a00440348043003e019c7128b78802300c4006806500d200d2006c069002200c419c805f001a017202fcaa10023006c03483c100f500260048010800f001c5f4402b800e00aa000c00100dd0086010805e8007000c004807c8133002405540978006391204ac00706a9024e003811c8123002400180ec811f0084079408d800602c2045c0211a45021e0038d76810b001c610408380060422040c001149501fe0018ac680f7000c004899480f3000c00089b480ef00040018b2880e7000c0048b0480db00040018ac880d700245584067800626b2032c0031581018e004800115710186004800315fd016e0018009160101660018009155d015e004800300022c1a02ac00314b5014e0018a6c80a3002455b404f80122572026c0091565012e00382028093001c103404580122ab2020c00300122bf201fc00100062c4a01dc003157500e6004800315bd00ce001800115d500be0048992805300244ce402580122662011c0090002267a00ec003135d003e0108371008a003a00dc003003600ec03f808a803700c404580031c8e289a00bc003003a0172002c0030009003e19380c7084e02e4010836d0a12003a008c003132a00dc4d840078006020c001800702660224064800906be005c0138011086201a400c801b1ab6073c03d857b0afe17745c480c31c7202445f281fd0d85006e00380c3000e04cc06480d30da10066001801c802f002452a80070112004400b8019064e031c20f801b0006073c011807b0b0618cc0048083007e043404d81df14ae3a54528401b800600640088327000e022400d800902662c142428d5e8033005c0e78089004601ec2bf8b890036002400c80628037022406180068033010c526401780d201da008c069000e0044001809e8023000c0088009149e02240118019000e005c67f40198022002452940118006001c00880191c7229a200cc06912a60046034800701120064001808900d2001c00481330022015412440198266255423c8036802f15fc5c48be6802b00044ac40138002002452c40078062001a007c02107d60dc408d4007800601e40348009009e0262000c003001e149c0008512800b001400e4001806200040ea8003001e149c00384c10a1d001e0018013000e000400785271a26057413c8181002a005c00c801b1ba209cc02b80e28033000c00f84e2802f149c02040138006003c29384bd0a1d001e0018527001e009407e800105420a940048021006204ac12d80070026045c0ce40139a2605ec13f8092800f003c14c82a50002015c5e640018112000c03480310012001c000800f0a4e3a240098017068a143c25a8053054a04ac111842b050a10d451b8b4b038e26fa00bc0030a4e004c00780fd0002007c00b863b0171004e00185270012003c7448031000e000428784b508ba004c0298327025610ba009c0030002001c00f80290a4e00240078e890032143c25a845d0026149c018842f025600ba009c0310066004c017c0b700d5004e01880128053000c2938009001e3a2428784b508ba03f411a8233085e0dd405c401b800601a401881070faa1c1a00cc003001e149c1a2827908c9004e2938012802f019c3c640138b320b0c04940078006003c29381b3001601a4745829f013a000400382af0faa152a003c5270a4208fc0d9809709a6090411c823100360252000c527000e06cc2908097047e08c406a8000800f00c400180690012065c00981df002e2a14003848b040216cc6078b4100322c0c69389b08033125c0074007800601a45428009001e13c45938ae913662c142488006802f01a4044801700321244014894516be2a92014c0690012313c4ce898308120f8200cc08915aa271457782db1a02071c0ff401780d20024245801700320b6c10285b3181e34044c08029133500660348945025e2a8a00bc0690012003c2788017128a1c342ae804c802f000c00480690916003c27882db189e08142d98b41174602143c140138006003c29380fd0026005c13280530466022402580190a6610bc05c80af01350066004800f1d12014c22d40178112012c00980d50006003c11f823b001209142938e8904f2014c3a640138a4e097c009812b01aa0222009c00f05320a9412f806501aa) (q (ReplayFast.packedGroup 3 0x6c0e780951c16001c0188044800f002404a801b16f215ec2ee8da1006201aa001c00b00d20fac00380cb0006001400d8b790af6073c038800b00120254705803d141209f40224003800a00244a2800d009e00bc001802900ea0e64177833b050e0212006c0050012009c61f80b30bb636a44af400786ce001c0068367004e00241ef8de6801b001c0028009001e011c017802901320bbc68b833b09a9001e0058005003600d401e894505120112002c009003600140068069006225145bc81cf0afe17540088007045a018a008c009187e0142006c069001a00140188009003625146a5804c801b001400d802b00d2) (ReplayFast.packedGroup 1 0x224002801b000e2de42bf800900622e2400180008013000c0094007800601a400a4003800601a400b80050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19601 : (runProg 6 (evenMask 217) (s19601,get4 s19601 0) p19601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h72 h74 h85 h102 h104 h108 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u117 (R u101 Z1896 101) 117)
  have u97 := (R u117 (R u101 Z1899 101) 117)
  have u109 := (R u117 (R u101 Z1901 101) 117)
  have u69 := (R u117 (R u101 Z1903 101) 117)
  have u53 := (R u117 Z2700 117)
  have u118 := (R u117 (R u101 (R u85 Z2736 85) 101) 117)
  have u119 := (R u117 (R u101 (R u85 Z2742 85) 101) 117)
  have u113 := (R u117 (R u101 (R u85 Z2745 85) 101) 117)
  have u125 := (R u117 (R u101 (R u85 Z2746 85) 101) 117)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6011,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z7141,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,Z2553,Z3745⟩,⟨⟨(R u72 Z287 72),(R Z6338 u118 118),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1507,(R (R (R Z7291 u10 10) u74 74) u118 118),Z1507,Z1507⟩,Z2860,(R Z4933 u120 120)⟩,⟨⟨Z713,Z6830,Z713,Z713⟩,⟨Z1758,Z7755,Z1758,Z1758⟩,Z3181,(R Z5123 u120 120)⟩,⟨⟨Z934,(R Z6956 u118 118),Z934,Z934⟩,(R u44 Z2229 44),Z3376,Z5735⟩⟩,⟨⟨⟨Z35,Z6082,Z35,Z35⟩,⟨Z1351,(R (R Z7196 u10 10) u74 74),Z1351,Z1351⟩,Z2600,Z3811⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z6587,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1539,Z7407,Z1539,Z1539⟩,(R u121 Z2934 121),Z4963⟩,⟨⟨Z765,(R Z6871 u118 118),Z765,Z765⟩,⟨(R u104 Z1845 104),(R Z7835 u119 119),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R (R Z3259 u119 119) u125 125),Z5177⟩,⟨⟨Z1013,Z7003,Z1013,Z1013⟩,(R Z2350 u38 38),Z3472,(R Z5773 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6175 u10 10) u74 74),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1388 91),(R (R Z7242 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2660,Z3858⟩,⟨⟨(R u44 Z574 44),(R (R Z6731 u10 10) u74 74),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1580 91),Z7474,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2979 121),(R Z5014 u36 36)⟩,⟨⟨Z789,(R Z6898 u118 118),Z789,Z789⟩,(R u37 Z1973 37),Z3277,Z5400⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z7032 u119 119),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2404,Z3577,(R Z5834 u120 120)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6238,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1427 91),(R (R (R Z7262 u10 10) u74 74) u118 118),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2697,Z4904⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6759 u10 10) u74 74),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1645,(R Z7528 u118 118),Z1645,Z1645⟩,(R Z3099 u108 108),Z5041⟩,⟨⟨Z883,Z6928,Z883,Z883⟩,(R (R Z2166 u74 74) u108 108),(R Z3315 u120 120),(R Z5503 u120 120)⟩,⟨⟨(R u24 Z1157 24),(R (R Z7052 u10 10) u74 74),(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z2451,Z3645,Z5956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6022 u119 119),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7173 u10 10) u74 74),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2560,Z3752⟩,⟨⟨(R Z323 u8 8),Z6363,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1515,Z7310,Z1515,Z1515⟩,(R u24 Z2866 24),Z4945⟩,⟨⟨Z721,Z6839,Z721,Z721⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z7764 u119 119),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z3197,(R Z5144 u120 120)⟩,⟨⟨(R u91 Z967 91),Z6983,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2236 44),Z3384,(R Z5748 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6094 u119 119),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1357 u74 74),(R (R (R Z7200 u10 10) u74 74) u119 119),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R (R Z2641 u113 113) u119 119),Z3817⟩,⟨⟨(R Z455 u74 74),(R Z6689 u118 118),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1543,Z7440,Z1543,Z1543⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R Z4987 u120 120)⟩,⟨⟨Z771,Z6877,Z771,Z771⟩,⟨(R u104 Z1851 104),(R Z7842 u119 119),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3265,(R Z5330 u36 36)⟩,⟨⟨Z1030,(R Z7007 u119 119),Z1030,Z1030⟩,(R Z2355 u38 38),Z3491,(R (R Z5783 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6194 u10 10) u74 74),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1392 91),(R (R (R Z7246 u10 10) u74 74) u119 119),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2673 u36 36),Z3866⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6738,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1591 91),Z7478,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 (R u27 Z3003 27) 57),(R Z5020 u36 36)⟩,⟨⟨(R Z798 u8 8),(R (R Z6906 u10 10) u74 74),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u57 Z2067 57),Z3281,(R Z5408 u120 120)⟩,⟨⟨(R u24 Z1108 24),(R Z7036 u119 119),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R (R Z2430 u103 103) u109 109),Z3603,(R Z5849 u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z6295,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1447,(R (R Z7279 u10 10) u74 74),Z1447,Z1447⟩,Z2771,Z4910⟩,⟨⟨Z674,(R (R Z6763 u10 10) u74 74),Z674,Z674⟩,⟨(R Z1657 u88 88),(R Z7555 u119 119),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R Z3103 u108 108),Z5062⟩,⟨⟨Z913,Z6936,Z913,Z913⟩,(R u44 Z2175 44),Z3326,(R Z5544 u36 36)⟩,⟨⟨(R (R Z1199 u88 88) u119 119),Z7072,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,Z2465,Z3661,(R (R Z5963 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6038,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7184 u10 10) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2583,Z3780⟩,⟨⟨(R u72 Z332 72),Z6534,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1526,Z7353,Z1526,Z1526⟩,(R u24 Z2874 24),Z4953⟩,⟨⟨Z728,Z6850,Z728,Z728⟩,⟨(R Z1788 u36 36),(R Z7785 u119 119),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z3206 u118 118) u125 125),(R Z5156 u36 36)⟩,⟨⟨(R u91 Z979 91),(R Z6990 u119 119),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u44 (R Z2247 u36 36) 44),Z3390,Z5752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6126,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1379 91),(R (R Z7206 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2647,Z3823⟩,⟨⟨(R u91 Z546 91),Z6720,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1549,Z7448,Z1549,Z1549⟩,(R u57 Z2950 57),Z4999⟩,⟨⟨Z775,(R (R Z6881 u118 118) u119 119),Z775,Z775⟩,(R u104 Z1863 104),Z3269,(R Z5377 u36 36)⟩,⟨⟨(R Z1040 u88 88),(R Z7024 u118 118),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R (R Z2376 u102 102) u109 109),Z3545,(R Z5788 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6212 u10 10) u74 74),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1400 27),(R (R Z7252 u10 10) u74 74),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2682,Z3875⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z6745 u118 118),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1598 91),(R Z7483 u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 (R u91 Z3029 91) 121),(R Z5025 u120 120)⟩,⟨⟨(R Z803 u8 8),(R (R Z6912 u10 10) u74 74),(R Z803 u8 8),(R Z803 u8 8)⟩,(R (R Z2112 u97 97) u109 109),Z3288,Z5461⟩,⟨⟨Z1114,(R (R Z7042 u10 10) u74 74),Z1114,Z1114⟩,Z2435,Z3632,(R Z5853 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6311,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1475 85),(R (R Z7283 u10 10) u74 74),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R (R Z2778 u38 38) u53 53),Z4914⟩,⟨⟨Z685,Z6792,Z685,Z685⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7565 u118 118),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z3158,Z5081⟩,⟨⟨Z924,(R Z6943 u118 118),Z924,Z924⟩,Z2214,Z3352,(R Z5616 u36 36)⟩,⟨⟨(R u24 Z1206 24),Z7089,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u104 Z2475 104),Z3668,Z5989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6058,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,(R (R Z7188 u10 10) u74 74),Z1307,Z1307⟩,(R (R Z2590 u113 113) u118 118),Z3789⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z6577,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1530,(R Z7368 u119 119),Z1530,Z1530⟩,(R u57 Z2927 57),Z4959⟩,⟨⟨Z749,(R Z6854 u119 119),Z749,Z749⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7789 u119 119),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z3219,Z5173⟩,⟨⟨(R u24 Z1001 24),Z6997,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u37 Z2285 37),Z3463,(R Z5767 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6158 u118 118),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1383 91),(R (R (R Z7212 u10 10) u74 74) u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2652,Z3833⟩,⟨⟨(R u91 Z555 91),Z6727,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1559 27),Z7452,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2975 121),Z5009⟩,⟨⟨Z781,Z6887,Z781,Z781⟩,(R u37 Z1969 37),Z3273,Z5382⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R Z7028 u118 118),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,(R Z2381 u102 102),Z3551,Z5799⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6222 u10 10) u74 74) u118 118),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1422 91),(R (R Z7256 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2693,Z3882⟩,⟨⟨Z647,(R (R Z6753 u10 10) u74 74),Z647,Z647⟩,⟨Z1622,(R Z7488 u119 119),Z1622,Z1622⟩,(R u44 Z3069 44),Z5036⟩,⟨⟨(R u72 Z817 72),(R (R Z6916 u10 10) u74 74),(R u72 Z817 72),(R u72 Z817 72)⟩,(R u44 Z2131 44),(R Z3311 u120 120),Z5478⟩,⟨⟨(R u85 Z1129 85),(R (R Z7048 u10 10) u74 74),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u44 Z2442 44),Z3639,(R Z5869 u120 120)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z6330,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1500,(R (R (R Z7287 u10 10) u74 74) u118 118),Z1500,Z1500⟩,(R Z2827 u53 53),Z4919⟩,⟨⟨Z700,Z6800,Z700,Z700⟩,⟨(R (R Z1735 u36 36) u38 38),Z7701,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z3173,Z5106⟩,⟨⟨Z930,Z6949,Z930,Z930⟩,(R Z2221 u108 108),Z3359,(R Z5714 u36 36)⟩,⟨⟨(R u24 Z1214 24),Z7124,(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R Z2484 u108 108),Z3727,Z5996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6014,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z7159,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,Z2554,Z3746⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z6342 u119 119),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1512,(R (R (R Z7292 u10 10) u74 74) u119 119),Z1512,Z1512⟩,Z2861,(R Z4942 u36 36)⟩,⟨⟨Z717,Z6833,Z717,Z717⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z7756 u118 118),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z3182,(R Z5134 u120 120)⟩,⟨⟨Z935,(R Z6957 u119 119),Z935,Z935⟩,(R u44 Z2230 44),Z3378,Z5736⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6086,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1354 u74 74),(R (R Z7197 u10 10) u74 74),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2616,Z3813⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z6589 u118 118),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1540,(R Z7408 u118 118),Z1540,Z1540⟩,(R u121 Z2937 121),Z4964⟩,⟨⟨Z766,Z6874,Z766,Z766⟩,⟨Z1847,(R Z7837 u118 118),Z1847,Z1847⟩,(R Z3260 u125 125),Z5191⟩,⟨⟨Z1018,Z7004,Z1018,Z1018⟩,(R Z2351 u38 38),Z3473,(R Z5778 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6177 u10 10) u74 74),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1389 91),(R (R Z7243 u10 10) u74 74),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2662,Z3859⟩,⟨⟨(R u44 Z583 44),Z6733,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1584 91),Z7475,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2980 121),(R (R Z5017 u36 36) u120 120)⟩,⟨⟨Z790,(R (R Z6901 u10 10) u74 74),Z790,Z790⟩,(R u37 Z1974 37),Z3278,Z5403⟩,⟨⟨Z1095,Z7033,Z1095,Z1095⟩,Z2415,Z3589,(R Z5843 u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6240,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1428 91),(R (R (R Z7263 u10 10) u74 74) u119 119),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2698 u120 120),Z4905⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6760 u10 10) u74 74),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1648,Z7533,Z1648,Z1648⟩,Z3100,(R Z5047 u120 120)⟩,⟨⟨Z894,(R Z6929 u118 118),Z894,Z894⟩,(R (R Z2167 u74 74) u108 108),(R Z3316 u120 120),(R Z5505 u120 120)⟩,⟨⟨(R u24 Z1158 24),Z7064,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u44 Z2454 44),Z3647,Z5960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6030,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7178 u10 10) u74 74),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2563,Z3754⟩,⟨⟨(R Z324 u8 8),Z6377,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1516,Z7343,Z1516,Z1516⟩,(R u24 Z2868 24),Z4947⟩,⟨⟨(R Z723 u74 74),Z6842,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1765,Z7782,Z1765,Z1765⟩,Z3200,Z5145⟩,⟨⟨(R u91 Z970 91),Z6986,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u44 Z2239 44),Z3385,(R Z5749 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6096 u119 119),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1358 u74 74),(R (R Z7201 u10 10) u74 74),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R (R Z2642 u113 113) u119 119),Z3818⟩,⟨⟨(R u27 Z518 27),(R (R Z6714 u10 10) u74 74),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1544,(R Z7441 u118 118),Z1544,Z1544⟩,Z2946,Z4994⟩,⟨⟨Z772,(R Z6878 u118 118),Z772,Z772⟩,⟨Z1854,(R Z7843 u118 118),Z1854,Z1854⟩,Z3266,(R Z5363 u36 36)⟩,⟨⟨Z1031,Z7008,Z1031,Z1031⟩,Z2367,Z3495,(R (R Z5784 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6195 u10 10) u74 74),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1393 91),(R (R Z7247 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2675,Z3868⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6739,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1592 91),Z7479,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 (R u27 Z3012 27) 57),Z5021⟩,⟨⟨(R Z799 u8 8),(R (R Z6907 u10 10) u74 74),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u121 Z2093 121),Z3282,Z5409⟩,⟨⟨(R u24 Z1109 24),(R (R Z7037 u10 10) u74 74),(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R (R Z2432 u103 103) u109 109),Z3613,Z5850⟩⟩,⟨⟨⟨(R u72 Z184 72),Z6308,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1469 u21 21),(R (R (R Z7280 u10 10) u74 74) u118 118),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R (R Z2774 u38 38) u53 53),(R Z4911 u36 36)⟩,⟨⟨Z675,Z6769,Z675,Z675⟩,⟨(R Z1658 u88 88),Z7556,(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R u57 Z3106 57),Z5066⟩,⟨⟨Z914,Z6937,Z914,Z914⟩,Z2196,Z3339,(R (R Z5547 u36 36) u120 120)⟩,⟨⟨(R u24 Z1202 24),Z7078,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u104 Z2469 104),Z3663,(R (R Z5964 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6042,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7185 u10 10) u74 74) u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2587,Z3784⟩,⟨⟨(R u72 Z334 72),Z6550,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1527,Z7356,Z1527,Z1527⟩,(R u24 Z2877 24),Z4954⟩,⟨⟨Z729,Z6851,Z729,Z729⟩,⟨Z1799,Z7786,Z1799,Z1799⟩,(R (R Z3208 u118 118) u125 125),Z5158⟩,⟨⟨(R u91 Z980 91),Z6992,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 (R Z2248 u36 36) 44),Z3441,(R (R Z5757 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6128,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1380 91),(R (R Z7209 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2648,Z3824⟩,⟨⟨(R u91 Z548 91),Z6721,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1553,Z7449,Z1553,Z1553⟩,(R u57 Z2953 57),(R Z5002 u36 36)⟩,⟨⟨Z777,(R Z6882 u118 118),Z777,Z777⟩,(R Z1868 u108 108),Z3270,(R (R Z5378 u36 36) u120 120)⟩,⟨⟨(R Z1041 u88 88),(R Z7025 u119 119),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R (R Z2377 u102 102) u109 109),Z3546,Z5789⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6217 u10 10) u74 74),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1401 27),(R (R Z7253 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2687,Z3879⟩,⟨⟨Z618,(R (R Z6748 u10 10) u74 74),Z618,Z618⟩,⟨Z1606,(R Z7484 u119 119),Z1606,Z1606⟩,(R u121 (R u91 Z3038 91) 121),Z5026⟩,⟨⟨Z804,(R (R Z6913 u10 10) u74 74),Z804,Z804⟩,Z2117,Z3291,(R (R Z5469 u36 36) u120 120)⟩,⟨⟨Z1115,(R (R Z7043 u10 10) u74 74),Z1115,Z1115⟩,(R u44 Z2436 44),Z3633,Z5854⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6314,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1481 85),(R (R (R Z7284 u10 10) u74 74) u118 118),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R Z2779 u38 38),Z4915⟩,⟨⟨Z686,Z6795,Z686,Z686⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7691,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z3166,(R Z5084 u120 120)⟩,⟨⟨Z925,(R Z6944 u119 119),Z925,Z925⟩,(R Z2217 u108 108),Z3353,(R Z5671 u36 36)⟩,⟨⟨(R u24 Z1208 24),Z7118,(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R u104 Z2476 104),Z3670,Z5991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6062,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1329,(R (R Z7191 u10 10) u74 74),Z1329,Z1329⟩,(R Z2591 u113 113),Z3799⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z6579,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1531,(R Z7390 u119 119),Z1531,Z1531⟩,(R u57 Z2929 57),Z4960⟩,⟨⟨Z754,Z6855,Z754,Z754⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7791 u118 118),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z3234,(R Z5174 u120 120)⟩,⟨⟨(R u24 Z1002 24),(R Z6998 u118 118),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u37 Z2291 37),Z3469,(R (R Z5770 u36 36) u120 120)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z6166,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u91 Z1384 91),(R (R (R Z7213 u10 10) u74 74) u119 119),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2654,Z3835⟩,⟨⟨(R u91 Z557 91),(R Z6728 u118 118),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1560 27),Z7455,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2976 121),Z5011⟩,⟨⟨Z783,Z6891,Z783,Z783⟩,(R u37 Z1970 37),Z3274,(R Z5386 u120 120)⟩,⟨⟨(R u117 (R u85 Z1081 85) 117),(R Z7029 u119 119),(R u117 (R u85 Z1081 85) 117),(R u117 (R u85 Z1081 85) 117)⟩,Z2382,Z3564,Z5820⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z6224 u10 10) u74 74) u118 118),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1423 91),(R (R Z7259 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2694 u120 120),Z3883⟩,⟨⟨Z656,(R (R Z6754 u10 10) u74 74),Z656,Z656⟩,⟨(R u24 Z1626 24),Z7512,(R u24 Z1626 24),(R u24 Z1626 24)⟩,Z3074,Z5037⟩,⟨⟨(R u65 Z859 65),Z6918,(R u65 Z859 65),(R u65 Z859 65)⟩,Z2148,(R Z3312 u120 120),(R Z5490 u120 120)⟩,⟨⟨Z1138,(R (R Z7049 u10 10) u74 74),Z1138,Z1138⟩,Z2445,Z3641,(R Z5870 u120 120)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6333,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1501,(R (R (R Z7288 u10 10) u74 74) u119 119),Z1501,Z1501⟩,(R Z2829 u53 53),Z4922⟩,⟨⟨Z705,Z6801,Z705,Z705⟩,⟨(R Z1737 u38 38),(R Z7720 u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3175,Z5108⟩,⟨⟨Z931,Z6950,Z931,Z931⟩,(R u44 Z2224 44),Z3372,(R Z5715 u36 36)⟩,⟨⟨(R u24 Z1216 24),Z7133,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u57 Z2490 57),Z3729,Z6005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6016,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z7163,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,Z2557,Z3749⟩,⟨⟨Z300,Z6346,Z300,Z300⟩,⟨Z1513,Z7303,Z1513,Z1513⟩,(R u24 Z2863 24),Z4943⟩,⟨⟨(R Z718 u74 74),Z6835,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z7757 u119 119),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,Z3184,Z5140⟩,⟨⟨(R u27 Z945 27),Z6958,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u44 Z2233 44),Z3380,Z5737⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6090 u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1355,(R (R Z7198 u10 10) u74 74),Z1355,Z1355⟩,Z2618,Z3814⟩,⟨⟨(R u65 Z443 65),Z6598,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1541,(R Z7409 u119 119),Z1541,Z1541⟩,(R u121 Z2938 121),(R Z4969 u36 36)⟩,⟨⟨Z768,(R Z6875 u118 118),Z768,Z768⟩,⟨Z1848,(R Z7838 u119 119),Z1848,Z1848⟩,(R (R Z3263 u119 119) u125 125),Z5261⟩,⟨⟨Z1019,Z7005,Z1019,Z1019⟩,(R Z2353 u38 38),Z3475,(R (R Z5779 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6179 u10 10) u74 74),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1390 91),(R (R Z7244 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2665,Z3861⟩,⟨⟨(R u44 Z584 44),Z6734,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1585 91),(R Z7476 u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2981 121),(R Z5018 u36 36)⟩,⟨⟨Z793,(R (R Z6902 u10 10) u74 74),Z793,Z793⟩,(R u104 (R u72 Z2055 72) 104),Z3279,(R Z5404 u120 120)⟩,⟨⟨(R u24 Z1106 24),(R (R Z7034 u118 118) u119 119),(R u24 Z1106 24),(R u24 Z1106 24)⟩,Z2427,Z3591,(R Z5847 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z6254,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1429 91),(R (R Z7264 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2699 u120 120),Z4906⟩,⟨⟨Z671,(R (R (R Z6761 u10 10) u74 74) u118 118),Z671,Z671⟩,⟨(R Z1653 u88 88),Z7552,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R Z3101 u108 108),Z5048⟩,⟨⟨Z904,Z6932,Z904,Z904⟩,(R (R Z2169 u74 74) u108 108),Z3321,Z5507⟩,⟨⟨(R u85 Z1186 85),Z7067,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u104 Z2463 104),Z3649,(R (R Z5961 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6032,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7179 u10 10) u74 74),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2581,Z3756⟩,⟨⟨Z326,Z6379,Z326,Z326⟩,⟨Z1521,Z7349,Z1521,Z1521⟩,Z2870,(R Z4948 u120 120)⟩,⟨⟨Z724,Z6844,Z724,Z724⟩,⟨(R Z1786 u36 36),Z7783,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z3203,Z5147⟩,⟨⟨(R u91 Z971 91),Z6988,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2242 44),Z3386,Z5750⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6098,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1377 27),(R (R Z7204 u10 10) u74 74),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2645 u119 119),Z3820⟩,⟨⟨(R u91 Z541 91),Z6716,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1545,Z7444,Z1545,Z1545⟩,(R u57 Z2947 57),Z4995⟩,⟨⟨Z773,(R Z6879 u119 119),Z773,Z773⟩,⟨(R u104 Z1856 104),(R Z7844 u119 119),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z3267,(R Z5375 u36 36)⟩,⟨⟨(R Z1036 u88 88),Z7022,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2371,Z3496,(R (R Z5785 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6198 u10 10) u74 74),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1398 27),(R (R Z7248 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2677,Z3873⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z6743,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1596 91),(R Z7480 u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 (R u27 Z3014 27) 57),Z5022⟩,⟨⟨(R Z801 u8 8),(R (R Z6908 u10 10) u74 74),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u121 Z2100 121),Z3283,(R Z5412 u120 120)⟩,⟨⟨(R u24 Z1110 24),(R (R Z7038 u10 10) u74 74),(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R Z2433 u103 103),Z3614,Z5851⟩⟩,⟨⟨⟨(R u72 Z186 72),Z6309,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1470,(R (R (R Z7281 u10 10) u74 74) u119 119),Z1470,Z1470⟩,(R (R Z2776 u38 38) u53 53),Z4912⟩,⟨⟨Z679,Z6770,Z679,Z679⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7558 u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z3112 57),Z5074⟩,⟨⟨Z920,Z6940,Z920,Z920⟩,Z2207,Z3341,(R Z5550 u36 36)⟩,⟨⟨(R u24 Z1203 24),Z7085,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u104 Z2470 104),Z3665,Z5973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6046,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z7186 u10 10) u74 74) u119 119),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R Z2588 u113 113) u118 118),Z3786⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z6554,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1528,Z7358,Z1528,Z1528⟩,(R u57 Z2915 57),(R Z4956 u36 36)⟩,⟨⟨Z732,Z6852,Z732,Z732⟩,⟨Z1811,Z7787,Z1811,Z1811⟩,(R (R Z3209 u118 118) u125 125),Z5165⟩,⟨⟨Z985,Z6995,Z985,Z985⟩,(R u44 (R Z2249 u36 36) 44),Z3443,(R Z5760 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6134,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1381 91),(R (R Z7210 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2649,Z3825⟩,⟨⟨(R u91 Z550 91),Z6722,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1554 27),(R Z7450 u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2973 121),Z5005⟩,⟨⟨Z778,(R Z6883 u119 119),Z778,Z778⟩,(R u37 Z1879 37),Z3271,(R Z5379 u36 36)⟩,⟨⟨(R u85 Z1070 85),Z7026,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R (R Z2379 u102 102) u109 109),Z3547,Z5793⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6218 u10 10) u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1403 27),(R (R (R Z7254 u10 10) u74 74) u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2688,Z3880⟩,⟨⟨Z640,(R (R Z6749 u10 10) u74 74),Z640,Z640⟩,⟨(R u24 Z1620 24),(R (R Z7486 u118 118) u119 119),(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R u121 (R u91 Z3040 91) 121),Z5029⟩,⟨⟨(R u72 Z808 72),(R (R (R Z6914 u10 10) u74 74) u118 118),(R u72 Z808 72),(R u72 Z808 72)⟩,(R u44 Z2119 44),Z3294,(R Z5472 u36 36)⟩,⟨⟨(R u85 Z1126 85),(R (R Z7044 u10 10) u74 74),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2439,Z3635,(R Z5857 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6325,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1487 85),(R (R (R Z7285 u10 10) u74 74) u119 119),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2815,(R Z4917 u120 120)⟩,⟨⟨Z687,Z6796,Z687,Z687⟩,⟨Z1712,Z7693,Z1712,Z1712⟩,Z3167,Z5093⟩,⟨⟨Z926,Z6945,Z926,Z926⟩,(R Z2219 u108 108),Z3355,(R Z5710 u36 36)⟩,⟨⟨(R u24 Z1210 24),Z7119,(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z2477,Z3719,Z5993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6066,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1344,(R (R Z7192 u10 10) u74 74),Z1344,Z1344⟩,(R (R Z2592 u113 113) u118 118),Z3800⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z6580,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1532,Z7401,Z1532,Z1532⟩,(R u121 Z2930 121),Z4961⟩,⟨⟨Z761,Z6869,Z761,Z761⟩,⟨(R Z1815 u97 97),(R Z7792 u119 119),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z3247,Z5175⟩,⟨⟨Z1005,(R Z6999 u119 119),Z1005,Z1005⟩,Z2329,Z3470,(R Z5771 u36 36)⟩⟩,⟨⟨⟨Z88,(R (R Z6173 u10 10) u74 74),Z88,Z88⟩,⟨(R u91 Z1385 91),(R (R Z7238 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2656,Z3839⟩,⟨⟨(R u91 Z558 91),(R Z6729 u119 119),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1565 27),Z7456,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2977 121),(R Z5012 u36 36)⟩,⟨⟨Z784,Z6892,Z784,Z784⟩,(R u37 Z1971 37),Z3275,Z5390⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),Z7030,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,Z2398,Z3570,(R Z5828 u120 120)⟩⟩,⟨⟨⟨Z139,(R (R (R Z6226 u10 10) u74 74) u119 119),Z139,Z139⟩,⟨(R u91 Z1424 91),(R (R Z7260 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2695 u120 120),Z3890⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6755 u10 10) u74 74),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1629,(R Z7519 u118 118),Z1629,Z1629⟩,Z3089,(R Z5038 u120 120)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6922,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z2160,Z3313,Z5491⟩,⟨⟨(R (R Z1147 u88 88) u118 118),(R (R (R Z7050 u10 10) u74 74) u118 118),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,(R u44 Z2447 44),Z3642,(R Z5871 u120 120)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z6334,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1503,(R (R Z7289 u10 10) u74 74),Z1503,Z1503⟩,(R Z2830 u53 53),Z4926⟩,⟨⟨Z706,(R Z6803 u118 118),Z706,Z706⟩,⟨Z1752,Z7735,Z1752,Z1752⟩,Z3178,(R Z5111 u120 120)⟩,⟨⟨Z932,Z6953,Z932,Z932⟩,(R u44 Z2226 44),Z3373,(R Z5716 u36 36)⟩,⟨⟨(R u24 Z1219 24),Z7139,(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z2541,Z3742,Z6007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6018 u118 118),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z7167 u118 118),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,Z2558,Z3750⟩,⟨⟨(R Z322 u8 8),Z6361,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1514,(R Z7304 u118 118),Z1514,Z1514⟩,Z2864,Z4944⟩,⟨⟨(R Z719 u74 74),(R Z6837 u119 119),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1761 u97 97) u102 102),Z7758,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z3196,Z5141⟩,⟨⟨(R u91 Z964 91),Z6982,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u44 Z2235 44),Z3382,(R Z5747 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6092 u118 118),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1356 u74 74),(R (R (R Z7199 u10 10) u74 74) u118 118),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2630,Z3816⟩,⟨⟨(R u65 Z450 65),(R Z6677 u118 118),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1542,Z7410,Z1542,Z1542⟩,(R u121 Z2944 121),(R Z4981 u36 36)⟩,⟨⟨Z770,(R Z6876 u119 119),Z770,Z770⟩,⟨(R u104 Z1850 104),(R (R Z7840 u118 118) u119 119),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3264,(R Z5276 u36 36)⟩,⟨⟨Z1029,(R Z7006 u118 118),Z1029,Z1029⟩,(R Z2354 u38 38),Z3489,(R Z5780 u36 36)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6193 u10 10) u74 74),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1391 91),(R (R (R Z7245 u10 10) u74 74) u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2670 u36 36),Z3864⟩,⟨⟨(R u44 Z585 44),Z6737,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1586 91),(R Z7477 u119 119),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2982 121),(R Z5019 u36 36)⟩,⟨⟨Z796,(R (R Z6903 u10 10) u74 74),Z796,Z796⟩,(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),Z3280,Z5405⟩,⟨⟨(R u24 Z1107 24),(R Z7035 u118 118),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R (R Z2429 u103 103) u109 109),Z3599,(R Z5848 u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z6293,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1430 91),(R (R Z7278 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2764,Z4908⟩,⟨⟨Z673,(R (R (R Z6762 u10 10) u74 74) u119 119),Z673,Z673⟩,⟨(R Z1656 u88 88),(R Z7554 u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R Z3102 u108 108),(R Z5051 u120 120)⟩,⟨⟨Z906,Z6935,Z906,Z906⟩,Z2170,Z3322,(R Z5532 u36 36)⟩,⟨⟨(R u85 Z1188 85),Z7071,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2464,Z3651,(R (R Z5962 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6034 u10 10) u74 74),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7182 u10 10) u74 74),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2582,Z3757⟩,⟨⟨(R u72 Z331 72),Z6533,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1524,(R Z7350 u118 118),Z1524,Z1524⟩,(R u24 Z2872 24),Z4949⟩,⟨⟨Z726,(R Z6845 u118 118),Z726,Z726⟩,⟨(R Z1787 u36 36),(R Z7784 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z3205 u118 118) u125 125),(R Z5152 u36 36)⟩,⟨⟨(R u91 Z977 91),(R Z6989 u118 118),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 (R Z2245 u36 36) 44),Z3388,Z5751⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6100,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1378 91),(R (R Z7205 u10 10) u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2646 u113 113) u119 119),Z3822⟩,⟨⟨(R u91 Z544 91),Z6717,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1546,Z7447,Z1546,Z1546⟩,(R u57 Z2948 57),(R Z4998 u120 120)⟩,⟨⟨Z774,Z6880,Z774,Z774⟩,⟨(R u104 Z1857 104),(R (R Z7846 u118 118) u119 119),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3268,(R Z5376 u36 36)⟩,⟨⟨(R Z1038 u88 88),Z7023,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2374,Z3508,(R Z5787 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6210 u10 10) u74 74),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1399 27),(R (R Z7251 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2681,Z3874⟩,⟨⟨(R Z616 u108 108),Z6744,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1597 91),(R Z7481 u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 (R u27 Z3015 27) 57),Z5023⟩,⟨⟨(R Z802 u8 8),(R (R Z6911 u10 10) u74 74),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u121 Z2106 121),Z3284,Z5417⟩,⟨⟨(R u24 Z1111 24),(R (R Z7039 u10 10) u74 74),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R (R Z2434 u103 103) u109 109),Z3619,Z5852⟩⟩,⟨⟨⟨Z191,Z6310,Z191,Z191⟩,⟨(R Z1473 u21 21),(R (R Z7282 u10 10) u74 74),(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R (R Z2777 u38 38) u53 53),Z4913⟩,⟨⟨Z680,Z6782,Z680,Z680⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7564 u118 118) u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z3117 57),Z5077⟩,⟨⟨Z922,Z6942,Z922,Z922⟩,Z2209,Z3351,(R (R Z5613 u36 36) u120 120)⟩,⟨⟨(R u24 Z1205 24),Z7086,(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z2471,Z3666,Z5975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6048,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7187 u10 10) u74 74),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R Z2589 u113 113) u118 118),Z3787⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z6566,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1529,(R Z7359 u118 118),Z1529,Z1529⟩,(R u57 Z2926 57),Z4957⟩,⟨⟨Z733,(R Z6853 u118 118),Z733,Z733⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7788 u118 118),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z3211,Z5172⟩,⟨⟨Z989,Z6996,Z989,Z989⟩,(R u37 Z2278 37),Z3446,(R Z5763 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6136,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1382 91),(R (R Z7211 u10 10) u74 74),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2651,Z3830⟩,⟨⟨(R u91 Z554 91),Z6726,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1558 27),(R Z7451 u119 119),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2974 121),(R Z5008 u120 120)⟩,⟨⟨Z780,(R (R Z6884 u10 10) u74 74),Z780,Z780⟩,(R (R (R u37 Z1888 37) u38 38) u53 53),Z3272,(R Z5381 u36 36)⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),Z7027,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,(R (R Z2380 u102 102) u109 109),Z3550,(R Z5798 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6219 u10 10) u74 74),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1421 91),(R (R (R Z7255 u10 10) u74 74) u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2689,Z3881⟩,⟨⟨Z643,(R (R Z6750 u10 10) u74 74),Z643,Z643⟩,⟨(R u24 Z1621 24),(R Z7487 u118 118),(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R u121 (R u91 Z3041 91) 121),Z5033⟩,⟨⟨(R u72 Z811 72),(R (R (R Z6915 u10 10) u74 74) u119 119),(R u72 Z811 72),(R u72 Z811 72)⟩,(R u44 Z2128 44),Z3297,Z5474⟩,⟨⟨(R u85 Z1127 85),(R (R Z7047 u10 10) u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u44 Z2441 44),Z3637,(R Z5863 u120 120)⟩⟩,⟨⟨⟨Z247,Z6327,Z247,Z247⟩,⟨(R Z1496 u125 125),(R (R Z7286 u10 10) u74 74),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2824,Z4918⟩,⟨⟨Z691,Z6797,Z691,Z691⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7694 u118 118),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z3172,Z5104⟩,⟨⟨Z927,Z6948,Z927,Z927⟩,(R Z2220 u108 108),Z3357,(R (R Z5713 u36 36) u120 120)⟩,⟨⟨(R u24 Z1212 24),Z7122,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u104 Z2481 104),Z3726,Z5995⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6068,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1348,(R (R Z7193 u10 10) u74 74),Z1348,Z1348⟩,Z2594,Z3810⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z6585,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1533,Z7405,Z1533,Z1533⟩,(R u121 Z2933 121),(R Z4962 u120 120)⟩,⟨⟨Z764,Z6870,Z764,Z764⟩,⟨(R (R Z1817 u97 97) u103 103),Z7833,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R Z3258 u119 119) u125 125),Z5176⟩,⟨⟨(R u24 Z1008 24),Z7000,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2345,Z3471,(R Z5772 u36 36)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6174 u10 10) u74 74),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1387 91),(R (R Z7239 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2658,Z3854⟩,⟨⟨Z565,Z6730,Z565,Z565⟩,⟨(R u27 Z1572 27),(R Z7458 u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2978 121),(R Z5013 u36 36)⟩,⟨⟨Z787,Z6897,Z787,Z787⟩,(R u37 Z1972 37),Z3276,(R Z5399 u120 120)⟩,⟨⟨(R u117 (R u85 Z1086 85) 117),(R Z7031 u118 118),(R u117 (R u85 Z1086 85) 117),(R u117 (R u85 Z1086 85) 117)⟩,Z2403,Z3575,(R Z5832 u120 120)⟩⟩,⟨⟨⟨Z141,(R (R (R Z6228 u10 10) u74 74) u119 119),Z141,Z141⟩,⟨(R u91 Z1425 91),(R (R Z7261 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2696 u120 120),Z3891⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6758 u10 10) u74 74),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1636,Z7525,Z1636,Z1636⟩,Z3096,Z5039⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6923,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z2165 u74 74) u108 108),(R Z3314 u120 120),Z5493⟩,⟨⟨Z1148,(R (R (R Z7051 u10 10) u74 74) u119 119),Z1148,Z1148⟩,(R u44 Z2448 44),Z3644,Z5872⟩⟩,⟨⟨⟨(R Z272 u38 38),Z6335,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1504,(R (R (R (R Z7290 u10 10) u74 74) u118 118) u119 119),Z1504,Z1504⟩,Z2831,Z4930⟩,⟨⟨Z707,(R Z6804 u119 119),Z707,Z707⟩,⟨Z1754,Z7754,Z1754,Z1754⟩,Z3180,Z5120⟩,⟨⟨Z933,Z6954,Z933,Z933⟩,(R u44 Z2227 44),Z3375,(R Z5734 u120 120)⟩,⟨⟨(R u24 (R Z1222 u8 8) 24),Z7140,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,Z2547,Z3743,Z6009⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19601 ok19601)
