import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s33574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358969585) (lf 57349) (lf 57349)) (node (lf 15503532199) (lf 136352865214584) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241696) (lf 1035953272043389028) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108608643271) (lf 8781541979780278698016) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 110512261243017) (lf 3277117) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468655) (lf 1135012668878323776) (lf 16040468655) (lf 16040468655)) (node (lf 1044945627757707400) (lf 15839158380) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1639378441399517228)) (node (node (lf 14429708439) (lf 3449251) (lf 14429708439) (lf 14429708439)) (node (lf 516135) (lf 1080956280014962716) (lf 516135) (lf 516135)) (node (lf 6376054855) (lf 792708306576998408) (lf 6376054855) (lf 6376054855)) (lf 2056439)) (node (node (lf 105014166282383) (lf 864783491928686632) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311917) (lf 1080990365681238056) (lf 68723839311917) (lf 68723839311917)) (node (lf 1144036915530088654) (lf 130855037943876) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 2072701))) (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 1135032463510175844) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197630113) (lf 1144046262049292388) (lf 141300197630113) (lf 141300197630113)) (node (lf 1621361843598311524) (lf 999895880608383024) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 96217938927759) (lf 3293511) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622125) (lf 138554572406908) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925327) (lf 882803945067020336) (lf 1925327) (lf 1925327)) (lf 8855504637150434525356)) (node (node (lf 50029859676187) (lf 3539327) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361316282518) (lf 9297969746852769595420) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 991317) (lf 140747018862606) (lf 991317) (lf 991317)) (lf 8389566549)) (node (node (lf 18144022470681) (lf 878300894926897196) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021037) (lf 1117002670294368300) (lf 139100906021037) (lf 139100906021037)) (node (lf 761937) (lf 127558113624156) (lf 761937) (lf 761937)) (lf 141304224719069))) (node (node (node (lf 2617319431) (lf 3375389) (lf 2617319431) (lf 2617319431)) (node (lf 12550774947) (lf 109961632940060) (lf 12550774947) (lf 12550774947)) (node (lf 1459221260487139394) (lf 12013797408) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789388489) (lf 1071964470836330564) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1812127763) (lf 3277149) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 9150296712871999160344) (lf 132504104607919) (lf 132504104607919)) (node (lf 5302181903) (lf 1112511166905303108) (lf 5302181903) (lf 5302181903)) (lf 140203907735727)) (node (node (lf 33537319477275) (lf 878294296514854936) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526441) (lf 9150395795362336374814) (lf 12953526441) (lf 12953526441)) (node (lf 16846151899) (lf 10738073632) (lf 16846151899) (lf 16846151899)) (lf 974935)) (node (node (lf 106113677861009) (lf 1135014320159031342) (lf 106113677861009) (lf 106113677861009)) (node (lf 9298023808193998979228) (lf 131954818531374) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8634112179769926238370) (lf 7231970431693979353102) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023726687))) (node (node (node (lf 7305658333200028598407) (lf 3375413) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906349229) (lf 810742500590780460) (lf 15906349229) (lf 15906349229)) (node (lf 12027736546106338197510) (lf 16577511494) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742819) (lf 8781713137456840015942) (lf 7315742819) (lf 7315742819))) (node (node (lf 14295670917) (lf 3195245) (lf 14295670917) (lf 14295670917)) (node (lf 8855301943827363070096) (lf 9297996766251510611992) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14430134419) (lf 78074452492296) (lf 14430134419) (lf 14430134419)) (lf 141303419363505)) (node (node (lf 990895282853224602) (lf 1026927927893983260) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9224227824150620029082) (lf 9371756729744811786280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135028616763703500) (lf 140749300564016) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 1153058410315186360)) (node (node (lf 6778363945) (lf 1135014320964337722) (lf 6778363945) (lf 6778363945)) (node (lf 12819325087) (lf 9150611983537613340730) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079493) (lf 8781641049076476379150) (lf 134706081079493) (lf 134706081079493)) (lf 9445881518900173848766)))) (node (node (node (node (lf 155655) (lf 141304224751809) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 1026937276360065108) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 1117019164847833190) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 1071944679627030560) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7379454317793297612932) (lf 3440961) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458762415) (lf 126457260146790) (lf 131404458762415) (lf 131404458762415)) (node (lf 745551) (lf 15972884590) (lf 745551) (lf 745551)) (lf 139104396091627)) (node (node (lf 2214797321) (lf 3219847) (lf 2214797321) (lf 2214797321)) (node (lf 1515687) (lf 6862963500321660567580) (lf 1515687) (lf 1515687)) (node (lf 122609976533143) (lf 9445804897225986129928) (lf 122609976533143) (lf 122609976533143)) (lf 2056419)) (node (node (lf 122606218076311) (lf 963877533915988008) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570810909) (lf 9372062974519473537064) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144036915261587614) (lf 122059079008326) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 70926889361469))) (node (node (node (lf 1597603) (lf 3211529) (lf 1597603) (lf 1597603)) (node (lf 128105521225897) (lf 1135033563021803622) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933595480224) (lf 9127223304) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1621361843598295080) (lf 7305793462074738245692) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 927837191354318991) (lf 3244363) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11215908654132681343016) (lf 6641530511643681980440) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1053962173398220994) (lf 1071955129416925232) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1957999)) (node (node (lf 85232590957989897477251082) (lf 13423370384) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639449) (lf 9150422815860589019164) (lf 3825639449) (lf 3825639449)) (node (lf 1549304248285167640) (lf 107762474844186) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 16712114405)) (node (node (lf 4362346525) (lf 1026927928967725100) (lf 4362346525) (lf 4362346525)) (node (lf 139101174472885) (lf 9150539918246993887276) (lf 139101174472885) (lf 139101174472885)) (node (lf 6241787937) (lf 127558247841886) (lf 6241787937) (lf 6241787937)) (lf 141304224522429))) (node (node (node (lf 4764852231) (lf 3211553) (lf 4764852231) (lf 4764852231)) (node (lf 102266259734690) (lf 774711504548495400) (lf 102266259734690) (lf 102266259734690)) (node (lf 117111747322053) (lf 12013928496) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474212521) (lf 8707863109667572662340) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 7822194189957278826520) (lf 132503030833321) (lf 132503030833321)) (node (lf 14966972615) (lf 1112518863486812228) (lf 14966972615) (lf 14966972615)) (lf 140203773255855)) (node (node (lf 10478164998020239958042) (lf 878307490654584856) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16711622825) (lf 9150611968144450551838) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 129753110380576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023639)) (node (node (lf 864779649745649808) (lf 963877534721294388) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8523358271) (lf 9150422829054728552500) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971973) (lf 8781532962685419290638) (lf 59930430971973) (lf 59930430971973)) (lf 115457138711701987074490430))) (node (node (node (lf 1188972292462395396) (lf 3522869) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26941189316623) (lf 1026915282704957484) (lf 26941189316623) (lf 26941189316623)) (node (lf 8486466157489772093634) (lf 2023504) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726115) (lf 1044957166320730192) (lf 15906726115) (lf 15906726115))) (node (node (lf 954862087250788484) (lf 3342701) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 417827) (lf 7896161310237346398232) (lf 417827) (lf 417827)) (node (lf 5704933445) (lf 103363220307976) (lf 5704933445) (lf 5704933445)) (lf 141303419314353)) (node (node (lf 18144022421519) (lf 1116999920441557020) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026781) (lf 9371783751342576058408) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298154428528259072156) (lf 120958896275516) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8389615675)) (node (node (lf 10773348927599370633250) (lf 963877535526600768) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 17114325151) (lf 131954818678848) (lf 17114325151) (lf 17114325151)) (node (lf 1099005867797004484) (lf 8781532969282489057306) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 8658083965)))) (node (node (node (node (lf 548883) (lf 9482770506747171700928) (lf 548883) (lf 548883)) (node (lf 2751782921) (lf 1026938375871692886) (lf 2751782921) (lf 2751782921)) (node (lf 106115557171361) (lf 1080981572540874836) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076843046387410583718) (lf 8781641058972081029152) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 221195) (lf 3195205) (lf 221195) (lf 221195)) (node (lf 12819226767) (lf 1035944472192270420) (lf 12819226767) (lf 12819226767)) (node (lf 876635) (lf 882803942785318926) (lf 876635) (lf 876635)) (lf 139104396091621)) (node (node (lf 10268893321) (lf 3441021) (lf 10268893321) (lf 10268893321)) (node (lf 1466535) (lf 6641611578635998052380) (lf 1466535) (lf 1466535)) (node (lf 1108007568553853078) (lf 107761669537806) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1859763)) (node (node (lf 122608365592719) (lf 1116985074618007563) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187765) (lf 1080962878158569516) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657821789) (lf 140750776959046) (lf 8657821789) (lf 8657821789)) (lf 114852565098911132447113276))) (node (node (node (lf 4630585349) (lf 3162383) (lf 4630585349) (lf 4630585349)) (node (lf 1044936280432255142) (lf 139654084452478) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 565315) (lf 846775145363636232) (lf 565315) (lf 565315)) (node (lf 128108608659625) (lf 9445615774628938547260) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 97317584773263) (lf 3211601) (lf 97317584773263) (lf 97317584773263)) (node (lf 1369129474381414440) (lf 8486204919017992585240) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 129757137707204) (lf 1112510066856788028) (lf 129757137707204) (lf 129757137707204)) (lf 13503516619794991923246)) (node (node (lf 102815008776339) (lf 126456924602470) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120705081) (lf 9150539909450900865052) (lf 8120705081) (lf 8120705081)) (node (lf 8255168603) (lf 122056126218266) (lf 8255168603) (lf 8255168603)) (lf 16980549845)) (node (node (lf 88521357631633) (lf 1135014320024813612) (lf 88521357631633) (lf 88521357631633)) (node (lf 103915996946589) (lf 9150611975841031946284) (lf 103915996946589) (lf 103915996946589)) (node (lf 1056801) (lf 129757942218856) (lf 1056801) (lf 1056801)) (lf 139104127525053))) (node (node (node (lf 10134560903) (lf 3309861) (lf 10134560903) (lf 10134560903)) (node (lf 128655344124066) (lf 864783497096069160) (lf 128655344124066) (lf 128655344124066)) (node (lf 8412670172896167502018) (lf 16577429564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835670185) (lf 8781695121958818873412) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14295441555) (lf 3424615) (lf 14295441555) (lf 14295441555)) (node (lf 106114751733905) (lf 6862972505321892069400) (lf 106114751733905) (lf 106114751733905)) (node (lf 14966972559) (lf 135802974240838) (lf 14966972559) (lf 14966972559)) (lf 9372026984762365821102)) (node (node (lf 121506840682651) (lf 131954482806808) (lf 121506840682651) (lf 121506840682651)) (node (lf 11585104751533025091634) (lf 7084324435803647606824) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241820701) (lf 107763951239216) (lf 6241820701) (lf 6241820701)) (lf 8121032761)) (node (node (lf 319523) (lf 1116999922052169780) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 1144024268595511348) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 8191246159524894654478) (lf 7315693637) (lf 7315693637)) (lf 141304358887647))) (node (node (node (lf 110510650499207) (lf 3473719) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049777679) (lf 864790094165835828) (lf 61026049777679) (lf 61026049777679)) (node (lf 8486466157489704943750) (lf 16577691740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846282987) (lf 1153049056546455632) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 3342703) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 1080989265095852056) (lf 1466531) (lf 1466531)) (node (lf 14295916741) (lf 120955406614536) (lf 14295916741) (lf 14295916741)) (lf 1153054011597586608)) (node (node (lf 86441664369572614550798358) (lf 963877533244899358) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860085) (lf 963880282695057448) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376054815) (lf 130854501072956) (lf 6376054815) (lf 6376054815)) (lf 16980599019)) (node (node (lf 10773348927599370633220) (lf 1116999922857476160) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 35738222010417) (lf 8486466149786613104704) (lf 35738222010417) (lf 35738222010417)) (node (lf 61029942616163) (lf 8117360113933724549152) (lf 61029942616163) (lf 61029942616163)) (lf 8658083905)))) (node (node (node (node (lf 1204357) (lf 1157563659344281792) (lf 1204357) (lf 1204357)) (node (lf 3825541129) (lf 1144031966183538774) (lf 3825541129) (lf 3825541129)) (node (lf 141300197728417) (lf 1080990368768245846) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500755045) (lf 8117450194722365145136) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961593105863866925062) (lf 3342661) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 131956697333860) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794253) (lf 999897533097164814) (lf 1794253) (lf 1794253)) (lf 139104127590605)) (node (node (lf 12416393353) (lf 3383707) (lf 12416393353) (lf 12416393353)) (node (lf 2023615) (lf 8412526031313100505116) (lf 2023615) (lf 2023615)) (node (lf 5839167513) (lf 122055320911886) (lf 5839167513) (lf 5839167513)) (lf 8389599349)) (node (node (lf 8191210140627843104910) (lf 1134999473396146216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665325) (lf 9297996777246626889772) (lf 103916399665325) (lf 103916399665325)) (node (lf 778273) (lf 15838576720) (lf 778273) (lf 778273)) (lf 139105067180253))) (node (node (node (lf 1613957) (lf 3326223) (lf 1613957) (lf 1613957)) (node (lf 1044936280432255112) (lf 756688309945958424) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1630403) (lf 12013649934) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 8781541999571487998020) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96767761850510) (lf 3162451) (lf 96767761850510) (lf 96767761850510)) (node (lf 106114751783081) (lf 6198817661073102192664) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449747535) (lf 107764152664132) (lf 7449747535) (lf 7449747535)) (lf 132507192090799)) (node (node (lf 981886983952629915) (lf 138551552508028) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526453) (lf 9150611967044938924060) (lf 12953526453) (lf 12953526453)) (node (lf 14832853203) (lf 96767761055776) (lf 14832853203) (lf 14832853203)) (lf 16443416757)) (node (node (lf 106113677910161) (lf 1035935128356700206) (lf 106113677910161) (lf 106113677910161)) (node (lf 7084401006900703232156) (lf 9298276000423524368428) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772459235) (lf 140753327095916) (lf 15772459235) (lf 15772459235)) (lf 9445872513899808129212))) (node (node (node (lf 11208351879) (lf 3211569) (lf 11208351879) (lf 11208351879)) (node (lf 59927477755949) (lf 131952670801960) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172895966150788) (lf 16577495108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150634525732254580904) (lf 1153030364848586822) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12147957893) (lf 3211625) (lf 12147957893) (lf 12147957893)) (node (lf 8855301943827497320616) (lf 900822190256504856) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 102157552558725185994768402) (lf 129754385449040) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 141303419363565)) (node (node (lf 12684894365) (lf 878300893853155356) (lf 12684894365) (lf 12684894365)) (node (lf 12685107355) (lf 6862999535715749363752) (lf 12685107355) (lf 12685107355)) (node (lf 139103053766869) (lf 122057602613296) (lf 139103053766869) (lf 139103053766869)) (lf 1153058410315284712)) (node (node (lf 1859747) (lf 1026927929907249210) (lf 1859747) (lf 1859747)) (node (lf 12953575599) (lf 1080969476167958586) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681093) (lf 999877188910710798) (lf 130307497681093) (lf 130307497681093)) (lf 140203773386943))) (node (node (node (lf 110511187370117) (lf 3391803) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142328850567594819598) (lf 954868683783176256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595131529) (lf 15570108467) (lf 128106595131529) (lf 128106595131529)) (lf 1941613)) (node (node (lf 14429659287) (lf 3252619) (lf 14429659287) (lf 14429659287)) (node (lf 12685090997) (lf 9150296715071022415900) (lf 12685090997) (lf 12685090997)) (node (lf 16443416773) (lf 130851011411976) (lf 16443416773) (lf 16443416773)) (lf 2056437)) (node (node (lf 105014166282395) (lf 878297596123529256) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221977645) (lf 1117002670025932840) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699612319) (lf 120959433146436) (lf 140202699612319) (lf 140202699612319)) (lf 17114816731)) (node (node (lf 6912598055) (lf 117661167542358) (lf 6912598055) (lf 6912598055)) (node (lf 70922862534705) (lf 1026938376207237206) (lf 70922862534705) (lf 70922862534705)) (node (lf 108203214782563847118798886) (lf 8560172043696106668064) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 8658034753))))) (node (node (node (node (node (lf 155653) (lf 141304358969537) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 138551888470140) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268019740704) (lf 131956697792612) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407277777095) (lf 990879885126402080) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318524477583) (lf 116561655496788) (lf 97318524477583) (lf 97318524477583)) (node (lf 127556839325832) (lf 16577822828) (lf 127556839325832) (lf 127556839325832)) (lf 13429788191944845590572)) (node (node (lf 14429642887) (lf 3473785) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123072213014) (lf 9150341751067296202780) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122609976631495) (lf 1044909887320621064) (lf 122609976631495) (lf 122609976631495)) (lf 2023651)) (node (node (lf 122606352326799) (lf 878307491728326696) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311901) (lf 1117024660258488360) (lf 68723839311901) (lf 68723839311901)) (node (lf 1004422578034032798) (lf 140750642741316) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 70926889558125))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 1144039662764933220) (lf 128104984289447) (lf 128104984289447)) (node (lf 7121298999747529801888) (lf 1135043461646352504) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621353597059760168) (lf 1044931877553176624) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 783713206245908614) (lf 3342663) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622121) (lf 139654084034686) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794243) (lf 1112496871911751728) (lf 1794243) (lf 1794243)) (lf 9298240007368015970476)) (node (node (lf 50031738724379) (lf 107212585435160) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 7084387479601361141788) (lf 1515577) (lf 1515577)) (node (lf 696345) (lf 87971265249306) (lf 696345) (lf 696345)) (lf 8389566517)) (node (node (lf 2214846489) (lf 878304193461829676) (lf 2214846489) (lf 2214846489)) (node (lf 139100906021021) (lf 1144024268058640428) (lf 139100906021021) (lf 139100906021021)) (node (lf 1056861) (lf 129757136912476) (lf 1056861) (lf 1056861)) (lf 141304224719037))) (node (node (node (lf 4764803079) (lf 3490077) (lf 4764803079) (lf 4764803079)) (node (lf 12550791331) (lf 756691608480841758) (lf 12550791331) (lf 12550791331)) (node (lf 1459212463387459588) (lf 10738393120) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132506789388457) (lf 8560280149878373056580) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1237139) (lf 3293533) (lf 1237139) (lf 1237139)) (node (lf 132503030849681) (lf 9297870665461944008728) (lf 132503030849681) (lf 132503030849681)) (node (lf 7449862223) (lf 1044942877702815812) (lf 7449862223) (lf 7449862223)) (lf 131407411994799)) (node (node (lf 51129505521691) (lf 878296495538143256) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526425) (lf 7822257243650597011486) (lf 12953526425) (lf 12953526425)) (node (lf 14967070875) (lf 120957017227296) (lf 14967070875) (lf 14967070875)) (lf 2040055)) (node (node (lf 7084274890716363292816) (lf 878304193998700596) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4362592315) (lf 7084387492795500675124) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 882783597659455502) (lf 1876069) (lf 1876069)) (lf 115457138711704186634747998))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 130304812916909) (lf 837764098355052588) (lf 130304812916909) (lf 130304812916909)) (node (lf 118211393167559) (lf 655411) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255283307) (lf 999920069864292432) (lf 8255283307) (lf 8255283307))) (node (node (lf 810733705035399300) (lf 3244397) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1466419) (lf 963880281621315608) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 84671522357256) (lf 14698569875) (lf 14698569875)) (lf 141303419347177)) (node (node (lf 1302559) (lf 1035935127148740636) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 7084387486198430908456) (lf 1548349) (lf 1548349)) (node (lf 995415378645057692) (lf 107764756545596) (lf 995415378645057692) (lf 995415378645057692)) (lf 2056315)) (node (node (lf 6778429481) (lf 1144021520219095098) (lf 6778429481) (lf 6778429481)) (node (lf 17114325179) (lf 9150620990736868098106) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 8707863079980758712334) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9408965512754617893054)))) (node (node (node (node (lf 286727) (lf 141304224686273) (lf 286727) (lf 286727)) (node (lf 15503515783) (lf 131955624009812) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744817) (lf 136355549610104) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143297191) (lf 1153009474127659040) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379454317793767399558) (lf 3522881) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403519221903) (lf 16107765904) (lf 131403519221903) (lf 131403519221903)) (node (lf 876623) (lf 16577839214) (lf 876623) (lf 876623)) (lf 132507057873069)) (node (node (lf 3825410057) (lf 3375485) (lf 3825410057) (lf 3825410057)) (node (lf 1515671) (lf 7084324429206577840156) (lf 1515671) (lf 1515671)) (node (lf 1108007568553951430) (lf 87970459942926) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056403)) (node (node (lf 105014032031887) (lf 1026927928699289640) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570745373) (lf 9372080988917983051816) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371950412022486253726) (lf 127556637229126) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 68726792364093))) (node (node (node (lf 873787397950718084) (lf 3227913) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289417) (lf 1144040762276560998) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933327044768) (lf 12013600776) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132506789404901) (lf 8117450201319434911804) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 927837191354310790) (lf 3293515) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1369121227842879528) (lf 6862891440528599253016) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832738501) (lf 882808893070671932) (lf 14832738501) (lf 14832738501)) (lf 61030076833839)) (node (node (lf 85232590957988797898440714) (lf 116561319952468) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639541) (lf 9297996768450533867548) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 108861986488346) (lf 1794139) (lf 1794139)) (lf 16712114389)) (node (node (lf 4362346521) (lf 1035935128222482476) (lf 4362346521) (lf 4362346521)) (node (lf 106115557073053) (lf 1080981569856520236) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657805345) (lf 129757271130206) (lf 8657805345) (lf 8657805345)) (lf 139104664527069))) (node (node (node (lf 4764917767) (lf 3277089) (lf 4764917767) (lf 4764917767)) (node (lf 128654538801314) (lf 783718703803252776) (lf 128654538801314) (lf 128654538801314)) (node (lf 125907840344261) (lf 11812134960) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803273) (lf 8781650085962545086532) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161207443) (lf 3539301) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 8412490000317058220056) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 1071964475467087940) (lf 16040714439) (lf 16040714439)) (lf 9372026984762366017742)) (node (node (lf 1279072875734892573) (lf 109964250251288) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 16711622809) (lf 9298275992726942973982) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 130852622024736) (lf 1810525) (lf 1810525)) (lf 2039929)) (node (node (lf 864779649745617040) (lf 1026927929504596020) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4228341807) (lf 9297996781644673400884) (lf 4228341807) (lf 4228341807)) (node (lf 7315726437) (lf 9445615749340171108366) (lf 7315726437) (lf 7315726437)) (lf 141304358985967))) (node (node (node (lf 9740061028098481635332) (lf 3359031) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026184060967) (lf 131952939237420) (lf 61026184060967) (lf 61026184060967)) (node (lf 7896134315035445444742) (lf 14764703795) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 1071978764487606352) (lf 16846266603) (lf 16846266603))) (node (node (lf 954862087519223940) (lf 3162479) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 417811) (lf 9150539907251877609496) (lf 417811) (lf 417811)) (node (lf 6241820741) (lf 107761266884616) (lf 6241820741) (lf 6241820741)) (lf 1085498367919587504)) (node (node (lf 52229017165839) (lf 1135014318951071772) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311931) (lf 9150449844055423057960) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616360984732) (lf 122058407919676) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 8523833435)) (node (node (lf 10773348923201055637508) (lf 1026927930309902400) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 1581121) (lf 1144024269400817728) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260036) (lf 999883785980477466) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 70927023841345)))) (node (node (node (node (lf 548899) (lf 1157564759124410560) (lf 548899) (lf 548899)) (node (lf 3825606697) (lf 131955758227542) (lf 3825606697) (lf 3825606697)) (node (lf 141300197728441) (lf 9150548947436481200212) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076870068535266164902) (lf 9445723845626832846880) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 16040583343) (lf 131955623592020) (lf 16040583343) (lf 16040583343)) (node (lf 12175328519692063621130) (lf 1112497969141694478) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 132507057823917)) (node (node (lf 88520954929289) (lf 3473789) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466519) (lf 9150368772665060474908) (lf 1466519) (lf 1466519)) (node (lf 9076798001593970114710) (lf 108861181181966) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1728691)) (node (node (lf 7010483411371519295630) (lf 1116985074618228776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187757) (lf 9297969755648862617644) (lf 106115557187757) (lf 106115557187757)) (node (lf 6376103969) (lf 14764703824) (lf 6376103969) (lf 6376103969)) (lf 141304224768237))) (node (node (node (lf 565253) (lf 3211535) (lf 565253) (lf 565253)) (node (lf 1044931881915957384) (lf 1135043458626453624) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 581699) (lf 1112497968739041288) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 8707755018878469062716) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 97317584773257) (lf 3244369) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751783085) (lf 1080949682676662296) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 1071960077420576828) (lf 1695823) (lf 1695823)) (lf 13503584176538449985582)) (node (node (lf 120409073901723) (lf 16107307019) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825541145) (lf 1080981568782778396) (lf 3825541145) (lf 3825541145)) (node (lf 6376087579) (lf 129752707727386) (lf 6376087579) (lf 6376087579)) (lf 16980549813)) (node (node (lf 106113677910173) (lf 1144021519279570988) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971885) (lf 9150620983040286703660) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657707041) (lf 130857453863016) (lf 8657707041) (lf 8657707041)) (lf 9445872513900345131228))) (node (node (node (lf 11208302727) (lf 3326245) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 109962438246440) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 13153894451) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9150666052579048063176) (lf 9445804930211334963268) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14295474323) (lf 3457383) (lf 14295474323) (lf 14295474323)) (node (lf 132504104607913) (lf 9297942723055982067736) (lf 132504104607913) (lf 132504104607913)) (node (lf 16040714383) (lf 122057803939920) (lf 16040714383) (lf 16040714383)) (lf 9372026984762097385646)) (node (node (lf 12684861595) (lf 1116999920173121560) (lf 12684861595) (lf 12684861595)) (node (lf 94905178124558541550665754) (lf 900814494748737576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 108863462883376) (lf 8389369885) (lf 8389369885)) (lf 113643749955258445950943288)) (node (node (lf 811043) (lf 1135014320561684532) (lf 811043) (lf 811043)) (node (lf 8523341871) (lf 1080989266974900276) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 8707754993589701623822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304358887615))) (node (node (node (lf 110511187370119) (lf 3506487) (lf 110511187370119) (lf 110511187370119)) (node (lf 61027123585039) (lf 864793392700719162) (lf 61027123585039) (lf 61027123585039)) (node (lf 128106595147973) (lf 14898937907) (lf 128106595147973) (lf 128106595147973)) (node (lf 1958123) (lf 1153052355081388112) (lf 1958123) (lf 1958123))) (node (node (lf 5838675991) (lf 3482023) (lf 5838675991) (lf 5838675991)) (node (lf 1466515) (lf 9298194924635115274264) (lf 1466515) (lf 1466515)) (node (lf 134705007206597) (lf 122054918258696) (lf 134705007206597) (lf 134705007206597)) (lf 1007715)) (node (node (lf 86441664369572614550765582) (lf 1116999920575774750) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33539064438813) (lf 1026930677478359080) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523603999) (lf 140750105870396) (lf 8523603999) (lf 8523603999)) (lf 16980599003)) (node (node (lf 3154452519) (lf 1135014321366990912) (lf 3154452519) (lf 3154452519)) (node (lf 35738221944865) (lf 1117024661869101120) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029942616135) (lf 8560081971703559094304) (lf 61029942616135) (lf 61029942616135)) (lf 8658067577)))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 1035953271707844708) (lf 7046897705) (lf 7046897705)) (node (lf 106115288670369) (lf 1117024663345496150) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498665) (lf 8560172052492199690288) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9961593105864873598986) (lf 3162439) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8781505959783715618958) (lf 131956831551590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925325) (lf 846775146571595802) (lf 1925325) (lf 1925325)) (lf 139104127590573)) (node (node (lf 101715631349897) (lf 3408255) (lf 101715631349897) (lf 101715631349897)) (node (lf 1368215) (lf 8486313007608072929308) (lf 1368215) (lf 1368215)) (node (lf 991319) (lf 127552879132686) (lf 991319) (lf 991319)) (lf 8121131109)) (node (node (lf 8191210140627843072142) (lf 1135014319756378152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399665309) (lf 1080969475228434476) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657821777) (lf 15972810832) (lf 8657821777) (lf 8657821777)) (lf 139105067180221))) (node (node (node (lf 1105927) (lf 3408153) (lf 1105927) (lf 1105927)) (node (lf 11745468579) (lf 109961364504600) (lf 11745468579) (lf 11745468579)) (node (lf 1728707) (lf 16577052686) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 9445624786226239815748) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 792721505079378056) (lf 3277145) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 97318524493969) (lf 6420178589958019465240) (lf 97318524493969) (lf 97318524493969)) (node (lf 5436465167) (lf 135802840023108) (lf 5436465167) (lf 5436465167)) (lf 140203907735783)) (node (node (lf 981886983818403986) (lf 139651064135806) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622761) (lf 9150620974244193681436) (lf 12416622761) (lf 12416622761)) (node (lf 16846135515) (lf 103364830920736) (lf 16846135515) (lf 16846135515)) (lf 991351)) (node (node (lf 88521223381137) (lf 131953072824366) (lf 88521223381137) (lf 88521223381137)) (node (lf 9298023808194401697948) (lf 7822257252446690033710) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789603) (lf 140753461313646) (lf 15369789603) (lf 15369789603)) (lf 9335178535360133824700))) (node (node (node (lf 13355835527) (lf 3244337) (lf 13355835527) (lf 13355835527)) (node (lf 7315365933) (lf 1116985076229275688) (lf 7315365933) (lf 7315365933)) (node (lf 1630279) (lf 13288128563) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 8707854103567829532742) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14295441541) (lf 3228009) (lf 14295441541) (lf 14295441541)) (node (lf 8855234388183685070992) (lf 7896044216647034552344) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430150867) (lf 135805658841168) (lf 14430150867) (lf 14430150867)) (lf 132507192107185)) (node (node (lf 14832378013) (lf 878307490923020316) (lf 14832378013) (lf 14832378013)) (node (lf 16845873339) (lf 7084360464600666636328) (lf 16845873339) (lf 16845873339)) (node (lf 121510733455517) (lf 127555160834096) (lf 121510733455517) (lf 121510733455517)) (lf 9445854497302812360888)) (node (node (lf 3020234787) (lf 1035935129162006586) (lf 3020234787) (lf 3020234787)) (node (lf 12953575583) (lf 9298023806540972556346) (lf 12953575583) (lf 12953575583)) (node (lf 134706081112293) (lf 1044913185855504398) (lf 134706081112293) (lf 134706081112293)) (lf 9445881521099734106334))) (node (node (node (lf 110512261111941) (lf 3440955) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702695) (lf 963875883037933632) (lf 11879702695) (lf 11879702695)) (node (lf 127556839325892) (lf 15570722920) (lf 127556839325892) (lf 127556839325892)) (lf 68726792429613)) (node (node (lf 10671546515) (lf 3375481) (lf 10671546515) (lf 10671546515)) (node (lf 16443220149) (lf 6641584557038233780252) (lf 16443220149) (lf 16443220149)) (node (lf 1098999269653364932) (lf 140746616209416) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2007267)) (node (node (lf 122606352326811) (lf 878300894658461736) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221977629) (lf 8486457129393218813992) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579599) (lf 122058944790596) (lf 140202699579599) (lf 140202699579599)) (lf 17114816699)) (node (node (lf 11342766243) (lf 125357748936804) (lf 11342766243) (lf 11342766243)) (node (lf 70922862469153) (lf 1035945575461994582) (lf 70922862469153) (lf 70922862469153)) (node (lf 108203214755541699262988326) (lf 8781532972581023940640) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304359002361))))) (node (node (node (node (node (lf 286725) (lf 141304358904001) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 139651400097918) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421873) (lf 1117018065336205412) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777063) (lf 999887084515360800) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7379382255801213173892) (lf 3375425) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403519221927) (lf 117661167124566) (lf 131403519221927) (lf 131403519221927)) (node (lf 127556839309448) (lf 15972810803) (lf 127556839309448) (lf 127556839309448)) (lf 1639378441399468076)) (node (node (lf 7895918115861830975622) (lf 3539321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515699) (lf 9297915703657241051164) (lf 1515699) (lf 1515699)) (node (lf 122609976631447) (lf 8707863076682223829000) (lf 122609976631447) (lf 122609976631447)) (lf 2023635)) (node (node (lf 122608365609119) (lf 109964250382376) (lf 122608365609119) (lf 122608365609119)) (node (lf 33538661785629) (lf 1144046258022760488) (lf 33538661785629) (lf 33538661785629)) (node (lf 1144036915530088606) (lf 13288210502) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926889492573))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 131956831969382) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933595545776) (lf 1144050660901109880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13282196222757368004648) (lf 8781650074967428808752) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 927828394321764486) (lf 3162443) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416605737) (lf 6346382606463792283672) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925315) (lf 98418102501424) (lf 1925315) (lf 1925315)) (lf 9298226494919463764140)) (node (node (lf 50029859659795) (lf 107213659177000) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362543157) (lf 7896044218846057807900) (lf 4362543157) (lf 4362543157)) (node (lf 8120868889) (lf 96767358402586) (lf 8120868889) (lf 8120868889)) (lf 7852564533)) (node (node (lf 4362346527) (lf 878307491996762156) (lf 4362346527) (lf 4362346527)) (node (lf 106115557138605) (lf 8412670155297269645356) (lf 106115557138605) (lf 106115557138605)) (node (lf 761889) (lf 130856648556636) (lf 761889) (lf 761889)) (lf 141304224653533))) (node (node (node (lf 1543626759) (lf 3440927) (lf 1543626759) (lf 1543626759)) (node (lf 15772016803) (lf 774706006990356510) (lf 15772016803) (lf 15772016803)) (node (lf 1459221259480481796) (lf 16577200160) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835899593) (lf 8707854102468317904964) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269907) (lf 3318163) (lf 1269907) (lf 1269907)) (node (lf 106114751766697) (lf 6862945483724127797272) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989263) (lf 1112516664463523908) (lf 6375989263) (lf 6375989263)) (lf 140203773485231)) (node (node (lf 51131384569883) (lf 878297595049787416) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711688377) (lf 9150422816960100646942) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 122056528871456) (lf 14698569883) (lf 14698569883)) (lf 2089207)) (node (node (lf 725166411895472272) (lf 878307492533633076) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4362592303) (lf 7822257255745224917044) (lf 4362592303) (lf 4362592303)) (node (lf 7047258211) (lf 8117450176030667472910) (lf 7047258211) (lf 7047258211)) (lf 115457138711704186634747966))) (node (node (node (lf 9740061028098481635332) (lf 3424565) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129754989985965) (lf 864785696119324716) (lf 129754989985965) (lf 129754989985965)) (node (lf 127008023060679) (lf 1466448) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255299691) (lf 1044956066809086032) (lf 8255299691) (lf 8255299691))) (node (node (lf 954848893111255172) (lf 3260781) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 434227) (lf 1035937875659374616) (lf 434227) (lf 434227)) (node (lf 8043744303020015894674) (lf 87970057289736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507057856689)) (node (node (lf 18144022454287) (lf 131951864864796) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026805) (lf 9150422822457658785832) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135028616763703452) (lf 108864268189756) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8523849851)) (node (node (lf 6778429485) (lf 109964250579008) (lf 6778429485) (lf 6778429485)) (node (lf 12819226783) (lf 1135039059975962682) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611234) (lf 8117414153830718210074) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 2105473)))) (node (node (node (node (lf 548871) (lf 141303956250817) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 1117009268907638868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744801) (lf 138554572865660) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394310) (lf 8191345248612301635616) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7379454317793767399556) (lf 3547567) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745419407) (lf 136352864796792) (lf 11745419407) (lf 11745419407)) (node (lf 647179) (lf 17181335680) (lf 647179) (lf 647179)) (lf 139104127639781)) (node (node (lf 10330428900450345598984) (lf 3391869) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2023609) (lf 1080958479038251036) (lf 2023609) (lf 2023609)) (node (lf 1108007568553951382) (lf 96766553096206) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056371)) (node (node (lf 122606218076303) (lf 1035935127954047016) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899919622172) (lf 6862999537914772619308) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 778333) (lf 129755660517446) (lf 778333) (lf 778333)) (lf 114852675792889672658419772))) (node (node (node (lf 1089541) (lf 3293449) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 136355549569144) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602263833815416992) (lf 16577003528) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835916005) (lf 8560172059089269456956) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 88520417992841) (lf 3342667) (lf 88520417992841) (lf 88520417992841)) (node (lf 1369129474381430828) (lf 7822122132363240767512) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15906480325) (lf 1112496872717058108) (lf 15906480325) (lf 15906480325)) (lf 69826438291503)) (node (node (lf 85232590957989897410068490) (lf 117660831580246) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543145) (lf 900825489059872796) (lf 4362543145) (lf 4362543145)) (node (lf 6376104027) (lf 10335420442) (lf 6376104027) (lf 6376104027)) (lf 16712114357)) (node (node (lf 10625612834976808796184) (lf 131954482970668) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472877) (lf 8486529189186280128556) (lf 139101174472877) (lf 139101174472877)) (node (lf 1056849) (lf 130856782774366) (lf 1056849) (lf 1056849)) (lf 139104664527037))) (node (node (node (lf 4765048839) (lf 3195173) (lf 4765048839) (lf 4765048839)) (node (lf 128655344124076) (lf 810740301567524904) (lf 128655344124076) (lf 128655344124076)) (node (lf 125908377215173) (lf 16577331248) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803241) (lf 9445732872617296904260) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161240211) (lf 3359079) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 1080958478769815576) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893165199) (lf 1112519962998456388) (lf 13893165199) (lf 13893165199)) (lf 9372026984762366017710)) (node (node (lf 10805813403) (lf 954870333587488792) (lf 10805813403) (lf 10805813403)) (node (lf 9150449853405299277976) (lf 6641602578033813061672) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6241869853) (lf 140748226822176) (lf 6241869853) (lf 6241869853)) (lf 8121131113)) (node (node (lf 864779649611399312) (lf 1035935128759353396) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 4228341791) (lf 1080969475765305396) (lf 4228341791) (lf 4228341791)) (node (lf 7047258181) (lf 891790796914212878) (lf 7047258181) (lf 7047258181)) (lf 141304358985951))) (node (node (node (lf 1188972293469052934) (lf 3408183) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 34637904994319) (lf 1116987275252531244) (lf 34637904994319) (lf 34637904994319)) (node (lf 8486430125394151096454) (lf 14765416540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941739) (lf 1153043558988234832) (lf 1941739) (lf 1941739))) (node (node (lf 954862087519273092) (lf 3285391) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1482931) (lf 1080981568514342936) (lf 1482931) (lf 1482931)) (node (lf 121510330785989) (lf 108860778528776) (lf 121510330785989) (lf 121510330785989)) (lf 1153054011731837104)) (node (node (lf 17044242358287) (lf 878307491057238046) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064504365) (lf 9298023796645367906344) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 127555966140476) (lf 1826911) (lf 1826911)) (lf 8523833403)) (node (node (lf 10773348927599102148612) (lf 1035935129564659776) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 35738356260913) (lf 8486457142587358347328) (lf 35738356260913) (lf 35738356260913)) (node (lf 1099008067021611204) (lf 7231916398394055458848) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 8658083961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564759124345024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670217) (lf 1117010368419266646) (lf 3288670217) (lf 3288670217)) (node (lf 106115557105825) (lf 1117024663211278420) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870067985174806694) (lf 9445732852826087604256) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961448981879698046982) (lf 3260741) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16040452239) (lf 1035945571703898198) (lf 16040452239) (lf 16040452239)) (node (lf 1695949) (lf 98415820800014) (lf 1695949) (lf 1695949)) (lf 139104396091565)) (node (node (lf 10805780617) (lf 3539325) (lf 10805780617) (lf 10805780617)) (node (lf 1564839) (lf 6862999529118679597084) (lf 1564839) (lf 1564839)) (node (lf 712789) (lf 9530114062) (lf 712789) (lf 712789)) (lf 9224480056518695862450)) (node (node (lf 8191075032088930599054) (lf 1116999921246863400) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187741) (lf 7084387488397454164012) (lf 106115557187741) (lf 106115557187741)) (node (lf 778321) (lf 14898937936) (lf 778321) (lf 778321)) (lf 141304224768221))) (node (node (node (lf 1122437) (lf 3244303) (lf 1122437) (lf 1122437)) (node (lf 1044936279962468488) (lf 1144050657881211000) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 680003) (lf 98415418146824) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 891820483728162884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 87970662170760) (lf 3293521) (lf 87970662170760) (lf 87970662170760)) (node (lf 97318524526737) (lf 9150287705672744402968) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436465223) (lf 891820490371940420) (lf 5436465223) (lf 5436465223)) (lf 13503584176538181550126)) (node (node (lf 837756402579759250) (lf 16107724944) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639529) (lf 9150548916650155622428) (lf 8120639529) (lf 8120639529)) (node (lf 6107586587) (lf 130852219371546) (lf 6107586587) (lf 6107586587)) (lf 16443547861)) (node (node (lf 88521357598865) (lf 878307492130979886) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100905971869) (lf 1117024660526923820) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913040483) (lf 140753058660456) (lf 6913040483) (lf 6913040483)) (lf 9445872513900345131196))) (node (node (node (lf 13355786375) (lf 3440943) (lf 13355786375) (lf 13355786375)) (node (lf 4094042157) (lf 963862688898400296) (lf 4094042157) (lf 4094042157)) (node (lf 8412634141899923931268) (lf 13154803780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063144) (lf 999907975236288582) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14295670931) (lf 3539303) (lf 14295670931) (lf 14295670931)) (node (lf 132504104607889) (lf 6862999526919656341528) (lf 132504104607889) (lf 132504104607889)) (node (lf 1071978770998018190) (lf 127555362160720) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 9372022478413690945710)) (node (node (lf 14832345243) (lf 1135014318682636312) (lf 14832345243) (lf 14832345243)) (node (lf 12819341499) (lf 8412490009113151242280) (lf 12819341499) (lf 12819341499)) (node (lf 68725718556701) (lf 11811815472) (lf 68725718556701) (lf 68725718556701)) (lf 141303956283625)) (node (node (lf 1368227) (lf 1144021519816441908) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 1135039059573309492) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132963) (lf 8781541969884674048014) (lf 130307766132963) (lf 130307766132963)) (lf 141304358756543))) (node (node (node (lf 92918464454789) (lf 3522871) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142112670088899641358) (lf 109963646206010) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 110514274869385) (lf 14899142750) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925347) (lf 9445732885811436437596) (lf 1925347) (lf 1925347))) (node (node (lf 5838725143) (lf 3391859) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 1117024659184746520) (lf 1482805) (lf 1482805)) (node (lf 14832804037) (lf 127552476479496) (lf 14832804037) (lf 14832804037)) (lf 111830139851395718072385586)) (node (node (lf 88521357615255) (lf 1144021518340046878) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 1035937876733116456) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451359) (lf 108864805060676) (lf 69825364451359) (lf 69825364451359)) (lf 16980598971)) (node (node (lf 6912548903) (lf 1144021520621748288) (lf 6912548903) (lf 6912548903)) (node (lf 70922862567473) (lf 1135039060378615872) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029942616103) (lf 8707655924293503942688) (lf 61029942616103) (lf 61029942616103)) (lf 70926889590849)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 7046766601) (lf 131956697751652) (lf 7046766601) (lf 7046766601)) (node (lf 141300197695665) (lf 1080990369707769956) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500754985) (lf 8707746005082144538672) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723245044522893318) (lf 3211591) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1450033) (lf 1117019161089736806) (lf 1450033) (lf 1450033)) (node (lf 1695939) (lf 98416626106394) (lf 1695939) (lf 1695939)) (lf 9298240007368016167116)) (node (node (lf 828750302635278472) (lf 3441023) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023591) (lf 1080962877084827676) (lf 2023591) (lf 2023591)) (node (lf 712729) (lf 129751902421006) (lf 712729) (lf 712729)) (lf 8121131061)) (node (node (lf 8191210140077751713934) (lf 1144021519011135528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 9298023798844391161900) (lf 139100906021045) (lf 139100906021045)) (node (lf 6376005665) (lf 17180917840) (lf 6376005665) (lf 6376005665)) (lf 139105067049149))) (node (node (node (lf 1006706695) (lf 3490073) (lf 1006706695) (lf 1006706695)) (node (lf 12550791341) (lf 1035911486843437080) (lf 12550791341) (lf 12550791341)) (node (lf 1859779) (lf 16577151002) (lf 1859779) (lf 1859779)) (node (lf 128108608430249) (lf 1044942872669454404) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96767761850504) (lf 3178845) (lf 96767761850504) (lf 96767761850504)) (node (lf 132503030849705) (lf 6641539518842936737816) (lf 132503030849705) (lf 132503030849705)) (node (lf 6375989319) (lf 1112510067393658948) (lf 6375989319) (lf 6375989319)) (lf 132507192058031)) (node (node (lf 981886983952621714) (lf 878287699444989976) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622745) (lf 8412471989217083588638) (lf 12416622745) (lf 12416622745)) (node (lf 14832853147) (lf 107762877497376) (lf 14832853147) (lf 14832853147)) (lf 1040503)) (node (node (lf 106113677893785) (lf 131954482987054) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401632412) (lf 8412553062806469427246) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772475619) (lf 7231844330904412749838) (lf 15772475619) (lf 15772475619)) (lf 9445872510601273245884))) (node (node (node (lf 13355901063) (lf 3309873) (lf 13355901063) (lf 13355901063)) (node (lf 12685025453) (lf 1134999474738790440) (lf 12685025453) (lf 12685025453)) (node (lf 12027736550504854511682) (lf 13289021510) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 8781641079862801956934) (lf 1925227) (lf 1925227))) (node (node (lf 14295670937) (lf 3309929) (lf 14295670937) (lf 14295670937)) (node (lf 8855301943827497320592) (lf 8486340027006813945880) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698586323) (lf 140749501890640) (lf 14698586323) (lf 14698586323)) (lf 141303419363561)) (node (node (lf 121508719763613) (lf 109964250284060) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819325083) (lf 9150395800859894513704) (lf 12819325083) (lf 12819325083)) (node (lf 139103053766813) (lf 129754184122416) (lf 139103053766813) (lf 139103053766813)) (lf 1153058410315284664)) (node (node (lf 6778331171) (lf 131954483085370) (lf 6778331171) (lf 6778331171)) (node (lf 17114341567) (lf 8486457139288823463994) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132933) (lf 1071934784022380558) (lf 130307766132933) (lf 130307766132933)) (lf 9445881521099734106302))) (node (node (node (lf 110511187435657) (lf 3506491) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819243183) (lf 131954281414720) (lf 12819243183) (lf 12819243183)) (node (lf 110514207752328) (lf 15570231400) (lf 110514207752328) (lf 110514207752328)) (lf 1639378441399517284)) (node (node (lf 14429642899) (lf 3408249) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675520925874) (lf 6862945485923151052828) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1761367) (lf 7305631303900850290696) (lf 1761367) (lf 1761367)) (lf 2007251)) (node (node (lf 88521357582479) (lf 878304193193394216) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311925) (lf 1080981569588084776) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 127556503011396) (lf 140202699579551) (lf 140202699579551)) (lf 16846119099)) (node (node (lf 11745435815) (lf 126457260564582) (lf 11745435815) (lf 11745435815)) (node (lf 96716463925156082222497824) (lf 131955758268502) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108203214782563297027211302) (lf 9445615759235775758368) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 141304359002353))))) (node (node (node (node (node (lf 90119) (lf 141304224751857) (lf 90119) (lf 90119)) (node (lf 11745419399) (lf 963886881576763476) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421857) (lf 131956832010342) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608413863) (lf 1044923081460154400) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7379454313395251101828) (lf 3408193) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015240155279) (lf 125357748519012) (lf 105015240155279) (lf 105015240155279)) (node (lf 647235) (lf 15973376110) (lf 647235) (lf 647235)) (lf 132507057873125)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 6641602571436743295004) (lf 1564857) (lf 1564857)) (node (lf 118211661586583) (lf 8781650052977196253192) (lf 118211661586583) (lf 118211661586583)) (lf 2023603)) (node (node (lf 87421577519247) (lf 954870334661230632) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 9298275998224501112872) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144036915530023070) (lf 120959567364166) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 70926889492541))) (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 101716705222793) (lf 1117019164512288870) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545760) (lf 1144052859924365436) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361843598311464) (lf 8707908134668730171440) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 927837190414786694) (lf 3195211) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11215908654132681343016) (lf 6420169582758764707864) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1925339) (lf 1112516663121346608) (lf 1925339) (lf 1925339)) (lf 9298240007367613317292)) (node (node (lf 85232590831888008332066826) (lf 107215269789760) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825639465) (lf 1080966175619760156) (lf 3825639465) (lf 3825639465)) (node (lf 991257) (lf 103364428267546) (lf 991257) (lf 991257)) (lf 16980582645)) (node (node (lf 2214830105) (lf 109964250415148) (lf 2214830105) (lf 2214830105)) (node (lf 106115557138589) (lf 1080980470344876076) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657805393) (lf 140752253354076) (lf 8657805393) (lf 8657805393)) (lf 141304224653501))) (node (node (node (lf 2617368583) (lf 3490079) (lf 2617368583) (lf 2617368583)) (node (lf 15772115119) (lf 864777999537930270) (lf 15772115119) (lf 15772115119)) (node (lf 11953940565910645915652) (lf 11811577904) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835899561) (lf 8560289157077627813956) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1728659) (lf 3514795) (lf 1728659) (lf 1728659)) (node (lf 97318390276241) (lf 8486258962213521129496) (lf 97318390276241) (lf 97318390276241)) (node (lf 7449731087) (lf 1062957276212330564) (lf 7449731087) (lf 7449731087)) (lf 140203773452463)) (node (node (lf 51131384602653) (lf 878304192119652376) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416524441) (lf 1080981568916996126) (lf 12416524441) (lf 12416524441)) (node (lf 16846119067) (lf 127554087092256) (lf 16846119067) (lf 16846119067)) (lf 2023655)) (node (node (lf 864779649745649816) (lf 109964250480692) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592287) (lf 1080966177230372916) (lf 4362592287) (lf 4362592287)) (node (lf 6778806341) (lf 8560172033800502018062) (lf 6778806341) (lf 6778806341)) (lf 115457138711704186634616894))) (node (node (node (lf 1188963496369373188) (lf 3506485) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1433647) (lf 109962706681900) (lf 1433647) (lf 1433647)) (node (lf 127008023044231) (lf 974928) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 1153042459476590672) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519273106) (lf 3309933) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 483379) (lf 1117002668952191000) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 96766150443016) (lf 1744981) (lf 1744981)) (lf 141303419347121)) (node (node (lf 52229017165851) (lf 131954482839580) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026797) (lf 9297996775047603634216) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135028616763637916) (lf 12617121852) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 8389615707)) (node (node (lf 10773132750418941853700) (lf 954870336271843392) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 17114325167) (lf 9298276008120105762874) (lf 17114325167) (lf 17114325167)) (node (lf 1062977070778040516) (lf 8560172040397571784730) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 70927023841401)))) (node (node (node (node (lf 286739) (lf 1157564759124410608) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 139654084493438) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266394278) (lf 8560280130087163756576) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 122891) (lf 3178821) (lf 122891) (lf 122891)) (node (lf 16040452263) (lf 139651399680126) (lf 16040452263) (lf 16040452263)) (node (lf 876611) (lf 17181892736) (lf 876611) (lf 876611)) (lf 139104127639725)) (node (node (lf 10805780631) (lf 3416479) (lf 10805780631) (lf 10805780631)) (node (lf 1564851) (lf 9297933718055750565916) (lf 1564851) (lf 1564851)) (node (lf 1108003719927611542) (lf 103363622961166) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1859795)) (node (node (lf 122606218043535) (lf 131954482937896) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899516968988) (lf 7084360466799689891884) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6376104017) (lf 130855172161606) (lf 6376104017) (lf 6376104017)) (lf 114852675792889672658288700))) (node (node (node (lf 73733) (lf 3326217) (lf 73733) (lf 73733)) (node (lf 828759099802173576) (lf 138554572824700) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1597507) (lf 806222407751811080) (lf 1597507) (lf 1597507)) (node (lf 128108608659657) (lf 8781532987974186729532) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 97316511015049) (lf 3178833) (lf 97316511015049) (lf 97316511015049)) (node (lf 1369129474381430824) (lf 7895909108658213191704) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15906611405) (lf 990895284127760444) (lf 15906611405) (lf 15906611405)) (lf 13503584176538450182222)) (node (node (lf 120407194837147) (lf 125357412974692) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543129) (lf 1144024266984898588) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 120956614574106) (lf 6241869851) (lf 6241869851)) (lf 16980549861)) (node (node (lf 88521357631641) (lf 1116999921515298860) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472861) (lf 1080989266438029356) (lf 139101174472861) (lf 139101174472861)) (node (lf 663585) (lf 140752387571806) (lf 663585) (lf 663585)) (lf 139104664395965))) (node (node (node (lf 9597689991) (lf 3227941) (lf 9597689991) (lf 9597689991)) (node (lf 128655344107682) (lf 837761899331797032) (lf 128655344107682) (lf 128655344107682)) (node (lf 125907571875973) (lf 12617932860) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789159081) (lf 8707908145663846449220) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12147957907) (lf 3408231) (lf 12147957907) (lf 12147957907)) (node (lf 132503030833297) (lf 9150359763266782461976) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040845519) (lf 108863664291910) (lf 16040845519) (lf 16040845519)) (lf 8855513644349823500462)) (node (node (lf 103914654638235) (lf 963877532842246168) (lf 103914654638235) (lf 103914654638235)) (node (lf 1531963) (lf 6862963506918730334248) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 103365904662576) (lf 8389369941) (lf 8389369941)) (lf 8658034793)) (node (node (lf 1335331) (lf 131954483036212) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 9298023803242437673012) (lf 8523341883) (lf 8523341883)) (node (lf 7852630117) (lf 8117459183229922230286) (lf 7852630117) (lf 7852630117)) (lf 141304358985919))) (node (node (node (lf 1188972293469052932) (lf 3424567) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 61026184060943) (lf 837768496401563700) (lf 61026184060943) (lf 61026184060943)) (node (lf 8486466154191170060422) (lf 14764925020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943843) (lf 1071984262045827152) (lf 16040943843) (lf 16040943843))) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 9150548914451132366872) (lf 1532083) (lf 1532083)) (node (lf 14832804051) (lf 9127460872) (lf 14832804051) (lf 14832804051)) (lf 1153054011731804336)) (node (node (lf 52228882915343) (lf 109964250300446) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504349) (lf 9371810772940340330536) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523604055) (lf 129754989428796) (lf 8523604055) (lf 8523604055)) (lf 17114833147)) (node (node (lf 10773348927599370584068) (lf 131954483134528) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 70922862583857) (lf 1080980471687053376) (lf 70922862583857) (lf 70922862583857)) (node (lf 1892455) (lf 792721500716531744) (lf 1892455) (lf 1892455)) (lf 70927023808577)))) (node (node (node (node (lf 1106053) (lf 1157564758855909568) (lf 1106053) (lf 1106053)) (node (lf 7046832169) (lf 1135024766928781398) (lf 7046832169) (lf 7046832169)) (node (lf 141300197728433) (lf 1080989269256601686) (lf 141300197728433) (lf 141300197728433)) (node (lf 1908841) (lf 882802289357127728) (lf 1908841) (lf 1908841))) (node (node (lf 9961593097067773902854) (lf 3293509) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403384938639) (lf 131955757809750) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679555) (lf 135799216144398) (lf 1679555) (lf 1679555)) (lf 132507057627309)) (node (node (lf 12416458905) (lf 3359103) (lf 12416458905) (lf 12416458905)) (node (lf 1564823) (lf 7084360458003596869660) (lf 1564823) (lf 1564823)) (node (lf 8120885333) (lf 120955809267726) (lf 8120885333) (lf 8120885333)) (lf 2007157)) (node (node (lf 8191210140627843104918) (lf 1134999473395925003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472891) (lf 1080966176693501996) (lf 139101174472891) (lf 139101174472891)) (node (lf 1056863) (lf 15570108496) (lf 1056863) (lf 1056863)) (lf 141304224768189))) (node (node (node (lf 13221568645) (lf 3293455) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 1144052856904466556) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1614019) (lf 999897532694511624) (lf 1614019) (lf 1614019)) (node (lf 132506789404841) (lf 8560181070686570725444) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96766755192968) (lf 3342673) (lf 96766755192968) (lf 96766755192968)) (node (lf 132503030849709) (lf 9297861658262689251352) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376005711) (lf 1112497972765573188) (lf 6376005711) (lf 6376005711)) (lf 140203907735787)) (node (node (lf 981871590655615122) (lf 136352529252472) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639513) (lf 1080989265364287516) (lf 8120639513) (lf 8120639513)) (node (lf 14967087323) (lf 140747824168986) (lf 14967087323) (lf 14967087323)) (lf 16443547829)) (node (node (lf 106113677910169) (lf 1026927929101942830) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905906333) (lf 1135039059036438572) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023779) (lf 130857722298476) (lf 15504023779) (lf 15504023779)) (lf 9445872513900345000124))) (node (node (node (lf 10134610055) (lf 3178801) (lf 10134610055) (lf 10134610055)) (node (lf 7315267629) (lf 1035920282936459304) (lf 7315267629) (lf 7315267629)) (node (lf 8412670170696942895236) (lf 13154312260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8855486620552901755048) (lf 1044943972181082182) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14295474329) (lf 3178857) (lf 14295474329) (lf 14295474329)) (node (lf 7084346957107568115856) (lf 9297969744653746339864) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 22549241934) (lf 135805256138832) (lf 22549241934) (lf 22549241934)) (lf 132507192107241)) (node (node (lf 121508719730843) (lf 878294296783290396) (lf 121508719730843) (lf 121508719730843)) (node (lf 105016045559963) (lf 1080958479843557416) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492372788973043740) (lf 120958090969136) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141303956185273)) (node (node (lf 15235080355) (lf 878307492936286266) (lf 15235080355) (lf 15235080355)) (node (lf 12953575611) (lf 9298276004821570879540) (lf 12953575611) (lf 12953575611)) (node (lf 128108474425541) (lf 9445624756539425865742) (lf 128108474425541) (lf 128108474425541)) (lf 140204578824415))) (node (node (node (lf 110510650499205) (lf 3359035) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567662002214) (lf 109964048859200) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 128106595147913) (lf 16577708126) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056427) (lf 8707908159957497610334) (lf 2056427) (lf 2056427))) (node (node (lf 10671562903) (lf 3539315) (lf 10671562903) (lf 10671562903)) (node (lf 11363716799950966136882) (lf 6641539521041959993372) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443482325) (lf 129751499767816) (lf 16443482325) (lf 16443482325)) (lf 2023669)) (node (node (lf 88521357615247) (lf 878296496611885096) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860061) (lf 131954818482216) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610245099679) (lf 13153992772) (lf 122610245099679) (lf 122610245099679)) (lf 17114816747)) (node (node (lf 3154436103) (lf 116561655914580) (lf 3154436103) (lf 3154436103)) (node (lf 70922862567457) (lf 1144046259633373248) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731273252903) (lf 882793493264105504) (lf 57731273252903) (lf 57731273252903)) (lf 8658067521)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 1117018065000661092) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197695649) (lf 1117024664285020260) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500738601) (lf 8781532981377116962864) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 87420906365063) (lf 3227975) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189365801) (lf 136355549151352) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794255) (lf 98417028759584) (lf 1794255) (lf 1794255)) (lf 9298240007368016167084)) (node (node (lf 32437673631771) (lf 3473791) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023575) (lf 9150395794262824747036) (lf 2023575) (lf 2023575)) (node (lf 8120885273) (lf 130851414065166) (lf 8120885273) (lf 8120885273)) (lf 8389566565)) (node (node (lf 1318945) (lf 878297596391964716) (lf 1318945) (lf 1318945)) (node (lf 103916399599773) (lf 131954818514988) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657821729) (lf 122060555403356) (lf 8657821729) (lf 8657821729)) (lf 141304224719085))) (node (node (node (lf 1543577607) (lf 3162395) (lf 1543577607) (lf 1543577607)) (node (lf 15772016813) (lf 131951597060120) (lf 15772016813) (lf 15772016813)) (node (lf 1613893) (lf 10737836064) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 1062957271447371844) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1204243) (lf 3244381) (lf 1204243) (lf 1204243)) (node (lf 106114751783057) (lf 8486213926217247342616) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449731143) (lf 999906881429028932) (lf 7449731143) (lf 7449731143)) (lf 140203907735759)) (node (node (lf 1286173) (lf 878288798956634136) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 9297915704756752678942) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 108862389141536) (lf 14967070931) (lf 14967070931)) (lf 974951)) (node (node (lf 106113677893777) (lf 1116999921649516590) (lf 106113677893777) (lf 106113677893777)) (node (lf 9298010295745849426076) (lf 9150422825756193669166) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504007331) (lf 8560009904213916385294) (lf 15504007331) (lf 15504007331)) (lf 2089087))) (node (node (node (lf 13356032135) (lf 3326257) (lf 13356032135) (lf 13356032135)) (node (lf 15906250925) (lf 1144006673993547816) (lf 15906250925) (lf 15906250925)) (node (lf 12027664488512300269574) (lf 13288529990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 9445723866517553774662) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295670941) (lf 3178861) (lf 14295670941) (lf 14295670941)) (node (lf 8855301943827497287824) (lf 9150422813661565763608) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14698602707) (lf 1112518865902731368) (lf 14698602707) (lf 14698602707)) (lf 132507192074417)) (node (node (lf 14832607389) (lf 954870333855924252) (lf 14832607389) (lf 14832607389)) (node (lf 16845856923) (lf 9297969753449839362088) (lf 16845856923) (lf 16845856923)) (node (lf 139103053717661) (lf 130853695766576) (lf 139103053717661) (lf 139103053717661)) (lf 1121531563521933496)) (node (node (lf 3557138473) (lf 1116999922454822970) (lf 3557138473) (lf 3557138473)) (node (lf 12819325103) (lf 9150548933142830039098) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644037) (lf 1152999578523009038) (lf 134705812644037) (lf 134705812644037)) (lf 9445881521099733975230))) (node (node (node (lf 110512261177481) (lf 3522875) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702671) (lf 1116998270368809024) (lf 11879702671) (lf 11879702671)) (node (lf 1044945627757707400) (lf 16577790056) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1639370194860933164)) (node (node (lf 10671546503) (lf 3424633) (lf 10671546503) (lf 10671546503)) (node (lf 516153) (lf 7084306414808068325404) (lf 516153) (lf 516153)) (node (lf 5839151175) (lf 8781370829800298774536) (lf 5839151175) (lf 5839151175)) (lf 2007219)) (node (node (lf 122606352326807) (lf 864783491727163403) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221912093) (lf 1080989266169593896) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699514015) (lf 129755526299716) (lf 140202699514015) (lf 140202699514015)) (lf 9372081034554964132026)) (node (node (lf 11342766215) (lf 16107765955) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228421268288241712) (lf 1117010368754810966) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777123) (lf 8117459193125526880288) (lf 131407277777123) (lf 131407277777123)) (lf 141304359002305))))))
set_option maxRecDepth 524288 in
private def p33574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa541a78fc58ce609941264fc3842a01a27e0c6dd1f7b19cc3684fa989de143a7cfc67304a200a42544e0180423ea26e8c4b90b5e38026e7c4bb097212dc25985ad1f3e37546e88dd71f5e16846e74fbb8b8611627cfcd6509663e7c7d58ced096e3ef47dd8d889f7f0a540544fbd8b5a36427ddc4b9096e38cc2d68fbb097212cc6c787d10b0e16142518499094e150c3a48d8d0966122c244868111c623946c38d2b11f223b40a288931182155c273829501561b4436a801700b21b746c58f171d9211646ba4fbb8966363c6c88faf1b113e7e7198f9e9f7319cc2544fb7842a0ac27dac5370b0d3e7e14e84b31a7e0fcc7cf890910b20ab41338fb3815202ac7d8c04f01793ebe29b8f869c67095412b8e329f5b03143de4fab809e02b40524fa9871a3e9e1a78fa58ce609427d1c0c51f43150c09b4f9f91c2122c7cec6811b193e6e42e88b49f331d243a2858a9f2f126424a8f958e921d142c04f9383220f9c0554f7186221c443074e538062173410e88dd91ba11126e5cdcb0b423dc42d684ab1b4d372e2d68dca9c9b05740e64e3b816237f614580a69b9738ec7b884b7097212ec6e58e531c9a3e4c2d78dfc9f27016c24a8e5f83063dca71dc5a11ee212d472f85ad1c75397e7b884b5095616b472f4f9186b204e21d3c0e5074e03a27c7c6d11f1b1b841324f898dc21b427b8cf71097212ec24c84951f1212ac6888d810fa2161c0c18f8b8b5e34f27c4cf71097212ec24c84951f0a16846d285af0fa2350c0c185869f0f1f442c34f858b42345a7c1c03701111e5e3cb87a30e293e0602a847508d93dfe24d84950dba180c3654f79842a0aaa7b8cf791ee13df6206841f06413dee17982f100553de625b84ab1eef16846cf4f758c0611cc2364f73852a02aa7b8c4b71af53dbe40c86c110253db614a80a690bb231442e4f6b8fa2203a7b4c1830b053d9e7b18f650b2a168473a4f659ec6399c2c68e6c9ec7165c2d685a31cc53d8621c8e89064211b423781fb099200ac270850c9ebf08b408c80889ebb00e425584f508a53afe2578ebe9eb705f40c0832091cf07d473c4589918a239a2c2c589093e16127acc6bf0d6e12a27abc0fd0a1921ae3a283e310d51f7e3a287de9eab0e843ba87b4906320c448388269ea70c2c183819c915b22b42494f51912222c27a7c3dd08493d361d280e29dbf1d0c76f4f4b91f220aa3b0c743068a192c3b04f278e861d8248bcf27122d3d264198f4792122382752c7431d493d161a58ea49e7f193479f4f4387ba2014215435385ce047c1a94f4185ce0d4a48cc919122d3cfe3a183490eb53cf60df8428912324244484f3b9136237a79cceed08893b7e3288ede9e6f040479ac4db0a1d3cce44f88f91069222e445888d12292196480886490ef246443b4f318402184241dc83b05ed3cbe2ea87148333066417b4f138e860d247894f2d8e863c4a795c74306921c9c326875a90d30f9c36742d386820f7416984249047208c43442f785ca0bda794c7450ede1f6a793c91911f53c9644488ff920223fa791c6410de13c863b787b48333218c47e4195832a0c5c0cc4f1f859e1bc278ec8231115234e47988d29e371d0c3948f1706121d6a78cc7430e5a0cfc3ad483b90c620ea78bc5b70c21218e487886290d71dec3ef4825904a21ac1814f15910a233648c88cc9e271c9c3ad483d8e1a0c82410c82110793c4617787450ef61c5217ec2ed05f93c3e0ae87b49e1b1da41a8c2e706a12b3e3b787dc95932b3c2908ac88f7b14f409b47b98f7a1be43dc4f0b95fe2d6c1b78b629e130cc41958b5a9e0f1d2407c84db0a193c163a1872915dd3c0e39787bb1e031c242f243478e860d1a77fc7310f753b4e2018e9786063a5c44245ed8e863b4a2f3c747040a16fc307442d8bce1bec2f64429885a0c1c2144efd96de1fb45b5434786921cac3af4235868e047418d823498472fcc61187eb18493bee0ad84f50ac53be60bd8ef7818a04da11bc347046d3bd608e818506413bce1a181b702393bc620e840b0641237644b8623103f207c46e4eef9d8e3b24776c8e31dd723e44494ee9862a1092773c3450ec13b961818ee390aa2404437446d887211b2770c7431dbf0d243b04edd8b92307a76dc8e11212236276cc6f90e1613ea76bc0f9023908e61008612846708cc184823895df0d243af4aeb95d22bac28a8aee9dab0d2c3b04ed386961d7a574c51b0a422ba2768c2090b6e183a767c7290eb13b3605280a7010e021408083e5068e3a22765c2810d9d3b2621885c900621112763c5c90cfd3b1647688c09d8710c42e8803308893b06017821d00d13afe33684a89d7b199c2544ebb83b21c5275cc11501c507be0198431088a07bc75bc89710a323144284eb58a7e1c521abc35702f204d2759c0491d6309bc04c4eaf8a8612a2756c1fb04613aae0198ea9842a3a9e02180689d4b1c9c3ae4099811e0262751c033042e17340f54ea184fe029a74fc22b010d3a761a382309d370d0c215489b920e226a74cc90910513a5e48c886a9d2b012404c4e93920e20c2748c11306413a3e483883e909f23e44274e8d8b9619fa390c54f0e421e3a745c4cf0da53a263a3820106413a1e1f1877b06c13a1626980aa9d071d1436382090c293a06100860e9cff03e42864e7d8452088c1904e7b80ba11c273cc5b50bf1) (ReplayFast.packedGroup 6 0x3f6a763c32100b20a340554e878eaa2062693cd3b1a4e050c6b44cb1843e01b2657ccaf19620c82540c3fb0f0a2a02719c43b095138c671587851c6138061778e869bab27d43f689f09183230447688949ba71de43ef4dd1970e1fb45c54d2f85220c8264bc04f192700d404148f58fa60a64368436185de0f841b0414791ea05040a38d2e97370a5474248f59a86051469148e192ee2694151899e91a31e2c54048938e1219c430886d491030bbc1b0485f852a19cc125450f8e92143a424c7150cde10f4254484787e60ab2259c10900cd000e64984b51ace324c26084b500063452246c2671ef100b648088d08007000c64984bd096a00b40c18d94891319cc126402d9926000c64b84bd096a12cc7d5802d091a1224677448d9b2a04fc6c981451f4634b2244c4891b2a36642598faf1b3a095424587870d0223a4246883f9106217a246c2551f6d12261fa84b31b2a12346c98d9d028a374c2a18d2c805b324c25a8d99192600b42448c9704aa12cc2458847107d122625a84bd1b2a12d464b84b31f5e366412a84b30916122441fc68111c2239448488ed10b2220415682671c0202aa244c4b50f0e3672016c4b300063eac64984b519de324c25a84bd1b2a324c64b84b504aa20fc1fa83eb108e36640018c93096a12cc24584890d02238447188e5121223e4476882911b2224c4608d930aae139c6ce87d11ba6128c24c854110921eec3978727102e1b746cb821f1d923a9c6bb802d08b1212640a88130dba1d2c6cb821f1d923a9c3148d77005a3eea423c4b5108e1e2c6cc4847896a364a41fc4bd096a36541fa84b5091b12cc7d78d9c890f087c7534003992612d40018d66871f23d437a438d8fa23f020f9c2950ce63752001cc93097a12d46ca8c93098212d468a8c93096a366464984b5000635040f983f30916122412c838d02c606340b08d930f161a0446f88e111ca241c48488ed107e212444088c11f9637421c6cc93096a12fc6cd829d09660a547d94279918e211a0f9c1471b2503060a08d2c8007324c00184c1096a121c68a84b50a6e35046cc83f3096a122c12c8b9b02c606346ce87870d02237c47088e5120e2424476883f10b2220415882ad18ce34b40a081f3097e13042468489071a0e3c17383270796049c0608278973709641f9829d097e12d4259848b1f66161c1338b9b0f0e1a0447089091f392e6e2148e730d822e6a6eec43708f23d72001cc93096a000c6cc427986063b8c13c4dd99f921c52001cc93098212d424380031a29121e25e84b51b29000e64982590916121c3408c9711c2242442c84b5053a12cc0018faf0f2a06440c68d4107e60ab4632826706c23f126e8c48d091234b40a08127071e06b405f82f5020e039a64bc4bf096a366a001cc93097e12d40018dd0890f1e0464984bf098212f425a84b3090e3b1c64b8dd91bba14dc7194ec79926121c3c084bf097a12d46ca8dd1896637446cd4487898212d468a8781097a12d46ca80038956096425f84b5053a12cc246848b0912121c6a08d9b1aee3ebc7f78163031a1b746968d970282172476388df11c6241c47c883f1126049c00184449fdf1f447f74ff5821201b27f9c18d1f453fc6470890911613fbe40a880f068a108c0c882990b0e129c3684dd19f5e063c6e84c93992635926ebc43709563ee25cdc265173501be2558dd680db01bc000806c9fdb041c0e54feb862e108a415c82b11f2216a79ccec70b923ce26ebc4371bae15827f4c4f309da19ba7f3c4f51fc310dc7f04fe387d21f7a779c0f71de53f8601c84589baf13cc2768dd69e6f1d2479b4fc9887a19d42544f738cee3dca7dfc715087a3e5e0ec802a9ee719d438a4f35852a3ef2730c5370acd375e33784a89ba314dc3e885610b02373e3a48f348cdf19c433787149927373c6498dd09ba7060c7c34dd19b1a1e2c6c34c939b9e324c6e88dd31fc5375612880210155374e3c0853702b6159a6e8cfe31926361425984bb097237546e88dd31cc2060c7df4dd1897637446894dd59b1a12e425d8f970932373c3c084b30f0e37446ea8dd71f0e1f440d8817f0b023cd42b24dd19b9e1e1c25c84990966060c6c88f871b1d324e6498fe29a570ce42114c939b0a363425d84b90a6e34ac6e7878109661e1c6e88c931baa375c719cfaf0fa2158479b85809ba312e46e78781096614dc6308d911b1e3ebc3e88561031e38ca695cd2b09763612695cfe31ee636146e88d2b1b1937467e48d129a57344c25c84ab1ba20a74259848b1b1e3efc0b1818d1a563f827f2c26514c93dce7f18d851b1a12e414e80b91f9202f402784ab1ba23dcc6c74fe39b0a12dc6c44f739ee6058c0c68d2b09163f8633f85d11ae93dce2598f729fbf150433884a89fbb056c2b14e999d3223827edc1d904a13f663ec85869faf1f443684efb89563bea7eac43d0e293f4e29b8fb89fa300940714fcf8686108a7e6c34108493f1e08a80849a573f1c6954fcb89ce155a7e4cfcb031a3f2469f4fcb827e34fc7d18fc89b9f373c6c24dd184b236326e7cdcf0976344a6e7cdcf096e37440c18d889f5300840534dd19ba23592719cfa90b01374625b8dd11b11212e476884a9ba3373c0c68dd11c6634fa7cec859055938ce6e781631c660a747ce8fc9828234aa7cecd2b09163e747e3c48d0912237c483883f0252)) (q (ReplayFast.packedGroup 6 0x4ea86bc25f0d41435601c8454a05f199c26586d7205d01964188064a177131485d50d3867e1d72868c0c709c9433605b90cca19f199c80e50cd8466294a865c4611e663a52748ce9100cd43260f380ed85ea039e076801901cd431e336825f049543160bb80aaa18712b42ec85e1089a3e742b4868d095143062a28714a17f02c4813828b052e06040be8f5b1cfa106c16f50bd895e1a74719c7ab0f323e747198714a09b05dc8269052a17705bc04b507d8cda097c83e50b984be08ac37282daa16f14045425057806e415a85ac0ad009e06bc0c0817d2167088404150b18f3e1c52857c4af215b1e9434e50ab816642a601b811520ad429e01e8068a14b206440b876f0fc5428e05381b1015542861f1877b0fc53cbe2ed8f2ea13f16dc307509d892a1284350509b84ce0aaa84cc0a500ae0c8284bc4db0a19425633386db0d4141662639058a127199c36b86a09d23407c221412b8a5e04aa08dc11b1d2142462848104a11f423422150898b9a4222846c89b111d422e2e68444a11311142f9888f11361182843c3df1101421625685e10d4a1cc422c50838c4e078431050818e621eda83fc89b104d41f625686e50bba1a827bfc7d11efd41ee33f88e31dd6111282bc47500aa0212475c6dd11d61f4482b50798fa2160283bc77d06c141d6190907381f603fc01550719d26025a837c7850d0941b63018468a0d707ac42788e30cfd3abe2678eaea0d3026441b906790ba0aaa832c45320c71cd42f2506180aa00aa7e1c02f1f85417e80f8444a0bb1404413889b08bd416e8018082a0b300f47585057894e1b2a82ac4210166072a829c14d1ded4146385850ea09f02cc11582de9e2b3c54200504d893e09fc054504b89d6110a824c52f0251411e2788714a08b21fc4904f87829a3e1a821c54311d54106394862d0b6e179281fc7d1102940f60898220a07717bc32940119d1e14bc0088126a0731ce417e4011802221c281bc5f308c140d646288a0a067083c0344fdb9fb63a52804c4092011324e08a8c929fcf12ac7f3503188e63fba817c6030d9d40b601e8096a057043c08b8320a053132c235502781620a2c26980a89fb300f40334fd1899a016c7b64faf899a016c0554f87818a03927bac60504193d7e0248f358a02117a77ac26f1d293b367e88fa49cf3197c13786b295d3180c236490f80b62232110c221044e0c82486c04908bd2426266805b0149241e2558f709203134c0f948dd8862237247cc0f71de923de0278ecc91271c0444948f5896a135a479c4d311e923b601a8f5e91d7133c7c348e7899e3f6246dc73f11cd23262938ae88ea71cfc73c45fb8e7e17ea2fec73f0bf917e639f85f8888710c422144478862111a220c4310881111621884448e771cec3a947c78e7a1f1a3e4c73d0f911f0e39e87c28f8b1cf43e2412d812204b2095c091025504a6048812888bb10cc22e446188661182093c091024d026e047809a812b023c04a409d811e027204bc08f012d117e219845e918f134c79a488d89963dd2441c4cf1f5d21fe446887e90db240443648539106214a41cc8831071229648488a4802b242400a484d92122132421c8c7108522ee47988c8871f243c1c748b9921e243243cc90f10f122ae47688ba915323e446d489f91f2227a26cc90709b121c648388709037241c40d48a7920e23aa37ac8f70de9136645c84d8892722a424948a5914e124a439c8ab092521c64528492860721cc181486f90e20c0a436c86f060520764368302802b207400a481b9036005274ac4c1011e3a527b8c03708a93d163a18f448ec320343b04f318e8e3cc27abc4e11ead2b3e3a28ace9e3718b478d4f178e8e3c5a169c80505a53c2619a8f089dab1d0c76a4ecf8e863b3a773c7431dcd2bbe3a18aee9da31d1c76842398e8e08e2238c43908e111a621c84689cf710e473d47db8e8a1f6a3f1c7450fc51f763a287dc89cb10ec272475f8e861d7a3adc7430eb51d663a1875888a710dc22947e18e8a1f823aec7430eb918463a386108c2b1d1c30a460d8e8e1832740c7471d01183e3a3860e8c271d1c309446f887211ba235c43908d5170621e85c088a310dc2284459886e116222bc43708ad115621b84549cff1d2473f450b8e92142a289c7490a2514363a4850c8a231d24288429789a60a5a383c7071ee13cae4038f2a9e0b191c78250258162408e02d84cd1d4140863a78628a03f2244414501d899612a27cec53b1f39406e2dd802aa01f02c408a8c97044e08847ad900f03854066280849308be229c484889ca02f125424f856291df0a0c19048c5918a23ba80ac5d70bbe1c52809c437090611527aec4371eb93da626885371ed14046269828b0d9d37f62698dfca01f3d6c058840905720c8402b80a2a01b1084059900b82b604540e64ff9822a3fe2804c41b2005401e3ba824ea00701448014f5d89063d72802c5ef0cad400e02983209ff33fe407250018cbe1aca7ffc5f30c413ff6181886f1202215413b4ffb899e14dc2c14ff9803e020a7fbc51900cd3fbe21b8f5c905f220c41747bd82a21ef27edc26704950236115808b8116005c0464fcb8e5e1ed27e0c6730502092a7ddc04309653ede1f58816852f016414b80a69f670d0c0714fa3830e0c827cec5390e293de61168320818303046a048758606223443a4ee38cea) (ReplayFast.packedGroup 6 0x1084206841f038a335c36c9251246e0a3c92951678e3a459a92bc8231229495643b890aa4a702dc36c92510932129c34e856509ea494c2ea8f9d05e600d48795253816e0bf424f823124a601542f487110b6e0c84236847100ee03f407152538bd211ec01a871124794946253849f249f1d1c3a286ca99af071c29e853b0832480c210841f038a129c927803524a1329e66b9241194d4946132921921e5493e21080b6a49b00bc8534c51894e094c12781d91f3a096c628524b8976135a924c05d08d9491e4488858a48b10642108264a487128c18980611ef549061568003234b21748d2523f894e127c401880d0d9548de7d28ee305e23e72609c6c70d7a203a575c1c7094e127c2ac87a110121ffc40586cb246e232657588c90a3a148c609523da006022291dcb771806187c60552398a02356291bc7470a7214dc28683131f3a182428551e58a7614f424c84a3093e0a548f281f320ee3f120f9c1c7240607ca91ac65f097221c27c4c7d11f1148ce0b18582a4630d3c094456b809211822b2c565093215aa917c4a702660942916c35d06be1f72915c03708ea23da914c11b2165489e1b88556a44b19b4127522389a63eaa460c8c10aad488608b841b0399487e08a80350812105420d90f32006030c859521d8232486e17c80e2a16702cc8595219804a093a90bc04308bd48567a88442a4270314908c35902751dce37c875c8d4f1944577469f8d3e126c353420380563dec10183208ee31dc43b984a8a41f0a640c080a8a41b11dc02a8ae8a41710dc25584a8a4133c141a38456a40f205c40a872715dd48163b68f40a4070f5c440520180b6133405351ff8ffa0f9c3608acea3fb1ccc3ba8881060e0bf28fdc7eb23f30f2420051f78d761f82602c3c708012de66028b7916ea18645b94c05980a187c30e8c00980b302430d8c04a3eb122c45984d6916f12ec26b88b7013147ce33386a2a3e31dbc3ef51ef8a6e133c25451ed8db6134c36751eb8972135a8dbc433236d47a647a88b71d29479e2f991dea3cb09fc33984d31c76409c254802102ee4782745c7d11d15478e8ed9036a3c341dc7d251df8c46477640f88a0a3b746bc47a515d90e2237c34051218cce44842544ef7a2ba3bda85fc6df217d476629b91aca3af129c35051d5894e158a778c0571de141c60b29070a08f13e482351d39e963eea8e8c53d027541e62679078a39f41c44134ef9829a3be28e6c7430ca9470e0a891c2a397177484951c989a2060c05251c7830607228e2c7a50ace129c34e51c382f607228e0c66b0cd213cc2768714a37f147403351bd88420b828ddd071115d22de41c88b6a373059404b485390a623a28dbd0370cbe45c28dac02f222e23d48d9c82f116d46c63d28560a35f227c45951ad89a2160a8d5c67f23533fc447a51a7a1a219ba8d2c8b509ad468e29788a4a343060c813519f8556026c8cece9310ad466e21c85bb0b6e00ac237846d09923d5a8ccc6070641465e264846c9e7310c479c5195803e02228c9c5430335412e018904aa323199c368518f8e6e0bf2870c67321c1463622288971132214441781eb2317002c034518784ae461a8c4c02f22693a8e0198ea2a30f197c8bc9152a30b3adc0f55183905e01a28c0c8ef22ff063c052517d8b6e1c5233bc5410ced45ee2a0853f22b145e62c48872a2ef21d448251758066174422351738092130404b5171913e124a8b7c03308853dae3708f6aa2db20e4892510b88f2442a8b5c7d10d9545a6137809a91ef133402a846d11ee11aa758c4c71d61459e195873aa2cb058c0934ea3a1163adc75151638c1e11c28b0c5670ac61cc43b88714a2bf1dec1f187dca2bb0f8409d478d91721e328adc5470a8a45662ec85e10e2919de33b84a8a2af145422f515582ca40b28a9c5d1223d454623a8feea28f013c05788ef0442451a8a7c03509ea3f9c07280eb0e6e046417e514d8bfe42f28a5c4af0d41452617a81e6a28f046464b51458202144289cc04f22713de61128f78a2871cbc2f251418a6e3afa89fc4c310e123be05288ef014d34be0828d2ea27b13bc87a4d2f851a34ba89dc18f03220c82477c3e511dd1386270850ea27302bc750513782aa031409d51359f76010c82ec4bd20b944ce28284e4a263031c897c50309c944b62f38470a257015c02c8320a06f12fc81b4fa383163e8a894d0f50951433e21c90cea24f017c1905125898a05ac04b51238cda097c37286a0a24310f485e511f8cbe19fa88ec4af0f5613dc2b44eaf8cce3aba88dc4fd2233434438a5117843a3a9a08ec475007213d407280eb01ee0cf408e51158ce63aba889c3df05352ba62658ae8a22320c4034510f8c0e11ba886c1d90b81434e39690d2a21712b42ee8f70811b02cc04651098a021172883c3410461441613d824aa20713140b7809aa203038c39c80e4a1ff1dd41b050fd830613447d550fb815a134c14b8f5b1f5543e6056804f21ef134c7b64e3b89a638ea22ec4bf0be6117287ac66b0cd21c5286ec4af21b943ce071903901c943c60ec85e8a1df1b9c876c7a50d4543ae23082670bde1b3a874c81f0c51419e41b826f20cd439e14880aaa1cb3e7438a866b0951438e2ee8fe69ca710c472950e1852a094286fc437095a12a286ec6a10d4a1e9437750db8c1e1c3c2865089897e422286cc54706be))) (q (q (ReplayFast.packedGroup 6 0x29c61b38a70993312ac01b8458992b13044864c9182de40b2628c4ab08a1304e0af80e69733143c8cb850c972b0dfc1c28373178515762ae8b8d160e0d945854b8d8aba0da41b78b8e8ab300f48e7806883e70bb40f9855917260ddc583455d96122e341bd8b948ab307cc1b8836f161d07ce17782ed17322e341c48b08821f0bbc176927281c348e46a940db8f423a1a068c0d1173a2e4c1b28b9881a303445ca8371171d03461b5837d171901d606d87a90f4203442ae87a50a7614f429b84a704ca03846288ae7063e0c3418c9251033a1b7403a40d18a7a129c24f82810dc207cc70086d080eb036c3d28c99085a1e843d4855d01a201d429d853d094e09940708c13039231440ea8ae70462156463f810f00fa02da628ccd30495304e3d087a90a7614f4253880b24064944573824e951303dc0ce42378062417c61b40db992a326406d80d1094e08dc20c881910261b6436e87450d7613dc7ce842d221908de64a80d120e6036c03a853b0a7a4784648840d046e1b6493792510e6a327491b423780ea0344839853d0a764784648840d01b63f14147823724a240aa11bc6dd01a214f429d91e120e63f1460980751922070420683eb192a326406d81151f8a0a3c11b84851512127c29b8f07090a11a47e2828f04ce13dc8158ca718a2337a64cc4f51932325264ec28f2055326606d87a11d221e9493b853b0a7a129c24c849f1932327422c4e91894e1b7493692511f3932663d087a50a7614f4253849f003632643a38cd3246e092c7008f8e99a70a0414982651102093a64ec5e503b216dc64ccc990d961b3c700926699331b843fe82650daa093c1498880992b49dc06880750a7614f42b2907323c206f4648c8191ede1b647e240db85e60bb406d8c2f82b613d401c80ea81b71bfc17781f3052a099c03a81070a7a14dc6178c91197232546698c9d006200f406d4c91993212ec01e8099106a3d2c61b8c909933165464c4c378062019a617c0750a6e045461b859518692cf625d8098821f2de435e923a81b7019c418910281a301d408385390a7a14dc25384a3093e1d0c1a5926b15ce056c08a810f0ebe39fc36e92430aca139c27a80db01a200ac01d927b24fa0184301906d0d9e1a9c322826705020a4c93c9253033a2cf46488c2f005e3a42617c8b7185d324645b8c90967b336461a8cb9192a334c64e8ca5042a05bc2e88b3ca4fb129c14a88f3246e0bbc190527b894e127c302828f0d9d490e36e8743094e127c40487fb118e1b44365828f05020a4c93c8603033a490c92e81c8a4f30a3c1498320a4ef057493ac7a90ac949ce0ae84190f520eea938c21716fd49b62eb926ca4df1e94929526d8bfe4432935c7a10e5649a60ad8564a4cf093c140826480eb056c03a5245915e135a91fc88f088547962e885cb1af947867009203102541ce21086e110313e5e2e484449f1b1b648f94eb7888a3adc0f84f538baa3e72756c0fd00552a265448a530c3a2a325b8c50d08e12b9e17881d91f3907ce2ac923680eb14ec29e849f00ea0a542ac8ae723ca07cc3d2925320ee499491b4ae780ea038420c87a9039a071c2b280ad013e05f427b825d052a156429c8537093e48dc1778f9d0a1a2bac756823309062b9c7a98f8d1b0a3654280821d16e13e362ca91b51b113d4e679859519dd3ab6253849f0dba17fc3674aeb8c1211c2573cda90b2a365a2acc4a7093e1d1c3a286d481c30a5429c853d094e127c125824d00420bc40ec80a71d0a06e483b87a90782159439c8f9d1e221d0c40940758a7a2bac03a855920ee10643d483c101c23e5a2acc0750a6e14f45758f53094e093c012801b1f2e43ca120c25704aa35ba03ac5590a6e14f45758f5300ea2b9c7c687a10aca491439581cd1ede20641638fa50dba3ab203acf53094641dc1f08393048209740ce81cd063603fc07d822f00ea00aa2accaeb0a7a14dc25191e1247e15641f0824120e60672930c0fb0055156691f91e115d63e343d085590ac93e3629e8537094649840ce831f01fe03ec91b823b0055156657591e1247e1564922873924ca1cac1dd92531f1a2062922c53d0a6e128c20c840d0842067418f80ff01f600ac11d8265246e4994929523fa3c22bac29e8537094e127c7cb9077049e093401082f103b20a4c0ce831f02023e743d0856509e61cac6098e7b1ede06e4041847d15c53e5e29e8537094610643d483c1077a1594176873907c2067418f80ff01f63e5c7ce51e18a7a2bac253801b15ce093c83b84190f5203841e04ae780362bac29e8ae704ba0a048f04ae795ce106492e81cc99af17446d84ae799ae126457391c504c9335e57585370a7a006c931819d063e0c4c253849f24ca3e742db8cd70dba17543678281047a099420c87a907760386070856499af14dc575853d0036498c0ce831f062649947ce85b7093e040466b85390a76129c93386cf050249148ac925d039a48fc571803508fd499e36c86e1248b10b49228037016d491692281cca4cb1e8439a8564812b00f404a526387ca0f847d24bff8f1e22e448d4ae78dc21b641324ae395c6147428d8ae695c72b8c2938bfea4c30c641f29236a4bf172c5b9525d806a02da92dc0490982027266bc6091cf52bae575856509ee335a92ccf5109ad494e25384990db21a7266bcaeb038e14f429d84192406) (ReplayFast.packedGroup 6 0x4db29c7c5f325394e3629e9212a183151c860538b809e4e260568fc6a70f093c843824aa70b06347d643578cda0d5a964c15902ee4b229c1c499094e1a929c0c4d1030602a29bfc4d10155426637c87090bd142467ad909881ff0a2c2698667212237f436882db05ba02a407f83e906823a229bec74902020c828f8c7a723e147363a391cca6f7180c8485379895e1ec40ae8e60a6ef229c4575261809e088403d9260a5ff1cbc2f452a58222325a8dbc0fd254905e60598178a07b02cc81e5185806646128cdc4bf236d45b6381919a823b04747f74011812200425cac4c122d92e365ca8b8ca38b12bc8e2508980664222475c4cf11d5487601884b29ebf13047af51ed806a4872848c28b23d9422e019908a89b300bc845405d80ba424221ac43509b14b7613092dca51300d494452f387924bfa2b5c4c10ad549b61e792f295d7132c57546758cea49b28fec39d23f948161e79204a41f134c907504382f6410a46dc61b11b53e4e2688f92a6170ea4985510d8cea44329bac0f91b9d3d5e3a48f56a6e7128435153719ea2492a9b6d36d09ad4bae25792eaa6df02cc20a82e0a6db3d44222536ba3d622c4448908aa6d3132421c9140a6cf1e942578566a6cb14f40a88566a6c70f6414d53618f624d3a90ccf5123d50d5e1ac9219026905d60628357082a0534909835904ba129c79a824f077209340ba802100360be410152a581f2141c952535f806a03147e38115029a02cc04480e3067608c20bcc0351f8e04540a6903d201205e29aec28124f93e1e01a81151f0d21a643486caa6b7400c04253598b6e18c4740521ba056486a964c0c525914d5e29b85629f5b05547d6535588ea3dc29a9c53b22b130de0218c36a6a312d4937515384ae454a9a7c53d02ae15a21abc14f06ad40f69a78085207a021a9a7c05300a2046c110808aa5bb19b41aa824c9f8f00d47e34eb38092130496e8eb2a69b0d2c3ae534b83023de29a4c5f311b93a7e01b84791d3d4d1e01a8ff8953717cc54d53458052092a9a1c4c909514d0625b933fa4b23b0a99ec8911d85033e067802aa29719b48a54fd588763f5299dc899105e3eea99cc23314b14cde0179335842a4ae2999c72b0eb14cc600581eaa65f19cc36f8ecaa02700e48094ef98a863be2996c4ad1fc14cae29b84cf12194ca602186c8a64f02c491d53258cda092a991c03708ea114a961c21d258541de0999076a30b46142225321818a04f28c1d183113146de0478049236d4c7e26d850aa27f14b489f531d809e02bc6fe50458b863f9a449c89311011b4e1e7876d06a241143e246cd8da612843664f35818a04d2364c4bd1e691b1636286c909514c6e3b4878e9a4f1c9417b4147828e349a98cc71b0c3e4c5e19a873aa5e30f3c978531582020672989c8771e1920ee41d810ca6231cac353530f8e460bda986c64d1dc14c2e19c93098e660bf2983c809068a3a9297ac15d25e94c163938758a6071da47a0530187ce1f8297fc7eb25fb1d943e350b382fe061485952fb8e5217b297cc78f117223f2950c4c725414bde2b485c309ce111a97ac7a90acd4bce3b687c6a5e31db42b987c6867f1cb419f4047808a011c436433f867e1d7a977c4c121d54bb637387a70d454bae3d886a2a5d310e421d8e90a5cf1fec75252e5868a200c7a752e38e5617b2970c20905354b7e3ea81850b0d4b767999036a5b70eac214519d8136467415652d99f360ab296bc2ab065a0ab296ac255108d4b4e74988af11e94b46042864f01054b3e82c8e93115e47aa908c53d24211ebe3d78714a59b1314965c16f0ab1444688890589f2314f40ab8f90a5930d6409a521382a6484a963c05b00554b162b3856309521ebc3ce84ef1fa9419e83390589923131464852c3805e4a42960c4391fa54afe38a866f087a47ba95ec4a50da93fd64598f4b1fe94aee0178fbaa573010c94788f4a56f202c0e652b5842a4a42959c4db01d14ac633986d4a5434a8404c52af809240da956c64108594aae2f98b7482d301140b48096a39f473c03352a982c6041c0e352a787ba13443f052a5a20213ec07252a3843a01b2950c837118a1aca94fc0210bce11b288bc02f222d4a7625f926ea53701542364f0f8ac2158c37e870b1e1d4a662db860ca52f41fc03552958492009409d529390d61b52948c4bb007a135c947d1b300d13a9e0218ea720fe40da726c4151c9905e60bc81c2a51b03240ba8136a517056420c83c0a513030c08880e89b97372c26b5287883210543775285897212dc72551d78932475a941c03708ad4a0617383cd10e917ee2da85faa4ff0eb43dc527d86b20932486c4c1121949ee33384af23de374c254491d923a1f1a7cbd2591f2d43ae0248e93113643ac04c516d9ebe01248b688a2824f14bc0a18126a4e700c4221523388f23dc2486c89b1d260124486809709fa48ca344c4af094e1a242b4526f80861182935c7810cf9499e2ec85e11f3a1582921c1010a1948ee0c18908a4733bac220440f881e0b6291bc7a70d3d46c629b91b0a21f017c887512780ba449a8f0c72d067e0bf28cbc537099216027e6c2d11f9941ce012801b01d141b615f824aa03b10e480e4831807a12ec8168831186d3e3e02d84cd08d53dbe265906c9d2303e42874e878956116266fc46119a746bc26b4ca7859610a264ec64f0465)) (q (ReplayFast.packedGroup 6 0x46162e69184a88f18dc375540985de0bc47d2539d89d623048254f6d911e412a669c4c3273903066698d551b3250246698d551b320304761888f11360a54a238f6d240236149c086c91b29511e05694459fea33baa21c0c709f5510629b88e6a87f13440c180aaa87b197c358543b82363de4041516f912245baa1cc42d153150563a487450b09504612c9410a7af133423689090c0e06040be93899ef2046c0454cd381824f5c66984b9096a12dc6af8d53282a3562669d3d7018235749c48ce719a650de2ca8d5899a7334c9bbc5a11aad334e0c184d11ed214dc27e85870f7e50dc6af8cd3242e354c7d7826726ed50dea1994358b5a35829c4d3d7018243f46ac93890b1e355aa19c183110550c61299386a85f17cc311542d8b4236929ebc0c127ae12e425b91f52859222e4458400a85b36dc6d5942d282d4f5e8fa93d6a82b060c14a8faea7af50540609413006216846d18c81190613440c18f690a6e161c3df93d7116222d461b8891118a3634939844500b63ebc28184e70b863e4c133815b0aca1dbca168db7159e1ad43d085ef280550b60c18883285716b46dc53d7a3d616b49eb54298dba3642a13c03126694f5e9eb8db6a82b50548fa8cf6a6ef197c8f593770d65397e2688e5ea84b1ffc567541982ee1ef2a0ac0c1009e43f4056941521ee1654a0c5389a82a030405690fd009e056c86b9389022a00d4a13942505e60bb40715427887e1d24186831d0dee1c0c9d58c6118ee08c42f585010ba2193c60b5425818204540279389015a435c0ad90fd284a08b411284771eb6028c0e183d91ef24f4c98f93dea84b03040ad843f08f6480448481fd1eb60d040e65423878208f41dd54218f522062a0fd0f90dd550760fe82309fe33fc4342541b87b21092a0cd3ef1b59505e2d08da2a82b030487e94138b2a36aaa08c78b0d09503e2228eed0d0550361fa8e0aa817197c25f8870a317197c25f88a49feb00c476185d104ae085444c9185105e462a060cff51b3235540609409a7de366a259c3dd0fc103067fa80c119de350401880bd09663fd47618d988967226441784b31edb134c01d8f6ca80f00c47cb54058bde394a95fc7950f424afaa01d10d0e2950063058470a7ff12dc7cb4c37896a22c445788b31122226c7a58c3724e54ff6242846ca7f703140cb4ed79eae03ac072833d1dad4fe68c581e6983f024460f53f784b21e2c9fac65f0d013fd606080bd1fea4fd47618eeb11664fdc8f58d5ea7ef3b0c77588b311ea3f446a953f5a3ea3fd29f9d3191207234c48153f180623eea9f1d1eb1162224493988b31e9622bc44d84b9186f485c28c8c36a79f02449cf53c3890a2a2a7fac0c1017a352467b8d5d042a4f0c6db8ff523d54f0e67b80311aba085495c8fd11b19474e01888f523a622ca958c89124e503060608c6901824eac641925918c148c626987450e8e0a5495840c1a79e35549e793f11d86225c2c491531b36013c14a8e8502c635049e18d9701823dd62cc8d9481834f3c9f88ec3112e16248a98d9b009e0a547428163111e3a3c632818f032206347bc8f750642030424893e2818334b46a080bf27e6359c7e280c124614fce8f6815f1f4f16946c940bf804a02fc7d353c39d86225c2c491531b36217412b82171d464f0c15881cf1a5a0fcc7d283591acd4f0e761888f1d1e095c0198f391d4612449e153f1a79e366260fc52f24692bc65788c1f0a3e305a9f7c65f27c54fb62808a12a7d7225c2c48684a7d31f4440b53e78ba24f329f2c5d114394f8e01985d104ae41ea9f0c2f305da03a27cdc4d71f360aaa9efc0350222030c07253dd809e2e6a9edc11905f2304a9ecc8f51ea33d4484553d7910636e2423c259108d4f560198f96a4b33b0c25a9258a7a70444061810482634a6460340fb81f604c29e7d3cf27a316bc6a453cfa3ea16bc69c51f59d8600cc2e882571dd647d483d53cd8cbe41ea9e5c21711b94f260808196a78f139c220519988ee23b48cc846ca75713349d553c59eae00aa9e1c00f039e3e9e7d3812ca2bb197c8ae53c1853206447424f7583aa3dd28c3c431230d4efe00d8fa4a77b48d445753bb8a7a15a2429c0330ba2454c42981eaa73b02449ce53218a864c829dcc5d104ae19fa9dbd263032d04c61f08131032d4ed60938d2ca767229c42b537b8cce4dea89bc53d226d45fe02b917e8b171d143a481830b154ec620a83c0a75f126425386a291df016447753ad8162016c484817d11dd4eae3a3874900b611c29d4c4af0d3e1a24352531d89b613ea952c0b1050e06040515261883608a417050d7822a325a07fc0b105164e04907866709a61b6c36880ff05ba1c3421087de9c2b19b486b48f78b1e169c70a428391ee02bc9008287050624242668439009e00d49528c971ef604648a3937d1d131d1c23848f7815e48041438909099a4c74027822b044e23dc03d846d08d61c1c0808e8891ef089c11580af24020a1c1418909099a10e498e804f1ef623dc9be84710e8e179c93053a784c64baa872c4af21c94e96257869d094e15829b9c49526e54e8e25f9216a7431b9c268828b0cce3f5a9cfc4b7273b14cc4384deb8a5e14b46f5518189a2013c0579180a73719b413f824ca73319b413f927ca72f0bb417783bea72b0bcc177813a9ceb16742d98e74a72719b434e53918b86) (q (ReplayFast.packedGroup 6 0x4e146968d770212359c0a080310cbe1744761825b281e225444c884b105e09fc7d7816300ce06b4005837d03dd542e29b85610f42542aa8dc819102a1d5c3ea8320aa3324241618faeaa2f16f430753df8e6e1c52733ce670b2639b28d4c27f2237097480744e59f7602bc6728fbb09ca42266a3938f113e22cc47a8d4089cb13947dd8d411882311413f907d1a92422469d825d22365452844c25b2112350c3c591a927e942267f385c3235513967dd84e51a8e422469e44e5a7be13947dd95158b42350a9efd5151f7631046228d4927be34f2a8ac4e51f7653de90c8d3c9f7716bc7dd539ba0fa33da7ddcfbb27354f1e448908aa577168467851d38b864f1a7a9c5db1ea546ae32f91aa9f773eec8f588b31e964aea7ddd1d31f7653dc6bb54e9a9d22282a7bd07d1b2e00bca7b4fbb9f76366288dc03902be3fbc27a8fe7095619042eb85df0c923e7416c856907521e7406380ea9f774a546cb8fa723a635dc017843718ca31a427a8fe70956175c2ef8f9d1f7644d44138d951136134433b911b2745544e24f8568a3a7474c21f84e598d21392a88d11f2a1f1624a4a550d831a02aaa4cd49919d146b62a1818d2359508620b94208f5f12bc3d7526b8b8649aaa85c7710e294d4e29c9352a7e314dc2b0533b9f3a12ac2b0881509da1f3438a52978cda437a7d4c4d1228109261ac927d049212847d451478bba1142272cd7709ca4e6c6c98d4100664cec82544e59aee4a5c272939aa11317342f9821d228d139602180331b324fc464f908909ca381a9f8c03327e2365ca7bc10922714fc663293df8066139637284af29ea097c3368e15004a076435185c30bb61e642228ae70e2a223c27784e5113613f49d1539b815e33ba990c18d26413a9e0178ea6a733098c9cc52979aee35040578ec3113220bc9f88cee9d4f08747535171886614b48b89328a52b17cc10e85cb228f477c94e51398086087494b9036a16b40dc79d867ea01f14f40ab9294815f02bc807859529ee31da807cc69015f02bc02780351ef6127489c4283886e00dc7bd422784be4e6a057d50b228e00d4141804f015e4a9486b900f0442089c85a93deaa17451ca8295099b2a541e2d78d44aa0b16542cc8d40aa0716746bd55018a3e28f2877c4a1092a43ba5aac5cb16a953fe4d081e3135153f638587b4a9f716746a554f9915222ca8bfc4d122fd4dae019936aa433486476153e780664f9aa7bc4d122711c0e38185e8a9eb09fc86352ff887a125c25286a325fe1a829a4c5cd269153ce6a394f18b3a36a2a39c5a90b1e35125d6c4b9096e36b25aacbad16aa18745d84b718e261c1c5b8407980f251caa77c421039953b633587dca9d7040423854e9918a1aba8fec77523fa22041d180e2a8bb226c22e47af8f6251723cec79d0f5d39d62d48e74a9cf16ac731483d84ba092a380c701107953961be8b0ea9c713bc06380e49fbb12bc7ee54e1a32604eaa6fc3b101d153760249088a9b7131c8e754d9a6e2422a9d4c4450886170c27393a8a74b1e949d2529586b24a52803d007270d535e8f080e8a9ab1c9c3db54d38c0211c2839c025003641cc0dd80eaa23312bc88e85690f324462a68c25f0d45533e11586e504c64dbaa66c5371fb9532e0ac841503990b8612f82e0a46f098c91b54c9894e15a2802c5c320093fe601a80b31ff1531e0ea8250a98b009400d80e2a9870314a60c14d01c552fe2e18e14a97b0e74075547188ee11aa045c115006a022ca388082a97709f496e54b9a0120b82a5bc4af1c2952d63d884af0d491c1638284faa96714142c154b18dca4272a57c7b1275143ae26084cf21d50a1614294ae883b107416c518182be405a8a3d18109a20c2c18391469d9719cc76554af85120c82908c157242152b6752875d0e5615a2a24c2ed289152ae1408fa4a9531f447dec2811f79529e7e080211d0952961ca80e2a94709fc7d7549da93a3f02a50c41705b1527e374841705b9413e21086e9209d52761458fa5118e09743bd8360a9371ba416f4aef85de0bc412847e3a14a481c57786f90fc552663c393f4a92f50f44629495916a47aaa49c5d1281d5246058827f27010b5e12e82d6a91f180c7b792490d9621a4286870b0fbd52363c293f4a91709747e054899d8a155aa43c05508dd5216300910ca7d74fac22242d784f60b5aa41c65f0cf9473e01e91cea9031d143664175a426128c0ba53bda77a47aa7fcc15b1ff151fe08a808ca8fb17449f58ec2a8f717443c38684a8f317bc267932ea8ef42342b554758e861d1440b54739ef6046aa38c05508f551be0e680f7039151b6140904ea8d73b8c38a465b8dd2132c301865b2492518c73e546991363d7a32dc6e90cb5519e24a8582a8cb139c90ad21509ad496e41a889f1ebd416e0b1925a95d3046c82d465b8996180c574865b2492017c3ab832128c70a243e986cca8c3132c301932e9fc710e480e86d123de14ec7f1545f80b611aa39ec73d0e7e1abaa2ec53d02ae159a9ddc1552775432600590c8a8b7192424252b39eae4acc28653dfa7a64a2628586fd09b64f7c944815905f93fde9d180431fed5166291806ca8af05542b2545582be159293ac15f24e94fee06193faa8a73e8c7d745318cca14c443854518e5e17aaa1ec4b92879513e44d9350a89b05742b2544b82b6039aa24c3390641) (ReplayFast.packedGroup 6 0x56be2569322ab5b05dc7d555ab8072456422a55a9807254c2ad3d1af2495427e4868b9d894e4bba5c9c2991d092e3e8538829112213621c5cb93171e0e2c1c28bce971f2e4c5ce8389171d2e4e1bf838306f62e4a769c33b26112f2e23286130636373a0fac73f065a07d47694b2b85da0cec1904b218c5e427a58acb1506da0e1c1c28b2a962b2c8458a838b17952c861ba837316412f0e1c383751785066638e819922cd55067929166984f0d9c1c083791795308eaa08c23184e2fdaad2c2571a9d568e02a8475006e415c0438f0726b2521aab2c0372ac9568602d9201287e02f2754c02f1d5155b601b847500aa0222aa0c7bf2ad9453e255914ea8bf0dc4a2f4fbb833e3eea97fc43725fd529e14a94a686af09841ab48f78b5223da9d6d3ab275939e62638e78971b0d145c64ef7818a3bdaa20c3cf2a814f8601a93e0a26314fc898522b850648aa91bc6e7246d4f4e0c29440a6bb01449e950d7815a435a2c5c67326b91386268858a81fb03f42704c9f9882327a66cc06119b1567e33c9240a58b057c9625121895e4482861c43721853d868938f60a2c3129c8b0559d8eee12a2acdc81f105944e60179138ab3313c480a559782ee02c44844e9f81663a7aacac53d1df5564e2b88d6aa19701243e884cf0da21b2c13385ef2195466602a9198a81710cca054f89899e3e22876c25f0cda12bc8765563842e23d42e594f9285d4cfe25d933e9ea33d4426b52358baa48d29d7c6e70f4a4ebcab15591908a05c295ac0312569493610a924ca367135c8d98fd88cb711cc32d558389a6560a778cdfd052e3bc2ac7c88d002e54c2ac6c70f0bc9562e7a48ef4ab131b2c4348dd2ab0f0fec6b955859d9e4ccc7f05583a1ee19cc14a8021004612a405490771f4945a62639168a493492484b535d84ba4d72ac0c4bb1f2e000445b557f85da0cec7ad557d822a05640e1557b9e66325281ad2af206a55e62f9865f097e1ac2abbc2811b59414e0b19052aaeb0eacab9c395049d55c60ac8264aadf1b041f387dc95130f94544556d984655b4613c7ef184d55b63f38bf4984f1fd4613471386261c4c28642b985720d04a0d556b9aea01246884cd78b9a335aab4cd7f04ae3542a0ec2bd2839559e29e81550ac51b0e36182092a2d55969aa847500aa45b4aa551199f3a4462a5ec0c50239453e01b80c502aa13d48a794bd269d558e3d28566aac3463c34e555f899e1b5436787d10de1557606080b6a687150c21c9342aab714dc77d5559a1321a72aabd1c124155556264805508da4d6404355538cda437c8bd8e14aaa305ec3de554f831a161aa54c4cf295145f629f8541094e133c3e886d91f1a1a84365879f22f9553621c843708f624a27f4cfe92a89552e9aa9063264546c625791b0a6ff013c9bf5549840a16fc30854bd82be0314a5e9136aa8f13d47fc5289a51214425c6c80d0c7e1d6a591d3730da11c1637b8704962f1c4c37f84fa8abb15745c68b23162a0d9c58b4b2386f20db4591502f852a40ba79bc53720f23cdc4415545886e12ac8f75543814e0f9405255418eda0d42a9fc4af0f4a3e329d6c4cd275954f6395875ca3b7476c9a854c187ae1dfa963c05b099a11b2640c03505da0bcc08a94c080c332040308c549d7300d475c4c819902547c9635537899e3f5aa97c7b128994b1ea9b8c8100664894a97825304ce30ac62492c7042a43841558c87292b2174a4a52c798924ad461c42f185e20bcc21c92c6aa6f00d4a9b553b82a25082a9cc667095e47ba9f0c11527c154de0308c410dfe1c4c17682f3022a038c9f0815b09f554d605780c094ab3104038c2ed05e630ba030cc812a6a00e40388c2b007a12ec049843706220bc418982f32a5e00ac1338061013254c441a8f4b007a3b0463d4a39842e0aaa038d10b18f600e4a9b951f06220c148858231086e312410b807108ea1c4c189850f0dfe442c182875f086e0bc41798a5514b600ac039851f147154dea8f84ad1ee2442c18883050462312410b8b770d264892a9ad5332a6a30e2a98c4ad2a6154d601c8283086e0bc4179802b00b630ac62e9337189154cea8f8c80aa6317742398454aa5f19b4577540984ce5022870c2f105de43827d8c4d31d0a3ec4054552d895a177434e52d9a5b2135aa95c253244954a6130922585e20bbc9125527939e0d944ee552586f62d62a91c26f116d54861be836b178d31062d78c40a9573d2c760539785e20bbca55539582be4e5a8c9c30f06260bbc179813523264e52a8fc2f105de097c912551d807200aa8a3c4ad08e6451a9cbc7b1272d542e25790cea9a70a2c26986670db61b3a830c2f105e610e4830540f88720154a074283809e0a0a03bc055050501c603880771ef5517e391931aa84314f49ca540f806a3dea9e2c0e5067a03aa91ac5db21c914a602d84cd087214a2455c1092545212e2ce8cf28a53517c94f93c4828316bc0a041ef800e003491a414189ca3614057814119dd06b627a8fe70956057c29b9131241615a42dc879c828305047d38c65099a4eac21c84f51fce12ac0d68f750a6e44c490585b92a1506b62d88d9c8283016c26680af1aee05046cb8485280a11b20a0cfa71aee042402d84cd27563dd40a08ec3112a22ac63285b11b3a1ba420b87a924ea508406d881509ce13bc3a587cd0a521c5427e94d28283))))) (q (q (q (ReplayFast.packedGroup 6 0x28e403b810f089e0b3c15b92010e0e0bfc63d887f0cf21bfc38885e50e7a31742f98c0090ff043c03b80af089e0b3c15b9201090521e6a8793f48e7b172c63d444f821e01dc05782ff089e197c62a8c2b1dde31ea227c07705fe043c22780b10282327a227cc7b147201dc2278c410e7a043c05782ff18564a5462e473d8626016c266923b16e1113e087807714721c1c37f830519aa1cf466782f124024b1c15e844f0ebe2d5239ec10f00ee02bc61a929505fd01de6328077021e30ac61c92c310f231ea03bc06105fe1cf403b8c3918ba21fc63d85cb110f4abc79d911e90ff043c43cc6e92c091db69f380608e7b0bfc030854da7ce315217fca39190d0b8e77e87f71ba108be3f389f483e709bc2639068821f043c63241b38d2a1f9c4f9410f821e28e4188830500c219e437686eb0c86193c11781b30fca31040f9938b00c20b8c6248c3918aa011c8a941f386220c3c0f941b386220c3c0d98ccb03e70a0c919829b09362bba0d9cca923ea0182023c4b90cbe237c453873d11d220fc749826f1cf23ac404d82ad25ae0f240f78575008e1dac48e41238972197c39e8e9304de39e4758809b055a4b5c3b283c903de15d4023891c821f319462082ff02b6310451c80610cf21bb417f810f18820f3c51c80610cf21bb4624812305de0bb413281b30aba202c0f943cf85da0bcc75c42ff8b4231b20d9c2151861066613293868247329451c8c6500c219e43758617024606641b1826505de0bb45a78b4d06ca0dc45a88b3f0365066662781591881048e30b806114720664091865f190d066617782ed25e23c2c40681b303320dc41bb8afa83330bbc1768b5907122bf2091c6170fca0bbc176812303322d8c5ac8afd100a20344058b6916ca2d9c3b2871d22ce154c97c41998246185c03087e50eda21e4443854d10fe0bfc1e7819916d620145c448878fca1e0440587fd100e1a044c0897f16de2dac46f920522ce4e7c48b487f82461db443c887f1e1a2db243fc80528823c345c5454d8fca20344008b6f110e153448548798c2e1f9443d887f11fe24548b3888716d6202c43c48878fca2cfc2d0945e90f31f945818b870aa6517a3b6c7e505da2d6c57d8805101a202c5b08b5d16be1db41e787190aa60d4492a878e824731040cf87e505de0bb41f5812316b20f0c4448b5f0ed20d4443c891b110e10047848b5d10022d842ca92f291130f0c3f287fd100e2d845ae8331080222142a6c9190b2a49b2091c3eb0c2e31040cf80610fca0c94a0483c308022224442888711fe21dc48c88b922ce048c3c087fd100e1a044c889931712237c902939f24d9048e03087e514720c44187830506260bbc17683bb196612e42a68caf28be50844cb8999160a326c091915c8a9b3c344cb8999160a15348ae540985de2d3c1f582ef1882067c30b940900c219e417782ed07760992a04c3250fca1ff44038b6916ca55048fc52f185de0bb497883692a494bc617782ed15f60d9457e4cdd8656066259fc80d100e2db20d9c3630fca0c3c18282ef05da2014405842317162d9c5af8b8706de459c58288fb036624649788b3e994b28e4376867900c23374652830f060a0bbc1769529244a10946b3869507ea2d6c5b1837116d928e6b0390e12c12319463d8c390976502426b88b510ba28e2b04d3971891581e36e9606a51f0854017928eac0f3194b02c5ad1919580e446801708e63dbc24d867108a6115426d9014ac030f44078882488bf00f425d8829113a3f6428e845ea253178489455ff807a08daafec437087a12942f485eb0dc657daafdc77f1fa957e618a8230abef10dc24b86a30bd55326a6492eaabeb0f6415f842aabe70f64160842aabe30f743ef55ef87ba200c2154b238cce2c8aaf6cda30ba235e2af5c0bd2a6a02e2af4c3db07b2577a8d9c4bb236553766bc8d171b0e53746d255e7894600aa477c2c1218d0c7618e88eeabcb339c10e8d5aabc7125c25286a4abc312b422c52fd88fa2a2a1a9c3cd06a50f562b983d525f94c6e1bb931a92bb257401552bd893a4af2aefc04f014557760128250922f245c9365513892a544aaedc4950932161a103c3d9040e5122a00c05f09965002016c02d0bf157660578d1a99fb139467e55d79a9657562728d3ea993126ca6455d3892a11b2ae7c7430e8a203a718d5cf1c6235baae7c7890f0e391209ac3db026a064aa70d5cf145904d6a708134aba300a412855cf8c3e263aae6c775240507fe28a892c81b335fc12c8d62819f036406741fb83fe07ea8d7c8f5235e3252ad1c51d19295556aaa95a2ab97042426b92a391663d2c95155c98a7614e4ae3d1591fcd5716017821d2595570e3c093f4823b4fec08e55a78092569c81b55c18eb23b3c393869cab7f05ac8b45469a8d2223aadec86b0d9956ee140848883f707ec0154d2786de349aadcc7770fb53b960af94ae84eb3b9413a4ebd89a63af28eac49b23a952b61a294aca7f31c748b3878d8f1a23f20f8c02f10b2216c4268f4b27f107a6336824c800b07c400281e8ab6f1df49c354938ba2172c721508d9ebe42347614f018df23c02a44c70f0e121522472d48911c945c6019949297e312f48b84bed97da14545f855b5a40e0b7a233cf570056119c0818510a25310dc8bd9128a3af45ec8eb52c189924b02ad9c667099e437aad8c6732a89) (ReplayFast.packedGroup 6 0x50fc05b4ad98272201416a86c115ab09843764ad1aade1f745df86bb17c62b1639f8c9c9557244416a83dd100a04e41c9934915562b1438b86f90e561ca4ab787dd0d522b4456a852317892b5609c839306c62b5456c8add10c223343a981f90a462eea56ec32905ed2b6640286171dcd2b5619482e50e7e2ef417b81f916052b46395852316852b164028ac3868a1d72555c345100a0f743ae86f90e561f7435d852317b92446402813907260b541ee8b4910ca2b7c3b08ad890cb0b541ee8805169204e41d683ab07260d8c9a488652ade1f7435486bb0a4e2b545558ae115a22b7419587f303f22b644888ac5158618745a54ca7a2ee1cea64ec1f92c012d2e3799167120617e25a4c1c11d35219609c839305aa0f74402934910ca0cac19b8ad49587149c5618adc90cb04e41c983ab075a0b541ee880526922192488c07f193921961b18b490ec6149c56a8ae10e3a1fcc2a9878f8f1e2444432930e960758044304ac38a4e2b1456a8ae10c3a1c743f9855325f21cea09cc2d507ba20149a48ca7084a4b9479e819f038206e41918fa126a61dbc09c8ac316062d262938aaa9607149c9b78ad495872f245948be70aa60e2498788671086052a09cd3530ef20b541ee880526920b4c79e8ca703723e84212832325ca2b0c09c8f9f096504e63bc876f0ec61f5c09c4377804e0074071413982721bb433c86930d2e159c1bb8b031672078c58f437796920ddc1b78bd6969335cc6b38de50b4e047c5a48b4116961c9469392570f212b0e16a83dd100a4d2421293530ef21ddc3b7870b1e7a329c0e081b91f420c2c9a584b327123e8409c856727fa15ec2939409284235cca2087f31585510608f8de4a8430ddc1b78ad69bcb35cc6b385a71bc9502628d8aaea50303c494053fd8b0612a421c850ea6971de47cfc6c10d7e4d2c7cf53eb8d7647dc30a843909924e7e25493898d2e1bb29b7d36f15c14e0e0199214a6a70b5440283dd1e7a329c0e0956f0fba06e47d09352a6df1fcc1c48d72a6a71adc1ee880526925314128534b8d2e3f127d0c77b10d638043ee8fa10a86009c7ac869704c94d2619c83a508494bc6320847a84131b2c10486d09bb319dc6ec52d7895a56aa969d5490c2210f401552ad8cce1b5c365484989de13dc4244e45a9263912954c6e30f261a72534c5d114d149b61b88b06a4ab0a0441e48938ce63e9441e8e011125490e7778ebca47717249f5522b8f6248aa91ac53b0ee215a2915d2eb16b25322912c183038d45769b386e322b945b619f826107814186255932309da13cc9aa805508ea00dc24f853b08d241848b68714a40b1aec40951f39d9e4ccc74351d18f5246ee20c903ea31b12ac01b84792466114c2eb85df09da3e743ce8566a2bb3d4c8e2511182fa4d2a877c261264943a610b9348a16b17cca74938ea0eb19b413092ea88d31d243a384689faf4d4c9c14f8d84c219b475f8eef29693d0638a901529093cee25585390a76405422884f3093e129c7ce86010b8200842364f0da552025a785c6db23e51a663d386e30d3d1a36346869909513bf6a6f80e49ddf14e424f92349d731e9c1308f8c9d5b45ecad94dd1886e4ab266ac4a500520f5c659c3d904a132be64d86a29953190c0434ca580624db21cdc39b049d327e3c9879f1fa9326e3cd87ad1fa93156018918c989f07541469324967f08540178b3e8aef15dc9214c4988e613b46284c39879a3d040b8827910f930d6058941902ee007c0514c3187ea09541564c2f8a6e4bd260ec00123752e76267888f173a2d8a600c05508ee02225e9c25f21de3afa5c5c0372aa92e268e090ae970f0a54ad04b71a00e1a8a5b7c0ad24552db6969917296d7200c3ee43538ed20d4a5b4c21f25212d9e019929096c724344474b61818202ea5afc26f23d12d760ab91d096b73b449924b59894e447489e4b55aa86065a5a8c03120be429a5a7c05f0c1611b2037c4d300dd2d36a4a82aa967f00f488848e984de237c4748047114e20fc73c87f10559156e94888b709ae46cc1088219115e3a4c04b83d101e23ff2037c55b0abe01ba582c6670db64e9a57ec65f21692a56874889694ab12b401c95e1226244a251cc4851f1d266627880e4932f00e43369085095a177422a95e10d421a9427886350f36500a4c9c4cf0db23f5a4c8c06d0a3e189a4c0c3450eb525fe1f29074923b1cac9a643a98ffe0ea4212410382063ab248bc4db17312456adc8f290d4522b6456805300a24e22456c085010e089408d476d897612e468f471185e631542a6c54d2a663122383c65f098e22b22a6cc65189248642a642ff84b64f9a03dc07b1892547c63d822b122a3364632891705e601dc38886ff05da17ac2e8876d17a6077c5bf407b922a3124a8f8cd9122e1aa417980770e221bfc30b85c90bd21c1c60e85f318ca3174620876d20c2094c17f8c0300f64dba48bc2f318a924562a68c489217496c89248898b962dfa43fca9d2a022a52179cc6518820bb417985a1185e31b239ec47928fd15369cb8c8680ef01dc2a68c4880ef01dc129922500ee095c66c454daa3e01dc66c82ff18ca3104177825305da10540ac83b885ff096c627410f80b613349fe4077821e54cc17f810f00ee1ba46328c8d0b4e2954636444f89a2060c7da42ff8a9a0bfa15bc4cd00b63e3c31a847080ef)) (q (ReplayFast.packedGroup 6 0x10e456f8d21015a33ec0188b031b3a364499a8d6095bf2b7c57b94d91b392b7e5818d6115ee128c24e8adf1b3a32346478db51b762b8401991f5088a36e42e186d722422c1e2d08da695bf131c5818d6115be3bd474988af09ae3672581caf715b6125c05980b119f634845708031088a170c57d8db51d86448c6dc4afb80622b2257bc4371b052bce252849704c632ba570c4391b22128c24e946916c636ba56dc4371b062b6c56f954d003a10ec011843919f604549688ae11b5e142c9f64ae195b633ec011954d022a00cc7e3801d0106194456f84a3093a43f46908b63124624dc292844295bf10e46c84adb886e10e40318ada95bb10dc21c8adb88fa24a256cc439086e11ea56bc9f313a60d944f04a0d941a2b5621d84390a4e146c4a68e91140d2b4e2688fde95a312b48944ac9843a2e3a562c11100b92b0602a9470957f3a4c7ed438d899e0e3255ec26f1b492aee58394e516152ae629e950a956f14dc21b84f309da376255ac6fd29f9224e140889286af053c0bb83569563158406f8566955f039ca2180e28413082478b86ca88bf224422f4aad9d5a12b422a4aab887a406a2dec6110c2616f43ec84cf0da12aa60748efd23c12a9e5fc8f1717f52586aee813a928f09fc61a4293852619cc128824b06aa0992488c4731edd23fe47f85cb0e7521f63b787270ff61ed2433c62d067d066e792819a908b07047e74047808e4fd23ddc7750f75210e56485230a4e2ea241dc30706120c14186830b24511afe4e087f5137d1ade3fe8ace8d17150c268954e892748e4249457b89ba13ea282cf050d3d12ce98988fa87974c6c0a1840086ef157c77f433787663b4a194c71b0e750c9e0de8fce85cf0d04162842283370f141ff414986720e9421141398e522e32086d3030292210c43e409f87ba04e40cd8411005a20143bc810d2ade027c25382d516920eac1c9934924ba57740714105a24e11c2077cee715c500b656c82d50272066c0868411005a02dc04fc80507ba1d1403b86750d7e4a9a016c2d507ba20149a481390756066c1bb802d250e2444378402d83360f7409c810505aa20149a483ab013e04341bb8b4907ba20149a4836307260eb40cf8411005a0eac1c98411075a0f74402875d01de1a2c34b86d72216159c25987dd1db223242bd84a881df1d1403b86ed0d6e1afc9068ee312c203bc38587d70a164d72077c7450fbe52cc38a402d8c2e018c3a286fd0e2e1be43ef87dd0ada1aa435d86bf241a160c9df850f01de00b417383270a4e2af42828ad6864f2f5c2828b4085cf01dc986864b247900b60168329107500b6433894707960b9c0fc832b064e2a9c08f833702e21bcc0168844954f2b049868ab8928f2aec2828ad290cf2bcc55f85058ed20cde08f8c3885cf0f2c173873f03f221d443688d510f617e43798350820b0b541ee8805269204e41d583ad013e04340cd837708220b9c5a4874500ee219c35d86c10d6e1afc08286fd0e2e1be43ef8583066e19d44a38ab7154e2ac47ac83cb0e7e07e405b86972abe185c282920d156a143c19587f301de329a4a3c9470d6e1b0435d89112abd251e19486c10d761aa430b85050a4e2cec5898af90e7e07e494088d50a461d4c5988735167119d689580aa8a0b1b5c360872b0c7e192c2b28f590962115c941801715b90cde35b86c10d761aa457b8aa916222c6c0fc8f590e7e1a5caaf8617066e4a0429388d5163e1d4c31f8b18866f0cdc1998b1f261a2bea082c2d507ba20149a4813907560ddc4338505122204e440282d50de257c438586b70d82066c208810d07ba2d241c9874500ee094448094c7004a008405b8321020a4834285450582720e4c08688670d7e1b043a280770fae160c28284db28d51416086819b10ce1afc2c187d70d6e1b0435d82d507ba20149a4813907260eac1d6837708221d1403b85651222251c7ac84b10cea1c542828961a98e0c824a3c2d52abd244634b8f5890cf0b541ee8805269204e41d5819b06ee2d2425987dd0e161be43bb88670dda1bbc34b9379095215ec2688aaf016e442c27d85151559219e1ee88050fba1ddc37c84b305aa4d2409c83ab03360ddc20886ed0d2e12a42bd85270a3a1d7459a482186524c3a1bbc2d507ba20145a483768343255c4ac81e312c1066e16a8805021a04e405c8ad50d823ec2086c10d07ba201416a934902720e4c1d58b490d824efc766410d87ba0b544028b4902720eac9a487dd06ee068204fc80507ba0b5408681b908560c2404f86c101420a6a04fc09f021a06e41ee82d5100a10ac1858b4902720eac1c9819b0ef220842598197027621960128fa490430b541ee8805021a027c5a4813907261f5c0d082e58a4e251a0cdc7df0afa149c28d8ada813f0f7416a8805021a06e42158345169204e41c98adf013e1f7c2be851d17bd027e09c836307ba0b54402810d037210ac191834526920e4c5e483ad17ce1c8c5a483ab05ee218446689df06822d94184830b0e121de43bb93eb17c6068435487d71eb2236c0cd81970d2e2f8404f813b017a3c8c00c808883431ddc3bc82d5100a12cc2bf939e821b04e41d683ab07260d8c16a83dd100a4d24432891115562f245a28b2917ce0b9419481a101e24c3c4308867104204340318ad10e121de43bb8ad9177e2b145f191f727d60c241058f4315bb) (q (ReplayFast.packedGroup 6 0x174c465882305ed0b4e1508adb068a0d044ca82d313361f9c4ce8387013e24921c3c2a106820d144ca8adb05a6266c3f3899d067225ec14784372bc625dc1c390991c5a55bc5c642d38d2a27044bb42a192620a3c09a84371c36330c6628adb0542326c71683f512da1a544e08977134a26ac58982b905a639444cf86ad1365270614784371986331464d8e2d026a095470d496d95b60a3c09a84371c36330c6628c9b1c5a0fd44f781350eb7129401486bfa83627f421242a195b6129424b82a116861a8c5948cd5026a098421242a192621d6c35f82a1162650745c649278046127405381b901550a863ad86bf051e04d421b8e1b15b62f7c36089271bf22f8c1fa8e2d17c22704150896c97c31d6c35f8bdf0d8210dc14781351c36249c5f08df897c727cc5f0c28f15b6129421b8029004e092c12882611c0221ac71695510f12390a493cadb07f6249c57989e497bf1d6c35f8931283a4af24b6c26113611d6e1478135086e386c6618cc515b6266c5ef8bd713061d6c1fa872912da38b25efc13515b6335421286bf171a1b043f4899c971b12940148261049527f61eb8250926310f421c8f31131e24c421c89fd051e10dc6618cc515b62f7c78d896c926310f421c8611062a0c242f7828f026a10dc70d8adb1c5a109449849fd8bde0a3c09a84371c36330c6628adb193630d4716893187ea2f8a147c617051e2e3449889fd0d2a1a445f0843d0872289c50f89af1e6207844ca4be1971a27f434a8077051e185c09a843d08722f8430f8bf90e8a326c61c86bb0c1930e621b88ef13552fe603b8adb17f21fbc5f18c35131a30e495e86ee98730d04a0e4c35887a10e43a3861119362fee1848ee897f310f421c8a2b1e6226725f1c43d087227b4798898297c31a4403b8adb087a10e450d87470c1a184435d8c9b06120c5451184250fde27aa4fec931171a0a3c30b8adb087a10e45f089fd0c1a1aec5f18bf90c3e28843f38a2297f32b6c5f3ca330fd228d25f1c4a5005210e430b843d051e2e344988be113fa183435e8693049527f621b8439144e187c50d92f113f92f864988b8d051e185c56d8bdf144e1fcc5144bdf887a10e4306843d08723cc435d899513361f9c4ce49318c2e10f421c89310c220c247934bdd93361fac4ce4bc99442078c4cd49318c2e3c645c6828f139a24c434a8f131356077c4c649318c2e0a3c56d8a29126228ac3f58ee713d924c61478a29171a129424b8bbf13da04e4352809f12612efe3fb8ada971b185c147843d08722894308830916862e325a5cb4b14590a3e1478617094a125cae08bbe978b186c4c74bbf851e2e365c68a2c971f0d245a14b8d8e9e2b6a5b2c7450ede3f52589c2b905a64af24b6c4a5092e326c497c2610d490a3e09a861712da08cc1478b1316ca01fc4978619126d2d965c689fa96274c344b6c28f0c2e10dc21c8b8e851f185c1478bbd12da0a3c30b8bbd087a10dc00e8027087217a439b873516ca2c4c23f8ba980fa03a25b2cadb0e9e2652589c61d14012bce21b843900fe11fa477cd6304aa3542147c13511de185c21b843d0bd21cd439b8693094a00a400e802704960a3c74e80e893c3280450187e7140923be30b86bf826a1bba1b3c437087232dc2f98ccc857b1afc4da413580522d9415e8bbf16ca2ea4348869308722c4c21e8af30c1a04d456d8437177a23bc5eb8bc51c5a0d9c5e489e1134a1fd44d849e1887a10ec5ef89e113e60de43f789d317ba28da5efc43d08760e1c1c087e7138a275c4fa8bdd8e6e3c425e4cbc9135d2f165a28bc50c3a2f225ebcb4113352f26519838113e125b64b6892491df00a44774bc5886e10e471485f31c5d2efe5b28ba90d2210e4589843d15e618340148bbf218d2ef621e843717792efe56d843d086e0b0459d8bbd8e5217a25d4c439162610f4579860d086e2eec5d4847b13f92eee21b8d7c857b0af48634ba9894a125c5d4825f0d492ea65898b65094a10dc01484390d2a092c15e8b8f971e11ec4fd4b8f886e10e430d847b13092e3630c8a0096cb2c4c12f92fe96c728b45128b4b8c3a263a5a1c4a5092e3cb43ad87290d392bce58986db086e10e423d89fe826b2c4c56d84a5086e12745798cc5026a333436d924e826b10dc21c8cb70e8a1d0c18f87470946127401385f3144e28ac3f387ef0f8228a44f68cc1082a0e5c1d78f9909ca04d2579cb13094a00a45798b43057a20f259dcb3b14512d0e13184a5092e2bcc03b8c9b0d4a10dc21e85e90e6e10e423d8b42968b26bc4d5861d12ed2afe2528437005210e471b8e3d2bb2492c55f88ae9687269c4c281df138d2d064c187f513292cee51387f513d92ce64f28a010fea280a579d52915e52c4e3728adb16261d0c3a28a310fda28b259ac2cb12692cc64c781e3139d2ca65178a2d0fea27ba589c6e5094a125c58994d0963f28bc3f98a2c96270a743888b12963728c43f78a2c96331fc44ea4b1396261294014825f049d2c4e372849708761dd4588cf2f1c292c0e5008af78a3627e2496c94b0a4e2802491c43b087224dc293851b12463a44496496d8c3a24da0d1c1a3035625b256dcd9d15b616bc6a64ae1a67a20ca1d1c3a3049d0dd64e2837113ad0d9e1ba836706d626c21bac9a506ea27ca4d0c9a1134a0db44e249a186ce0d944d04adfa7e6236a56dcaf715b6) (ReplayFast.packedGroup 6 0x4d421b89ad01b23542117c4a5005255d411742d1943a19ec517422f977604d400e8027045e0b54168828f072e3c644c0872b01d50e5ea708a1c851f10dc216422f851e08bc5dd84a500520e5c30a86332bea092a319c43d08720c241a0861116c5185609a86f0872f3c641a28f2d077e0f5c215438795b61294014824b049e57d43608397068a0a7a147c1350596009c1d683a5003a3c7c51780e315b63b545a48a2d07ba1f9c518422f803a009c0df81c11e9a00742528029004e06cc0714139894a00a4aba4135851e2eec09a8387027208bc56d843d087618541c995e30bb63c4414f4615826a12940148261049d0a7e5f387ed0fe628da0d9c391049d04d61178135094a00a40d983390d7d06ce0d985db053e1904349838702722b6c252843d005210ec39241b3853e1b5c21e8439026a08bc5fd8615027206cc1078659094a10a403b8029003a008c013863304a20f5c212830b061a0d0c31e943b1e7a038a31ec437087211f2319c29f0dae04d41178bfb036610a403b863d086e0f64a0d829b06160c3410a8ceb003a008c056943a870f0a7c11781b30d2a1a44985879082730a7c03b84a500521d0c09c8695193618cc1274139853e08bc09c874300ee04d42528497003a009c35283871faa1cac39687eb25b603aa3f5c22f068a00a409a84a50d7e0a7c1c3822f0272129424b86a50dae128c24e83ab080e52b45b587eb0372161c7b347eb853e192c4944387853e08bc09c84a5092e1a9409a82610fd50a7e11784a5092e0a7c34e85db15860e1a3f5c345094a128c97294c108490e1e14f8b1f15b50a7e14f822f261606cc150c9ad03bf077c4e7429f845e04d42528029075a0a7c1a286be853f04d411783ad17f606cc107869b087a127421c8655053e18548c883d92692273c0f18a1c853f06cc107869b239a08bc1d68135094a125c21e801d093a009c1ee876f2692109418283431c664204074422f8fd609843f5863d054206cc147813515b610dc4d2829f136a27bc03b822f198a326caf189f3177a27c43f3838713e908be4d289ef094a00a4127822f104707844f547eb8fd610dc09a82a111de2692117c43d087618fc34885db13e227cc788822e8fef232c4f947eb85422b6c3f589f30fee478446547eb85421faa3fbc2a1036627143fb869b10451fde15089c5054206cc3fb882383c627aa3fbc2a115b610f421b869316521ca415e85e88f2353fc0ef81e113951c9648989e08c7b10dc09a8d50857b279415e8645165116d615e863c854304d415084371aa10af6320863f16710a8615e82a107d62b6c25284970b6a1a7431ecb290c8a27fa2dac2bd03662b6c15082d30c7e1fdc51081e321a6274a169c5d315b50af656d81b305460a841f5813505a616d415e83871651174e3fb88228b6b3b5478c9333003a009c07443878d821bba169cadb03660a94150801d004e0b4c3c88f1926663b5407442d38fde18f44d942a1854219e421b832318b2326a150c13515b610dc15082d3066f10dc6b142d3826a2b6c2528497087a10dc24e83f5194638cc21b85a31c310a8665083f5195506ce2e981b30e4e1d0c2528497087a10dc00e843b093a009c75290d31e8a0c1471984fb01d106ce16985d303660a84147867915b6129424b843d0872249449891ff1d061a8432a823d066e1fe450f8a2713be27442da832506ca1c941c3493195b60a8416989251262255c4ca864f1401255e3f7899d0c9e2812498c4a5092e1a8431e8a2c924b0b4c2e98adb0d222c6c2e9869b0542176c252843d005210ec489cf11049d0b4e16982a1130627bc45dc64f13c91fae34a89ee8c8f0d2475245d385a60a8456d86470ba62ca43278b388f2328d43f58a328c8f0b4c1508adb17ae263c325898483670b4c15081b313061294014824b04a22e343238695131d191e56d8bdd1c02263c36b922c8c671d0c2528497087a12743ba8e3329a906ce15084a5087a00a424e8aef04a22e340d987430c9a191c2e990bd0eea53520d9cb8d094a00a4128824b05a60a8456d86330366380491686d713dd06ce4f889f5036627ba319c2a1094a00a41258adb0c6618f451a8a2d0fd61a54519463d8fea1fbc51b8695146118ce5c684a50052094424e8e01245a1b5c367863d13fd174e25284970c9a191c34e42d3826a129401482d306821afc15082d30ba6098425284970d46190caf145d385a60d0409a84a5005233542128397075a093a2aac0b712690b4e169898f0d2a1a444bb898b261607944bd432380c232e2169cadb13360b4c3f9899485a70a8409a898f13360a3c33c84a5092e18cc31f8345131a1a944c585b50e3e174c45d89130eb60d141b183ab0726255c4be87690f221554a9e898685430a84169892512620fac191493195b62ca45c7898e924b0b4c150828f026a10dc70d8cc3198a2b6c64d8e2d07ea0c8e4c7834113dd0b4e1478135086e386c6618cc515b60b4c1918c9b0d2a38b44e083f513490c8e16983232bc62ef456d82a1124a266c4f9834910471fe4519432385a60a841918931051e04d421b8e1b0cf22b6c349882306920cec59d896d146627cc51089d30e3a0fd42da838692db0a84169869310460d2456d89258fee232e3f989f090470a841918931051e04d421b8e1b0cf22b6c4c68bd71306266c4c58f1907ea16d438f897b070f)))) (q (q (ReplayFast.packedGroup 6 0x185625280290c7d0d4e56d839b13e20e8c51a8b1f07ba1294014886110ee18544a98343036e06f4212897312d20d4c4ef863f8ef60e4cab7824a8c2b041c1cd89f1003a009c49b81bf01c50e8e56d87bf07460a7a2e9c2d5126d0f6625284a306320f5cafd43a395b60e8c1ec45b5939e28740f1898e87b31fa451743a3823e0f641ce8761073a3b9c326898521a6078c4e3439d873627bc1da89e487372b6c2e98bbf0736280c3228ad887372efc5178bbf0736192c501439b977e3c645018edf1792274a169c64b2665047e31f8bbc821b047c08641358c2a27ba06cc2d301b204d409f801d004e03ac48e80e285a7434c06c41398b6a375206cc0d915b604e43fb8adb0ba604e609c82d301b22b6c176873316ca19ec176873316ca16d2169c135027e036456d801d004e10e407580e326ea1fe428d89e8857b1cc421b843b09f504e609a80d915b604e44f841a18e661dd41ce87b4827304fc00e80270b6a1d143b7855500ee3f54398873301d504d616981a1027204d40af91e0826b04e415e81a1026a2b6c1cd83a30e663c842da439b894a00a41cd43a395b6174c15e4139857a2b6c1d185d307460af456d81390aab1fe4516413995b60af41d182d30b6a1d1409c8135087a10ec03b879d0ff227440f181e50aaa26bc16482648b6b1fe43f88a348aab1fe44ca43a3857a04d456d83a30e4e15542da887d0cb23cfc3f8899c8cb3191c4c746158fe228c22dac74305a610f421d879d060a3a922aac3a30e4e068416981390b860af409a8adb0aaa1c343da83b70f2115563a1843d08761e7443e81e316310e8e1d18a03076a28ba1d1cbbf057904e615e82d3026a2b6c1d1843d086e04e4a2887f9143d04e621e843b0e8615543f88a1d0272288a1d1c2bd15b60e8c51087f5143a287c1ecc9fb076b10dc21c864b08f50e8e56d8437026a10b406c85b4857b036409a8adb087a10dc1d185eb085a1cbc15e43a385a6068406c89eb07b219644f9855f13ce0ed44c18f2b07450ed606c89eb0cb227cc09a84371afe068430a83b7076a1e4230ac0d90cb227cc30a80d9026a2b6c39991e10f6a27c43b7867b8fda27d232cc0d915b6232c06c83d905a6068432c930d130519660af91e10c2b078c4e243b5876a0ec44f9867b13490e8e29089f085a7068416984a501b218541d189f28c2b036409a8adb086e185421689eb1c8a1e146bf4615886e2b6c09a8e3101b219642aa89eb0d6e260c0f181e10c291ade32889e48cb310dc56d81351c621e0406c8b291176036456d8135086e1e046bf8b410c660af44f546338cf6078c30ac9a5076227121cdc3b107350f6606c89ee85a72efc25282d303420e8e09a87b9076e00a41d142d387b20b4a208c7370bd50f661ec84110c2a0d2c7938a030c9628ba30ac4370876185439584fa8c2b00740138aa88aab10f421b86148823068409a843d086e155420886158e5217aa2aac4a500520e6c8f0441187b228844d881e513a50f660d08135094a00a43dc87270f661dd41db824e875b10dc6bf41a1834225641d690d312d1068600e802705ea038c1d689691daa4d3439489670c9a06821d6c0d912b61fe456d413980ee1e7443e40d982720eb406c813515b610dc3dc8e31145d04e609c815b01b224d41d68139003a009c0e080e322020ce417e43ad81b20eb425280292ae60f6409c841501b20074011849d004e038c0e08115036e02942aa43d9894a00a40d943ad874a0eac1d6839795b6007401380e301d6247458f4139894a00a41cb824b01b204e415f8934872f04e406c8b34858300a47e04139803a009c214813925b60e941c982c11f6610aa160c4a5005232ca09cc4a5005204e421583d9049504e6214833906861294014801d004e529412740d981b200740138611058257cc1a1833902724b6c071413981b20b04af98339068604d409c861108522b6c20889af072e26c43f389b307531b043764397803a009c30a42c181b204d409c861108520074011849d004e0b0405380ab07b610ac5a48339072e10444d783a9136218561d780e287531fcc56d4397894a00a41c982508583036409c861108522b6c32c92db074a0eb405c8614827303642528029068a57cc09c82cd049504e606c83452be6129401489fd0855036606c81390c961934160801d0046021c0e0808885830b0409c8345059a1d6c1c984a500520364128864b026a1bb414a80b712510b062528029072e04d406c81390c960b040148345094a506c12542c1882a10444d34139826a01dc31982c1027210541d48411886e55a21d4c4070822105409a8adb087a007421d8027135e1fb43f989b313621d143b783a90f3a1ecc39880ea858318cc09a8adb086e1afc49382c107b255a44d787ed0d6e1b044d946bf8c66129401483970d7d1ade3f687f313661adc4d846bf8c6604d456d843717f61afc9b186c12ad226bc3f689b28d7f18cc32cc4a5268918ce31982cd026a0992319c2cd026a2b6c3768393075a1294014829f0d82094230ac01d004e24dc49c87e7127608be07183431e85036606c822f0c230b342528029072f0b04125422f826a1bc406cc935087a10e411780d905962fec3088135086e0e5c51284a5005235f430a82b913fa3f3230acbc5169628743948980872f0b2c37840d9826a036416a86f081b31294014906d045e) (ReplayFast.packedGroup 6 0x1e9415e45e3887a10dc32285e28aab1fd41d7861b0aaa187c49a84a50052093c04384a500521e341db461f85de1dd4495461b865e1fa432c893083ff07fc30f861b144d1a4639786908cb30cbc043807d100e24da1d7c935075e021c0df8945053a10a441086590eca24ec64f4659810e24d40df83af128a0a7421488090fea0cbc5b0808700fa19624a2c935075e021c0df854d058a10a44108c9f2bd524ee182854d053a108a49ac32f003a009c49a892312721d0c071864d0f2a434a49cc32f124624de3fa8658926b0cbc0438437087224743fa82bc9263021c21b843908fe1ba4aae464f810e193c5794691887a10dc348492d810e10dc21c847b08fa01fc32a492b8e861c9c7ea48cb9342275c46589c2925310f421b9450876f0edc13249279b0e15ac68b4925803a009c489c92301c51fd6197843912261fd418983051b9e248c973863e9247021c490c43708722472489c32f010e10dc21c8913123b01f423e4913804e1d143b7864d003a03a243ec15923c11fde251849d0f9a16023c6c2b504a11d9618c830f193d0f6618783d885cf0d04afc82e68aab155440b8ada8ae7288c4ea81e3133915c62b7857112e915be2b9856f12e11cce4df852712891c86251849d0c2a1602326c43d08761cca15dc2bb0495144e38c83310f1a1cea0cdc7190662066c39d409f810e027c40282d5094a00a40db824e879b45d477693b8865f27fc03b887d065e0f3440087f707350cbe4f28a05065e0f36500892d087214844fb937515ed0cbe3f88adb100e280c197836306fa47844e3432f8fe22b6c4038a03079a248478e891b11721d94014801d0046009c39089f7065e47ec0d481ab12ba035c4a5432f865a0cbc4c2894b0c9a4b8a1e6d2f3079a15b42b7896f0a2627e243ec08712260b1448e83dd0ffe2d244ff807710fa2d9248ec913140a27fc4058adb0fda4c1c50042c5858a021a160c2bf05810b1615f82c49227280c0868913100a27fa162c2c5010d244e501810d0c2a2c0c40689fe8d231a4432085e28e670bb4399871491970de44d142bd8c2a0af435b45558aaa27ba45dc521141921f63988727084d186638d86190e75214e0608d7690430c3418c84228fef1c9c5b247f58e622d92150c20f087a10dc0f2872f0bd61a44150461d93a2078c50f461194621ab451241ff943e187450d40878c2200740118add01064ba40ff8611003a008c56e8083010e24d4491864b25c624aa3f5c437087218d423d47e9886e10e4371847a8fcf08f41a8897c8f3b265430c898a8e7310dc21d873909f51e467a783a28ee7129424b95608ec351dc761475b8756129424b86a3051d1c9651789cf06fa27ba1bac37515ad104621e8437082115de21e843b05da4f7a1bac57706e91c7e6b782551ab91c5e3a1874510211c365168a250c32287235fc0c11c7d18463088934884f2834291842712a51ade35b894f0a2a253235bc51d0a46281a33dc80d100a196630a863f8c7e14742938a148c7f254c28d894e8c2b128c21d849d0872142c2c3c50f0202161a289c43b087204042894611aa9a193c49443518ed20f0c1b58350865328cc1948a2087370e6c08689f2874704341d18a368ba710f421b87170e3e1c642f58a1e8ae315c450c457786fa0dac4e14531879e487a1ecc3dd07b1109e2908ad4884b030c56244078cd64aa21eac26325d90e061c08bc2879b1fa41ea43b5895a472a1d4c4df0aed0e762658b4e872f0f74a12410d8f0204321cad4752a350e1e2658fe2835b13048654079899206b2039c07300f10d4e265948e869712648be42cd89364582159c4af275d05060cf8140853f130c298422f8866462a0bcc25710a504de6408178821b04dc56d82b3163e043416a82cc821b08bc56d82b3163e0a7c09b810d094a00a4214834b070e457c127434b95b60acc166c7f3126d08be09b8adb05660a7c1ee8b1f021a007401382cd25b64d241174343a6ba0c82162c4a500520b06165824a856704dc08683a3068a0acc1da8a051e860b5449442b3826e0d1408683a30566109c1ee8a30856704dc1a2810d07461294014875d0df228c41ee95ef24aa2daa0f2c791131625ec0f28976826f0e7456d839b1195047e0b78d22821b0e6c086811f13de04dc1a589e50c963c9a09bc9ef129204dc29189e6826f0b4c4f2411f821a0e8c251843b093a10e408f8317061e0f741ed83d707b2101c4f189750b0e1cb428989d514320dc4ac9411f826e04341a284250566047c0868393026e0e8c252802904a209843b083a91409047e0868137023e0e8c2528029049e06dc30a89b313aa079451142b3826e04341a28425094a00a4159824f072a129401481b3072d0ace09b810d068a10941d59349072d04de1d18611146210240868345026e1dcc5b54137894a0b0415995d1074618445188415021a128c21b8029003a008c24e802708723804435915f02f63b2c7e0813705960b140de808313fe18e423f410d95b61fcc08641b787ae0ce41c88424821b0e8c1cd84a5005227c451a83dd021a0ce40db9349036610920dbc39b13e22b6c2e98b1e821b0e6c4f8810d036e174c1cb410d93a20e6c4f8810d07120d0a086c9d106a604344108952868725a40dbc1bf126d043656d8b1f073627c41d18a3507ba067c1a181b7037a10944b989690aa618544ef83cd0219)) (q (ReplayFast.packedGroup 6 0xa940cd839b03320b54197864f06c6077c01680d90fca128c0138a1f132a27c451989af0b9e236c109861d119e23541d8839911723c744b4813b13be0b041e183ca834b07fc17281a513290b9601680d90fca0b94196c9eb15be260a172c1f9005a03643f282a30662262c30c89030ea5066e16a832f0bde07fc152864f06c6077c01680d90fca0b94133832d135e26944d888e103350cb613383670d520b44457802d094a128c24b8437085e00a41288359073e34a460f85671af10b9619780870bde07fc15282d503be10dc21c83ff123a0b944d7852712850b96197864f010e01dc16782e5047a1cca172c363005a03643f284a500520cb41d8834d04a20e8c172898b132a266c4c187e70b9e3c2447f887a85cb0d8c33c861d05ca27cc31989ea87471d140438023004e067c05c81a3014234ba196c4010aa60cb41d181a91279154e4ca8527128110064f8852712910cb633c802d01b21f9419682e5143e28cc4b489df0b9e154c1e1888b26350b96196802d01b21f9419489051e3a10041e182e4865300b406c87e50652174c39d43ff85aa0eb6016881301b10d9e01684371aed0c8e01680d9086e38f43748e1685ab0cbc2f781ff054a193c04381df005a036421b82d5100a0b0c36e83671aa20c8c1f5802d086e1ab4156885d116a47ac6bb436793660e942b94323805a10dc6c042d1805a10dc21c91eb09ae12d471c42c3805a0364402808705aa0fac33c84a5086e127421c8e370dd638f470d86d5096a099c96c42a1933a0a8c4fa41df805a021c25284370052094c0ef828f05420aec168824b058655a2177c25b2b490aee01683ac854b24b419742a183be07fc129828f0bde00b406c843d086e10ec15082a50caa0bbc6638cc90f2e35bc129802d010e129421b802904aa0aec70e42ef84a61294014825706460bbc1274323810e094c252802905760d9a152c1df04a60a3c0ff82a1065e00b406c843700ee193c6bf87fd10161ba41918367054a208a1b3c02d01b210f421b843b19461e5c12d8d4e8647077c0ff802d01b21f944c58995133a260c38d833107921cec4828f1d04b6095c1ff41ff8bde0cbc38681ff0c9e1e72150c02d01b210f421b843b198a330c727879704b638b2147c02d01b2129424b84370cf21a9435083230db21b8c64f83671989077e129832f005a0364252849703be186c0ef828f005a03643d38793065e1a44129843b25fe54ac797830d26120a8230dc7e90d45077e32c828f0822077a147c28f0c3619666e8832e8c370cbc043898f0c922bca147c28f04a60cbc01680d9094a125c21b85510d46263c3248cc3198a327a308c02d01b21e9c21b8cab195a327a2a8c32f005a1fa406c428f84a60cbc01680d9051e1fa4213c61725fd0a3e30b828e834b0a8c4f841a3887610e40e08e91034624fc0d2894887b312d44869244873700b406c84370dd21b8472842c1805a036421b8de70dba37a20ccc02d01b210dc70d86dd1c3d04e60568dc8826b18444de410d8f2a3f52016c427005a04d40cc839b102a0f6404f82c10eaa125c25281390d3a1c5c21d843919b23f543e6850b0d6e10f409a802d0736027c16087550876066440a8f1107b2125c25281390d3a1c5c2518437093a13ec55892c5021a35ba189c7cd0a1e0c4c7ea442792460cba1ecc19902724f92160c19905810e8e0d381ab12b5066604f81990c960cba0ccc43708720cbc23d819905a50e4601891b286eb135c60e921483330cbc4918437003a10ec013837509f63b648808135005a0e6c37186e9094a00a41c8814d02b206621c8c135005a0e6c37186e92bd6021a1bac087026a00b41cd86e30dd2128c24b856702b657aa09cc09f027219041974139813e04e4160c135005a20641cd410d805a04d41ba409f886e10e423d832e805b027c016810d03670cbc491867a8293129421e83a52bed027e09a832f0292007401381b31226125c252813502920b0439a869d005a043404f880f07ba021c01482c520da00a41628087037e1294ab98087087221141b4c3911b9e18fa162c08705960eac13242c1826a0524016810d013e203c1ee8745010e128c24b8437087610e427d856702be06fc06b893b1faa1f34285863e813f052409a8087094a128c24b8437005210ec395834507b213ec2b3815f037e0b04211402d826a0b145198a2f026a052439583d9068a1d0c04384a300ee0b544068fd5074610ac3c8877b005a06fc04f83be858b04d421d84390a36285c748852712a9070621d84390afa142a0d9c4a3092e037e06f85670e7105262a88427058a0da41ee8087094a00a400e8027038221140a4861b036603aa30dc08703820b14252836907ba21140a480292ae5052600e802702920eac07545559e2209422a8c369026a021c25280290582200c0868a0f07ba021c5a485548a9f153c507855112d5153e2a9854f12bd15562918954875f021c252849705aa0b2c35143a7803a009c07483a71a550da6197808712420da4213439186163faa1b4c135003a009c0748743094a128c176872d1faa1dfc1c88368874f007401383a686d3007401394d685a710ec21c88bb141a109c28a8e9114290af64f6836913b504e6322832e826b021c21b801d004e10e419787f5075e0af456d8139026a192c169847f1e322ea215ec7f5065e021c31e807d0aaa) (q (ReplayFast.packedGroup 6 0x201c39380df0e42185435381390c721b2c08682ed061e0c446658cbf026a15c40f280a1056a0a6a086c023065e00b406c87fb0c2a1d0c04384370872043448e86b6827300b406c80230ff61854393874302721d7c35b8305021904e61978087086e01f424240df80461c9c30f8743065e00b406c85e30f26184434d864d1195008e49c802301be0cbc01680d90fd22062011c0df005a036401187a502721d1c0cc4139805a036401187ff01be1e94405808702720afc09a82a105aa327a09cc02d01b2008c3ff81391456037c3d387a5029206661508c9e829300b404384a3086e12743a48f95104233040dc856e8047037c197802d01b2021c2528497075e0524402869d033206cc0e08023034a2d8a011c149092e129406f802d01b2201434e819903660f743a283af087a007401180270872183496987cb06223f540cd81a303be021a0e0c149092e129406f802d01b2201434e819903660f743a283af010e128c21e84370872330c0e0860d0f963f540cd85611c86153c0efc1bf0eb60c9c1d341c181be00b406c8149100a06641ee83af0272021c21e843b145227340e0836307120dc4422896313b606fc788819b074d070609c8a27005a03643f280df029220140cc89cd22ce23f4431832b14521c6417b41b381be19e409c832f005a03643f2843d0876185c2ed862f1e22289c51489cd13b61da41b893f883330ce425284970d460e943b9414981be00b406c809f0dc6203a06fc32f01be1fac016843701be021c09c814913560b3c6a880df033200b40d980d8833304e4513819914521c6404380df029226ac167832f0c9e263401680d90fca27b415189b9075a08f436089db0dd60dac1e1861709664c5a0ccc08701be04e40a489ab059e289c197864f131a0cd401680d90fca1a443fe880b143628ac98c89051e3a06641db8962833327b41e4802d01b21f940d491f908060af4151823d13710526197864f131a19640f08a1a8277106440c40df865e10dc21c847b010e04e409d807f01be16d43178a2481bf1044197892d0e8e0bb4251849705a6043406f413983fe077c0cc832f094a125c21e843702720a3c35186410e6e17a209cc1c1005a036409c86e3005a2eea09cc1c103be066401680d9094a125c21e843b0d3a1cdc0a485770ec60a943b9833910223c4451789ef13ba0dac09c42a58332125c25281df0d3a05242bb876303820d8c1d2813983be04e401680d90fca28b4517851313dd052624b84a50d3a1cdc01680d9061a1c5c0a4877283bf0664176802d01b207fc3d38c9f061a4c220ccc1ff0332068c2f7802d01b2021c2528437093a1e943cf87a70aa20a8464f8b65249e3334a3a81df02690a8621b82e483bf06fc15f8820833300b406c843703fe07040cc86e31af906660d181df03fe0cbc00e80270332035c043802d01b210e440c83af037e0eac1b441ff82720aea0efc139005a10dc6bf832f005a036404384a5092e10dc00e802708720a3c351864108fe01f4afe873501d107060ff81df0bde0cbc0e0864f0d262d120e0c617065e021c2138b4b058e069603f823283472494197419b894a125c39887350d3904e61978437087204e497881390cf2077c01680d90fca28b44d68411139e066c5a5892919ba021c1b18725059609920cdc32f086e19242164199924603a209dc63d065d04e60cd8437065e10e423e802d054a10dc6a8832f010e01f401680d9033204ec33c8439000604e432f81a50346070415086b30f7e204a150c02d010e10dc21c88f1118a20fc41c88b5108e47ac71a8df71dea02b46e141c1805a04ec19b41a3865e193c0cc813b005a10dc011849d04ce1ab413782a103460b043c58dc10c7e070405542c193360a8c4f941a384ce00b406c84a5086e00a421d8023093a009c21c88130c7e07040d1850b0156342c6e282512aa238020d2c02d0cf6036209cc32f010e01f4160802d01b21b74327813b086e38bc72082d1116a22bc42e8e93027219ec0d24139886e10e40168e39010e211c74a81391bf50b06152832f0c9e021c09d81ff0cf2077c2f7802d086e10e471b8e2d1c360b0c71e847f0dd6000c35484d7034a22bc9208e9307e63a546fc80ad1b8d0a96197808703fe00b421b8439054a0b3c55f847e833307fc0ef878103320a740cd832310f20e6a152c1df0bde00b406c80870dd226b41638654833304ec0ff85ef005a03642528437093a0a940cc8cab1c5a38bc36e86cb0fa22d946b587a11ace163c7154199854a1e0409d81ff0cf2077c2f7832f005a03643f284390582066c32787fd101606640d280032b3e135c1f883ed116222d47a3885d0d021a14155866311b6233446988fb123e18643e28a34858300b406c84a5086e127471e8cbb1c821b7436587cb0d9e26b43ff823d0c9a549c4f742a58f02077c016843710f235da0cdc5ef0549043601680d9086e10ec398810d09f504ee0ff813b03360b02172cb1705a50b5601684a5086e12749278ccc858300b406c836303be1f9451689ad076633744e7419b805a03643d484a3087a10dc21d849d00ee1e5c65d8f95197a163c660413b83fe17bc197802d01b21f94152864f05aa066c1cd8199034a04ec19681ff065e193c33c81df06620ca447d88cd10ee0b044cd89770fce25e2160c8db144226dc4d48351047a276209dc5ef03fe) (ReplayFast.packedGroup 6 0x74015426b85a609ac1f6c01d0ce6545425591ef065d09ae6a58d3904d60fb4ab18d4687db08dc672826b1a72095c6a582d308f247ac4588f47223e170c4839514864f0d54148824c84d7352413582d3095a0c9c75c85ad1a990ede00e82611d72199c2698ebd052a4b74244932506b60764aa487150daa14fc0a4437b974201fc5364327846e3394169910b04d6199c25683231a1616546a2954506d20c9a191c01d0cce013c2698ebd052a2e6c83b8fa52a921b3c36a86d907d20b962bc814884d709ac69c8d4b046e3394169910b1a8e3acc68585f3095a00dc10b866d04c2313c30982e504623a741858349064611542298ae51812170c6e7851f154d0c8e03f887f153a28f46e7852515210b968858d471a9617cc2568b8114ae2dd4377807d0f4e2b1c35285c3089a50bc5bd88d70a325172135cd3b046e3394169910b1a8e352c69c83b723d6007410b84b50be63acc6858c3f188622c445a88af109a217440f889b05620aac3138623206e117488483ed07e2099c135874d0b8a002c000804b09fe351443a937f03ce3ea437a8163031a0dec6a186650022348a169c2d3046e339469e8679096a00cc1728d3d082248646a586792a6a342c36f8322884f48646a544119a7a47d469c440391ee384a1e1c401065d0afe00e86d70cce12bc75e82bf1dde1bec2ff8ae70b810b4e69e9515078608dc6728d49015e342c12f82d288030074a9c42d3803a00cc25784b50802352ca9c909505a63512200c03326d6351c372939122950ffe33384b511ea4db445785c3213a4bba1e5c01d1f520cba1e1d515003a34e46a4832f1f5254e46858b5f1a950ede12a8d388763230422043af8dc23b2a1d6c7d90da90eae37094a8874f23d42e58ff0874738540199390873f096c88f439b91d2454a009c013091e41aa1c4ce97180906b633981ac86d71b740d643698cce1b640d64367896a0d46019936c869b09bc12a821716990cdeadb824e8577172c10b82ba866b00cc87443318dc642ba175c28b09a602a46fe802124c619cc12880570dbe39f47de949d05be1dec0c68ef12be10b2e3368b70846f34fc8da82371a8d0b0e70095ba846f0b0c17582370d520a746218c3f057a342a11bc32f003a34fc16582eb046e16846a184ab09a63f4a197c5951a890c8e69e83231d8508de02184b51a7a3b0c2e8823685db096c69d42eb805e34fc031832f05da02d468582eb1a9647ac45788b311363d2c7fb8fe71fde13d43208a9285d7352c8f58c43187e0bac6a1432f859653dc6a54329808614dc441832920f10cb600e82a1222a3802194c16309fa025c799921686271d1ca4042e988be3b0a165cd4905960b0c69f82e9096a351c68591171d4e209c6a5889b0cce1b6c90b92ef099e14046a242e985960b0c69f95d505d10bdea69954929e90ba66a38d4b222e534c41385ef289d0b2e6a48c4105860ba417b83130dca342c871802f1a7e34f416585c3088a0c8e5ce94691a890b2e00e866705d242bc6a6859b05950c4e33386e509a6534c92785ff057d0bde1618d3f05da018c05a8d0b04be1b94017937105ee170c2ee831285d30ba46a483231a8e4b0c685432386520c8c16143299a7e42246a542edabae0b0a174cd4905d20b0c3728d3f05da199c1918d0b06520caea398d42865306b4193cd430b4e3532191cd4328e6169c9d08d4c85db0b0c69f806305da02d4685825f0dca00bc9b882f70b860c4e2228d3c85ef00bc95c8a6b03c22a62176c2c32baa168470842eb811e00bc25a8433116222bc749889b1d2a45cc9a89217257209c4355827301ea0864452913f10da14bcac842e9a0fa0b0a172cd491f2e351a16ad13b0ce90b4e2e1946908890b0e1618d3885a314dc83c4237846e223c44d851d242d0b2ea9c8d44858f0954162c3f505610b0e99b8d3e8583422c80f911681bf007425690951e160a2c26994d31d7a3ab43b88f1722b20c6c18483150a8a037a15fc01d0cce134c257924321790af601e84bb005e156a15dc685000a0df415842b58b86404a152c79321610a8e0578cfd19fd0a862678fbc851f0074062951c84eb053479a420b8cda0942102c0ad2bbd080617482eb103507fe10086311e2d079600e8bd283c741947b841dfa63a12b486a41c1a03e3b0a0d9c3b31825069600e915f2a7221aa0d1c33b231d066e00e8205041600aa0ccc7fb159d052600e8dd32b3a1f7a09cc4ab09a22ada09ac4b519bd0436219852d2031037e0cb8674813f007c04f40d980a6083206bd2051031027e8f6900280532db48d791e901ea00a2043c3d304e900b610a95e480530f447fe402784a20e641254023a1e2092a00ec02700460cbc01680d9013e191432587550052021c06b801d1426147428a895101ba282a06bc027005a10dc21c82ed196a32fc2808138810f00a40118743005a03643fb810d1fa900a60118743005a036421d84390a160c4c30a402780460cbc0438437087201fc3288480803b00b406c80230e861d54014801d065e191424b84a501be1a7404384a3087a10dc21d849d004e079409c813509f6035c07192c5058a099440a82b50aa904e64e48a1103c6262209acb310a2a282206bc0df0946125c21b843b09f6035c2b3410d80460cbc17683050dfe01dc3af86a70c8a16d206fc023065e00b406c8087094a10dc24e87fb1012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47d424b87271a3e3484200859b1a311d9620391f5006612d45af84d706ce4cdc45985c31e96125c3b2825304aa1dd4674861507851dd622d8573096a48543ba84e70f1a43f43bd815d295d1e3630a8d0e8ecb101c8fa8b5f092e12d426b88b31e961d943c683c38b420f0a3c6d33716be338467a84b50066485427383670b861c9c2518cfb0eff166c6794765880e116c2b9876500662d7c3bac4b5242a3e1487e84eb0ee716546cf4765880e47d45af8497096a00cc90a84e706ce170c22d85730eca346c30a8d6d0ee61dd46da47738f4a49a23b2c4b50066485427383670b862d7c39387650ee643f43ba86150ef716546b54775896a135c45a885d07ea0ac410790d68ee72d7c25a8033242a139c25794cd0ed3165468c47659a4243f42ca8dae8e4f1b8c9d2449781823472203c45b080e125c39385728e6b41fc0344727a6ee165431cd55b1ab1178eaad8134892f3544203c49708b615cc20386391b021c9c2f187350b2a13f47b48d7a8e4f116c688956b2a4518e6203845b0ae6125c31c87690e4e1ce239dc5951b511ce62ca955b1b511c9e22d85730e722d7c3b287270e751ce60218ea90e6a2cfc2ca85ad104e13f444d87751ed21ce43b98dae8eeb347469087738bba19b419847698956116c33c8257266e47ac45888af1e8e3a4c88f93f51dea170c3c087692466326463f8c7b0dd6346c09c931f015a36a43b8c501152d1da62558c2b185a33842ca8cf30a6e04e42b046399b664cdc31c4407880e1d6e2d08d78880f116c2b98497096a16846d28c6d18e236843ad8da3221612b42ee8cf11d522cfc2ca85ad104e345c6cf8da71136134433686e3080e49bc208952d0bde14fc3cf94028eb731c46368257266e47ac67888b1115e00dc23c8f471d26447c77a85c31a2e48cc02780ad092a1d6a3b2cce1221634723add54311591cce148818104091c9e01b804f08f202b44838ca91515125e393845b0ae6125c68887330bc733ac87e85718b2a35ea24bc4971a1a134c2d08d57095616542f18d58892f116c2b984971a3616846d085951b523da487e84fd0e6a33d224bc45b0ae615c487c875b09561d8c2ca87651ed2113c29b9433092e50fc02b8dcf1e1e143a3b2d33719e51d8e33c8061057d1d6e22d85730ae243e499b92ba8eab16b469045718b42345c25585950ae2346239ac4b51d5241fc90b47278e6a1c9c6be85952b6236a23a9c15b26cd1d16267853707b11cd639a87271bba12d42ca84d71af64cac4574743880235ea39ac73519ce312c62386a905791cd639a873319d51cd639a87268e77438c67b47398d9236aa39ad3370ce61654aa28cf28a8f199c4c941dd8a8e0772393c45b0e4e012404984b50b4235e46d08c6d18e219cc2ca8d9f099e135c45b88af04ce226c49385ef0daa1f5c48684990a7e40549194733a66e3542393c45b0e4e15cc02484b519e233d426b88af1d26226c8b9856b02c617bc3998ce3217633cc47585a719f51cce77c872d8b2a33ca393d33726ed0d7e82e8ea883bb0d7c09e41db9f2a3fa200ac01503b607748d5472580ea4bd2390d3c710651c6e35287a70ddd1c660e7856e8e1b3ab484a41e9869e07a237fc07f17011bd637491bc85d300c417446c58f4a573c8ae46c1843e1ade8f3938e8d670a04add8e010d991ab6216925e8cef172433b46ab899e0a8c2ad87b70bfe45aa353d0fb045a435a34dc54108211a4621483f714ed1a36268950c8cf71b84745467789d61102332cda91b56442c6794659863e0c640c98f988ca3134c22f464f880236a2326d5c90951192e26984ab0bc50afe26982be8c8b024c32284d32a6a0afe33386d7249e0afa322ccf719c230b415f463f880233da31ecfad19c518e66ee8cf88c673d4c21b46319f5a349230fcfad1a691876257912319cd186e2ce8d188c3314f421b46158cda0984a5a46118cce42b22f1c53708bd15c6339843a87ef15c46b083f71a9d174e29b84d1082107863c281e1290504f68b98e9502c6099c432813c8287050c82445cf803246522e2c8b31e96010c0189033116222bc448889b088a4014230455b899e10f42ad45b584c2265a2bbc5a11b4115ce2d781348ae30fccac343b78bc20eda2b7c2950495156e267924f1d6a10422aac2610d310fb604891a28787355c7558cf08547133c21c4135826a34fa0fcc6e7236207e4135c44d171108de29b81e483f312b437381311ee104d61358555046e0a8c35480af053a310c61f8d471a1601241e18d4911ea172c45b8595026a22d46a285ef03f2207c26783af1a9a00a43a7821b0c510f0e1e1951485a7097ca9f42a3815e352c6a395a71a1508de16983ed05a6155423c910b006e09ac11b82a3188231146a58d0b1a9201248f588b71162099c7a385a11a8612ac48384530b86177c2eb84ed223e1c547b9825305da0d6c1264555846e33922a9c4cf08bd154621e85488a9f42141db401d803a2b4a2a2c01d1f19145600e868c8a27007491a44ff803a3762259c01d12fd040e00e810283f700740fd40cf803a033a254c01d1d79119e00e8466894b007475744a3803a3ea2039c01d00e5127600e90e4892f0074362448f803a4502240c01d24f5117e00e8fb888bb00747bd443d803a1dc221dc01d23dd080e00e82028873007433b4437803a3afa217c01d1eb1104600e84a88057) (ReplayFast.packedGroup 6 0x36e14095bb0ab656f2033c0b100cd01ce1f48b92802b00542bb80db002a01cc22d857301c212d40798db32342346c19480d881e714dcaad815b1afa48642d68db126ce36d206dc0150e75019e8138e3b241e0a5c26981770042224a00ac0e108b615cc039801500ce036c372843f00c612d422d847d0b8a23d206dc0db024a0ba4a0b40dba7c612d406d82e91b6e0ca4a1540db81b616b40798d2081b71ba421094a91a3e056c05891c680cf019c06d807301c20a7407a41e1899e427a06dc01501c2116c2b9806701b60496a488f8481b7036c255812482e314dc05891a12702134422790df050e53b2092c5372922154c68f40db83ea3442033c073005e010c25a91eb115e22cc44d8f4b237e485a00ac5951eee116c2b9807300ce00542ca80e1053a036c1748dab1b5a1b7c38885ad1b5e056c36240dba43236ac06d8f76802b00542ca80e118ea31cc0338073053a0af207ac08f005e010c21991db11ea1cfc45782010579005607083d900ce023c039802f0086116c2b9819f096a10cc2ca8dab18e631d49de91eb116e4a4445888af04e609c410c8e93113645cc90b80f5060609e40b881250029019e22d857301c2019c0f08f8507e216841e443f1894219920f0c06701c2116c2b9876907e216540f043f181c20a7422d85730e2219942ca8c770b5a0fc2332d2192825019e070806707b3165483e8d7a87930a743888c71217e36920fac29d0e2207d2033c067282507d662c90bf1b01078614e871103c1019e03380e1053a116c2b987110ed216540f0cc77217e36b2079c29d0e2236ec64790be80cf01cc017804308b615cc0cf80e1053a12d421991eb23b64ae445a88af1166083c462889b1e96485c03380f307b207843f286e908421da4058893305be29f4100826703ea0f2480041e1a3d622c47a3802f257216546cf8daf03c252321ecc07323d622cc7a588af113600bc22d857301c20f642ca8ff71af6346405884f515250f662ca8d7b1fde19047f343678dbe324c804946c80e7116c2b9807306ce16546d4857724b236c429b84b52706139c7ee436780e603841ec925919ee0a741b392ba8c3b3aec803436786ce170c30e44a18dca029e12f80a687b3116c2b980e124b216841ec8da30dca02cc115825f237a0f8e2d68da687b308ac01984b507b2485206dc6e5095e036a1ecc4e71ff1036ea5f836680e7038403980db015e33ac67b907d19e9036e06d8d7d0aee116c39c857281b701cc07080db01c2116c2b983d90e7a1d6a1ecc0e108b615cc03980b304560a7438883d907c611e474f910b011a014c64185ad023640246dc827d29350f8e29b8d7f03ca1dea1ecc0b3053a1c4422d83d908f200dc2558665011a114c280937515090f666bf8c590dca42e412f85f90502135206dd39b19d501ce070845b0ae601cc05880af04fe4e04396407381b635f467a8d1b0aee12ac2ca8da90a6e116c2b98c7f0cf203841ec85530b2a36a40248c7f1b6647ac45b88af04ce3a4c44d9173192a15ac0b184fd0bde161403980d98b5a36d2039d0550faa01cc04081d501b10f662558037053a1c4481e845303c60c5c0c2827d1b9e3b8c1f1858481b7116c2b980e10eea33ac670859519e6168467884ab0a6e154c29b804919f247ac45b83d9116222bc13384a11e8e3a4c44d9173192a15ac0b184fd0b0a036c67d915f049a094c12e949881b717bc2558c2d053a1c44374842101b630bc674825b223e4fd42e18781221a4cea3bac45b0ae603843ba84791a2255ac45b8267209e1dee2d68d828eeb116c2b9947f01c11d960ad8531201500460b180108ec707fc34f464589a2088c11482d48c6748c485f40a78162089ca7a827f00420b7405380a3082a4dcc0bb90fe8bf318cc8a5440789ea49da109c5dd0dca0a743888421274a0cc4a3a91c081c3116c20382130ae617e49bb8d0d0aaa12bc25a845b11ea4e0c45784e711363254a6680e08bf3101c109845b0ae623d42e38c3719cd171e87e94368aab49646ae43ff8b8640ea1fccc7707e336bc1e1c15b22b909b6168888302b6538c0bf850e84271d9420391f5284e23d44598f4b04260f0c67b8cf519f21b5c203845b087e1d8c05b92fc842719142bb84070426094c3ba864500661d9422d85730ef63e14a1686d707fd084e3ba8645080e23d4457889b1d2622d442e88b1109a00cc1b385c70b861d94219878d011e012474a91730ad63254100826704d209b439f80f50bf2235443a821305620fe41f8832503ce073c3c8855521de35b23c8d0ef1ae515562aa85a11ad11e36322876508b615cc7c2877b815a43f402790f71b5a163c6d247758c8a101c1b3843f0b4257b2322c40706ce170c47a88af0eca47d4322825304aa1dd4257877b0cce424ca5a8d6c8ef718546b8477584a6226c7498db70e3e125c0248e9522e63254133816309fa403c7fd8d33217636aa322c40711ea22bc44d8e93116a217425a8033242a139c1b385c70b861d948fa845b0ae610cc322808f00923a548b9856b192a0804134826d0e7e17e407a88d510ea084c15883f907e21dd43bd93a524ee1b646b8477b8c2a35ca3bacd6f24ee36e2322c4070eca509c22d85730c8a36cc87c8d1a8c8b47d4030845b0eea191402790fd015a36b4280803502b60454a7192d10a162a5a3bac3670b8612d4019921509ce)) (q (ReplayFast.packedGroup 6 0xa541308eb90c2a4b7462784811e2e1b52066c0151aaa05ac25784a5002a36540668015172a3502066c01502a214f49b38d9d00921ebc6b38255019a365c10b82c50d92226c42b40cd802a12bc63481510a7a4d9ca9d86670dae3d7c451883922e63a540ee813d02c6099c0d287bd0d9a03342ff87151e5e1eac34e416b802a34b42e384011b29047e0b5811e8b8f01242e3467f8dae127c92886d7095e199c22f86cf1ea6453233dcddb0e9e377a070c037022a056ca7184f51fce142c070466b82ee09d2334c66721d518fe062814d21e518e60c288e681e703cc68a45c7a4b642ea2b7c0151b2512262d18d9c876f05bc6ca43698092005474992ef224a133c6ca40df86d219e406f41f98e9e302c54f807f170502ae47984d30d9e54dc05593fb03f10e9e26f8410818f031c062854886f752242084369802a364c2d18d9d06d218c21a5cf5f1b290bde25695b31d5a0a8c29f940281bf037c2b742c18b9a087462a40ffa2b6104206fc0df002a366206fc0df08b60bdc07f4209876e359a0a1c143074e340a07fc66709a6005422d8c691aaa31946cb821706960dec6bb84ad21be0b04677901300863f0c01785c30d26456c1048829109a03fc0f58e01039e0a54105437b802a365c10b8d930b9a171c8c2908b19de003c0e7888f006a013c0158e8f21f24f740628d4102c64ed21a5c0151b2e085c333845b091235dc256834b19de404c0218fc3005e170c414884d0e3207aa1a5c66709a6437c00a8d9318ca31a41bd834b0c6316346ca437b802a36746cb8035210a1d64318874f06f6435a318cd930c2316946a044899b2e085c38c9184876f0fdca068dee874f050c10b8d00869f0dc452742c1895a116c130832281ff12b46328c69076d037e07f856f04a6005422d80df015e00546bb8d97058233ba07fc01501fe345400a8d99002a116c1d38d5481ff15bc00a80ff0d7d050e10a821d1c4503fe3338253002a35546bb8d971b26095401985cd1ace11142e382950912223c677927d069e3a3c87c93dd1a5a050c6a040df85e63664a6980ff0e8e037a2b7c0151a290e9e333825318d2319412a8d670ade006c1d345f78062460c22245c78062417c243426d822a09b22e2c47b2715156e74992ef22e6127c829455582c618c22a9c0c50055153e2579360894313dc89e445189ea3e748d3920a87e3120c05e8a8a850b4f4c210947505a2220c9f4817f0eae0a149be86050cf50f6625786d90c2109ae335869a83f3066c969404d89be142a014c48314a5005600a91b50b4200a2025c0210add00a6014804b19e201340fc8cf90b2a100467941f9802a3acc2ca8ce719e614dc0f2806f8b5a33ea026c04b005233c433c8ce1009a18fc396404d8096116c00a8617090600a467884af185a19e40308cf90be64dac2ca8ceb19e6134429b90df0cd2470430684510d0e301a025c029009601bc02685951b4a367c1b483e280df00549ec867900c2005430b845b03f204940fc845b00de15cc2ca83d90cf20184059826b0b5a01346dd426b8dce1e948d88a8b2b9e09aa1ecc049002a478c6d6406f8b2a16b403741f988b616540fc87430ae6165411b8401079316b46d7423780ea3bea0fcc01508b607e42b98595002a08dcaad8dac846f3acc31c41f99aa23acc6c0406f9af608dc6c1404b805201bc0578d17005202bc33c8061002a185c22d93d91a2204940578c3b0cf2018400a861708b6012c2f985951a3207e43aa406f802a116c9ec806f0ae50e9e256866704c2153a194c5c32bc10ba630a8d6a80df0ba419486670cf2018422d804f09a643f40568fab2a860a5c8a283a7006e437c2ca8d9f18ee14ec29c90fb023645640418c99068201bc0e643a7802a185c22d847b216e35ea194c2e91a2e16542008d1885d300549ec82e90b8e3432174c01511ea22d440f821705d243f42b885951b5a367c822942e85d3345c68885952ab6346210dc74b102500a62d080288287058c0a1404b99f202bc68f4029809600a467b821b1b450a1e44182d102c613f4abd9172843702bc68e821b1b6e16543a28daa843702bc68e804d8092478c00a4029853a005422d88f50b9622d4457881f11360134043802919e231ac63780af1a2e086c4934029802a172c47a88b5103e021c14388af1136496414e82e90b2a46bc2b587410bee00a463995b118a50ba600a92590c2e116c1748f5d19d50ba692c80af1a2219ccaa280af0ed10a1e00a88f5115e226c14e8cf9190a32240578d1f0ad6086e2fb8028810f086c3a88628809b23d445a881f118a22c47a388af0b9612d42f985950cbe478c88f94832af23ffc35781ef04b61d3c3a6876b07a62ffc3e3404b802a0a1c2aa8d5d1aae311c6258d510096357c3399545286d012e2e588f5115e226c45a881f118a12d42f992af0cbe478ca1795790d5e0134025821b010d0a1e00a82871b4600549ec82871afe0ba4339954528250ba600a821727b2185c22d86eb05d2018467b8c831b6e35fc75985f3095600dc68e85951b56134429b81391f92114c30686ff15350ba600a8287842e23d42e58257074e22c445a8f47109a217440f82bb0cfe001415886290cc61c74192874f0f1d07d60598764824b12bc33386db0502097c70a93251e1654fc397954903b2036a07ad32104864dfa079c177244503862f085d92231) (ReplayFast.packedGroup 6 0x1406d90fd0802545206dc00521f20cba06ccd970e9e3672002c3050802036c68a80d9060a0b6c06d920d1b2e00142578d950b3e3ae46ce4005800a036406d830505b62ae40ca920d064602e46b38d2d1aaa059410b825507e6290c52282e7148d0c8e06c83050627132c169c2d309490c1606d8d930b4a0b6a16ec5931b290b6e0028d4101b70b6c06c80db09960014247861b1a150b6e06d840105b60364906800505ba53c4a6c82da85bb12ec7a88d4685b7036c20080d901b60b6c182950285b7036406d8005060a34f206dc5af01b50b1601a855283bb16847a88e0e81b70014a8a40d9881600142b9405d90ba0b12002c0d9076a483402a80db00ba00149bc85e91b3a04ae2cb8d94800b0ed402e80d9241a132c06d8d67025619146bb8d971aaa367401985cd04aa085c3a7862911b221344488005088e0bd42738115289504ae1da832300bb017406c83b5241a04ac0ee82db1b2e35546c98d9d0b9a085c275874f152a110216dc2dd00b907760ee82a18c62364a095c0d901b635da02ec0d91ace0ed4906805501b60a84095829d0e22132c33386db249e02cc140825f2b763ef476584a5218e0b6c1898e010c1605ec012822102360172150c0d91ace0ed4906805501b6121c095cd971aaa364c6bb80330b9a085c12a84eb088a3adc8c2888f112a00d400781cf1d1e3b142a98d2d028a14bc913812a81b3036415083b5241a132c06d8d1b1a2217348458897103e18143228d0d1a42085c81045e98f6205749bc8ab907b21b6420c9265102a20642f485ed0fa62bac98a81c681b30ed426582a10c8a483406d861129b20362322c075086d18462ca87428c0b0ed4150832388022ae490684cb094a1b6c1ec87a508420c8c40c830b0e521d7a191c0b30db60f643d28421064620640ce87290bda41522c2c26703d115be6bc855b8b1e35ea150c2a101b60ed490684cb0ab615bc1618f848adf35e42d18d828ab7199c36c875b0ab63ddc3e886cb0bde00cc1618d1b1a1a17349e5455b896e163c25ecf511b410b0ea6c857685430b741da84bd0db6156c7bb82a104be0b0a2adc4cb0cce1b6c92780b30cf20184140825f1f8256ec7de82db0626121c01281d510d6088408d817b00b912f6265856d090e129636d825f2b7621ac7de44878166121a16ec0b3082a0b72243c42105bb1b6c140825f05b90ed620583b5019a10ee2ca84011b11102e0668d8481bf344c6ba94d91b15036e06d80df060b4184a8540df81b603341828ccf19a2037a182c67900c2318406f40dba216036c1da8475073a102c08a8305046255b220ecf07083755b4118830b0a19102e256932308ea015481484cb08d2136c1ce803722160454ab6823106162ab428643b5819a36141b4c0cd06bb16846c340db85e602cc01b910b2156036a1a5c58f1b11036e36d84ad0cce0a0412f8fc1210a3c2c16e954903b2036c3ff86cc86470a243e9840b2b690c4e144840905b90afe10b8cf483ff1bdc38141e5822a3f9c27a815b2a8e068c07341dd8db21e9c8dd412584ce416c2c240e18f021e249298d9c81bf556c07040cd819a0a7438886db002a199c09293a704c6037c63481ff1a2a0a2c26994d3232218140f28015019a04940ff8d1508b607720ffc01503fe350406686670db604949d380df04c60ed46bb80330626364a0ffc0cd0cce1b6c09293a7002a037c13183b51aee364c14e8711299e121c6778d1503fe0c8c7b641ff802a199c06686db053a1c4409293a701be121c68a8263076a364c6bb94cf19de07fc696855b1ed907fe00a8667019a1b6c14e8711024a4e9c06f848706be34520f2c7d90c8a103c16a41dd8db6134c145919104c6089c15f94a110d5049606681dd024a037c83e801501be033414e871103fe079468a41ff802a037c6c98d7703fe350401980cd0db6199c189c4eb06d248fa0ffc0151aee00cc066829d0e221b6c33384871a2a13ac221888f11360c8c1a541e583ca063412f94a683cb1b6c140825f218e0c4cadd802103aa231c5cd886b1f4608a420e4125819a0a74388845b024a005425781dd0a7a12a468a80490cce10ec6ca81e5121635020f2c0cd053a1c4422d853d02a24d9c94684af0db6199c140825f2296431c4b08f0b0bb617540ea835d01b61d1c0ff832108360b620eec0cd08b607940ee80de890f134c92790be8647033436d8668811b046c04641dd8db60a0412f86b32b7638047de8b2303ba52c20f2c0cd053a1c4422d8125019a116c25786db0cce38549cb82810cfe097c2ed85d503ca0c8c785435f802a171c6ca4323ab76036c14081ddab9a07fc16c40f3828a34b2066c0f3019a037c36b856f002a199c6348d5519de31940218fc31052209c448889b20964ca46bb8d95095a1774a96932d09f216d4355404b8cce43dc130804a81e7033406f910b0dae15bc00a8d77006607742758443111e184400a86670ab603ca0eec01503ba184215fc4d30cce0a5446382610d9e4b748f8876283bb005469680df221635dc0198c6518d21b5c33386a71a2a13ac2e384431b2a43ac44740cd802a03346aa413d80860d7a066c0cd027a12bc00a86671a2a33bc632802f057e10ec6cb8d95090e12f4413889b24de06962f7816b89a6199c14a86d50d9e1b640d2848107d2240209ec0cd002a116c68a8c65057e134c25786670646))) (q (q (ReplayFast.packedGroup 6 0x4c2c5e8459199de36540028d9b0f8235dc25787e51b2e15142e6821d18422e14a2d8c0e874700147b184af175a0e8c2c8453182c605bc30f42e1816608ac0ad853105c116462cd8d7a8aa7097c2fc4545ab721f6c79495588a771f943d893a702ba098c20a93b12b72434c611451f8fca3d921b9c59b1eed0dbe119814314b10db61b68b0d17220dbc5cb436d86da0e141b98bc686db2c9c1b68b1c89c7138c3fc87f11849138e5fb87ed17e513665f48c0b0fde303a25fca9f0fda2a8a254d3ab28a50b9624f82e4890f127cac44403897e42d2175d23105d50cde9ca840280cf4094033431d894e0cda188c3110639120629f912e888f1b84a3140cb8a7e032a220c4af1c6510ee2558ab6881700cc75b440382be48aa200c0052abd0f6600290dc87030c542de4379aa5215121b4c4731e750d96a9485b4869f11345c54323811e1c1a18ec31b0639032e065913286271bec38487b685ef138c2a442e9837e159a02ec05d05d20bdca738e04860b132c02a82dd073a046c044405d80ba399c70542f78b3e164470142e98b6623dc2cd8e0c85cf15746b341b9949a0d3c52e404b8372012a0b5c16b17b22f341b88bf4819b0e7406642dd8e923a22169cacd176a147c5d541b983720db453841b994de0de4539416baa422f541b28be481e703cc6b3414987d20f9436840f381e6364a06dcb15161e49b458440d181b603441c08bcf06da2f6a06dc3eb184e0342066d37d224e40a202ece75080500b62268b7680471eb438a4005805a03346c2802d0cce132c01186d70c064ab44348c65090200b40028cef00ba345401e80232b1e35dc6c980db1aaa0386825901f1f85036ea3080228097012c530405da05e008a025ca6306ca2992011c02d0046012c6328c691aee01743d8950b04c23f5a02ec04b099600b46b3805d04aa0b4c6aa405d805a001467780db1b2e087402580231aee00b468a8d67157234b4634800519de31942238d550802365464883d9106e01746ce40db805a012c0118d7718d23194257864c8097008c016800501b6050c1198d77095a038402580b71d720364191404b800a036c119802d0286008c6bb80e10096364c0a486d90911052605e84ad052a3ae4ad0814881c300b46aa8d6704aa12b40028cef005e31a46c98c6502d6345405b8a4901c234b49668d9505463ab47f084f9208e182417b40e18cce132c86f84ad18d2319407f80e114b21a5452e416b805a359c2568d9300b605ac69681451736560c0168d671aaa001405e81b903622bfc58083f50db23672160c00b1f8507a60ac921a8293132c7d79191030205220b5c00509960a54096c05b2402431405e40db804600b46bb84cb0cce1b6c927816b025a12b414e871101b505ae011802d1aee00146778d971b2a05ac68a84c5043a00bc0f492cb1a5907a625684cb0cce1b6c927829d0e2211020b5c4ad0996199c36d829d0e22016c1458e8523220fa4182412d853a1c44173412780b638ea011c4cb005a001409382d30466132c6778d97157234b41698d55043a00cc21f812d04a60954a9f8d671b3a123c6ca8023259a3452011c66725d618543d8805b02d60a540258023173504b61608cee824f00cc016800519de364c6cb85cd09b2087444788991d1e20bc09390a71a2a016c14a90f71d0a568405e816302ee31542fb8deb1a5a094c00481e90259049e016800519de365c26c888f1d1e08742e68d930066049c5648d14824f016c1458e3b1d0a35040b185f70012049c696818d05b900b600280cd005a33b4002802d06d2132c247872c85c702f416d42d388020b4a016c369019a00b421d42c78b2a36220d2cd890b363642016c3690cf2018433384cb090e069425b8369157200bc2578005058e0c4c174802d05c6433c29d8539081630ec9658c3c881719e403095c685d30694174836887b30f642f085d91f3a542a171cd11259634a2011c6bb017a008c0dc872905c50c4e1b493ab0cf2018425784a90a7614e4ae3800506d20694163867900c2102c01682330626151e2cd8d8286271b642428b76858f069425b8369000a0b1c174c56d06250b1e0168f5105d2094ca9f82c685d331542e183d9058f166c6da41a5834a0da4257867900c200142a38553005a433c200853b0a7231dc6ac8d191af6456492683d9105a0ba46d7885d058d154e265867900c22c1417387428a8f06941b484cb0c9e08742e68b51091e34620d2c369095e19e403093ab0952100429d85391b520694ae38d7a834b069472944a58f623f5a243c6d70c064ab443484818cce1b5c92784af082212047a983d8888f1004189440b8996199c36d924f157212bc02d94d305164dec20584a91c7618247d791910a72127485e83e90bc2065c0808a38888303fc70a440b8db6132c14584a91f5e15e48c843e38afa11c21b4c369000a1684678840b1a2e1dcc26584411b42180c95687d107c5110601e84bb1d82209c749809904ce151c1f1440b8b2a102a182c3050291102e2d08369081640bc6d0440b8b42367c0028cf106d22e1c6cf84cb0cce1b6c14594d31f5e46442f7857921be394c6bc43b58b523392191d58514b50c161ea82e7895a199c36d924f1f7a097cadd8e1501fe380206dc2630e1900161738401000a036c7ba42e7800a036c7d3400581b6001487c8d4085b72d5405240db8b5e) (ReplayFast.packedGroup 6 0x56c9b391c524ca127c7ce85c30b6e085c3188d8500aa11c47ab8aaa8cd3013c056847727564f5a0e2c7a52b9e013c0568035022a4e2c64b815b2016117423d9367238a0714206841f099a0ea49ac81048c37013c0568035022a4e2c64b845d08f64eac26692011212550c0fe817d1efa1f8a1a9c21702de467a112c2251ef23df430d8f2f06a61c52330c16f1a59194e6cd864f9b0a3acc6cb411d82be0472326c495093e4bd22f4c7a3155d16fe3a3846e88cf119c2ca802d1aa90fa600a8d5286fb0df40f3419b89a6016c3018faf08e21b341f493c8805b066c016419d82ba1ea420c81c928de20541f4819c8b7747941f843ff8a3a2cca016c3ff033600b22bac0151a2514e600090ba805b00b46cc44638cbe0f321a9c6010ca500b6a22802d0182119c231920d1a2a366c04784c5230e454c46f8e93114e0d4a231c0c108ce36148468d1487e310b4231402d805a0fc2225c4eb211e3d7a1eec81907ba203a20dc0151ae90c8e1918ef487ff00b46bb43f1885a17446cb85e902ce01fc60143c5802a396a1d2c0151b190dbe9ac8f808577096415d43539cf215d48b442698cc20f141348f150bf90cae2ce832a860f52f47d642d38b964cc476041a3ac060d4a016c02d0337165423340a1832a290a016c02d1b31020624a9322805b0ffc040814304660284233825716ae09941dc819b1b3a49dc01681668337101c738408187fe0204063c47500aa00dcab2849508d63e047ab819b018e136c0559282818f39fc20d40818a7202841ff8467018e191404082d302ce395a09dc7a902750206040807f03464c443b88e570b962bc2169cd970b96140460b41a384ae00dc22c849b03462e9c56685191755068e1328efd02b20094073833b07e1031e29c803701420ffc226844b022a02ac285825708ce068c06382d31ce2395c93b850104ca2eaa169c36f04ca49dc72c8501042e2df2063c0ab0a16068c78080c7067e1ca43af8345060e3e1c07381591ace099478185be818f02ac2858f0104ae119c316836f04ca3bf486b93e105a6030c0638d9d0e6e0be41d983a50732179438b8ee31f9249e426a436f842e2d5a0d1c2571e0a0b4c39b833b0346179411885bb0b720dba169c2d32ae2039a316ce570a022bb460d8525182116fe44080d08a73193405043f184620dbe0fe802682cf172c93840a187fe028405e836e814302848a885be81430ffc1f8862d09ea18b401b83ff014202e47438a9302ce2a5c28c8517147e4bec54f41678a1602ae37e958c814318b41ff84671b3a36142808d411b2e013c25580371d0e170c8a7864f042e34b425385390c62059c2858d9b168e2a5c05080aa8c9f085c31886511b3518c68f391088c5b119c1dcc58d1b250b9e1dc82e687ff0ffc233858d2062364a1ffc3ff08ce33bc09e8d848c3f041c8644085809e02b404243ff8c3e119c12b86310c9e48343168d151b36131432f811504de00dc23c8c01041e0aac0f9885910ae002c000884d114e07ac1ff86b08c5b11e4333956d0cd23c1c5609487092a18b49194669806e4c8c22b849520823e02333c05508f23c1431d95d32465193e30f84790c9b119c6c2850117fa1916288830b251118c630f8479015a2a2a30fcddd0b7f16fc701859908cd186e3e788168b7f163423345a989764f52233cd590b52365423385bf0c3639dc72486311a09186e2df84670b52365430d82170c3d16fe6d584670b523654a848da9042e08cc5bb8daf04ae172c5ab8b7f04ca113493b8f7688cf36ac6ca85a908ce54242168da90b962a640568d1929b235ea233cd950b52119c6d545b5a6b20454ab644679b5200dc2c9805508ea559424a8f8108d617bc23385bf0b6918c6060803116d2378a30fc42d0466222230dd1f51c8d17a62e894388b6b00dc21f82170b96078c31194f91b9516a66ac8dab1b2a17a42d485b51af63464679861189760e461c880310a4648522dac593241a16d2302c115180116d62da8c731af60e6c68c45a98b5217a66ca85e9002a40c46c445f988e6180c2659249122117b615593b3287917a67bb8d948b7b35ec0608d188b6b47d4725439b84ae0e6a091c12327e916a60608d7a8b2700546c44591a2ae155a2a2c4cb0a7701d422f451f906645a2191c8390645118e1328bae870b09945db437386d2451c2669556869f12b49aa834f2b5d0b8634790bc8573165c6ca85b30386165c6a2422d96b210420e1c5971b2a19e40308f630b2e0b843f2800520ea35ac116829d07ea36b46bd8c7706e602b415c8d89066a070c6d442b9800a1f946b583f506e60604056920121ae4e2c15c8edf09c50dce1c28cf2845b165c1b98d58840b521485e4181815a1f8498081812bbd070e86b815b022a08b488882052836070a1b9c0a705c30dcc6ca83731a2a0dcc23182e10a3e130c13790751ace0fd412a919d02c605bc7d68d2c8a3f0dcc28f42e185c20dcc6aa446386e60e8e0028d9a870b095410a949505610dce170800506e6166c6d68d591a3209bc83a8d6b292a30c21bfc00528590b863f280051ec612bc1d18d9b1b2a35dc63487c106fe0b8406c8d970a8a17346108ecf18490dfe1d18d95000a366c3e08c690fca0a743888f630a76359c257859102b6097c336914b0bf21a8c2ea85db1ea613543cc871509de43442318915165e2e8c1bf838517d6)) (q (ReplayFast.packedGroup 6 0x366a0bdc7e51df244dca61886b21a606840db8c22827f1ee41c2412390a63452090c121038a43f40918005027e358400a817b221612b46908d911b76132423a8f8126aa09bc7688bc082f743f46b080051b061db46908dbb2a4600042d092151b4e139c29b8fdc827f07140918005027e05ec256833e82f707140908123027e005433c8061095a00dc8858c610b42361c9bc853723621e949b391c11aca11bc0b5869d081a107c0de82e9089a4d6a09fc1c50242048c33c8061000a05ec09f90fd02fe0e0c3ad417f82fe47ac45888910d0e3e148f588b111221a1c161417f9a3e53646d9413f80aa132416e813e82f7048400a8123000a363c6ba91eb116222442d086871b0d04c609889068237181c7bc811b2ad9048e0e2812302f6556c0f18d5682f7048c6ae81c50246048487e8d5102774cfc686412382420714091813b2ab62c1c2d08015022a056420c81c7030a05fca3a955b079e361c02a84c908ea55b48cc846b0afa481a09dc121027636e48fa8d82827704840918159022a071487e8419038e058c0f1813b1a3a35fc0bd8da2827743f409d91f51a2104ee20c947521fa04540ac81c702c608940c283cf02fe13248cc8055006a12ec13687a924ee04ec81f881509ce13dc1a3875f0afa0224184847116420dd40b38d7c84db51d408a81c7030a0f3c0bf84c923320e546bc8da127d22af4ac04225802a361c6898d7502f749dc25d867e82470714090812302f6556c583417b824636e40908123002a35cc12c82251b21048e0e281232ab6078c6d181e3024200540e281232ab6045487e8c711ad231b468b8d8704b213247c0956d02f617bc1078da504de17b2091c121024635bc8fa8d62824704840e281231afe1c7c87e8d1d097604541328acd0a464e0a091c259024608961328b9f08ee16ea091c2590242078c00a81c521fa000c62d8d131b0e135c13688b1116a22bc6c78f4710ba231409141e38b4204860908d54827f11dc56082a52535048609081c51b3a089409f81e30a6e4d9a0f1c13f03c61e9c20c8819079a078c3d38419102a1f5440c8d93027e31a46328d7709d60e546c2841921fa345408a81c70af215fc019890d247d08960e28d9d02420e0c0e28d9d024208943d3841907fd089600290fd1a2a359c11284ad0552361419fc4c91f0216d49aa42a9800a366c8858d97098e09bc02485f308c2228442e88c5103e1ad43df8255042e189c154874b1f6d08966c98d7707da132402a8c6918ca43f401a81151df20cfc23b8ac1180223b494d85090a063d8431d82250f3e0f7219fcd2d0a5e13ac6cb833f0f0217341d8433f9ace00146cd8d9702d60fac68a826f04aa422c10b9247054d05ae40a88191c020cfc0b543ed9b2635dc6c280051b3643f468a8ef509d645bc41943cda21645b21cac4c9006a04540e3817f23320cfc073872b155d0e0e29b8752854b142428186010c0e3df41528394824304846aa41ad8f1610cc29783ed10e2227445e859082f704542db4121838a43f46cc8d151b3a147c0d68d9b0cbe09bc20e817b024249dc61784e709560f32090d0fd1a2a131c137865f1ace096429b90fd1a2a3be477d8d2d1aee10c41c183eb011e0ab48ce8859024222921c1c11504b204fc0e381630706026a0bdcd9b0cbe04fc6c981e30832132487e8d151b36131c08a8ef9038e34b40b18185013620cc1f68431137605ec6bb441da1fa3454137865f027e31a46328d85206a365c20e85931ace49dc8c684e7079b0f346bb459384b243f468a826f0866131c32f8ef91a5a0c8c77a8121070720cc8ce8f4707061a0220ecd9307e310cc87e8d151df2107469641e39df203ca0d6c51f099e06b42c981e323a2366490683f11b2d164e9069043027e31a463280f3083200d408a93e9207e16dc19f85e88a3f366430d85930832147c3d483fe8a3f10646cd865f1b2643f468a84c7022a3be40ac8d2d12ca071c1f681630a3d164e87e8d150c36366c263826f1b32164c2648d6704b2199c6c9815b04ca2c32333c65f00aa4fdc46f88e3114e3bac35885ef1f0211b46bb84770cee365a30dcd990b2648346cb8c6918ca04542db8d770b92186c0ac842d166d186e6cc8593241a365c6328c69022a16dc1f8cd770b92359c12c83f08b6f48343e8805508ea55b4814839d240e14247be45939b3243f468a8d85009204540d68d9b0cbe09bc77a92a1106620dc41a87bf1e8e217444f85931ace0564ad18ab28b27096415683eb2b8620520d6d0fd1a2a06b46c2417ba5c23e020a7c17b029e07221ffc815022a05640e38ab30afa0ffa280c667241111be29b817b2aa24d9407e946683c7483401b84751f0212ac30481e284db00d4136441d8a5e0c8a11cd58b27ed07162338005038a0f0c11c85930b2a08e21fcc0151b1d08e60e28467000a08e41e1c115078508e66ca80051b3635548858d971b0a17cc28082170c8a306411c8b7c878712b4885847526464d54ab6805509e21764740846f17320c6c20e41c5838a119c1e185b70cf201842ca83f88b6f0f0c7bb8595078707142338c651b3a31a41e182a0838b0714a1b8d54838b16dc2b885b708ce0014347861b0b2a07146d7461b8c362c1a347c5b70b2a36a4a6c8d188d0f1e940ad926923a6471233fc4e706e916de2338d9d1b2e36541dc80051b3631a46ca8c65006a) (q (ReplayFast.packedGroup 6 0x355206fc4b3038d011610b8630801f003c39980ad008a01fc03b80df2756480433484cd051a0484848841f2015037e007807f03021714007c07f008a04ac06f841b02f2003c120812b01be011403f841b024605e2007c07f008a003c09580df083605e423b81310dd905e603f8045001e04ac06f841b02421bac3d284af26d24d94942817911de34446c08d291afa35ec137835282f301540e840df8256003c022807f02fe037c1348045001e04ac0bf807f02421e943b6817924d1037e022800f025605fc03f80df038a07fc00a8c60838b1b8c2ba80151b1e07846c8417f80fe1bac37681c508ee04c6098812388ee048c112863702fd04ae6bb800f008a01fc0e9826d0dc63674150936902550a8668a8d9b04de31a46c281ff1dea359c41b885d186109b66cd93ef1b3109a69b4822504831854321812282631934098422588ee015401a811502b623b409190f30c6e3d5ca4341ffa6f213541bc41d3801e011403f81210dd634546cd826f098e365c10b87a5095e4d94696864f00aa4da40e88d951ace05bc12a919e83a312bc3d2815d0c2a098497a9277083207fc93283c115ce035401a802a801f003c0e8801503a648346ba41d3801e074400a800500fe55a46bf86a9033e04843f28d1123ca35f425d821709ae22c445a8f47109a217440f8e8d05760ac41558623010e09a20e8cd77001f0014120920d001e08946cc400fa3ea090490685d1000a132c02a845b0d5203a46338c631b2e00cc10b923b21163a8c79c840b11ba223c00781d103a6124433187230bde17f423888cf09fa0e3c27484348483001412083a51b3109068fa80451a2a361401985d1211a11146ca932b111d07e62008d9481d3095c6cc4085809e4b4423d8084808b0114056807f00ee03a49008669121207e400281ee83f3133402784b10dd61af435c8471075240720f7c0ad121205f402784cd2b5a01dc3349201275643f401a811521ae07f4abf81ef256611c20f7c66d0bce183c37d870929122abc20881590d2e4e1a074c04500fe06042e28045808a07bc6bc404583de03a40ac804500fe00546c381f91a2e12ec25e41f9822a00d402a812308ee18dc94d9487099246dc7ab891701c9071600a8d8d18b6344c1cd8d8e81d307bc0748005008a01fc3b68d171ad2369413784d7116a2174a6c8c311b421b8c6d3417989ce4e0a074c17901d2045401a804500fe00546c3805525a235a40e282591b4507160e28da282f3090408a80e900fe00d40bc805525a201140fc82259b62536468e41f980fe0454074803502f2015496881c584ca10b45344179838a037c02240e9808a005407481ef1b0e48346d181791a2d07be2d0804483c7163c7bb41c5808a01fc00a8d8d002a316c689839b1b1e169ca1440e9848210b4132807f0dd619cc09084b1022a00d402281ef01be407418e8025034206fc0e280e910fa335c0f141ef822a00d431f80c51f0e530c0a6841f21b2478477f81a1085e204a0f1cbb1174a149456541c59db213741bb854909f61f443958812834344042bd80e48303013c0568035022a4b42022c1a1008905fe264929a82634a6c31b8123806a1812090c6f1000a1bba022cd77008a367403f8d9309d61b8c6cc86dd08c6366a022c045017f43f415040459b2e318c6338d15033e00cc2e682172116237444b888f10ba207c7498087017e095c12a8d99000a366c2fa826f055e3ac48b48045078e0e2205fcd972116223c74982171a2a461400580bf1d62366a05fcd97042e173420582f52116225c4478e8f0b1200cc46e85ef1b2634546ce80051b324ee4a3e812109221e046b384190ce600d408a94c302b234b4a1180e308020edc05f41218ba2504203fc12100fe048c2569355000a04541e1956d09920dba090c1210b5a01fc09181210386132424781a1024101fe03f8d53002a355403fc1210b5a048c0bf910b03de00dc09087e523e6071400281e300fe02b487e8181097d01fe01b91f31b9a376c33d85f3042e2a7c5c1807f026107be0e281210fca345487e8f6683c739bc10b81f8838b048c0bf910b0c9e0e8a0bfc123000a04840e1817f038a43f400a8d1326f20fe40f0c26f097600546b291a5186107160908123038643f468a81210246070c0bf93791ace0e8c1378c3110ae3a4c77a8d8482ff05fc0dec01506b905fe091812107da070a091c1210b5a048c6cc417b8a6607ba091c12102f6048c3f2943482f73554091c17b0245059e00a85a71b0d04fe25d84b71a31048e08a8123037a11e401b81210fca04fc23a816723e605fc0ae84f50fca47cc2558e8701564d5c28581c50e9e2bd460a8519183507163168e6882ff095c1328acd0a4e2ed20b3c7e51cca1d3c0b38edf02fd06f609f81231fde364a09fc1150242095c2a5813f02461e142a5825702b206f423c82570fca365c06c82170b9618a476d906e82cf085c0b38ecf170506f601b87e5173e303493f83b301c6039c2e784f90f661dbc32384d8836f00dc280413f8fca359c3c3813e82ff01fc54f417b8b5a0482091c1210b5a048a0bccda518d60e6a06fc01501bd048e6aa8d990246048401a8115034205ec6968257036e35dc0bf8d85180248341078d9b03e6002c0bc41b79aee1f9406c8d97085a3b74770816682ff35dc1af8ec302fe223a0d0c5a31b2505fe74981e11dea) (ReplayFast.packedGroup 6 0x35a40a583fd02b21054596433f84b616b49fa8da70f02108437487cd10290cee638845308ae126c2e19015223e094c12d824d06b635a20fcc1f91a2e0cae9b48d1c83f30cac0fc93691b6d07e6aad9031095613d47f3853709924da47e48d4903f2450c01794db27760594699432b9b4613242568c710b5a369c373955285d30ba405f4323895613d47f3926b0ad10ba613682e90ed10c162ca83c885fb1654a8342e99fde11cc961873a85871d242df42bd9e1a3f620b3c1671a410aee2b4951305ba3e72154c4f528a90a964558d0a854312ac27a9566851f0cac6cf428da062368a136c5951eed0716336825f0389090e266805b24023ebc851817d036a090a134c59b1ab1092e20c87970779074e266805b0415054e05e8152825f061c26681d3025e4a5a124c4ad0cda098494b91d722f61c6a121c0391eae26642864241807214a40ac84ad099a016c9d5866d04c24a5c6278327291240ac30784711eae137c0728549089a1e6c352420b9f5e4a5c83b83a9225a082a11dc239007214a425684cd00b619b494b828d2912183c2388f5709be579c2a4850d04761be421e830b05fa1a9422690728473242490084cd00b64a5c14694890752458a11bc66b0463090c1474225802a33b20f0c4cd03c2528a10dc66d29a107fe2c78cf283fb463c07541ef9212133402d81ee83f304246a441e383c652ec0cb41ef83c60b6a0a9c4cd00b6550c484803927f600ac0a982db020207ba0a9c153030e074e266805b1fe60a3c0e981ef9f1e11c423985e683c70c6c08084710c1e545c1bd41e1844e41dc94b4133844e04cc94b41d380723b5c278850c83a3031401c90d9208e4f120e2c6a50d421b9c84041b789e244c20d8d2c31ad9060668d81811a15068e3738f668303042407a417f81222fc20bcc0b104fe097412440a384fe53d401080a2826318cc03341238262132c23984690245059e6d78c911a6d04c636f84cf08e6244430184690a12140cb0186cb10d21f5c73e90150cad048e36f84730cb6068a08dc5af1a95044e63c8c7d057903d695191ea81d3344400a8d75258651846be40d78dbe180c1f186cc819b00548128d74818f454c7a49168815b1f9436e8466810b013c0c680f50589020612c8d9880ff003c0428ddd00070214040800307d23552001c0850102000c09285a10007003c6c9808500fe000c0408d850912442c6cc8d930dba0fc46cd4003810a000c04080d680070214040800300fe003c0c0910b1aaa36646c28d931b2a34546cd84330a5a0c8a001c07f010a1b74007808108f2000c01b811502b21914571930d21a6173c071408580fe0484001800f080e000c0ac811500fe048420c800f018e071c042805508ea1324ab6846b036e15f440987a7015a1baa042c085002a361c2d08084818f003c06680c7000a044a06bc0150696361a066c085017f005416340ad80aa132c16e80ac810b01fc00780851b0a046c0078003010a361403f812118d20014056c4cb1f02182435d847500aa40a420c803700ee031caa585030932576c3cb8639019a035c1a48304810b01fc090800f000635546cb80850dd6366c25687a7017e43f40568d94817f003c0018d97010a366c03f81210dd6355468a85f30f4e12b410b866d04c21a942e191df255d021687c800f000601fc09080851a2a0ee46ca800300fe04843e880051b32365c6aa841901d2085c2e586730246237c46b86850c521e0410d40ad842e18c42e1866d125d021625587248007003c01b807f000602b40278085095602fc23c8ca9246502fe0078085000602b403f8121022a056c95b812a810b0214007800316de02fc092c0151b0d02fe87e81e2810b02fc001c08500060206007910b241a0202001c00f010a01fc001811b8dd6044e25693550bb20454ab681250785000e03f8121001e0214001800509963e0435d81671a9d02160018d5507d2000e007800308ea01540bc81310103003c23a803700fe01dc37586ed010a55b408980810e8e18ac08d935508ae125424c8ac125be3c1a040c47500aa3e04a438917010105e6007800300fe001490684cb02423e0435d86bd08ea015408a8f83036e0e74906935f09963e0430480c72a96441caed80d721fe3f120b3c47500aa04547c181b7073a48349af8fc709963e0430480c704ca552c88382312bb6035c19d81b121fe157209dc4c9087104c688584ad26aa04541e185d91f0604962648e811f01021631b86431f0212549aa4003801e000c0428ddd0379021668a8d850006003c6ee80852216359c6cd8d9304723662042c12500fe000c36e800f1bba0212092c07f00061b740078ddd0912364a001c125000615d400a8d65002a362c1a68d8e825713d493441259a2a194c001c07f0242003c11b81bd00fe048400782370005048e749889b0ad632542f784fd024a1002001c0051b3234546c98d971b0a01246b38259000a000c13285cb042e5044834867311be099c44d824b1ebe55240fc4085802a059c6c8400f82460014007807f010a01dc33480ad2402435c0f781fd220e402a091c085001e01fc03b8669283d021600780ad00fe00d408a8084801f048c0078d50824704ac007807f02621b8c6b085ad024504c6007812302763572095c00f1aa204ac091800f1ab600149b58d5e8257048c0078d0d1ab616a46ae4123801e))))) (q (q (q (ReplayFast.packedGroup 6 0x35cacb832e81af016c90c80d7051638ec36f819a81af40946a540698b5e03c404b800701d6352409a843f00d2035c08794051a8d03ae29b80b11ed2060c99384e102b6044c8bf91c901fa07246e78017040e03aa089c0b1270101a60349327084d03c6078876901e2025c00381e3022600f409f843f090a08045b38ca509ae083c2e188af1d262cf413384af000a097c33690c70d4a179c9828b790e7508062578170822710fc37282b9040236bc089816302de3eb469b42018dca43b20f1c00701e2078c09f803128263e5c39d41e381e2001c33280bf012e001ca3081679b5a14c408940f181e2025c0b3832b0ae9059e3088006822712ec4188167205903c608980f10b5e342a078c113000e00c425d8f9701e216bc6a340f1800e078c0784113812e078c00387110226347c01885d11d86225c2c4881f0402346c7cb821d091619f431483ab0fe63482100cd1f0dbe0a143aa4113800e00c425d8f9703c6044c078c03d0976023c00a8031086217447618b512bfe223c10882191d2608048168b3d01e20f4413b885510da317ca308c8883c748640034131a6d636fa092c5d11949025e00380970e2204940f181310426049ca3942719a8e4ffc6a24213802a0d2a098c131051d078e2d081e281af134c145805b01ae3eba0f1d1a1002a134c1458005087e368c6a18d8700b63ebc06b8da1021e501c76485c90bde122c44b8589103e16cc33e86211b4e1e043a58f6a824b168404b8005000e00c468b81251b4612ec7cb94611b41025e04b85a103c507e69b58d8a83c70ba400a90251b0d025ea1680070b42025a0d8c58f1b55025e25c809682cf148c9588832812f0e4468b4069802a48646c74007800e339c03480071aa101a60038167012e01a41f484ab121e01d602d8673052a43dc3288b9b017a01d4090838680d3025c0b3800707d201a481882332756133402d81e30e2200e47f784f51fce06c42f085d921863e7424e815502b6434428382e280d340c4388806900b61334ad0853724161b0c2388503275612ac8e08ad121ea46c43d586ef2725078e00a8d5303c640c433c86eb04d2119a0f1c6790e220cfc034c4cd0a6e482c27a8fe70b7201a20d8c6eb1c4e119c3a7821d0fca47cc5c14167800e025c0b38d0d03620fa20f0c4ab111a244423980170e92114c7f485f8836312ac3888c4d2586356cb0183692039059e0b38007286d059e0038d0d000e059c04b41a582ba4d5a0b3c01502ce354c9b48d5c82cf00543888d530362357a04bd377000f001c04b8cea824740940d2936903c5025e00385a119e2025c06640e982aa0c1a066c5af19c9025eaad872c800f001c2d08711012e03340988f8a819b168400380e9012f025c06681230e2215cc71d801701620a5c8d086330956120c229845509e613b478b816703c219ba0b3c0b1241e409c255828b09a6482c80886d50dc20b92091c64b024e0bf208fc53d0ca10336388813105d1025e38880cd0ae6025caad80be819b1c4404b81670246033409f94f309ae22bc4598e931e960a9481681631f5a047c69891551a89059e3888097019a04fc09184cb1fce56542e1873b09ae22bc74981f902ce04fc26b88b5103e1d3c10e862883f312ac29d40cd89564b0204bc1251a2e048c9618da0800f001c066809683c7133402d94a329ea4e64a5d85e729d6065a0d2c4cd2946089c83b843682db12140b641818dca154a066c0cd1f1505c63d286e7043505b69d692c71f1e0c2c18490da81eb1084374805b264e4eb495287572149025e00385a11af23e2c688876d012e056c2d68d8304be0aca04bcd811afe197c00a8d75007a47ac45b88b1116a22bc0ad8f47118a3a4c04b81631f5a34a4648816d1af613247da87bf0d5e03d49618d7c81eb185c139827118a6315c017929123660ccc083886f038e234c20a85fb073e358a003c5a10302001c07a81e30ae600547ae821302e206920f1c1e3026a00546c681411b1d078e0f18f5d01e9078e07a8711016209fc9c0813303c3165463b41339fce175c2ef8f9d1df503d607a8d871b4a368409984ad1b0e368410e82b50d6d04ce94a8da281eb41f41e28773002a39740a094911bfd001e0c085a10266001c38880f52756133421b81e104be129207ad02527a1001e09987112062001a034c537095615848a18fe6800f078c8128bad000e352cae58db2800f05048f58d451a8e22c445a88af1166166c017821d01ea172c7a3884d103e3d2c31480690216447ca41874d0016001c006825b03da0a7c3c741e3a64e046c26685372416197499393ab028247ac6a388b11e8e3a3403c82ec826707e46d18323095a133402d94a3204a078483e813303c50c8e99382e98b5e350a0fccda5028240946a141818b420ba40c081250b5e178a0c0c2e90b4207e468b81811a3d06be29b84ab099210ec21c84ff26ae1584281815d0f6a160c8cb92df035e06644644181a062556c0c041f98e2207e43b6833b0e2206c464592c3003236ca0d8c33f23d622c47a3865f0a6e3f9c19185c302be447c12d81b0867f13242398469003311cc25584c9087610e42298c510032120480a433b807a1c446d28c6f18e231ac45b91eb04ce09c413988b1115e00e40db8f471d26025c01792c30b5e4a448d98da11a860ccc23996011082221419d84f9068e0cfc7a043479a86) (ReplayFast.packedGroup 6 0x8ea092c03f000e00145d6805b099a04947cd40f5807e001c33684cd21be08549d58005095a0a74ad0813b268645ec29f826702960aac12991d701ea0c720a5c00510ba22d48f5942c824b099c10540ff84c2092408580bd00ba07bc3d380ff0d49042e0028357048103d635286ef03b242c2037c03f01ea15c2011c03f000e008c037941300de35fc030833f282d01bead4805f800a2cfc6c04023807e01bc02f806100463474085806100be008c09281b105190496030805f0046042c9d58019282d042e030805f004603ae01f8d7e804700fc003829d0cda0984011810b08e654c42ee9147095a005c00d94850c2a1a941619325049e1eb407583df03be443c14d410b807e344401f8023275613341bc856e8047098433684c901ea11cc2ee84ad21be11a4a42813b0d4a14fc01140f5807e4da43ad405f807e017c037c0051afe243c68e405f807e001c02f829d1afe11cc68e871f04ca4b1c5cf8215288e2d4a02fc06f00be018401f866d01ea344468c85dd0662166c69040f58cda4eac2668373086e3d4c19885471af501be02f8061007e0cfc9b48d7e80bf017c03781b11b4501be02f95a900dd03ae39884ad099a3e3c86f843d09b643042a4406f807e15ba02fc05f00de12e46db406f80be00fc003829d0e3e09946bf847314ce02dcad0826701e9017e01f95a90eb500fe03791f5007e017c67b4069899e03aa02fc069256a01a48fa803f00d20a7424b403f80be00fc112405f821600fc672884b26d2017a085c03f000a33e4037803f02163384137805f23d622bc749916926d2058c67991030c79042e01f805f094633cc25784b9086247ac457859b19f61e949b28ce3279e1974019936b26da33d42e1833080bf00fc95d40418cda008402f824f22264c9201fc03f00d2010400a80051b1e12e465285c30c2a00546b28005002a363c8f588b510ba12e4018921509ce32942e1821526d609546c582b10e4e0fd46c84041837a00fe0858041007e001468f937124e6139c0b38005095e533408d410b824a042c020803f00d200146d694fb000a2eb4018815d194a485426b85c309ce22c445994af109a3d2c12980cc824b128c01f410b808200146b8803f00d2085412a8c550b8617346d980050cda128c1988dad0b3636ea020c03f097232942e18615008201a4967803f1a1e47ac45a885d006212e490a84e7194a170c967821526d609541588d1b07ea1c9c69040cd842a3f0c30f806c808313349d58069097232942e1803f095e0a7433c8061019a094c33683d90d4a5214220403f86fe078c002942d0b4231ac637806923d622cc7a588b510ba00c425c921509ce32942e1820106c6024c0928253053a08549b58fc300da3684020803f020e1a646d3859b1b3e568413382af0b5e042c29283ef1a86209418181590306210413c80e7029605cc8698af8840f09546b842018b4201a409281e784aa35a2092c069000a04940f385a1256a37820f3c12503c701a49678f84824b03341bf40f5842a3e6a066c06923d622d442e80cd053a02f4246920081db099c7cd40cd806201a425c921523d622c442688b31e96139c02d84cd042a3f0c0368f9b0016041c13381e7214603b2037c06f00d20332037c06f00d2089204bc15d04c61ec49d88e4d01ba54ba037c125012e01a40378c2d02e901be034872d000e01a404b812501ea0804002820703c61c440038069012e049407a82010dbe0a140374201840e08040ae87b126f2098c1598ce3042222c445788911d264ea4670853919e508468f58d070b363422103d3270e5907e6931889283c7338466b819b89760d42078c537099e196416888830dc21f44284850303264afc078416d8ac21e8427f4125824a01a40f1819b012e01a40b68006833700540348ced000e01a4092819b03f2080667c921919ed07e69b481e3909633920b6cce9000a05b20cdc12500d2066a0b6c16d19ed066e1da8cf0824b0494034800703364d04679419b80d2025c07a812519ee12bc3bf817119f504960cd8ef90249066e0348ce8824b001c04b812500d205b612d93e71d8633e444b83ab0b1251ec67d412580d233dc034871101ea025c12f9369024a19b4257853702b6533488e8e6109de1e6430e4125802a30ca091c78704b651f207ac0692575025e673806980d2001c04b8d5d0182343425d812481e30f6c40a40d788e218d4235409780d203c404b80f5000a035c26b88af1d2635646868c910aaa40b207ac069002a354c03480f1012e001c07a80bd0246242402d84cd000a10fc6b082b90dde0adc080861905b5048e484805b099a4eac0788097000e10fc38887a502da048c16d416d895e14f40aa822d2775048e26680050636040473d866d1f1e1214590833081eb01a400280f101ae025c003803101ea09a46b040f58f4a519493440f1812e01a49b483e881d71f4436e86ca81af12e425b8e24812f4ddc034c0f1012e001c38880690946035c1008015000a10fc6c78d9105721b940fc40d781ae001409140d7899a4eac0c040698e22001c07880690b5e504c06b813501d6335c2ca8031088a223c44d8897103e36a46c4821d096a485c28d862881d718cc05885951b5a0bfc9f38d6b04a616b413f949f1b5d035e07580d7087e3524093816c81d7035c6d58d49024e03d42cd8db881af00c481180b104e2)) (q (ReplayFast.packedGroup 6 0xfc6c6803f0b5e04d403780030956362c2e591eb2a2222c412d8f471aca520c0ae87811cc20b1a037c0011bba000a023c4ab2ac900fe00091510007000c0de4019822a00dc31f830d095a3e1c09b80c5029a113486c81c48007001c000847500aa000c0598fc6800f16841744001800200fc00c8cea8003000400c82248003000400c872c8003132403a84ab0a6e117c037801900ea14dc255803f000e30ac6708c2d185213240008cf90b5e16b46728cfb185e33a412c80470f0210ec2b0407580324aea037c01900ea185c07580bf01da01bc67840ed81d600640ff40bf803233cc01f8007053a000433c86eb017d03ae01f8007053a568414a80750032000467c865f23d622c47a3803f000e03b40004075803201d42398cf480eb4b1c9d584cd0032000401f8007053a19e403a8cf5185633cc2cd84670c56163c67884ab06d23124628841109e63dca03ac01919ea30ac19f92ba803300fc00a80751aea01d400c803f1afa03ac9618d1081d701d400c803f1afa001c00080ff01d6042c0928d7a821701d400c803f000e0a74ad0810f0d7a1b1c22780bd278503ae03a8019007e001c14e80010cf21bac6c080eb017e35ea075c075003200fc0038001053a03aa07fc075007e35e42ad8075007e35e407f812f1b0103fe0498075003200fc0038001053a19e42c785bd01d7568408782670bde525a03ac0750032120c00a85a11fde361a03ac0ff007e001c00080eb00ea04fc08540f58a060412075c56d007e001c14e8075016e03fc10f8019002a000433c823301d61bac09086a90fca1f4452f81390d7a295c0a5886101e9052e46689190f921f0c18086f30bf904e601f8007053a02dc00c8233043e000433c80eb0dd604843e88a5f0fca1aa42b68a4b07a61f2448d886301eb006401f8007053a000407581210fca19e437586a90466087c07a8257149103d613283630da6293c1d08399072629745268a51064a4c3a03ac0f50956006401f8007053a01d409c80ff000200fc0038bad021504e607a84ab01fe006401f800700020a7403a84cd0a6e482c10f8679053a1bacad08233047e095c5ab40f581fe03d4136812f807e001c14e8b8681eb168401f80070002369407a91ea80830a7402080ea81ff03fc00c8d1b007a04e4255803f000e0a7405b812f2a4636cc2a2812101d503fe00c8139095600fc003829d00ea006463d8139275604bc01f800700020a7433c86eb01fe02fc6d44139803215da097c03f000e0a7405e8019000219e407586eb1fa200bc10a92910b5e36fa092c4b70217135c07ac8b31e9622c4426821f04ae00bc16940ed84ae3a3205fc59b08cd006605f801500320b1a05fc0bf20620064136403b858207aa00cc019021603d405f89110a06223401d8017007e001c14e80b7099211cc234928f01d9006601f8007053a042c05b80f5017e0494264847308d22a2c03b8018824b50b43b6803f000e135c4578e9320b23e12085c0f5017e11cc01f800700020a74ad0890f258e099c2f7810b292e321c19f410b8002525ca1640f5807e001c00a80f50216344c9678d8e821703d401f8007002a000405f8c6118ba363c25c85a11b0e095c10a81390b5e54447cd81350b86099c7438017287d03d60de8537099e375c05f40ed9b962a2c151845500ee405205fc03f002a35d401f8007017e00bc10a92911a2102fe04980bf007e001c0008679053a360414a95a10b7a02b42a340bf807e00546ba8001007e001c12b80bf042a419c68840bf807e001c04980010972095c33c829d042a02fc2de803f000e085426684b900020a748f58f9b115e22cc1338f4b025a3f0c0bd8d28817f00fc003829d01da5682000c015000102863498b80800302840008cec8143028400a80011b19028600280150002363c00080a1017e00fc00384a3259e15d2050c0010379008e3618410800300040118cf68003008c0028cf900c2008c0858125007e001c67080f5000a0a748718233000241d413087af0dde1ec401f800701ea4da414e80b7095e33cc6168cf519c63f5c10b816f25ea0282000c03f000e0a741198ce1007e001c137829d016e33d4674821704aa0aac5248a59149607cc42c8695047a002c000884d229206e2092c0232575042e011806119ee03d426693ab252e572409280f52b52001401f8007053a04bc0858152825f049400280f52b52074c0a5800500b6133401f8007053a02f4052812f0471049607a95a9000a00fc003829d2756133407a82492b42099c0b3866d095a4d0c09d8a55208e04940ec943082cf12e467c4125807e001c15f8f9a81eb00fc675405f84662d5a020c6eb0a8a0482011c041004636c402f92c31a39017e01180411906017c03080f500de16bc6a4941301ff12ac266803f000e0a74ad0843b0a6e04ec22781af052215843d087dc81eb0104a0b40eb853a085499c406f807e001c14e84ab00e9017e075804180460184037803f000e0a74002809300be08cc10a80b714b21bbc07a87a5095a19b452980ff04a601041ec85e10bb2113415d815f007e001c59f820681ff085452c8a490d263f9a07ac005007a548ca16405f807e017c003406f8046018403780f50b42345c9b4876881eb19b49d584cd21be572426693ab007e001c00284ad0cda0a7407f803f000e085407a81250b42079a0a5c05b046e) (q (ReplayFast.packedGroup 6 0x5be0008cee82d700046a04167800234b20a9c0011b39052e0008cda827f00046c941398002398a09bc0011b2904d60008e6c826700047024131800238fa097c0011cd504ae0008e72824b0004710411b8002382a087c0011a05042e0008e6881ff000470340ef800239c2076c0011ca903ae0008e56815700046c240998002396204bc0011aed02360008d54811700046cb407b800231a2030c0011a29003e000806100de3454677800f016e025c6ca808b1b3200040468d67271a34b42e38c911b0a20cc818807a811b00046328c69011a04cc6bb40978002556c6bb803102b600f42638097082a4de46cc8ec3111e2264749882f0579025e000955b1aee14dc0ad8c6518d2359c0468d99095e1b947ee80971cc10236018808c801f000468a806f19de02640558001001e33ba03dd33d1aed003e000808b001e3654354807b082a1ba43d4819d01d62052045c00102b6319463490e30dca4574045400f805e00046cc8d6702b6003c0468d77095613d47f3812b202e144c7e5400f8002359c6cc825b0cbe365463486a908421ba40078d7708623b0c8b8888f0f02334c40a8d2d01d7428489b400f82b612ac27a800f202e144a04cc0011a2a01bc677809901572cfc6aa40998002056c9108c6518d2026420a94cb039251bc0c288f91cfa0b5a04cc00102b633bcaad8d77006214dc6328c691ace02346cc84af0dca3f742b3809789de1e64588408d8ba2096c9e6408b83863672037c00100de01fa03dc5971b3901860008d93000235040008d1500c2355403f8b3f19dd01860008d15098e365c03d8cef007a00bc753821d1d8236142ac8829104e058c4488e931f5a0264696826719223654030955b1b323b0c6bb407b800201be63481f480c300040b190c726d200946ca87bd0cc1005626485370821003eaca8fe72ab613d40ad8421033a53bc93281c91df647541b08ae715120942003c0011b2e366481a8d148007000403f8dee8003003c0008003015e01fc003400f8b5e000400180af00fe0182001c06f0b5e003c3b48003001e30ec0558d0a8007000c03d85af000202bc03f8015000a352a03dc003001e00540028d1e807f4eac63040038b5e000c14e803f000201fca8a403f8002000c14e807f007e01861e58014807f0004001829d00fe003c68540038b5e0004001807f1be6003c000807f26d600fa001c00300c20004057806f801e3e12030c061001e0004057813080c300040598015001e02bc2d685951a42346404b84210dce1e9468791c302d5000e00080af001e000c68840538dce46f2007c5af001d01460ea80ec801f0144197826d00020054001800f095e05c4182405180a201bc03080532a290186264800100aa11dc236860705ba005433c80610006003c059822b0dca0234204827d05bd01be02884bb00de014c0ee805100de01ea029c05300a101be00080150006003c059805509920b7433c8061006a045404590b3084a088420481ca80a74da400a4051826a01bc0018001001e08ac0598ef91926008402980510006000400780150dca533c059866d04be42e4930938704fa1c02055c015095e000c000800f0dca08aca6780b30cf2018412f8ef921720b2c930827d04f6006c574406f802a0014001809300de1684a6e8da080df000c000800f016601ba00ac5af002a0004055829d00fe3522055c5af01d6168405540eb802a000403f8df4815700546d18001002a320c0fa8d48813f4afc4248560807f000c0008ded015e36f200ac03f0006000404f953501d601fc00a8d0b0b3a16f200ac03f0156027c075800100fe0054077859d000204d49068d4a81df1674000807f1a7230fc1cd4015802a00046398d591b1248341cd8dac81d703ac2ce803f000202ac04f80151b12483490c8dac81db181c13d820c81d700fc055809f0b2a351400080b3045616b46d7904f0dea094c9f395768117000c04580008157165404f80012a6a00fc09f93d51b51027e01f80030ae101ee0018d3c807f01ec04f80ab0b4247d401f40bf85120e04223407b80f602ac003407b813e02ac03d8001045602cc07680150b4200046c3920d017d01ee04f80010166000c66b842d150e11ec02a84c905ba01ec04f80ab0b4203ac05f40ed800600040ac807b0e0a4d1a075cd690756048c6d340bf9ad20bfc6d2409f815602fa03dc29d00f600d404f40bf80061d6a055c0ab01da005405f91f51aa502fe05580ed018203ac000920d19ae066c8fa8d0c8157000405780eb015602fc2b9920d19ae16bc0cd8d0a81db02ac05f40eb8156046c0559219017f000c7c540ab8002000c00780ab00aa132416e81f481570004001800f002a31840fa406f80020454001800f03ea056c805847b0e9253bc077403f800201fc2d78df08007000401f807f000602ac002806f000d02ae000803f017d027e05984152afa056408a8185013e42ca01fc03f000e000405990a9037a00fe0018005000200fc037d20d008d00fe0008ddd000200fc00a806f015e000c0028c6105e619cc12e858b29163f9caa295bb03aa07640559063032a0d5428593db068501be00182f3058e12ac267853703b6069201fc06f0ae5000e01f80150002000c8a88d8e80df0794000403f802a000401f806f017f01fc2b9406f80de00fc0008003017e07942b940bf800601d63d882a880df) (ReplayFast.packedGroup 6 0x31477b82c5281e0c84101860b2802075c2008503059901962cc85a502710146046810d029a05ec032805102dd0196094817b029a1534049809b099e019490680ab265e17bc3b0406580ca1b840ab4065811605ec0a780bf02a603640328123035d019621f815f00c902fe26782d1110604040c98149017e126c078414f811605ec21f815507560364032c065085a3b7207ac4cf01e905360948097027756c404d4051807a0142094c5a5027d0436003819481eb0a8c29e88492acd03a6a5a84a11dc9003e2418a3a800f001c04985a5001d001e049800681cf4fdc3c588e4819b00bc06640df87162aea064d51f0301019676a8064805b0a7401640c7894e121a04ed0e105d5023eaca80e8810f0c24188408189a20b5203acf290fb61de42b040538bc213e499640278f0a2a7c9828aa0801f003c0b540198c2e120c0404013806a40f2008c1b70022576c3e69015010d0046239803908a6115409d9598801f003c03f80750119003e003800f0032004400980270092014c0b78097033a01eca5d8afb0116033c37284c904c6056420a92370f4e17542ed93b1077a205440c82f91e22219c07a405382de025c8258899105e223c44d802f007a02740554027895a19b41ea80ce8027003c003801902de131c047817b0cbe004c04b843109d6412c2e8888f092644fc2978052802705ec003800f002200640b7804900f605d40b3852f04ba00f40ce8013004e022c06380ab036e0324067c5a302a503260ac80cf202a175c06440cf82b2521404380c986b6092a063c02f007a023c1178829113a02768df8c94804f172ca4194ab11c5004e03d817502ce14bc12e8159082a00bc0ce808f0f024ec41de835b06aa004c055822f1052227464a851d1fb1004e17c82fb04ba00e40ac8415036e449c38a8f7303b2033c88280df004d004600c816f098e00440098097013a02d677c8048813b097c825888f035e00f407981670b1a14bc09b939d013a1e043c480b502c6054caed84210dce380440c91e101a1004e008801902de41f4045819d00f6031c0558013009102767498e8f013a161409440c7843a12b422d9139255e17cc80988a10b86207c2938624816b1e043c4821b0dce054a009c4ad036e132409d9159038a2952008c1af003205bc0bd865f0f16096c05a8039035e096c3c5865f033a01ec0478011029a031477c90d9026e2fc429680ab0026022c04385d703a2411c0fe408788e600e4a42904708ad00460d7825b0f16197c01e84c7011e03cc0b3852f035a02ac009808b002201262c68136802311cc29780390cbe067403d81b70092155c2d184e702a6114c22b85c3202a1a0c3e688df0022576a024c8c30b124fd2009c65f005e131c04785cb043a1a0c00991788033045405994cb0092097c00c405382ce3be409b40198092006404b84eb0066045401a819d00f6021c0458443111e226c95780ab00aa20ec31f80f302ce14bc0294087816608ac37294b91925014e04b84eb0166022c2e683b10b461e040a984210dce014c2828818803306bc0598115006a067403d86a920ae12b488580ab01164abc2f988a1103e006412f858d026e031c0a9958501b21e240438bb317720c4c30640c784be02cc21086e703960b2c01090b2809306bc0bd865f0f16096c02480b5a2e2025a024c73d0091021e3a79082809302cc0bd8049215202aa024c08b0b96197c263808f0092074c8cd8afd021a0364297825b026e10840b3814f035d003e2a5800e8103050c86640659e324ccc0734007800e04fa028c1c12439001e0408051011a0184003816f007a4164084802f042a0192003c08d000e01846ee8047012e031c0bd808701564da404dc599026d021e02380c702f645a441984af106a227c41b885d112200cc1378f5f026e14dc96a81af02be1ec497b861480a30204028816f02120184017804729b50146040800700c205c46ee8097006a08ac0ce807b010e057c9c6825d02ce026c055847700aa3004476805102220c84202835504fa09340dc849b094e03742b1409b82f6131c0248ec320e2223a043cddd012e05ec17f81ae808f058c0b28fad02cd001e0458061000e025c0438047011a0cd49f780ab02f64da409b87212b7d021e045819f016a05bc2428109043a28ec11a8a52808f001c04b8033011617342188061098e023c0ce807b033606140b8817b0cbe3b0c83d8897111e094c12d8589103e3a4c44d8871035e19f40438169255e1e043b380ab008e01540b38165237214d404d81f704e600d4064881d02a603643c190830be20e3a0b8c4af02e2055e2d881528193057c20b83bd078215941ad82fb01aa13bc7df404786b2055c7c8911b24220efc1de83db04f60324a244007811601840cf86a9000e02e40468eb30156011c03acb3f02dd011e1a78046800f022c03081c3037a01d404581c300c2131c02380ab255e012400388a304ce446c41c91b902cd06f60d781bd095605c404580d91fce45442e180ab03a73ffc8ee92ae83870184263819f02de00bc0848ea7239e02ac0b280e902cd06f6045817b008e172c12d88870155020609f800f801e05aa000c001010106e600082e681e7000407941438002050a0d8c0010411036600080d8835f00046b3419d800231920cdc00118c506560008d9a830b0004633417b800236620b9c0011c11)))) (q (q (ReplayFast.packedGroup 6 0x2bc03f85b102d500ae01b84ab26460184027809309a214dc9bf841123b203f4122802a812700dc255845308f24c8c030804f0a22024c464807d23020292049d27523e5024653c8a7f0a2e29ea030c00100c1020e0ca81370756054a037c001001501a600080050015015632f8402803319e414e819f0a961ee421483f715020062029c70b0a82014c2c3858080a715043bb8410808f1bac233400b80c2001e09f800b000d00b60b5817b0282065200dc19509ca02aa005c00b00110046099812f1f7603b2007d3ab099a097c11394f52946313c07d801b07c2065c18580f7020247f47c781051642179c372869e8017003c058904d0015003e13f80a70226068a005c0af02de09fc812811302f6065432f800e800f04fc00380098b4a05aa003c13f0012001c008800b0119004603f816e8017065496480c10015003e0b380ab02fe04da006c039012d002e0bd8167012214bc00580ab0086502c4138fc2801705ec12b8097033a4eac0068183001621647a3911f291a172c0088152801b14bc048817b0cbe025c09b82150986003c4168873001a3f0a007c257099a016c2c4885d0556447ca4682670b9600b412180d70115002e2468fae800f0024005815900fe05bc046821500f606740ca866d06ae09841b28c4f064e022c119902b000e02ac24186132555001e1308c4f06ca19b401c84ad00b6133494b8249291214a430784711eae137c0728007089a1a92005c07f02de025c825889710a209840468215005e038400580cf0f4e4a2c17a81ed0b86173434c808a8013002400740118022022a007c1af00fe01240bd8195027e05bc046802f042a4fdc46f88e311363d2c02380ab0086003a023c13f035e02349fb88e31e9601fc0b7804702ce03cc297945901cd012606080968013065409f8009035e01fc0b7808d015600bc12a82150092025c0298049012e010c03d819d00aa04dc39a932880ab12b42ee932d0086134421c9047221a17bc39a929c80a712b4055808b0466120c80985f316a64a6405040498086412c4478899113620bc007d3a30a3a01aa004c13f00fe05bc0d7807f001e011c07995a90116059c26692970a5600e4256808d042a06bc12a819d2756016c004858d026e568452a81b7087245ec13384e725ae421c82382ab0aae0764886885b03e200ac2f78bcb1e9622a41b880d313222c92004c215118622f445f885d1d1e3d2c15580091f8500ee10a802f1e96213c01d400f812e003c05a8166801f412c44b885110ba023410a8255005e01fc007858d026e568413380e1054e002c1be4047899a016c03f8177025a08c413a400984ce00248b28fae80833d2c066403d80a63f9c7f790e30bb2120c7ce84cd252d009e0ad8fe71fde438c24184cd2185009612c82b0803323446b9401385020ebc9494001821a0014000400f8a5e05149ce400182f6003c0128013000204fc00c80ab0ce60dac0674019802600940078001027e067403d96030c0601a40674001aab60002007c02500260064024809300c602dcad8813f001e054c06c8121004d003e049808b011a087c03180b7007200f42418a5324122a3428d85270a422a140079375150500f6045808d2b6204fc01e8041008e06ba020c001011a022c0ce807b0126018c05b841902b207340e48107022e058c65888f9104e182c749809504ce19cc20040198002024c020804900fe006408740498092009409f83ab019d012600995b100490106009800102de42ac03f4025826e0094019c58d027d0096000819d026e004c01281e10156171c0194025802612ac0128093000201fc05b816f011a01047ae4025809204dc09f802500a3165c0a94033ab2a059a012c137053a1c4400980250066078405585c70542059a019c16f098a004c04582a12b8a059a012d00d0001004e009809702f600947fa808c804b004c04b817b1d86223c44d8afb0116518405584c1211a01449374013800201ec0ce816f00fe02cc0378013011608ac1b3401382f612c409f800100fe025c0ce807b0c2e19dc447889b006619cc1408025015611ec225856b002604dc2f784cf075900963398115006a01fc0598055203a324c1078083004a073c0d0918502b2096c0d74083850219cc01a8fc11f4a20f4162802b05921df419682f680df05bc037800080a351e409b40478b963f0c74c9410800300040b540078aa21042000c10d000a0434094813b00a2024c04d8001000e02e40ab400780a2011c04d800102ae024c29b84cf0cb20a7405d80070fca0b4444187d10a12140c0c9830f07ca0f6c1f0809f01c61b52000c09b00a20a7404980470176000423e8083271a1a42041c287015500060aa80932326026c028829d008e02ec041815307f64e340d7842900023f92041cfad02aa14dc2678f9501ea3dfc2428a41034e06a451d8ef314ed011e09d817b0106025c02380ab15c245ca05cc2d11106040414e8f37110649d40c983e507c23f12041c09b00a20a7404980b90106133c02a82dd241a16c40a982d10a1203c2041c4cf00aa0b7401a80bf018a020a078c5b1053a001c04982d111061f442818193061e0f941ed83e1013e1004071c46514ea2a3c0788a76813f14dc267849b0ce2027a062c53702aa03147d68ef701c607ec0c48b2a81e30fcc36940bf82320444267805505ba483429b803502aa) (ReplayFast.packedGroup 6 0x204a2b85150bd5020637e805d000e019402a829d0e2219543ae834505b2515c38782e100ff1c2c37e87b51eaa2d72032c061002e0a2c36f84d300ba001c032849b0da221ac89b406580c2047c02ec01700b9015602a806080bf139404c405d800e017202cc02d00c1001e003816b002e026a003c061016205dc2109027000e05440e4405780c20c2c18b81870ce9015601f84e50295014e81180608097128c030401780c2134400e80af00aa014c00b805b00ae001c14591ad1b9e0164241804b0dbe01943e8805e80cb1b44366849b0c5e116202cc06100aa014c02b805b003a001c8d6828b1b9e005c02c845309363e2402fc15702d501660308055000e150c00284b10ca101569c2806080a70184346828b00dd012e03080af00b611f2012c21f196220ac0124021852a43dc03980a90042015c90993b6803b0074030401f832a02ac0bd805501150076025801f003a43f4268805300b214dc7b4920b09561ddc3ee83171f26005c02d850f1b9e114c22c8561034a120c2ee8ab480a70074037804b1ed2025c032805300bd0196025801f003a016c9938f9301821f74257806480a7007c00e84d1016245fc828805280bf128c060404b803a113c037401f833a060ca0a801d09a2017c037853725be021400f804b02b64892025c0f9067a3b1a00fc08509a2060c00e806f292201fc247807d04ca03040d7853725be3ed40258e012832007ca1f82472416025a025c06f0102012a042c4d103060074037949100fe123c03e8265035e14dc96f8fb500be505420f8803100a0e5c763917f0a1203e40df846f1086380481c836c810306e406881bb0332157c421407f83060074037805f02ba1ea420c9277038e03749ba83c1077608f47d7407d85de1c7a02fc18323b2016600e806e809304840a1805e803b012472f805700b2008400b801f2342060c268801d093212b427090e110be0a4c13281e91d8d0076268845f21fa129c00e80491cbe016402d8021002e468403d819d00fa404c78b8295080101f629f84a7202a116422a904700fa1702024c0052342012203ec6090bfe120a03ac7e502422d5a039c29521ee02a4010805724c648bc0cb40538fba0644029404f809e01fa032c4d104d5014e1f380a8809f02bc030404da53e11b45ad8b72806f010c2fb400b82de018400581af033e00dc0029535012e000427a8128808b16ac0a9403780c2013c01a8001015e01bc27a809700f654d4130800500de12bc27784f708ba43d42e9833701d21ec40af8567093e3e747a98aab0242035406183bf07820f5c07d84131d8d002e022816f00ca01bc030804f2782067c0029535012e00dc26980af00020d8c005842908463f3c3e8833906821a2c044956d028e1124029826502c23bfc90180da8017067c030806f000a02bc000836300e61ee43988eff0f961eec3458147001609940b08b0b009a1572039c061000a02bc000808506c6067c0a3800b04ca058406f8b0b009b03740d58aa4808b05bc030804f000213d401a84f709de025c22e9535095e01ec87a85d301350056257804f08ba13349d5929b002a127430085288057134c13f808720463a8404e80a9004207e2005c25501190026251806880070004900944d017900060308001000a54d400440018006025c000800b00c202bc03f816b00c254d4251809a8013025c001c00300c202bc03f8008800704fc01b84ab19324c8c2298479000600ac1858061015e01fc18b842b006e47cc090831b1e2e0c7c2e18283009a011426885370102482c122818f02064762022c061015e04843f084e3013203bc6b08135008a04aa026c06109560a0c9ee831f06360c2c89d80c70ca100ae2559323006e114c23c8c9900060c6c78b831f062e0c2c0308283009e00ac26990f7052a1944339807d0102013436a86cf10022322015c7e500060c7c01b84ab08a611e464c8061050602bc015804709a214dc065816c805712ac0484003806e12ac2298479264632640308283015e013c00183190056144403a87e500e6011c048c7a524cd01ce2559323006e114c23c8c99062a3c5c18c8283009e134c14c80730daa129c2dc85610f42114203ac4ab264600dc22984791932000c18a8f1700c2013c057812100ea0a6403986cc80eb00dc255845308f247cc03080af02424c8c02780030056144403f8075119201f4af484e30236166409a402b89a206448734003806e12ac229847900c202bc03f802b00061f9421481b1024247cc5f78061015e01fc3f28429036214845f9400380c202bc03f8153000602448a78196812300dc255845308f2024464c400382a600dc255845308f2326403080030123134429b91b1241615842dc87a10bc9000e00184ab264602aa001c4ab26461444015803708a611e464c85c300c202bc03f8091000606bc03080af07e616640924091806e12ac22984791932170c03080af00fe0244001c00301fe04cc04993dd008d024e002804502e5024601b84ab08a611e49918c9900c202bc03f80930b32042c04887290ebe0c2478b8bed0be64f740974091919201f404840939f9e108c1a288c8805700dc255845308f20184057807f0056024c04a8121013e06342a78466813f326403080af00fe00ac0cb85370956134420885b9006e114c23c85610f62450a04ac7a9269e4fc40cb409380c2)) (q (ReplayFast.packedGroup 5 0xdc255808b00c20654017845f0a6e00fa018c073012e015c0b58081001600c40259135026d0206034805680ff1ab403a407d80de001403dc057012d01d602b813080e7005c00e8137009e04f40b74061802e4a540bd83290d8100fe0398060804300840304007807e0182001c061000e000a00ac01500c101b600380748093001c0244047800e011a013c02700c100f601e806080d7001c05640678a520182032c0070285017e487806080bb0adc030405b85e2018202cd54300c1015e03080070181015687b806080a73ebc0304051a4020182021c90900c100de00380bc805f134c030402d800e0482015c29500c1008e0038264803f001c119401b82fa018200bc0070119004e26680608023016c030400f800e01f2004c48500c213347c792c7240224241d48022800f01840078009000e00b400e81370022022c3748050802301840048007005a06540bd80af02de4a5481280aa800f018400786df00ce05ac0038061002e003c36f80110dc2054c26982cf0ce63f04add9549002616acaa2813e800f0184003802a802f0184057816f001e1b7c045801101560874004817b0b9600dc04b401180c202bc0b7800f0dbe022c10e800902f6172c370812702d6022c06c81090c52566c036400f80c2003c00880af02de05ac05584e5231216c4041401180c2003c05580af02de010c004817b000e01ec14e8711003a02c409b9329114620bc13f802b032a165c017929502a6022c21082df041e08a4111806b1eb63fb2007c06100a602c40b5815700c2014c058816b001205ec0a087e50106018402980b12a090026004801d026e003c3738050801f0184053800980c2001414e801b000e1c44007800900c1001e03080070022054c00f8055000a006c00b8061003e001c0a9816b031a167c09b40558022025c003815300aa06bc091817a802f546400b82b8802301840088056803f0184008c177204e565c058801d0022001c057816f02a6065409b87c10146007a02bc05d011e018402e853d0956194400d40558b16018402a93990059006e00d806080ab05e4030401180c20a7438880110c6601bc030894700230184032805500ae005c2cb801080af0184003805f02550156030805b099a019402e8055056e3e3c238862f296e016202ac06100ba001c00b80550dca54640c3850d212e1bf4385945723521ed202ac06104fe018400b8f57099a019402a805d053a1c4402b8faf0a1a425c0c58e7d0102181c254808500fe515a042c06100ba13340328055019101fe38586fd000e1ed403f840e810301840328055053a1c4426680571f5e062c73e870f0dfa017429e92c708e6) (q (ReplayFast.packedGroup 4 0x17c818806e8007002400e8137000600ca004c01901560044001816b0016018c01b805500dd000e00b80030016018c0048f5d0006002c00c800901d6087c0cf8063006e11fc00f8a528013000c0cf800b00c600dc00684af00120064003803900b600f2006c003033e002c03180370026004402c80430032001c02b8097011600340d783f3004205ea006c03900b601e408e4003801a000c007804f042e03fa007c00d00ca000a006c0190155000e00c8007000605ac027800d00e212ac27a8027001e007c93b802d2b0a03645c1400d800605ac02782530022004c242808b012e015c00285cd003e0132001c02302de007c0018039090a2d4c045803900fe00342e68b730d262dda011c04f02d5000e031801f0006170c7f3848523ca294c01180748007018c00f805b0076216c001848516e6294c2168023806e001400e80668007007c00c80070956000c524806d006e007401380490a8a011a001c019000e00f427a8023213601440298003006e06d40d940218212009200cc01700e605ac0058063006e116c10a8019003e00a200cc03100de00c4034817b027e01cc0b5800b00c600dc017802b00d6008400c402b806204fc039816b00560e340224031806200e4039816b0016018c7f38fef09ea00dc10a803f0c82192452c403f80c6) (ReplayFast.packedGroup 3 0x64055819d0016002404b80570026000c00c80070cda10dc0008f5300ba0812000c00b000a002404b80570026012c21b87130752000401b80428017002403e40058006002c002805700be025a005c06f000640c403d815b0006013c0b7801d0022004c006807701ae005c00a801b00a6099c007800a802b12bc84b850d0d120e9a007c013000600640038379086e06bc7a9825507ea52141568f9d10b2216c27b884d008100360019031003a0ae40064001800a01bc0018019000e000401a847709ee13bc2508014801b0674005c00500de056c0018019000e45740a940098006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33574 : (runProg 6 (evenMask 217) (s33574,get4 s33574 0) p33574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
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
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h6 h8 h18 h36 h38 h44 h48 h56 h70 h74 h82 h85 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3295,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z971 91),(R Z4580 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1629,(R Z5774 u36 36),Z1629,Z1629⟩,⟨Z2623,Z7459,Z2623,Z2623⟩⟩,⟨⟨Z187,Z3602,Z187,Z187⟩,⟨(R u85 Z1178 85),(R Z4857 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z1868 u108 108),(R (R Z6090 u6 6) u70 70),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨(R u91 Z557 91),Z3861,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1371 27),(R Z5084 u56 56),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2175 44),(R Z6821 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2935 121)⟩,⟨⟨Z758,Z4271,Z758,Z758⟩,⟨Z1515,(R Z5408 u56 56),Z1515,Z1515⟩,⟨(R Z2429 u112 112),(R (R Z6999 u6 6) u70 70),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,Z4688,Z1021,Z1021⟩,⟨Z1652,(R Z5859 u56 56),Z1652,Z1652⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7662 u104 104),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨Z334,Z3649,Z334,Z334⟩,⟨Z1203,(R (R Z4899 u8 8) u56 56),Z1203,Z1203⟩,⟨(R u101 Z1896 101),Z6454,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2802⟩,⟨⟨Z622,Z3886,Z622,Z622⟩,⟨(R u91 Z1393 91),Z5125,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u48 (R u44 Z2235 44) 48),(R (R Z6900 u6 6) u70 70),(R u48 (R u44 Z2235 44) 48),(R u48 (R u44 Z2235 44) 48)⟩,(R u57 Z2952 57)⟩,⟨⟨Z778,Z4320,Z778,Z778⟩,⟨Z1535,(R Z5470 u36 36),Z1535,Z1535⟩,⟨(R u48 (R u44 Z2446 44) 48),(R (R Z7023 u6 6) u70 70),(R u48 (R u44 Z2446 44) 48),(R u48 (R u44 Z2446 44) 48)⟩,Z3196⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1073 85),(R (R Z4758 u8 8) u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6042 u6 6) u70 70),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2685,(R Z7746 u104 104),Z2685,Z2685⟩⟩,⟨⟨(R u1 Z417 1),Z3746,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1236,Z4934,Z1236,Z1236⟩,⟨(R u37 Z1971 37),Z6552,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2841⟩,⟨⟨Z674,Z4060,Z674,Z674⟩,⟨(R u91 Z1425 91),Z5244,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2316 101),(R (R (R Z6938 u6 6) u70 70) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z820,Z4416,Z820,Z820⟩,⟨Z1552,(R (R Z5547 u36 36) u56 56),Z1552,Z1552⟩,⟨Z2537,Z7118,Z2537,Z2537⟩,Z3219⟩⟩,⟨⟨⟨Z139,Z3563,Z139,Z139⟩,⟨(R u85 Z1130 85),(R Z4800 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1788 u36 36),(R (R Z6068 u6 6) u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2706 37),Z7794,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u74 Z505 74),Z3811,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1253,Z5000,Z1253,Z1253⟩,⟨(R u121 Z2106 121),(R (R Z6713 u6 6) u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2894⟩,⟨⟨(R Z721 u70 70),Z4168,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1496,Z5351,Z1496,Z1496⟩,⟨(R Z2376 u112 112),(R (R Z6981 u6 6) u70 70),(R Z2376 u112 112),(R Z2376 u112 112)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u18 Z896 18),Z4508,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u91 Z1591 91),Z5695,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,Z7161,Z2584,Z2584⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3303,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z980 91),Z4600,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1640,(R Z5780 u36 36),Z1640,Z1640⟩,⟨Z2632,(R Z7466 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z191,Z3616,Z191,Z191⟩,⟨Z1183,(R (R Z4863 u8 8) u36 36),Z1183,Z1183⟩,⟨(R u37 Z1879 37),(R (R Z6095 u6 6) u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2781⟩,⟨⟨(R u44 Z583 44),Z3868,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1380 91),Z5090,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2214,Z6883,Z2214,Z2214⟩,(R u121 Z2939 121)⟩,⟨⟨Z763,Z4284,Z763,Z763⟩,⟨Z1519,Z5416,Z1519,Z1519⟩,⟨(R Z2433 u112 112),(R (R Z7004 u6 6) u70 70),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3174⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1033,Z4704,Z1033,Z1033⟩,⟨Z1656,(R (R Z5953 u6 6) u70 70),Z1656,Z1656⟩,⟨(R (R Z2673 u36 36) u56 56),Z7688,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R Z350 u69 69),Z3665,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1223 u56 56),Z4908,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6486,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2806⟩,⟨⟨Z642,(R (R Z4012 u8 8) u36 36),Z642,Z642⟩,⟨(R u27 Z1397 27),Z5135,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R Z6922 u6 6) u70 70),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u48 Z793 48),Z4348,(R u48 Z793 48),(R u48 Z793 48)⟩,⟨Z1539,Z5478,Z1539,Z1539⟩,⟨(R u48 Z2450 48),(R (R Z7027 u6 6) u70 70),(R u48 Z2450 48),(R u48 Z2450 48)⟩,Z3200⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3470,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4784 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1749,(R (R Z6054 u6 6) u70 70),Z1749,Z1749⟩,⟨Z2689,Z7760,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z443 65),Z3780,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1240,Z4957,Z1240,Z1240⟩,⟨(R u101 Z1995 101),Z6560,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2852⟩,⟨⟨(R Z694 u10 10),Z4080,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1429 91),Z5300,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2325,(R (R Z6943 u6 6) u70 70),Z2325,Z2325⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z827 u112 112),Z4440,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R u27 Z1560 27),Z5595,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2553,Z7135,Z2553,Z2553⟩,Z3236⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3570,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1154,(R Z4807 u8 8),Z1154,Z1154⟩,⟨Z1812,(R (R (R Z6072 u6 6) u70 70) u104 104),Z1812,Z1812⟩,⟨(R u101 Z2732 101),(R Z7808 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 Z509 74),Z3817,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5021,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2119 44),(R (R Z6720 u6 6) u70 70),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z2903⟩,⟨⟨Z729,Z4180,Z729,Z729⟩,⟨Z1503,Z5362,Z1503,Z1503⟩,⟨Z2380,(R (R Z6986 u6 6) u70 70),Z2380,Z2380⟩,(R u57 Z3112 57)⟩,⟨⟨(R u18 Z905 18),Z4524,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u91 Z1598 91),(R (R Z5713 u36 36) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2591 u82 82),Z7360,(R Z2591 u82 82),(R Z2591 u82 82)⟩,(R u48 Z3267 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3312,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u18 Z992 18),Z4628,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1644,(R Z5792 u56 56),Z1644,Z1644⟩,⟨Z2644,Z7477,Z2644,Z2644⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3633,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1188 85),(R Z4871 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1885 37),Z6130,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2790⟩,⟨⟨(R u74 Z593 74),Z3876,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1384 91),Z5102,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2221 u108 108),(R (R Z6891 u6 6) u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2943 121)⟩,⟨⟨Z770,Z4301,Z770,Z770⟩,⟨Z1527,(R Z5439 u56 56),Z1527,Z1527⟩,⟨(R u48 Z2438 48),(R (R Z7008 u6 6) u70 70),(R u48 Z2438 48),(R u48 Z2438 48)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1037 u82 82),(R Z4720 u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5986,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2677,Z7696,Z2677,Z2677⟩⟩,⟨⟨Z387,Z3690,Z387,Z387⟩,⟨(R (R Z1227 u8 8) u56 56),Z4916,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z1957 u70 70) u104 104),Z6512,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,(R Z2829 u56 56)⟩,⟨⟨Z656,(R Z4032 u8 8),Z656,Z656⟩,⟨(R u27 Z1401 27),Z5162,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2290 37),(R (R Z6927 u6 6) u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z805,Z4364,Z805,Z805⟩,⟨Z1543,Z5496,Z1543,Z1543⟩,⟨(R u48 (R u44 Z2454 44) 48),(R (R Z7031 u6 6) u70 70),(R u48 (R u44 Z2454 44) 48),(R u48 (R u44 Z2454 44) 48)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4788 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1759,(R (R Z6060 u6 6) u70 70),Z1759,Z1759⟩,⟨Z2693,Z7764,Z2693,Z2693⟩⟩,⟨⟨(R u74 Z489 74),Z3787,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1244,Z4967,Z1244,Z1244⟩,⟨(R u101 Z1999 101),(R Z6572 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2856⟩,⟨⟨Z701,(R Z4108 u56 56),Z701,Z701⟩,⟨(R Z1469 u21 21),Z5316,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u48 Z2342 48),(R (R Z6972 u6 6) u70 70),(R u48 Z2342 48),(R u48 Z2342 48)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4460,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u27 Z1570 27),(R Z5616 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u18 Z2560 18),Z7140,(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3245⟩⟩,⟨⟨⟨Z174,Z3577,Z174,Z174⟩,⟨Z1167,(R Z4827 u8 8),Z1167,Z1167⟩,⟨Z1817,(R (R Z6080 u6 6) u70 70),Z1817,Z1817⟩,⟨(R u101 Z2740 101),(R Z7814 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3825,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5043 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u74 Z2152 74),(R (R Z6725 u6 6) u70 70),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R Z2911 u104 104)⟩,⟨⟨Z747,Z4224,Z747,Z747⟩,⟨Z1507,(R Z5374 u36 36),Z1507,Z1507⟩,⟨(R u48 Z2389 48),(R (R Z6990 u6 6) u70 70),(R u48 Z2389 48),(R u48 Z2389 48)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u18 Z909 18),Z4544,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1617,Z5727,Z1617,Z1617⟩,⟨Z2595,Z7428,Z2595,Z2595⟩,(R u48 Z3274 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3316 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1003 18),Z4648,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1648,(R Z5828 u56 56),Z1648,Z1648⟩,⟨Z2649,Z7646,Z2649,Z2649⟩⟩,⟨⟨(R Z323 u8 8),Z3641,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1194,(R (R Z4890 u8 8) u56 56),Z1194,Z1194⟩,⟨(R u101 Z1891 101),Z6150,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2796⟩,⟨⟨(R u74 Z605 74),Z3881,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1389 91),Z5121,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2227 44),(R (R Z6896 u6 6) u70 70),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z774,Z4307,Z774,Z774⟩,⟨Z1531,Z5452,Z1531,Z1531⟩,⟨(R u48 (R u44 Z2442 44) 48),(R (R (R Z7013 u6 6) u70 70) u104 104),(R u48 (R u44 Z2442 44) 48),(R u48 (R u44 Z2442 44) 48)⟩,Z3192⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3390,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1041 u82 82),(R Z4735 u8 8),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6030 u6 6) u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2681,Z7739,Z2681,Z2681⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z3697,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1232,Z4921,Z1232,Z1232⟩,⟨(R u37 Z1961 37),(R Z6538 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2836⟩,⟨⟨(R Z668 u69 69),(R Z4044 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1421 91),Z5180,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2307 101),(R (R Z6934 u6 6) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z811,Z4404,Z811,Z811⟩,⟨Z1547,Z5506,Z1547,Z1547⟩,⟨(R u121 Z2519 121),(R (R Z7035 u6 6) u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1110,(R (R Z4795 u8 8) u56 56),Z1110,Z1110⟩,⟨Z1763,(R (R Z6064 u6 6) u70 70),Z1763,Z1763⟩,⟨Z2697,(R Z7775 u104 104),Z2697,Z2697⟩⟩,⟨⟨(R u74 Z499 74),Z3794,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1249,(R Z4992 u36 36),Z1249,Z1249⟩,⟨Z2086,(R Z6618 u104 104),Z2086,Z2086⟩,Z2887⟩,⟨⟨(R u74 Z709 74),Z4140,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u85 Z1481 85),Z5340,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2361,(R (R Z6977 u6 6) u70 70),Z2361,Z2361⟩,(R Z3099 u108 108)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4492,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1584 91),(R Z5659 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2573,(R Z7147 u104 104),Z2573,Z2573⟩,Z3257⟩⟩,⟨⟨⟨Z182,Z3591,Z182,Z182⟩,⟨(R Z1174 u21 21),(R Z4850 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1860,(R (R Z6085 u6 6) u70 70),Z1860,Z1860⟩,Z2753⟩,⟨⟨(R u91 Z548 91),Z3854,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u74 Z1345 74),Z5070,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2163 74),(R (R Z6729 u6 6) u70 70),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2931 121)⟩,⟨⟨Z753,Z4260,Z753,Z753⟩,⟨Z1511,(R Z5379 u36 36),Z1511,Z1511⟩,⟨Z2424,(R (R Z6995 u6 6) u70 70),Z2424,Z2424⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z954 27),(R Z4560 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1624,(R Z5762 u36 36),Z1624,Z1624⟩,⟨Z2616,Z7449,Z2616,Z2616⟩,(R u48 Z3283 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3297,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z973 91),(R Z4584 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1631,(R (R Z5775 u36 36) u56 56),Z1631,Z1631⟩,⟨Z2626,(R Z7462 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z188,Z3613,Z188,Z188⟩,⟨Z1180,(R (R Z4859 u8 8) u36 36),Z1180,Z1180⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6092 u6 6) u70 70),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2778 u38 38)⟩,⟨⟨(R u91 Z558 91),Z3862,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1377 27),Z5085,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2207,(R Z6859 u104 104),Z2207,Z2207⟩,(R u121 Z2936 121)⟩,⟨⟨Z759,Z4272,Z759,Z759⟩,⟨Z1516,(R Z5412 u56 56),Z1516,Z1516⟩,⟨(R Z2430 u112 112),(R (R Z7000 u6 6) u70 70),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,Z4692,Z1022,Z1022⟩,⟨Z1653,(R Z5869 u56 56),Z1653,Z1653⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7663 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R Z347 u69 69),Z3651,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1206,(R (R Z4900 u8 8) u56 56),Z1206,Z1206⟩,⟨(R u101 Z1898 101),Z6456,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2803⟩,⟨⟨Z628,(R Z3976 u8 8),Z628,Z628⟩,⟨Z1394,Z5127,Z1394,Z1394⟩,⟨(R u48 (R u44 Z2236 44) 48),(R (R Z6917 u6 6) u70 70),(R u48 (R u44 Z2236 44) 48),(R u48 (R u44 Z2236 44) 48)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u48 Z784 48),Z4324,(R u48 Z784 48),(R u48 Z784 48)⟩,⟨Z1536,(R Z5472 u36 36),Z1536,Z1536⟩,⟨(R u48 (R u44 Z2447 44) 48),(R (R Z7024 u6 6) u70 70),(R u48 (R u44 Z2447 44) 48),(R u48 (R u44 Z2447 44) 48)⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1079 85),(R Z4768 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6043 u6 6) u70 70),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2686,Z7755,Z2686,Z2686⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3747,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1237,Z4935,Z1237,Z1237⟩,⟨(R u37 Z1972 37),Z6554,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2845⟩,⟨⟨Z675,Z4064,Z675,Z675⟩,⟨(R u91 Z1426 91),Z5249,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2317 101),(R (R Z6940 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z824,Z4424,Z824,Z824⟩,⟨(R u27 Z1554 27),Z5587,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R Z7129 u104 104),Z2541,Z2541⟩,Z3232⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z1136,(R Z4801 u8 8),Z1136,Z1136⟩,⟨Z1796,(R (R (R Z6069 u6 6) u70 70) u104 104),Z1796,Z1796⟩,⟨(R u37 Z2708 37),(R Z7803 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u74 Z506 74),Z3813,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1254,(R Z5013 u36 36),Z1254,Z1254⟩,⟨(R u121 Z2109 121),(R (R Z6715 u6 6) u70 70),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2896⟩,⟨⟨Z724,Z4172,Z724,Z724⟩,⟨Z1500,Z5352,Z1500,Z1500⟩,⟨(R Z2377 u112 112),(R (R Z6982 u6 6) u70 70),(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3105⟩,⟨⟨(R u18 Z898 18),Z4512,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u91 Z1592 91),Z5699,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2588,Z7164,Z2588,Z2588⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3305,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z982 91),(R Z4608 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1641,(R (R Z5783 u36 36) u56 56),Z1641,Z1641⟩,⟨Z2639,(R Z7467 u104 104),Z2639,Z2639⟩⟩,⟨⟨Z192,Z3619,Z192,Z192⟩,⟨Z1184,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1184,Z1184⟩,⟨(R u37 Z1880 37),(R (R Z6096 u6 6) u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2783⟩,⟨⟨(R u44 Z585 44),Z3873,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1381 91),Z5091,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2217 u108 108),(R (R Z6886 u6 6) u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z764,Z4292,Z764,Z764⟩,⟨Z1520,Z5417,Z1520,Z1520⟩,⟨Z2434,(R (R Z7005 u6 6) u70 70),Z2434,Z2434⟩,Z3178⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3353,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1034,Z4708,Z1034,Z1034⟩,⟨Z1657,(R (R Z5954 u6 6) u70 70),Z1657,Z1657⟩,⟨Z2674,Z7691,Z2674,Z2674⟩⟩,⟨⟨(R Z352 u69 69),Z3668,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4909,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1936 101),Z6494,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2819⟩,⟨⟨Z643,(R Z4016 u8 8),Z643,Z643⟩,⟨(R u27 Z1398 27),Z5136,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,(R (R Z6923 u6 6) u70 70),Z2276,Z2276⟩,(R u121 Z2975 121)⟩,⟨⟨(R u48 Z796 48),Z4352,(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1540,(R Z5484 u56 56),Z1540,Z1540⟩,⟨(R u48 Z2451 48),(R (R Z7028 u6 6) u70 70),(R u48 Z2451 48),(R u48 Z2451 48)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3472,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4785 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1750,(R (R Z6055 u6 6) u70 70),Z1750,Z1750⟩,⟨Z2690,Z7761,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z447 65),Z3783,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1241,Z4960,Z1241,Z1241⟩,⟨(R u101 Z1996 101),Z6562,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2853⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R Z4084 u36 36),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u91 Z1430 91),Z5310,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2329,(R (R Z6944 u6 6) u70 70),Z2329,Z2329⟩,Z3052⟩,⟨⟨(R Z828 u112 112),Z4448,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u27 Z1564 27),Z5596,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u18 Z2554 18),Z7136,(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3239⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3572,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1155,(R (R Z4809 u8 8) u56 56),Z1155,Z1155⟩,⟨Z1813,(R (R Z6077 u6 6) u70 70),Z1813,Z1813⟩,⟨(R u101 Z2734 101),(R Z7810 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 Z510 74),Z3818,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5026,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2128 44),(R (R Z6721 u6 6) u70 70),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R Z2908 u104 104)⟩,⟨⟨Z733,Z4184,Z733,Z733⟩,⟨Z1504,Z5370,Z1504,Z1504⟩,⟨(R Z2381 u112 112),(R (R Z6987 u6 6) u70 70),(R Z2381 u112 112),(R Z2381 u112 112)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u18 Z906 18),Z4532,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1606,(R Z5716 u36 36),Z1606,Z1606⟩,⟨(R Z2592 u82 82),(R Z7372 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3313 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u18 Z1000 18),(R Z4636 u56 56),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1645,Z5793,Z1645,Z1645⟩,⟨Z2645,Z7478,Z2645,Z2645⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨(R u85 Z1189 85),(R (R Z4872 u8 8) u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6136,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2792⟩,⟨⟨Z596,Z3877,Z596,Z596⟩,⟨(R u91 Z1385 91),Z5112,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2222,(R (R Z6892 u6 6) u70 70),Z2222,Z2222⟩,(R u121 Z2944 121)⟩,⟨⟨Z771,Z4303,Z771,Z771⟩,⟨Z1528,Z5441,Z1528,Z1528⟩,⟨(R u48 Z2439 48),(R (R (R Z7010 u6 6) u70 70) u104 104),(R u48 Z2439 48),(R u48 Z2439 48)⟩,Z3186⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3384,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1038 u82 82),Z4724,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5996,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2678,Z7702,Z2678,Z2678⟩⟩,⟨⟨Z396,Z3691,Z396,Z396⟩,⟨Z1229,(R Z4917 u56 56),Z1229,Z1229⟩,⟨Z1958,Z6526,Z1958,Z1958⟩,(R Z2830 u56 56)⟩,⟨⟨Z660,(R (R Z4033 u8 8) u56 56),Z660,Z660⟩,⟨(R u27 Z1402 27),(R Z5168 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2291 37),(R (R Z6929 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z806,Z4368,Z806,Z806⟩,⟨Z1544,Z5500,Z1544,Z1544⟩,⟨(R u48 Z2455 48),(R (R Z7032 u6 6) u70 70),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R (R Z4789 u8 8) u36 36),Z1095,Z1095⟩,⟨Z1760,(R (R Z6061 u6 6) u70 70),Z1760,Z1760⟩,⟨Z2694,Z7768,Z2694,Z2694⟩⟩,⟨⟨(R u74 Z492 74),Z3789,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1245,Z4977,Z1245,Z1245⟩,⟨(R u101 Z2000 101),(R Z6610 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2857⟩,⟨⟨(R u74 Z703 74),Z4112,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1470,(R Z5317 u36 36),Z1470,Z1470⟩,⟨(R u48 Z2345 48),(R (R Z6973 u6 6) u70 70),(R u48 Z2345 48),(R u48 Z2345 48)⟩,Z3074⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4464,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u27 Z1571 27),(R Z5639 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2562,Z7142,Z2562,Z2562⟩,Z3246⟩⟩,⟨⟨⟨Z176,Z3578,Z176,Z176⟩,⟨Z1168,(R Z4838 u8 8),Z1168,Z1168⟩,⟨Z1847,(R (R Z6081 u6 6) u70 70),Z1847,Z1847⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7817 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3830,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5049,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2160,(R (R Z6726 u6 6) u70 70),Z2160,Z2160⟩,(R u57 Z2923 57)⟩,⟨⟨Z749,Z4244,Z749,Z749⟩,⟨Z1508,(R Z5376 u36 36),Z1508,Z1508⟩,⟨(R u48 Z2392 48),(R (R Z6991 u6 6) u70 70),(R u48 Z2392 48),(R u48 Z2392 48)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z941 27),Z4548,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1620,(R Z5747 u56 56),Z1620,Z1620⟩,⟨Z2600,Z7430,Z2600,Z2600⟩,(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1004 18),Z4676,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨Z1649,(R Z5832 u56 56),Z1649,Z1649⟩,⟨Z2651,Z7648,Z2651,Z2651⟩⟩,⟨⟨(R Z324 u8 8),Z3642,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1199,(R (R Z4894 u8 8) u56 56),Z1199,Z1199⟩,⟨(R u101 Z1892 101),Z6250,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2797⟩,⟨⟨Z608,Z3882,Z608,Z608⟩,⟨(R u91 Z1390 91),Z5122,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u48 (R u44 Z2229 44) 48),(R (R Z6897 u6 6) u70 70),(R u48 (R u44 Z2229 44) 48),(R u48 (R u44 Z2229 44) 48)⟩,(R u57 Z2948 57)⟩,⟨⟨Z775,Z4308,Z775,Z775⟩,⟨Z1532,(R Z5460 u56 56),Z1532,Z1532⟩,⟨(R u48 Z2443 48),(R (R (R Z7014 u6 6) u70 70) u104 104),(R u48 Z2443 48),(R u48 Z2443 48)⟩,Z3193⟩⟩,⟨⟨⟨Z88,Z3433,Z88,Z88⟩,⟨(R u85 Z1069 85),(R (R Z4741 u8 8) u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6032 u6 6) u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2682,Z7740,Z2682,Z2682⟩⟩,⟨⟨(R Z404 u104 104),Z3729,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1233,Z4923,Z1233,Z1233⟩,⟨(R u37 Z1962 37),(R Z6540 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2837⟩,⟨⟨(R Z669 u69 69),(R Z4048 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1422 91),Z5184,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2310 101),(R (R Z6935 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z814,(R Z4407 u56 56),Z814,Z814⟩,⟨Z1549,Z5523,Z1549,Z1549⟩,⟨(R u121 Z2523 121),(R (R Z7036 u6 6) u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 Z1113 18),(R Z4796 u8 8),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z1765,(R (R Z6065 u6 6) u70 70),Z1765,Z1765⟩,⟨Z2698,Z7784,Z2698,Z2698⟩⟩,⟨⟨(R u74 Z500 74),Z3795,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1250,Z4994,Z1250,Z1250⟩,⟨(R u121 Z2093 121),(R Z6624 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2889⟩,⟨⟨(R u74 Z710 74),Z4148,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u85 Z1482 85),Z5341,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2362,(R (R Z6978 u6 6) u70 70),Z2362,Z2362⟩,Z3100⟩,⟨⟨(R u18 Z884 18),Z4496,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R u91 Z1585 91),Z5661,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2578,(R Z7148 u104 104),Z2578,Z2578⟩,Z3258⟩⟩,⟨⟨⟨Z183,Z3593,Z183,Z183⟩,⟨(R u85 Z1175 85),(R Z4851 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6086 u6 6) u70 70),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2771⟩,⟨⟨(R u91 Z550 91),Z3858,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u74 Z1352 74),Z5075,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2164 u108 108),(R (R Z6730 u6 6) u70 70),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2932 121)⟩,⟨⟨Z754,Z4264,Z754,Z754⟩,⟨Z1512,Z5385,Z1512,Z1512⟩,⟨Z2425,(R (R Z6996 u6 6) u70 70),Z2425,Z2425⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z964 91),(R Z4568 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1626,(R Z5763 u36 36),Z1626,Z1626⟩,⟨Z2618,Z7451,Z2618,Z2618⟩,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3299,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z977 91),(R Z4588 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1634,(R Z5776 u36 36),Z1634,Z1634⟩,⟨Z2627,(R Z7463 u104 104),Z2627,Z2627⟩⟩,⟨⟨Z189,Z3614,Z189,Z189⟩,⟨Z1181,(R (R Z4860 u8 8) u36 36),Z1181,Z1181⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6093 u6 6) u70 70),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨Z560,Z3864,Z560,Z560⟩,⟨(R u91 Z1378 91),Z5086,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2209,Z6875,Z2209,Z2209⟩,(R u121 Z2937 121)⟩,⟨⟨Z760,(R Z4276 u36 36),Z760,Z760⟩,⟨Z1517,(R Z5414 u56 56),Z1517,Z1517⟩,⟨(R Z2431 u112 112),(R (R (R Z7001 u6 6) u70 70) u104 104),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3172⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,(R Z4696 u56 56),Z1025,Z1025⟩,⟨Z1654,(R Z5870 u56 56),Z1654,Z1654⟩,⟨(R Z2671 u36 36),Z7680,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z348 u69 69),Z3661,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1212,Z4906,Z1212,Z1212⟩,⟨(R u101 Z1899 101),(R Z6462 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2804⟩,⟨⟨Z631,(R Z3988 u8 8),Z631,Z631⟩,⟨(R u27 Z1395 27),Z5130,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2239 44),(R (R Z6920 u6 6) u70 70),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u48 Z787 48),Z4328,(R u48 Z787 48),(R u48 Z787 48)⟩,⟨Z1537,Z5475,Z1537,Z1537⟩,⟨(R u48 (R u44 Z2448 44) 48),(R (R Z7025 u6 6) u70 70),(R u48 (R u44 Z2448 44) 48),(R u48 (R u44 Z2448 44) 48)⟩,Z3198⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1081 85),(R Z4769 u8 8),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6044 u6 6) u70 70),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2687,Z7756,Z2687,Z2687⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3756,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1238,Z4940,Z1238,Z1238⟩,⟨(R u37 Z1973 37),Z6556,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2847⟩,⟨⟨Z681,Z4068,Z681,Z681⟩,⟨(R u91 Z1427 91),Z5255,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2320 101),(R (R Z6941 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z825 u112 112),Z4428,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R u27 Z1558 27),Z5589,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u18 Z2545 18),Z7131,(R u18 Z2545 18),(R u18 Z2545 18)⟩,Z3233⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3566,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1147 u70 70) u82 82),(R Z4802 u8 8),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1799,(R (R (R Z6070 u6 6) u70 70) u104 104),Z1799,Z1799⟩,⟨(R u37 Z2714 37),(R Z7804 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 Z507 74),Z3814,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5016 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,(R (R Z6716 u6 6) u70 70),Z2112,Z2112⟩,Z2898⟩,⟨⟨Z726,(R Z4175 u56 56),Z726,Z726⟩,⟨Z1501,Z5360,Z1501,Z1501⟩,⟨(R Z2378 u112 112),(R (R Z6983 u6 6) u70 70),(R Z2378 u112 112),(R Z2378 u112 112)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u18 Z901 18),(R Z4516 u36 36),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u91 Z1596 91),(R Z5703 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2589 u82 82),Z7347,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3308,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z985,Z4612,Z985,Z985⟩,⟨Z1642,(R (R Z5784 u36 36) u56 56),Z1642,Z1642⟩,⟨Z2641,Z7474,Z2641,Z2641⟩⟩,⟨⟨Z193,Z3620,Z193,Z193⟩,⟨(R u85 Z1186 85),(R (R Z4865 u8 8) u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1881 37),(R (R Z6098 u6 6) u70 70),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2784⟩,⟨⟨(R Z586 u10 10),Z3874,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1382 91),(R Z5098 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2219 u108 108),(R (R Z6889 u6 6) u70 70),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2941 121)⟩,⟨⟨Z765,Z4296,Z765,Z765⟩,⟨Z1524,Z5431,Z1524,Z1524⟩,⟨(R u48 (R u44 Z2436 44) 48),(R (R Z7006 u6 6) u70 70),(R u48 (R u44 Z2436 44) 48),(R u48 (R u44 Z2436 44) 48)⟩,Z3180⟩⟩,⟨⟨⟨Z35,Z3357,Z35,Z35⟩,⟨Z1035,(R Z4712 u56 56),Z1035,Z1035⟩,⟨Z1658,(R (R Z5956 u6 6) u70 70),Z1658,Z1658⟩,⟨Z2675,Z7693,Z2675,Z2675⟩⟩,⟨⟨Z384,Z3670,Z384,Z384⟩,⟨(R (R Z1225 u8 8) u56 56),Z4912,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1937 101),Z6496,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2824⟩,⟨⟨Z644,(R Z4020 u8 8),Z644,Z644⟩,⟨(R u27 Z1399 27),(R Z5138 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2278 37),(R (R (R Z6924 u6 6) u70 70) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z798 u8 8),(R Z4356 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1541,Z5494,Z1541,Z1541⟩,⟨(R u48 (R u44 Z2452 44) 48),(R (R Z7029 u6 6) u70 70),(R u48 (R u44 Z2452 44) 48),(R u48 (R u44 Z2452 44) 48)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4786 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1752,(R (R Z6056 u6 6) u70 70),Z1752,Z1752⟩,⟨Z2691,Z7762,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z450 65),Z3784,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1242,(R Z4962 u56 56),Z1242,Z1242⟩,⟨(R u101 Z1997 101),Z6564,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2854⟩,⟨⟨(R u74 Z698 74),Z4088,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1446,Z5314,Z1446,Z1446⟩,⟨(R u48 Z2333 48),(R (R Z6945 u6 6) u70 70),(R u48 Z2333 48),(R u48 Z2333 48)⟩,(R u44 Z3066 44)⟩,⟨⟨(R Z829 u112 112),Z4452,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u27 Z1565 27),(R Z5604 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u18 Z2557 18),(R Z7137 u104 104),(R u18 Z2557 18),(R u18 Z2557 18)⟩,Z3240⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3574,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1156,(R Z4810 u8 8),Z1156,Z1156⟩,⟨Z1814,(R (R Z6078 u6 6) u70 70),Z1814,Z1814⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7811 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u74 Z511 74),Z3823,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5032 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2148,(R (R Z6722 u6 6) u70 70),Z2148,Z2148⟩,(R Z2909 u104 104)⟩,⟨⟨Z735,Z4212,Z735,Z735⟩,⟨Z1505,Z5371,Z1505,Z1505⟩,⟨Z2382,(R (R Z6988 u6 6) u70 70),Z2382,Z2382⟩,(R u57 Z3118 57)⟩,⟨⟨(R u18 Z907 18),Z4536,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨Z1608,Z5720,Z1608,Z1608⟩,⟨(R Z2593 u82 82),Z7424,(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u48 Z3270 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3314 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u18 Z1001 18),Z4640,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1646,(R Z5811 u56 56),Z1646,Z1646⟩,⟨Z2646,Z7482,Z2646,Z2646⟩⟩,⟨⟨(R Z321 u8 8),Z3637,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1190 85),(R Z4878 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1889 101),(R Z6138 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2794⟩,⟨⟨(R u74 Z602 74),Z3879,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1387 91),Z5115,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u48 (R u44 Z2224 44) 48),(R (R (R Z6893 u6 6) u70 70) u104 104),(R u48 (R u44 Z2224 44) 48),(R u48 (R u44 Z2224 44) 48)⟩,(R u121 Z2945 121)⟩,⟨⟨Z772,Z4304,Z772,Z772⟩,⟨Z1529,Z5443,Z1529,Z1529⟩,⟨(R u48 (R u44 Z2440 44) 48),(R (R (R Z7011 u6 6) u70 70) u104 104),(R u48 (R u44 Z2440 44) 48),(R u48 (R u44 Z2440 44) 48)⟩,Z3187⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3385,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1039 u82 82),Z4728,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5998 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2679,(R Z7733 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3694,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1230,Z4918,Z1230,Z1230⟩,⟨(R u37 Z1959 37),Z6534,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2831 u56 56)⟩,⟨⟨(R Z665 u69 69),(R (R Z4036 u8 8) u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1403 27),Z5169,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2294 37),(R (R Z6930 u6 6) u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z808,Z4380,Z808,Z808⟩,⟨Z1545,(R Z5503 u56 56),Z1545,Z1545⟩,⟨(R u57 Z2490 57),(R (R Z7033 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z1106 18),(R Z4791 u8 8),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1761,(R (R Z6062 u6 6) u70 70),Z1761,Z1761⟩,⟨Z2695,(R Z7771 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u74 Z495 74),Z3792,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1247,Z4979,Z1247,Z1247⟩,⟨(R Z2009 u104 104),(R Z6614 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2858⟩,⟨⟨(R u74 Z704 74),Z4116,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1475 85),Z5321,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2348,(R (R (R Z6974 u6 6) u70 70) u104 104),Z2348,Z2348⟩,Z3089⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4468,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1572 27),(R Z5648 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2568,Z7143,Z2568,Z2568⟩,Z3247⟩⟩,⟨⟨⟨Z179,Z3579,Z179,Z179⟩,⟨(R Z1169 u21 21),(R (R Z4839 u8 8) u36 36),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1848,(R (R Z6083 u6 6) u70 70),Z1848,Z1848⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7836,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3835,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,(R Z5051 u56 56),Z1307,Z1307⟩,⟨(R u74 Z2161 74),(R (R Z6727 u6 6) u70 70),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u57 Z2929 57)⟩,⟨⟨Z751,Z4252,Z751,Z751⟩,⟨Z1509,(R Z5377 u36 36),Z1509,Z1509⟩,⟨Z2398,(R (R Z6992 u6 6) u70 70),Z2398,Z2398⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z945 27),Z4552,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1621,(R Z5748 u56 56),Z1621,Z1621⟩,⟨Z2601,Z7431,Z2601,Z2601⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z1005 18),(R Z4680 u56 56),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1650,(R Z5853 u56 56),Z1650,Z1650⟩,⟨Z2656,Z7649,Z2656,Z2656⟩⟩,⟨⟨Z326,Z3644,Z326,Z326⟩,⟨Z1201,(R Z4895 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1894 101),(R Z6262 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2800⟩,⟨⟨(R Z616 u108 108),Z3883,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1391 91),(R Z5123 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u48 (R u44 Z2230 44) 48),(R (R Z6898 u6 6) u70 70),(R u48 (R u44 Z2230 44) 48),(R u48 (R u44 Z2230 44) 48)⟩,(R u57 Z2950 57)⟩,⟨⟨Z776,Z4312,Z776,Z776⟩,⟨Z1533,Z5462,Z1533,Z1533⟩,⟨(R u48 Z2444 48),(R (R (R Z7015 u6 6) u70 70) u104 104),(R u48 Z2444 48),(R u48 Z2444 48)⟩,Z3194⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1070 85),(R Z4746 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6040 u6 6) u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2683,(R Z7744 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3742,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1234,Z4924,Z1234,Z1234⟩,⟨(R u37 Z1969 37),Z6548,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2839⟩,⟨⟨(R Z670 u69 69),Z4052,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1423 91),Z5202,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2311 101),(R (R Z6936 u6 6) u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z815,(R Z4408 u56 56),Z815,Z815⟩,⟨Z1550,Z5526,Z1550,Z1550⟩,⟨(R u121 Z2525 121),Z7072,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3550,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1123 85),(R Z4797 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1786 u36 36),(R (R Z6066 u6 6) u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,Z7785,Z2700,Z2700⟩⟩,⟨⟨(R u74 Z501 74),Z3799,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1251,Z4997,Z1251,Z1251⟩,⟨(R u121 Z2096 121),(R Z6626 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2890⟩,⟨⟨Z713,(R Z4152 u36 36),Z713,Z713⟩,⟨(R u85 Z1487 85),Z5349,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2365,(R (R Z6979 u6 6) u70 70),Z2365,Z2365⟩,(R Z3101 u108 108)⟩,⟨⟨(R u18 Z887 18),(R Z4500 u56 56),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u91 Z1586 91),Z5675,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2579,(R Z7150 u104 104),Z2579,Z2579⟩,Z3259⟩⟩,⟨⟨⟨Z185,Z3595,Z185,Z185⟩,⟨(R u85 Z1176 85),(R (R Z4855 u8 8) u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6087 u6 6) u70 70),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨(R u91 Z554 91),Z3859,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1355 u82 82),Z5076,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2170,Z6784,Z2170,Z2170⟩,(R u121 Z2933 121)⟩,⟨⟨Z755,Z4268,Z755,Z755⟩,⟨Z1513,(R Z5393 u56 56),Z1513,Z1513⟩,⟨Z2427,(R (R Z6997 u6 6) u70 70),Z2427,Z2427⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z967 91),(R Z4572 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1627,(R (R Z5764 u36 36) u56 56),Z1627,Z1627⟩,⟨Z2620,Z7452,Z2620,Z2620⟩,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3301,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z979 91),Z4592,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1635,(R (R Z5779 u36 36) u56 56),Z1635,Z1635⟩,⟨Z2630,(R Z7464 u104 104),Z2630,Z2630⟩⟩,⟨⟨Z190,Z3615,Z190,Z190⟩,⟨Z1182,(R (R Z4862 u8 8) u36 36),Z1182,Z1182⟩,⟨(R u37 Z1878 37),(R (R Z6094 u6 6) u70 70),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2780⟩,⟨⟨Z565,Z3866,Z565,Z565⟩,⟨(R u91 Z1379 91),Z5089,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2211,Z6876,Z2211,Z2211⟩,(R u121 Z2938 121)⟩,⟨⟨Z761,Z4280,Z761,Z761⟩,⟨Z1518,Z5415,Z1518,Z1518⟩,⟨(R Z2432 u112 112),(R (R Z7003 u6 6) u70 70),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3173⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z4700,Z1032,Z1032⟩,⟨Z1655,(R Z5871 u56 56),Z1655,Z1655⟩,⟨(R (R Z2672 u36 36) u56 56),Z7682,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R Z349 u69 69),Z3663,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1222 u8 8),Z4907,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1901 101),Z6480,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2805⟩,⟨⟨Z640,(R Z4008 u8 8),Z640,Z640⟩,⟨(R u27 Z1396 27),(R Z5134 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u48 (R u44 Z2242 44) 48),(R (R Z6921 u6 6) u70 70),(R u48 (R u44 Z2242 44) 48),(R u48 (R u44 Z2242 44) 48)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u48 Z790 48),(R Z4332 u36 36),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨Z1538,(R Z5477 u56 56),Z1538,Z1538⟩,⟨(R u48 Z2449 48),(R (R Z7026 u6 6) u70 70),(R u48 Z2449 48),(R u48 Z2449 48)⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1083 85),(R Z4773 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1737 u38 38),(R (R Z6053 u6 6) u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2688,Z7759,Z2688,Z2688⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3763,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1239,Z4947,Z1239,Z1239⟩,⟨(R u37 Z1974 37),Z6558,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2850⟩,⟨⟨Z687,Z4076,Z687,Z687⟩,⟨(R u91 Z1428 91),(R Z5288 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2322 101),(R (R Z6942 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z826 u112 112),(R Z4432 u36 36),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u27 Z1559 27),(R Z5594 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u18 Z2551 18),Z7133,(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3234⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3569,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1148,(R (R Z4803 u8 8) u36 36),Z1148,Z1148⟩,⟨Z1811,(R (R (R Z6071 u6 6) u70 70) u104 104),Z1811,Z1811⟩,⟨(R u101 Z2729 101),(R Z7807 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 Z508 74),Z3816,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5018 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R (R Z6719 u6 6) u70 70),Z2117,Z2117⟩,Z2900⟩,⟨⟨Z728,(R Z4176 u56 56),Z728,Z728⟩,⟨Z1502,Z5361,Z1502,Z1502⟩,⟨(R Z2379 u112 112),(R (R (R Z6984 u6 6) u70 70) u104 104),(R Z2379 u112 112),(R Z2379 u112 112)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u18 Z904 18),Z4520,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u91 Z1597 91),Z5705,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2590 u82 82),Z7358,(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3311 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,Z4616,Z989,Z989⟩,⟨Z1643,(R (R Z5785 u36 36) u56 56),Z1643,Z1643⟩,⟨Z2642,Z7475,Z2642,Z2642⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3632,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1187 85),(R (R Z4867 u8 8) u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1883 37),(R (R Z6100 u6 6) u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2788⟩,⟨⟨(R u74 Z592 74),Z3875,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1383 91),Z5100,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2220 u108 108),(R (R Z6890 u6 6) u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z768,(R Z4300 u56 56),Z768,Z768⟩,⟨Z1526,Z5432,Z1526,Z1526⟩,⟨(R u48 Z2437 48),(R (R Z7007 u6 6) u70 70),(R u48 Z2437 48),(R u48 Z2437 48)⟩,Z3181⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3359,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1036 u82 82),(R Z4716 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1659,Z5958,Z1659,Z1659⟩,⟨Z2676,Z7695,Z2676,Z2676⟩⟩,⟨⟨Z385,Z3689,Z385,Z385⟩,⟨(R (R Z1226 u8 8) u56 56),Z4913,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1939 101),Z6510,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R Z2827 u56 56)⟩,⟨⟨Z648,(R Z4028 u8 8),Z648,Z648⟩,⟨(R u27 Z1400 27),(R Z5156 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),(R (R Z6926 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z804,Z4360,Z804,Z804⟩,⟨Z1542,(R Z5495 u56 56),Z1542,Z1542⟩,⟨(R u48 (R u44 Z2453 44) 48),(R (R Z7030 u6 6) u70 70),(R u48 (R u44 Z2453 44) 48),(R u48 (R u44 Z2453 44) 48)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4787 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1754,(R (R Z6058 u6 6) u70 70),Z1754,Z1754⟩,⟨Z2692,Z7763,Z2692,Z2692⟩⟩,⟨⟨(R u74 Z488 74),Z3786,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1243,Z4963,Z1243,Z1243⟩,⟨(R u101 Z1998 101),(R Z6570 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2855⟩,⟨⟨Z700,Z4092,Z700,Z700⟩,⟨Z1447,Z5315,Z1447,Z1447⟩,⟨(R u48 Z2341 48),(R (R Z6971 u6 6) u70 70),(R u48 Z2341 48),(R u48 Z2341 48)⟩,(R u44 Z3069 44)⟩,⟨⟨Z830,(R Z4456 u56 56),Z830,Z830⟩,⟨(R u27 Z1566 27),Z5606,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u18 Z2559 18),Z7139,(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3241⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3575,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1158,(R Z4826 u8 8),Z1158,Z1158⟩,⟨Z1815,(R (R Z6079 u6 6) u70 70),Z1815,Z1815⟩,⟨(R u101 Z2738 101),(R Z7813 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z512,Z3824,Z512,Z512⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5033,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2150 74),(R (R (R Z6723 u6 6) u70 70) u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R Z2910 u104 104)⟩,⟨⟨Z739,(R Z4216 u36 36),Z739,Z739⟩,⟨Z1506,Z5372,Z1506,Z1506⟩,⟨(R u48 Z2388 48),(R (R Z6989 u6 6) u70 70),(R u48 Z2388 48),(R u48 Z2388 48)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u18 Z908 18),(R Z4540 u56 56),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1615,(R Z5721 u56 56),Z1615,Z1615⟩,⟨Z2594,(R Z7426 u104 104),Z2594,Z2594⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3315 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z1002 18),Z4644,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1647,(R Z5824 u56 56),Z1647,Z1647⟩,⟨Z2647,(R Z7644 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R Z322 u8 8),Z3639,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1193,(R (R Z4879 u8 8) u56 56),Z1193,Z1193⟩,⟨(R u101 Z1890 101),(R Z6140 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2795⟩,⟨⟨(R u74 Z603 74),Z3880,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1388 91),Z5116,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2226 44),(R (R Z6895 u6 6) u70 70),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z2946⟩,⟨⟨Z773,Z4305,Z773,Z773⟩,⟨Z1530,(R Z5450 u56 56),Z1530,Z1530⟩,⟨(R u48 (R u44 Z2441 44) 48),(R (R (R Z7012 u6 6) u70 70) u104 104),(R u48 (R u44 Z2441 44) 48),(R u48 (R u44 Z2441 44) 48)⟩,Z3188⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1040,Z4732,Z1040,Z1040⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6010,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2680,Z7737,Z2680,Z2680⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3696,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1231,Z4919,Z1231,Z1231⟩,⟨(R u37 Z1960 37),Z6536,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2834⟩,⟨⟨(R Z666 u69 69),(R Z4040 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1404 27),(R Z5179 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2304 101),(R (R Z6931 u6 6) u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z809,Z4400,Z809,Z809⟩,⟨Z1546,(R Z5504 u56 56),Z1546,Z1546⟩,⟨(R u121 Z2516 121),(R (R Z7034 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3545,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 Z1108 18),(R Z4794 u8 8),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1762,(R (R Z6063 u6 6) u70 70),Z1762,Z1762⟩,⟨Z2696,(R Z7772 u104 104),Z2696,Z2696⟩⟩,⟨⟨(R u74 Z498 74),Z3793,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1248,Z4989,Z1248,Z1248⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6616 u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z2886⟩,⟨⟨Z707,Z4128,Z707,Z707⟩,⟨Z1476,(R Z5323 u56 56),Z1476,Z1476⟩,⟨(R Z2354 u38 38),(R (R Z6976 u6 6) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3096⟩,⟨⟨(R u65 Z872 65),Z4472,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1580 91),Z5650,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2570,Z7144,Z2570,Z2570⟩,Z3251⟩⟩,⟨⟨⟨Z180,Z3589,Z180,Z180⟩,⟨(R Z1170 u21 21),(R (R Z4849 u8 8) u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1854,(R (R Z6084 u6 6) u70 70),Z1854,Z1854⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7843,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3841,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1330 u10 10),Z5060,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2162 74),(R (R Z6728 u6 6) u70 70),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2930 121)⟩,⟨⟨Z752,Z4256,Z752,Z752⟩,⟨Z1510,(R (R Z5378 u36 36) u56 56),Z1510,Z1510⟩,⟨Z2421,(R (R (R Z6993 u6 6) u70 70) u104 104),Z2421,Z2421⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z953 27),(R Z4556 u36 36),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1622,(R Z5749 u56 56),Z1622,Z1622⟩,⟨Z2604,(R Z7445 u104 104),Z2604,Z2604⟩,(R u48 Z3280 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,Z4684,Z1008,Z1008⟩,⟨Z1651,(R Z5857 u56 56),Z1651,Z1651⟩,⟨Z2662,Z7650,Z2662,Z2662⟩⟩,⟨⟨Z331,Z3645,Z331,Z331⟩,⟨Z1202,(R (R Z4898 u8 8) u56 56),Z1202,Z1202⟩,⟨(R u101 Z1895 101),(R Z6318 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2801⟩,⟨⟨Z621,Z3884,Z621,Z621⟩,⟨(R u91 Z1392 91),Z5124,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2233 44),(R (R Z6899 u6 6) u70 70),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z777,Z4316,Z777,Z777⟩,⟨Z1534,(R (R Z5469 u36 36) u56 56),Z1534,Z1534⟩,⟨(R u48 Z2445 48),(R (R Z7022 u6 6) u70 70),(R u48 Z2445 48),(R u48 Z2445 48)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3441,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1072 85),(R (R Z4747 u8 8) u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1712,(R (R Z6041 u6 6) u70 70),Z1712,Z1712⟩,⟨Z2684,(R Z7745 u104 104),Z2684,Z2684⟩⟩,⟨⟨Z406,Z3745,Z406,Z406⟩,⟨Z1235,Z4932,Z1235,Z1235⟩,⟨(R u37 Z1970 37),Z6550,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2840⟩,⟨⟨Z671,Z4056,Z671,Z671⟩,⟨(R u91 Z1424 91),Z5206,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),(R (R Z6937 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z817,Z4412,Z817,Z817⟩,⟨Z1551,Z5529,Z1551,Z1551⟩,⟨(R u121 Z2529 121),Z7078,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3551,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1125 85),(R Z4798 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1787 u36 36),(R (R Z6067 u6 6) u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2703 37),Z7786,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z504 74),Z3810,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1252,Z4999,Z1252,Z1252⟩,⟨(R u121 Z2102 121),Z6692,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2892⟩,⟨⟨(R u74 Z716 74),Z4156,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u85 Z1493 85),Z5350,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2374,(R (R Z6980 u6 6) u70 70),Z2374,Z2374⟩,(R Z3102 u108 108)⟩,⟨⟨(R u18 Z894 18),Z4504,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u91 Z1590 91),Z5684,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2581,(R Z7151 u104 104),Z2581,Z2581⟩,Z3260⟩⟩,⟨⟨⟨Z186,Z3596,Z186,Z186⟩,⟨(R u85 Z1177 85),(R Z4856 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1867 u104 104),(R (R Z6088 u6 6) u70 70),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨(R u91 Z555 91),Z3860,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1363 27),Z5077,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2172 44),Z6791,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2934 121)⟩,⟨⟨Z757,Z4269,Z757,Z757⟩,⟨Z1514,(R Z5404 u56 56),Z1514,Z1514⟩,⟨Z2428,(R (R Z6998 u6 6) u70 70),Z2428,Z2428⟩,Z3155⟩,⟨⟨(R u91 Z970 91),(R (R Z4576 u36 36) u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1628,(R Z5765 u36 36),Z1628,Z1628⟩,⟨Z2621,Z7455,Z2621,Z2621⟩,Z3294⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33574 ok33574)
