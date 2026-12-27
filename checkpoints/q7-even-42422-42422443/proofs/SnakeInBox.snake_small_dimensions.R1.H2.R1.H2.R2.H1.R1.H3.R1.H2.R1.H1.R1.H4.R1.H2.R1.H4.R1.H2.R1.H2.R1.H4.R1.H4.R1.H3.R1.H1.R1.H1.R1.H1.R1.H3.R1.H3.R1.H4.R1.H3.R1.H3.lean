import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s20553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372062987713613070400) (lf 57349) (lf 57349)) (node (lf 12953526453) (lf 846766893925957646) (lf 12953526453) (lf 12953526453)) (lf 1099008067021611172) (lf 3195163)) (node (node (lf 14295670937) (lf 12617441340) (lf 14295670937) (lf 14295670937)) (node (lf 9371810785588751483038) (lf 1062934181703090202) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 140203773452463) (lf 3375481)) (node (node (lf 12953297049) (lf 84667764260872) (lf 12953297049) (lf 12953297049)) (node (lf 7449731143) (lf 15972810832) (lf 7449731143) (lf 7449731143)) (lf 141303956283625) (lf 1116999922052169780)) (node (node (lf 59926403915789) (lf 1062934181702746124) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709890928797) (lf 9445804944504986124382) (lf 123709890928797) (lf 123709890928797)) (lf 9445881521099734106302) (lf 7084324429206577840156))) (node (node (node (lf 1597579) (lf 9372063005305799114848) (lf 1597579) (lf 1597579)) (node (lf 35738222026797) (lf 17180917774) (lf 35738222026797) (lf 35738222026797)) (lf 1908841) (lf 3408183)) (node (node (lf 14429642899) (lf 15838666860) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 120957285662756) (lf 1630403) (lf 1630403)) (lf 13577380159482921549904) (lf 3441023)) (node (node (lf 55528357404707) (lf 15838576648) (lf 55528357404707) (lf 55528357404707)) (node (lf 51132995625029) (lf 1044938474622844988) (lf 51132995625029) (lf 51132995625029)) (lf 17114816747) (lf 1116999922857476160)) (node (node (lf 12953444521) (lf 15972810764) (lf 12953444521) (lf 12953444521)) (lf 9371954918371161194702) (lf 70926889590881) (lf 9372062967922403770396))) (node (node (node (lf 2617368583) (lf 135802974158860) (lf 2617368583) (lf 2617368583)) (node (lf 68723570810909) (lf 122052099571726) (lf 68723570810909) (lf 68723570810909)) (lf 136904835670185) (lf 3293509)) (node (node (lf 1286173) (lf 1112511167039520838) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 990882084149657636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859795) (lf 1008913529384468508)) (node (node (lf 125906229436549) (lf 1062958370958917640) (lf 125906229436549) (lf 125906229436549)) (node (lf 8120885333) (lf 130849266335812) (lf 8120885333) (lf 8120885333)) (lf 141304224768189) (lf 1135023667417153620)) (node (node (lf 93091568025198314593337380) (lf 1062958370958917644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8657838161) (lf 141304224751809) (lf 9297969755648862617644))) (node (node (node (lf 9887652997285959254020) (lf 10335182874) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9298010295745849426076) (lf 8781388854094412939290) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8389500973) (lf 3211615)) (node (node (lf 1302559) (lf 120952453169160) (lf 1302559) (lf 1302559)) (node (lf 1794255) (lf 13288128580) (lf 1794255) (lf 1794255)) (lf 16980549845) (lf 878300894926897196)) (node (node (lf 1384489) (lf 84664140283916) (lf 1384489) (lf 1384489)) (node (lf 14832853147) (lf 8781713137456840015942) (lf 14832853147) (lf 14832853147)) (lf 9445872513900345000124) (lf 1144050657881211000)) (node (node (lf 1564851) (lf 1071978764487606284) (lf 1564851) (lf 1564851)) (lf 57731139018789) (lf 3293449) (lf 1035937877538422836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117010368754810966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524441) (lf 990882084149297166) (lf 12416524441) (lf 12416524441)) (lf 108203214782563847118798886) (lf 3227941)) (node (node (lf 954862087519273106) (lf 655411) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1441222253865320504) (lf 9445624763136495632410) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 1076488969238724782) (lf 3473785)) (node (node (lf 15101075613) (lf 90165322481672) (lf 15101075613) (lf 15101075613)) (node (lf 14966972615) (lf 129757136912476) (lf 14966972615) (lf 14966972615)) (lf 9445854497302812360888) (lf 109964250529850)) (node (node (lf 15906349229) (lf 90164517175308) (lf 15906349229) (lf 15906349229)) (lf 8265136760400524181660) (lf 2105473) (lf 7084387479601361141788))) (node (node (node (lf 7158066364012550996100) (lf 417800) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33539064504349) (lf 1062952873400696846) (lf 33539064504349) (lf 33539064504349)) (lf 7047274537) (lf 3309881)) (node (node (lf 1253401) (lf 1044938479656304700) (lf 1253401) (lf 1253401)) (node (lf 1459221259480481796) (lf 130852890460196) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 958563) (lf 878307490654584856)) (node (node (lf 55528894341157) (lf 990895278289027080) (lf 55528894341157) (lf 55528894341157)) (node (lf 134155184283858) (lf 8560280145480326545468) (lf 134155184283858) (lf 134155184283858)) (lf 16846119099) (lf 116561655914580)) (node (node (lf 1417385) (lf 1044938474622779404) (lf 1417385) (lf 1417385)) (lf 9371954918370892693662) (lf 70926889394241) (lf 900825489865179176))) (node (node (node (lf 108862792450183) (lf 98417296834574) (lf 108862792450183) (lf 108862792450183)) (node (lf 139101174472891) (lf 1153042459476590606) (lf 139101174472891) (lf 139101174472891)) (lf 1117020816129196200) (lf 3227975)) (node (node (lf 51131384569869) (lf 1044957166320730163) (lf 51131384569869) (lf 51131384569869)) (node (lf 1646790) (lf 8707854084876131860516) (lf 1646790) (lf 1646790)) (lf 8121131093) (lf 1144000076588236828)) (node (node (lf 8412526037914533249156) (lf 129749620490248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8120885273) (lf 1153042459476590660) (lf 8120885273) (lf 8120885273)) (lf 141304224719085) (lf 1117015865977405536)) (node (node (lf 12685090997) (lf 122052099571724) (lf 12685090997) (lf 12685090997)) (lf 17248821469) (lf 1157564759124213952) (lf 900825490133614636))) (node (node (node (lf 9961593105864873598986) (lf 12013830180) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8523358271) (lf 10335420442) (lf 8523358271) (lf 8523358271)) (lf 130307497500845) (lf 3514795)) (node (node (lf 10551960982613777399830) (lf 140746078388232) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1925315) (lf 15570108484) (lf 1925315) (lf 1925315)) (lf 16443416757) (lf 109964250415148)) (node (node (lf 10920940896786378440740) (lf 5368823820) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14698569883) (lf 1071977664975962192) (lf 14698569883) (lf 14698569883)) (lf 2089087) (lf 1117002668952191000)) (node (node (lf 2023615) (lf 1153049056546455564) (lf 2023615) (lf 2023615)) (lf 107598678076773038304034852) (lf 3244301) (lf 9298167918430513791028)))) (node (node (node (node (lf 1335429) (lf 1035953272043389028) (lf 1335429) (lf 1335429)) (node (lf 105016045559963) (lf 12616957966) (lf 105016045559963) (lf 105016045559963)) (lf 131407277777063) (lf 3424553)) (node (node (lf 2080579607) (lf 14765416540) (lf 2080579607) (lf 2080579607)) (node (lf 1581245) (lf 1062934181703188506) (lf 1581245) (lf 1581245)) (lf 7449976913) (lf 3375485)) (node (node (lf 1843393) (lf 1153011673150554120) (lf 1843393) (lf 1843393)) (node (lf 6510223439) (lf 129757271130206) (lf 6510223439) (lf 6510223439)) (lf 2056315) (lf 109964048818240)) (node (node (lf 61026049777679) (lf 1153011673150554124) (lf 61026049777679) (lf 61026049777679)) (lf 9298167940976408625308) (lf 70927023841345) (lf 1117002669220626460))) (node (node (node (lf 2483134469) (lf 108863664209928) (lf 2483134469) (lf 2483134469)) (node (lf 35738221977645) (lf 120952453627918) (lf 35738221977645) (lf 35738221977645)) (lf 66527500738601) (lf 3408193)) (node (node (lf 17044376608787) (lf 16576544836) (lf 17044376608787) (lf 17044376608787)) (node (lf 12027664488512300269574) (lf 8707709969688055742500) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2007267) (lf 963877532842246168)) (node (node (lf 99517145063587) (lf 5369266184) (lf 99517145063587) (lf 99517145063587)) (node (lf 122609976631495) (lf 990900775847247940) (lf 122609976631495) (lf 122609976631495)) (lf 70926889361469) (lf 126457260105830)) (node (node (lf 434227) (lf 127550328700940) (lf 434227) (lf 434227)) (lf 53332690051153) (lf 8657838145) (lf 1117002670025932840))) (node (node (node (lf 1188972293469052932) (lf 2023438) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 139101174472885) (lf 1071984262045827086) (lf 139101174472885) (lf 139101174472885)) (lf 15906726115) (lf 3178833)) (node (node (lf 14832345243) (lf 1071984262649856104) (lf 14832345243) (lf 14832345243)) (node (lf 745551) (lf 12617023548) (lf 745551) (lf 745551)) (lf 7852564565) (lf 878307491728326696)) (node (node (lf 3154452519) (lf 1153042459476590600) (lf 3154452519) (lf 3154452519)) (node (lf 8120967193) (lf 1062977062656868420) (lf 8120967193) (lf 8120967193)) (lf 141304224653501) (lf 1035953271707844708)) (node (node (lf 16443154597) (lf 140746078945292) (lf 16443154597) (lf 16443154597)) (lf 7181492323) (lf 3195139) (lf 9298167914032467279916))) (node (node (node (lf 1269907) (lf 98417297096740) (lf 1269907) (lf 1269907)) (node (lf 12953575611) (lf 140747824168986) (lf 12953575611) (lf 12953575611)) (lf 1135037413930401964) (lf 3359079)) (node (node (lf 14966579351) (lf 103358119657480) (lf 14966579351) (lf 14966579351)) (node (lf 8634058124478226382986) (lf 13288210502) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 974935) (lf 1116999921515298860)) (node (node (lf 15637749927) (lf 129749619949580) (lf 15637749927) (lf 15637749927)) (node (lf 53332555816989) (lf 1071978764487606352) (lf 53332555816989) (lf 53332555816989)) (lf 141304358985951) (lf 8265105198911463276568)) (node (node (lf 3825639465) (lf 738675003700232206) (lf 3825639465) (lf 3825639465)) (lf 134706081112293) (lf 3162383) (lf 1026930679088971840)))) (node (node (node (node (lf 1335431) (lf 9150548947436481200212) (lf 1335431) (lf 1335431)) (node (lf 1126003273486450842) (lf 14898937870) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 9076870068535266394310) (lf 3506479)) (node (node (lf 10268893331) (lf 15570231400) (lf 10268893331) (lf 10268893331)) (node (lf 17248559289) (lf 9445804907121590779930) (lf 17248559289) (lf 17248559289)) (lf 8657936489) (lf 3539325)) (node (node (lf 15235063971) (lf 655368) (lf 15235063971) (lf 15235063971)) (node (lf 14698586323) (lf 140753327095916) (lf 14698586323) (lf 14698586323)) (lf 17114833147) (lf 1008911878976176192)) (node (node (lf 130854635823270) (lf 14764703756) (lf 130854635823270) (lf 130854635823270)) (lf 105785658228184424664186958) (lf 8658083937) (lf 9150593952646429409308))) (node (node (node (lf 1105927) (lf 129750358917128) (lf 1105927) (lf 1105927)) (node (lf 68723839311917) (lf 108857020432398) (lf 68723839311917) (lf 68723839311917)) (lf 136904835915977) (lf 3178821)) (node (node (lf 8043492070650799079562) (lf 108863664291910) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 127007486189767) (lf 999889283538518052) (lf 127007486189767) (lf 127007486189767)) (lf 2023635) (lf 109961632899100)) (node (node (lf 125905692598437) (lf 130849266237448) (lf 125905692598437) (lf 125905692598437)) (node (lf 1108007568553951382) (lf 120952453726276) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 114852675792889672121417788) (lf 138551888470140)) (node (node (lf 1532083) (lf 108857020432396) (lf 1532083) (lf 1532083)) (lf 70925010329681) (lf 141304358969569) (lf 6862999537914772619308))) (node (node (node (lf 1269899) (lf 12013142030) (lf 1269899) (lf 1269899)) (node (lf 139100905906333) (lf 90170288537626) (lf 139100905906333) (lf 139100905906333)) (lf 1941613) (lf 3195229)) (node (node (lf 1548445) (lf 84664140267528) (lf 1548445) (lf 1548445)) (node (lf 1794253) (lf 127555966140476) (lf 1794253) (lf 1794253)) (lf 16712114405) (lf 1026927928699289640)) (node (node (lf 15503515811) (lf 1071984262045827080) (lf 15503515811) (lf 15503515811)) (node (lf 6376087579) (lf 1153052355081388100) (lf 6376087579) (lf 6376087579)) (lf 139104664395965) (lf 1117019164512288870)) (node (node (lf 1515699) (lf 1071977664975962124) (lf 1515699) (lf 1515699)) (lf 8634112179769926238370) (lf 3383707) (lf 7084387492795500675124))) (node (node (node (lf 12147957907) (lf 1062939679999754276) (lf 12147957907) (lf 12147957907)) (node (lf 12819325087) (lf 891797393312874522) (lf 12819325087) (lf 12819325087)) (lf 8523735143) (lf 3375473)) (node (node (lf 15100797081) (lf 127550328258568) (lf 15100797081) (lf 15100797081)) (node (lf 6376005711) (lf 14764703824) (lf 6376005711) (lf 6376005711)) (lf 2023639) (lf 878307492533633076)) (node (node (lf 15637881001) (lf 84666958954508) (lf 15637881001) (lf 15637881001)) (node (lf 12839492374438441861204) (lf 1071986461069115472) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140204578824415) (lf 8486258964412544385052)) (node (node (lf 3825541145) (lf 84667764260878) (lf 3825541145) (lf 3825541145)) (lf 1099008067021611234) (lf 3326223) (lf 9150593972437638709312))))) (node (node (node (node (node (lf 155653) (lf 9372081002112122585152) (lf 155653) (lf 155653)) (node (lf 12416622761) (lf 90164517175310) (lf 12416622761) (lf 12416622761)) (lf 1892455) (lf 3375389)) (node (node (lf 14295670941) (lf 1466436) (lf 14295670941) (lf 14295670941)) (node (lf 1581121) (lf 1071941381092048922) (lf 1581121) (lf 1581121)) (lf 140203773255855) (lf 3408249)) (node (node (lf 15100780697) (lf 1062934181702746120) (lf 15100780697) (lf 15100780697)) (node (lf 5302181903) (lf 17180917840) (lf 5302181903) (lf 5302181903)) (lf 136905641238713) (lf 1135014320561684532)) (node (node (lf 59927477723149) (lf 1071941381091704844) (lf 59927477723149) (lf 59927477723149)) (node (lf 139103322218653) (lf 8781713156148537688168) (lf 139103322218653) (lf 139103322218653)) (lf 9445881521099733975230) (lf 6862999529118679597084))) (node (node (node (lf 1335443) (lf 9372081019704308629600) (lf 1335443) (lf 1335443)) (node (lf 35738222026781) (lf 103358656905230) (lf 35738222026781) (lf 35738222026781)) (lf 7047274597) (lf 3424567)) (node (node (lf 14429708439) (lf 15972810803) (lf 14429708439) (lf 14429708439)) (node (lf 1728707) (lf 122056797306916) (lf 1728707) (lf 1728707)) (lf 1657395038999380072) (lf 3473791)) (node (node (lf 29140078370853) (lf 15972810760) (lf 29140078370853) (lf 29140078370853)) (node (lf 6241820741) (lf 1071960072789721148) (lf 6241820741) (lf 6241820741)) (lf 17114816731) (lf 1135014321366990912)) (node (node (lf 1433769) (lf 17180917772) (lf 1433769) (lf 1433769)) (lf 8265145767599913156766) (lf 70926889590849) (lf 900814494748737576))) (node (node (node (lf 4764852231) (lf 16576544780) (lf 4764852231) (lf 4764852231)) (node (lf 68723570745373) (lf 127550328799246) (lf 68723570745373) (lf 68723570745373)) (lf 1117020816129425608) (lf 3342661)) (node (node (lf 33537051025421) (lf 140746078945331) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486430125394151096454) (lf 1062939679261327396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9224480056518695862450) (lf 1116978478823964700)) (node (node (lf 6641602578041397330052) (lf 1153030364848504840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5839167513) (lf 999920069864292420) (lf 5839167513) (lf 5839167513)) (lf 139105067180253) (lf 1008923977362178134)) (node (node (lf 11363716799950966136882) (lf 1071965570347876364) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 141302345490653) (lf 141303956119745) (lf 7084387488397454164012))) (node (node (node (lf 9961448981879698046982) (lf 12013748250) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9298023808193998979228) (lf 103364428267546) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 68726792429613) (lf 3277151)) (node (node (lf 52228882915343) (lf 122052099014664) (lf 52228882915343) (lf 52228882915343)) (node (lf 1925327) (lf 655428) (lf 1925327) (lf 1925327)) (lf 16980549813) (lf 878304193461829676)) (node (node (lf 22542605918217) (lf 114700) (lf 22542605918217) (lf 22542605918217)) (node (lf 14967070931) (lf 999920069864292432) (lf 14967070931) (lf 14967070931)) (lf 9445872513899808129212) (lf 1144052856904466556)) (node (node (lf 1466519) (lf 1153043558988234764) (lf 1466519) (lf 1466519)) (lf 59930162274341) (lf 3326217) (lf 8265096207105371308084)))) (node (node (node (node (lf 1106053) (lf 1135024767264325718) (lf 1106053) (lf 1106053)) (node (lf 16711622825) (lf 999889283538255886) (lf 16711622825) (lf 16711622825)) (lf 131407277777123) (lf 3309861)) (node (node (lf 954862087250788484) (lf 1466448) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1441222253865304120) (lf 990876586591518746) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 1144045712696787118) (lf 3539321)) (node (node (lf 1581209) (lf 990882084149297160) (lf 1581209) (lf 1581209)) (node (lf 16040714439) (lf 130856648556636) (lf 16040714439) (lf 16040714439)) (lf 1153058410315284664) (lf 1008913531397734458)) (node (node (lf 130304812884133) (lf 891802890870751244) (lf 130304812884133) (lf 130304812884133)) (lf 9298167940976811344028) (lf 70927023841401) (lf 8264979100320919928860))) (node (node (node (lf 872488965) (lf 1466376) (lf 872488965) (lf 872488965)) (node (lf 68723570860085) (lf 1071960072789655566) (lf 68723570860085) (lf 68723570860085)) (lf 66527500754985) (lf 3309885)) (node (node (lf 1677910025) (lf 1062952873400696883) (lf 1677910025) (lf 1677910025)) (node (lf 11953940565910645915652) (lf 140748495257636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1007715) (lf 109961364463640)) (node (node (lf 88253503491431971867082756) (lf 1062952873400696840) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1761367) (lf 8707863105269526151228) (lf 1761367) (lf 1761367)) (lf 2072701) (lf 117661167542358)) (node (node (lf 1581229) (lf 5369266188) (lf 1581229) (lf 1581229)) (lf 9371950412022486253726) (lf 8658034785) (lf 1008916278968844328))) (node (node (node (lf 1188963496369373188) (lf 135800692178958) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103916399665325) (lf 1071978764487606286) (lf 103916399665325) (lf 103916399665325)) (lf 1117020815994978472) (lf 3162443)) (node (node (lf 1279072875734867994) (lf 1044957167327445086) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 15570903238) (lf 8707863092075386617892) (lf 15570903238) (lf 15570903238)) (lf 8121131061) (lf 1144021518205829148)) (node (node (lf 8412526040113556504708) (lf 140746078945288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8120967253) (lf 1062971565098647620) (lf 8120967253) (lf 8120967253)) (lf 141304224719069) (lf 1135030264486920288)) (node (node (lf 12416622757) (lf 127550328799244) (lf 12416622757) (lf 12416622757)) (lf 140752589668572) (lf 1157564758855778496) (lf 8265006130714777223212))) (node (node (node (lf 1204243) (lf 11006828580) (lf 1204243) (lf 1204243)) (node (lf 4228341807) (lf 120956614574106) (lf 4228341807) (lf 4228341807)) (lf 1135037413930598604) (lf 3391845)) (node (node (lf 10671579287) (lf 84664140283912) (lf 10671579287) (lf 10671579287)) (node (lf 1925339) (lf 15838576708) (lf 1925339) (lf 1925339)) (lf 991351) (lf 954870334929666092)) (node (node (lf 10920940896786378440712) (lf 120952453185548) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16846119067) (lf 1153042459476590672) (lf 16846119067) (lf 16846119067)) (lf 70927023726687) (lf 7896161310237346398232)) (node (node (lf 1368215) (lf 1071986461069115404) (lf 1368215) (lf 1368215)) (lf 130307766132963) (lf 3260685) (lf 9298023806540972556346)))) (node (node (node (node (lf 1597573) (lf 1117018065336205412) (lf 1597573) (lf 1597573)) (node (lf 855787295844221082) (lf 557070) (lf 855787295844221082) (lf 855787295844221082)) (lf 128108608413863) (lf 3359023)) (node (node (lf 5838675991) (lf 14764925020) (lf 5838675991) (lf 5838675991)) (node (lf 17248559293) (lf 1071941381092147226) (lf 17248559293) (lf 17248559293)) (lf 8657952873) (lf 3391869)) (node (node (lf 1008911880251736216) (lf 12616957960) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 184724396580942) (lf 130856782774366) (lf 184724396580942) (lf 184724396580942)) (lf 8523849851) (lf 109964250579008)) (node (node (lf 1360147564766552102) (lf 557068) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 1826911) (lf 8658083961) (lf 8265096193911231774748))) (node (node (node (lf 4630618117) (lf 16576544776) (lf 4630618117) (lf 4630618117)) (node (lf 35738221977629) (lf 122052099473422) (lf 35738221977629) (lf 35738221977629)) (lf 8121032745) (lf 3440961)) (node (node (lf 32437673631771) (lf 135805256138820) (lf 32437673631771) (lf 32437673631771)) (node (lf 12027736546106338197510) (lf 891802890871013412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007251) (lf 1008913529116033048)) (node (node (lf 125905424130211) (lf 120952453627912) (lf 125905424130211) (lf 125905424130211)) (node (lf 118211661586583) (lf 999907975236206660) (lf 118211661586583) (lf 118211661586583)) (lf 68726792364093) (lf 126457260564582)) (node (node (lf 417827) (lf 129749620391948) (lf 417827) (lf 417827)) (lf 70925010329693) (lf 141304359002361) (lf 8486529186987256873000))) (node (node (node (lf 106507) (lf 103366105989134) (lf 106507) (lf 106507)) (node (lf 103915996946589) (lf 1153049056546455566) (lf 103915996946589) (lf 103915996946589)) (lf 16846266603) (lf 3211601)) (node (node (lf 12684861595) (lf 1112519965414375528) (lf 12684861595) (lf 12684861595)) (node (lf 12175328519692063621130) (lf 108864268189756) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 7852564533) (lf 109962438205480)) (node (node (lf 6912548903) (lf 1062971565098647560) (lf 6912548903) (lf 6912548903)) (node (lf 1794139) (lf 1071984262045827140) (lf 1794139) (lf 1794139)) (lf 141304224522429) (lf 1117018065000661092)) (node (node (lf 9002857885867424759972) (lf 999920069864292364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15504023779) (lf 3227907) (lf 9371954890327439704108))) (node (node (node (lf 1728659) (lf 90165322604580) (lf 1728659) (lf 1728659)) (node (lf 12953575599) (lf 846761396904886298) (lf 12953575599) (lf 12953575599)) (lf 1135037413527748780) (lf 3408231)) (node (node (lf 14966841503) (lf 108856348885000) (lf 14966841503) (lf 14966841503)) (node (lf 15906611405) (lf 120959567364166) (lf 15906611405) (lf 15906611405)) (lf 2040055) (lf 1135014320024813612)) (node (node (lf 12416524453) (lf 130849265795084) (lf 12416524453) (lf 12416524453)) (node (lf 68725987057749) (lf 1153043558988234832) (lf 68725987057749) (lf 68725987057749)) (lf 141304358887647) (lf 9150548914451132366872)) (node (node (lf 8120639541) (lf 10334978062) (lf 8120639541) (lf 8120639541)) (lf 130307766132901) (lf 3211535) (lf 1117002671636545600)))) (node (node (node (node (lf 1597575) (lf 9150593983432754987092) (lf 1597575) (lf 1597575)) (node (lf 1126004372998078618) (lf 15570108430) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 9076870068535266394278) (lf 3375413)) (node (node (lf 10671562903) (lf 16577790056) (lf 10671562903) (lf 10671562903)) (node (lf 2105537) (lf 11006410788) (lf 2105537) (lf 2105537)) (lf 7315726417) (lf 3359103)) (node (node (lf 1351717) (lf 14764703752) (lf 1351717) (lf 1351717)) (node (lf 14430134419) (lf 140753461313646) (lf 14430134419) (lf 14430134419)) (lf 16980599019) (lf 1008913531800387648)) (node (node (lf 11745468585) (lf 14898937868) (lf 11745468585) (lf 11745468585)) (lf 105785658228184424664121374) (lf 8658083905) (lf 9371954881531346681884))) (node (node (node (lf 1006706695) (lf 135805524606984) (lf 1006706695) (lf 1006706695)) (node (lf 68723839311901) (lf 990900775847247886) (lf 68723839311901) (lf 68723839311901)) (lf 136904835915945) (lf 3195205)) (node (node (lf 8043618172539944263818) (lf 108859637760070) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 127008023060679) (lf 1062939679261229092) (lf 127008023060679) (lf 127008023060679)) (lf 2056419) (lf 109964250284060)) (node (node (lf 125906229469349) (lf 140746078846984) (lf 125906229469349) (lf 125906229469349)) (node (lf 1108003719927611542) (lf 122052099571780) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 114852675792886373586534460) (lf 139651400097918)) (node (node (lf 1466531) (lf 990900775847247884) (lf 1466531) (lf 1466531)) (lf 6510321745) (lf 141304358969537) (lf 7084360466799689891884))) (node (node (node (lf 1206980094170578948) (lf 122057803939854) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7084401006900703232156) (lf 6936714446720102334490) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 7315742821) (lf 3277149)) (node (node (lf 1810589) (lf 98312) (lf 1810589) (lf 1810589)) (node (lf 1925325) (lf 129754989428796) (lf 1925325) (lf 1925325)) (lf 16712114389) (lf 1035935127954047016)) (node (node (lf 15503581351) (lf 1153049056546455560) (lf 15503581351) (lf 15503581351)) (node (lf 14967087323) (lf 1062958370958999622) (lf 14967087323) (lf 14967087323)) (lf 139104127525053) (lf 1135033563021803622)) (node (node (lf 1564857) (lf 1153042459476590604) (lf 1564857) (lf 1564857)) (lf 1876069) (lf 3178761) (lf 9297996781644673400884))) (node (node (node (lf 12147990675) (lf 1112518861339328548) (lf 12147990675) (lf 12147990675)) (node (lf 17114325179) (lf 84667764604954) (lf 17114325179) (lf 17114325179)) (lf 7449927727) (lf 3457393)) (node (node (lf 1581215) (lf 140746078404616) (lf 1581215) (lf 1581215)) (node (lf 7449747535) (lf 14898937936) (lf 7449747535) (lf 7449747535)) (lf 2039929) (lf 109964250480692)) (node (node (lf 1044936279962468516) (lf 891797393312530444) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12839366271999406669852) (lf 1153052355081388112) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140204578824383) (lf 9150341751067296202780)) (node (node (lf 8120639529) (lf 1044919782924828686) (lf 8120639529) (lf 8120639529)) (lf 1062977070778040484) (lf 3358995) (lf 9298167925027583557696))))) (node (node (node (node (node (lf 155655) (lf 1008922878186094676) (lf 155655) (lf 155655)) (node (lf 16711622837) (lf 891802890870751246) (lf 16711622837) (lf 16711622837)) (lf 61029942616135) (lf 3440927)) (node (node (lf 810733705035399300) (lf 2023492) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11806492703664705601592) (lf 1153006175592677402) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1144045712696983758) (lf 3424633)) (node (node (lf 1581213) (lf 11006148616) (lf 1581213) (lf 1581213)) (node (lf 6375989263) (lf 122060555403356) (lf 6375989263) (lf 6375989263)) (lf 141303956185273) (lf 1144021519816441908)) (node (node (lf 12684992677) (lf 1153006175592333324) (lf 12684992677) (lf 12684992677)) (lf 139103053717661) (lf 9445881518900173848766) (lf 7084360458003596869660))) (node (node (node (lf 1597587) (lf 9150621013826612281444) (lf 1597587) (lf 1597587)) (node (lf 68723839311931) (lf 990895278289027086) (lf 68723839311931) (lf 68723839311931)) (lf 57731273498665) (lf 3473719)) (node (node (lf 14429642887) (lf 15973376110) (lf 14429642887) (lf 14429642887)) (node (lf 1859779) (lf 127554355527716) (lf 1859779) (lf 1859779)) (lf 1657395038999347280) (lf 878287699444989976)) (node (node (lf 55528357437477) (lf 17180917768) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832804051) (lf 1153024867290349628) (lf 14832804051) (lf 14832804051)) (lf 17114816699) (lf 1144021520621748288)) (node (node (lf 1581231) (lf 103358656905228) (lf 1581231) (lf 1581231)) (lf 9371954918371161194654) (lf 8658067553) (lf 900818892795314216))) (node (node (node (lf 13355901063) (lf 130849266098188) (lf 13355901063) (lf 13355901063)) (node (lf 95509714816837451367415836) (lf 129749620490254) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1117020816129425576) (lf 3162439)) (node (node (lf 51129237069837) (lf 140746079264848) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466157489704943750) (lf 1071946878650286116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389599349) (lf 1116999920441557020)) (node (node (lf 8412526040113757855906) (lf 120952453726216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8120967255) (lf 1044956066809086020) (lf 8120967255) (lf 8120967255)) (lf 139105067180221) (lf 1026943873429831776)) (node (node (lf 11363716797751741530148) (lf 1153030364848504844) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 15101321437) (lf 1157564759124410592) (lf 900822191598682156))) (node (node (node (lf 9961593097067773902854) (lf 98416626008090) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362592315) (lf 10335322138) (lf 4362592315) (lf 4362592315)) (lf 139104127590605) (lf 3318163)) (node (node (lf 52228882882575) (lf 129749619933192) (lf 52228882882575) (lf 52228882882575)) (node (lf 1695883) (lf 14764703812) (lf 1695883) (lf 1695883)) (lf 16443547861) (lf 878307491996762156)) (node (node (lf 31338833158153) (lf 4563517452) (lf 31338833158153) (lf 31338833158153)) (node (lf 16846151899) (lf 1044956066809086032) (lf 16846151899) (lf 16846151899)) (lf 9335178535360133824700) (lf 963880281621315608)) (node (node (lf 1564839) (lf 1062977062656868364) (lf 1564839) (lf 1564839)) (lf 107598678076773038304280612) (lf 3178765) (lf 8265105214304626065460)))) (node (node (node (node (lf 1138821) (lf 1117015866312949856) (lf 1138821) (lf 1138821)) (node (lf 16711622809) (lf 1071946878649925646) (lf 16711622809) (lf 16711622809)) (lf 128108608643271) (lf 3375401)) (node (node (lf 954862087519223940) (lf 2023504) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1581247) (lf 999883785980477466) (lf 1581247) (lf 1581247)) (lf 1144045712428351662) (lf 3187075)) (node (node (lf 1843353) (lf 1044925280483049480) (lf 1843353) (lf 1843353)) (node (lf 16040845519) (lf 140752253354076) (lf 16040845519) (lf 16040845519)) (lf 1121531563521933496) (lf 1116999922454822970)) (node (node (lf 129754989961380) (lf 1062939679260966924) (lf 129754989961380) (lf 129754989961380)) (lf 9298167940976811278492) (lf 8658083965) (lf 8265006121918684200988))) (node (node (node (lf 2483101701) (lf 2023432) (lf 2483101701) (lf 2483101701)) (node (lf 33539064438813) (lf 108856349327374) (lf 33539064438813) (lf 33539064438813)) (lf 8121032805) (lf 3350935)) (node (node (lf 1253527) (lf 1062952874139287612) (lf 1253527) (lf 1253527)) (node (lf 1630279) (lf 846766894463025188) (lf 1630279) (lf 1630279)) (lf 2023669) (lf 109964250251288)) (node (node (lf 88255274378863047984037892) (lf 1071960072789655560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6376054855) (lf 8781695117560772362300) (lf 6376054855) (lf 6376054855)) (lf 70926889492573) (lf 123158725681248)) (node (node (lf 1581225) (lf 120952453627916) (lf 1581225) (lf 1581225)) (lf 1843297) (lf 8658034753) (lf 1026930677478359080))) (node (node (node (lf 1188972292462395396) (lf 417806) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 139100906021045) (lf 1153043558988234766) (lf 139100906021045) (lf 139100906021045)) (lf 1925227) (lf 3195211)) (node (node (lf 1286299) (lf 1062977062656868403) (lf 1286299) (lf 1286299)) (node (lf 15570903238) (lf 8781713118765142343716) (lf 15570903238) (lf 15570903238)) (lf 8389566565) (lf 1116999920575774750)) (node (node (lf 8412526040113757855876) (lf 1044956066809085960) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6510256153) (lf 1071978764487606340) (lf 6510256153) (lf 6510256153)) (lf 141304224719037) (lf 1144037459983581280)) (node (node (lf 12685058213) (lf 129749620490252) (lf 12685058213) (lf 12685058213)) (lf 6913040483) (lf 1157563659344150720) (lf 9298023798844391161900))) (node (node (node (lf 10109185075051814371347) (lf 846775147242684452) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 4228243487) (lf 127553684439066) (lf 4228243487) (lf 4228243487)) (lf 1135037413930598572) (lf 3424613)) (node (node (lf 12819095707) (lf 90162369511432) (lf 12819095707) (lf 12819095707)) (node (lf 1794187) (lf 15972810820) (lf 1794187) (lf 1794187)) (lf 1040503) (lf 1008913530458210348)) (node (node (lf 11342766245) (lf 122052099031052) (lf 11342766245) (lf 11342766245)) (node (lf 1810525) (lf 1044957166320730192) (lf 1810525) (lf 1810525)) (lf 115457138711704186634747966) (lf 8265096191712208519192)) (node (node (lf 9076653869361316282518) (lf 1153051255569743884) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 128108474425509) (lf 3293453) (lf 1035937877941076026)))) (node (node (node (node (lf 1138823) (lf 1117019164847833190) (lf 1138823) (lf 1138823)) (node (lf 1126004373065261234) (lf 655374) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 131407143526599) (lf 3440943)) (node (node (lf 2080563219) (lf 15570108467) (lf 2080563219) (lf 2080563219)) (node (lf 17248559293) (lf 9445723842328297963546) (lf 17248559293) (lf 17248559293)) (lf 7449944145) (lf 3416479)) (node (node (lf 1335331) (lf 557064) (lf 1335331) (lf 1335331)) (node (lf 5704933395) (lf 129757942218856) (lf 5704933395) (lf 5704933395)) (lf 8389615675) (lf 954870336271843392)) (node (node (lf 16040452263) (lf 13288128524) (lf 16040452263) (lf 16040452263)) (lf 53332690034719) (lf 70927023808609) (lf 8265105201110486532124))) (node (node (node (lf 4630814725) (lf 129749620252680) (lf 4630814725) (lf 4630814725)) (node (lf 68723839311925) (lf 129749620391950) (lf 68723839311925) (lf 68723839311925)) (lf 136904835916005) (lf 3522881)) (node (node (lf 85232590831888008332066826) (lf 135805658841156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504384708614) (lf 90165322743844) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2007219) (lf 878300893853155356)) (node (node (lf 125906229436579) (lf 122052099473416) (lf 125906229436579) (lf 125906229436579)) (node (lf 122609976533143) (lf 1044943972181000260) (lf 122609976533143) (lf 122609976533143)) (lf 114852675792889672658419804) (lf 136352864755832)) (node (node (lf 417811) (lf 130849266237452) (lf 417811) (lf 417811)) (lf 6510338129) (lf 141304359002337) (lf 9150611973642008690728))) (node (node (node (lf 122891) (lf 135802302988302) (lf 122891) (lf 122891)) (node (lf 139100905971885) (lf 1071986461069115406) (lf 139100905971885) (lf 139100905971885)) (lf 16040943843) (lf 3244369)) (node (node (lf 14832345243) (lf 1153057309863182440) (lf 14832345243) (lf 14832345243)) (node (lf 1695949) (lf 12617121852) (lf 1695949) (lf 1695949)) (lf 7852433461) (lf 109964250382376)) (node (node (lf 6912598055) (lf 1153043558988234760) (lf 6912598055) (lf 6912598055)) (node (lf 6376104027) (lf 1153049056546455620) (lf 6376104027) (lf 6376104027)) (lf 139104664527069) (lf 1135032463510175844)) (node (node (lf 516153) (lf 1044956066809085964) (lf 516153) (lf 516153)) (lf 15369789603) (lf 3252619) (lf 9372062976718496792620))) (node (node (node (lf 10403111059) (lf 90167940087844) (lf 10403111059) (lf 10403111059)) (node (lf 17114341567) (lf 7305757414586021543962) (lf 17114341567) (lf 17114341567)) (lf 1957999) (lf 3539303)) (node (node (lf 1302685) (lf 5368823816) (lf 1302685) (lf 1302685)) (node (lf 1695823) (lf 127556637229126) (lf 1695823) (lf 1695823)) (lf 2089207) (lf 1144021519279570988)) (node (node (lf 15637749925) (lf 140746078404620) (lf 15637749925) (lf 15637749925)) (node (lf 53332555767837) (lf 1062977062656868432) (lf 53332555767837) (lf 53332555767837)) (lf 141304358887615) (lf 9150593950447406153752)) (node (node (lf 4362543145) (lf 846761396367736846) (lf 4362543145) (lf 4362543145)) (lf 134705812644005) (lf 3244303) (lf 8265096213702441074752)))) (node (node (node (node (lf 1204363) (lf 9150593984532266614870) (lf 1204363) (lf 1204363)) (node (lf 1548349) (lf 15838576654) (lf 1548349) (lf 1548349)) (lf 9076843046387410583718) (lf 3391797)) (node (node (lf 10268893319) (lf 15838576691) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 108862657576996) (lf 565315) (lf 565315)) (lf 8657936465) (lf 3383707)) (node (node (lf 55528088969251) (lf 14898937864) (lf 55528088969251) (lf 55528088969251)) (node (lf 8043744303020015894674) (lf 891816085010546748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599003) (lf 1026927930309902400)) (node (node (lf 12953444525) (lf 15570108428) (lf 12953444525) (lf 12953444525)) (lf 140202833862871) (lf 70927023611969) (lf 9150611967044938924060))) (node (node (node (lf 4764803079) (lf 1466380) (lf 4764803079) (lf 4764803079)) (node (lf 33538661785629) (lf 999907975236206606) (lf 33538661785629) (lf 33538661785629)) (lf 136904835899593) (lf 3227973)) (node (node (lf 8043618171440365453450) (lf 135802974240838) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007083520135) (lf 1071946878650187812) (lf 127007083520135) (lf 127007083520135)) (lf 2056403) (lf 954870333855924252)) (node (node (lf 125905424130181) (lf 990900775847247880) (lf 125905424130181) (lf 125905424130181)) (node (lf 1108007568553853078) (lf 127550328799300) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224768237) (lf 963886881576763476)) (node (node (lf 1466515) (lf 999907975236206604) (lf 1466515) (lf 1466515)) (lf 8657838173) (lf 141304358772929) (lf 900818893063749676))) (node (node (node (lf 1206988890263601156) (lf 135805256138766) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9298023808194401697964) (lf 738675005847797786) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8389501029) (lf 3342685)) (node (node (lf 14832607389) (lf 4563501064) (lf 14832607389) (lf 14832607389)) (node (lf 1679499) (lf 130854501072956) (lf 1679499) (lf 1679499)) (lf 16712114357) (lf 1116999921246863400)) (node (node (lf 15503515783) (lf 1153051255569743880) (lf 15503515783) (lf 15503515783)) (node (lf 14832853203) (lf 1153030364848586822) (lf 14832853203) (lf 14832853203)) (lf 9445872513900345131228) (lf 1135043458626453624)) (node (node (lf 1515687) (lf 1044957166320730124) (lf 1515687) (lf 1515687)) (lf 59930430971973) (lf 3211529) (lf 8265006135112823734324))) (node (node (node (lf 14295670931) (lf 12616958003) (lf 14295670931) (lf 14295670931)) (node (lf 17114325167) (lf 990876586591420442) (lf 17114325167) (lf 17114325167)) (lf 8523735087) (lf 3482023)) (node (node (lf 1843359) (lf 10334978056) (lf 1843359) (lf 1843359)) (node (lf 5436465167) (lf 15570108496) (lf 5436465167) (lf 5436465167)) (lf 8658034793) (lf 1008913530995081268)) (node (node (lf 1417261) (lf 84667764260876) (lf 1417261) (lf 1417261)) (node (lf 12839492374438441861148) (lf 9445732885811436437596) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140203773386943) (lf 6641602571436743295004)) (node (node (lf 8120639513) (lf 1071941381091704846) (lf 8120639513) (lf 8120639513)) (lf 1099005867797004452) (lf 3391763) (lf 9371954901322555981888))))) (node (node (node (node (node (lf 286727) (lf 1008923977697722454) (lf 286727) (lf 286727)) (node (lf 16711688377) (lf 90165322481678) (lf 16711688377) (lf 16711688377)) (lf 57731273252903) (lf 3490079)) (node (node (lf 954848893111255172) (lf 13288128563) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1441222253865320508) (lf 8191246166121964421146) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1144045712696983726) (lf 3449251)) (node (node (lf 1843357) (lf 891802890870751240) (lf 1843357) (lf 1843357)) (node (lf 7449731087) (lf 127558113624156) (lf 7449731087) (lf 7449731087)) (lf 1153058410315284712) (lf 109963646165050)) (node (node (lf 15906218149) (lf 11006148620) (lf 15906218149) (lf 15906218149)) (lf 9298167940976811344076) (lf 9408965512754617893054) (lf 8264952078723155656732))) (node (node (node (lf 1597603) (lf 9372081032898448162936) (lf 1597603) (lf 1597603)) (node (lf 33539064504365) (lf 999902477677985806) (lf 33539064504365) (lf 33539064504365)) (lf 8121032807) (lf 3522871)) (node (node (lf 7895918115861830975622) (lf 17180917811) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1459212463387459588) (lf 129753378816036) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1007733) (lf 878296495538143256)) (node (node (lf 55528894308389) (lf 103358656905224) (lf 55528894308389) (lf 55528894308389)) (node (lf 16443482325) (lf 8117459208518689669180) (lf 16443482325) (lf 16443482325)) (lf 16846250171) (lf 116561655455828)) (node (node (lf 12953428137) (lf 891816085010481164) (lf 12953428137) (lf 12953428137)) (lf 9371954918371161129118) (lf 8658067521) (lf 8264952085320225423400))) (node (node (node (lf 13356032135) (lf 130849870561292) (lf 13356032135) (lf 13356032135)) (node (lf 95509714830349899516968988) (lf 1044956066809085966) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1049465172316979368) (lf 3211591)) (node (node (lf 51131384569883) (lf 140754065293392) (lf 51131384569883) (lf 51131384569883)) (node (lf 15570903238) (lf 1153011673150914596) (lf 15570903238) (lf 15570903238)) (lf 8121131109) (lf 1135014318951071772)) (node (node (lf 8412490009117514285188) (lf 127550328799240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510272537) (lf 1062970465587003460) (lf 6510272537) (lf 6510272537)) (lf 139105067049149) (lf 1117015862219309152)) (node (node (lf 103916265447589) (lf 120952453726220) (lf 103916265447589) (lf 103916265447589)) (lf 17248821471) (lf 1157564759124410560) (lf 9297996777246626889772))) (node (node (node (lf 9961593105863866925062) (lf 11006271524) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362592303) (lf 108861986488346) (lf 4362592303) (lf 4362592303)) (lf 139104127590573) (lf 3342687)) (node (node (lf 52231030431759) (lf 130849265778696) (lf 52231030431759) (lf 52231030431759)) (node (lf 1794243) (lf 14898937924) (lf 1794243) (lf 1794243)) (lf 16443547829) (lf 109962706640940)) (node (node (lf 57727112224777) (lf 108856348885004) (lf 57727112224777) (lf 57727112224777)) (node (lf 14967070875) (lf 1062970465587003472) (lf 14967070875) (lf 14967070875)) (lf 9445872510601273245884) (lf 1008916277895102488)) (node (node (lf 1564823) (lf 1071984262045827084) (lf 1564823) (lf 1564823)) (lf 107598382910851810972958756) (lf 3195149) (lf 9150593965840568942644)))) (node (node (node (node (lf 1204357) (lf 1135030264822464608) (lf 1204357) (lf 1204357)) (node (lf 9150449853405299277976) (lf 1153011673150554126) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 131407277777095) (lf 3408169)) (node (node (lf 954862087519273092) (lf 14764703795) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 17248559295) (lf 1044919782925271066) (lf 17248559295) (lf 17248559295)) (lf 8657952877) (lf 3219847)) (node (node (lf 15101075609) (lf 1062939679260966920) (lf 15101075609) (lf 15101075609)) (node (lf 130856783569094) (lf 127558247841886) (lf 130856783569094) (lf 130856783569094)) (lf 1153058410315186360) (lf 1144021520219095098)) (node (node (lf 1433647) (lf 1071946878649925644) (lf 1433647) (lf 1433647)) (lf 9298154428528259072156) (lf 70927023841377) (lf 1008916278163537948))) (node (node (node (lf 4630585349) (lf 103366105989128) (lf 4630585349) (lf 4630585349)) (node (lf 68723570860077) (lf 5369266190) (lf 68723570860077) (lf 68723570860077)) (lf 7047258153) (lf 3375425)) (node (node (lf 1515673) (lf 135802974158916) (lf 1515673) (lf 1515673)) (node (lf 12027736550504854511682) (lf 8117414159328276348964) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2056437) (lf 954870333587488792)) (node (node (lf 88255274414891845003001860) (lf 108856349327368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5839052823) (lf 8781713131959281877052) (lf 5839052823) (lf 5839052823)) (lf 70926889492541) (lf 125357748936804)) (node (node (lf 105564794618024) (lf 122052099473420) (lf 105564794618024) (lf 105564794618024)) (lf 6510338141) (lf 70926620958785) (lf 1035937876733116456))) (node (node (node (lf 1188972293469052934) (lf 1466382) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 139100906021037) (lf 1062977062656868366) (lf 139100906021037) (lf 139100906021037)) (lf 16040960235) (lf 3342667)) (node (node (lf 12684861595) (lf 1062977063395098728) (lf 12684861595) (lf 12684861595)) (node (lf 1900745) (lf 9445795905419894161444) (lf 1900745) (lf 1900745)) (lf 8389566517) (lf 1144021518340046878)) (node (node (lf 2751782947) (lf 1062970465587003400) (lf 2751782947) (lf 2751782947)) (node (lf 8120868889) (lf 1153043558988234820) (lf 8120868889) (lf 8120868889)) (lf 141304224653533) (lf 1144037463741677664)) (node (node (lf 134702859460773) (lf 130849266335756) (lf 134702859460773) (lf 134702859460773)) (lf 6778806307) (lf 3162371) (lf 9150593961442522431532))) (node (node (node (lf 1237139) (lf 846766897885577252) (lf 1237139) (lf 1237139)) (node (lf 8523341871) (lf 129752707727386) (lf 8523341871) (lf 8523341871)) (lf 1067481769849749676) (lf 3457381)) (node (node (lf 14966579355) (lf 114696) (lf 14966579355) (lf 14966579355)) (node (lf 1925259) (lf 17180917828) (lf 1925259) (lf 1925259)) (lf 974951) (lf 1026927928967725100)) (node (node (lf 128104447402149) (lf 127550328258572) (lf 128104447402149) (lf 128104447402149)) (node (lf 53332555817045) (lf 1062971565098647632) (lf 53332555817045) (lf 53332555817045)) (lf 141304358985967) (lf 9150539907251877609496)) (node (node (lf 4362543157) (lf 1153052355081388044) (lf 4362543157) (lf 4362543157)) (lf 130307497681061) (lf 3326221) (lf 1008916280579457088)))) (node (node (node (node (lf 1204359) (lf 8265105231896812109908) (lf 1204359) (lf 1204359)) (node (lf 9224227824150620029082) (lf 14764703758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 131407143297191) (lf 3457327)) (node (node (lf 5838725143) (lf 15570722920) (lf 5838725143) (lf 5838725143)) (node (lf 1581241) (lf 9445795899922336022554) (lf 1581241) (lf 1581241)) (lf 8657952849) (lf 3441021)) (node (node (lf 11208532131) (lf 13288128520) (lf 11208532131) (lf 11208532131)) (node (lf 14430150867) (lf 140753058660456) (lf 14430150867) (lf 14430150867)) (lf 8523833403) (lf 963877535526600768)) (node (node (lf 16040583343) (lf 655372) (lf 16040583343) (lf 16040583343)) (lf 53332690001951) (lf 70927023808577) (lf 9150548916650155622428))) (node (node (node (lf 1351813) (lf 129754385448968) (lf 1351813) (lf 1351813)) (node (lf 35738221912093) (lf 140746078846990) (lf 35738221912093) (lf 35738221912093)) (lf 128108608659625) (lf 3547567)) (node (node (lf 6862900449933387776138) (lf 108857020432435) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98531217821735768159698950) (lf 990882084149559332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056439) (lf 878307490923020316)) (node (node (lf 99517413531813) (lf 129749620391944) (lf 99517413531813) (lf 99517413531813)) (node (lf 1108007568553951430) (lf 1062958370958917700) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 114852675792889672658419772) (lf 136352865214584)) (node (node (lf 1482931) (lf 140746078846988) (lf 1482931) (lf 1482931)) (lf 8657838175) (lf 141304359002305) (lf 9150620980841263448104))) (node (node (node (lf 221195) (lf 108863664209934) (lf 221195) (lf 221195)) (node (lf 139100905971869) (lf 1153052355081388046) (lf 139100905971869) (lf 139100905971869)) (lf 16846282987) (lf 3342673)) (node (node (lf 121508719730843) (lf 1153057310265835630) (lf 121508719730843) (lf 121508719730843)) (node (lf 1679555) (lf 122058407919676) (lf 1679555) (lf 1679555)) (lf 16980582645) (lf 1008913530189774888)) (node (node (lf 15503532199) (lf 1062977062656868360) (lf 15503532199) (lf 15503532199)) (node (lf 6241869851) (lf 1071986461069115460) (lf 6241869851) (lf 6241869851)) (lf 139104664527037) (lf 1144039662764933220)) (node (node (lf 93696104730989123072213014) (lf 1062970465587003404) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15504007331) (lf 3547567) (lf 1008916279371497518))) (node (node (node (lf 14161240211) (lf 1062939679261089828) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 8707709964190497603610) (lf 12819325103) (lf 12819325103)) (lf 7449960495) (lf 3285391)) (node (node (lf 1302681) (lf 120952453185544) (lf 1302681) (lf 1302681)) (node (lf 5436465223) (lf 140750776959046) (lf 5436465223) (lf 5436465223)) (lf 2023655) (lf 109964250431534)) (node (node (lf 128105521160357) (lf 10334978060) (lf 128105521160357) (lf 128105521160357)) (node (lf 68725987057693) (lf 1153049056546455632) (lf 68725987057693) (lf 68725987057693)) (lf 141304358756543) (lf 8412471988117571960860)) (node (node (lf 8120705081) (lf 84666958954510) (lf 8120705081) (lf 8120705081)) (lf 134706081079461) (lf 3260687) (lf 8265105220901695832128)))) (node (node (node (node (lf 1335435) (lf 9298276029010826690656) (lf 1335435) (lf 1335435)) (node (lf 35738222026805) (lf 15972810766) (lf 35738222026805) (lf 35738222026805)) (lf 9076870067985174806694) (lf 3359031)) (node (node (lf 14429659287) (lf 15839158380) (lf 14429659287) (lf 14429659287)) (node (lf 581699) (lf 11006509092) (lf 581699) (lf 581699)) (lf 8657903697) (lf 3408255)) (node (node (lf 29140078338083) (lf 15570108424) (lf 29140078338083) (lf 29140078338083)) (node (lf 1744981) (lf 990895278289092668) (lf 1744981) (lf 1744981)) (lf 16980598971) (lf 1116998270033264704)) (node (node (lf 1433773) (lf 15838576652) (lf 1433773) (lf 1433773)) (lf 140202833862815) (lf 8658067577) (lf 9150620974244193681436))) (node (node (node (lf 1543626759) (lf 16576446476) (lf 1543626759) (lf 1543626759)) (node (lf 68723570810925) (lf 1153030364848504846) (lf 68723570810925) (lf 68723570810925)) (lf 136904835899561) (lf 3260741)) (node (node (lf 8043618172539877081226) (lf 1112510067527876678) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8486466157489772093634) (lf 891802891542118436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2056371) (lf 963877533110681628)) (node (node (lf 125906229502117) (lf 999907975236206600) (lf 125906229502117) (lf 125906229502117)) (node (lf 6510272597) (lf 129749620490308) (lf 6510272597) (lf 6510272597)) (lf 141304224768221) (lf 1008922877850550356)) (node (node (lf 1482805) (lf 1044943972181000204) (lf 1482805) (lf 1482805)) (lf 70925010313297) (lf 141304224751841) (lf 8264952087519248678956))) (node (node (node (lf 1206988891270258698) (lf 135805524606990) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9298023808194401632412) (lf 738675006653104154) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 7315693613) (lf 3162463)) (node (node (lf 14832607389) (lf 5368807432) (lf 14832607389) (lf 14832607389)) (node (lf 1695939) (lf 140750105870396) (lf 1695939) (lf 1695939)) (lf 16980549861) (lf 1135014319756378152)) (node (node (lf 8486285992611741450374) (lf 1153052355081388040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16846135515) (lf 8781695123058330501190) (lf 16846135515) (lf 16846135515)) (lf 9445872513900345131196) (lf 1144050654123114616)) (node (node (lf 1515671) (lf 1062971565098647564) (lf 1515671) (lf 1515671)) (lf 59930430971941) (lf 3227913) (lf 9298023803242437673012))) (node (node (node (lf 12147990681) (lf 12617932860) (lf 12147990681) (lf 12147990681)) (node (lf 17114325151) (lf 1044919782925172762) (lf 17114325151) (lf 17114325151)) (lf 69826438291503) (lf 3252619)) (node (node (lf 1286297) (lf 891797393312530440) (lf 1286297) (lf 1286297)) (node (lf 6375989319) (lf 15838576720) (lf 6375989319) (lf 6375989319)) (lf 113643749955258445950943288) (lf 1026927929504596020)) (node (node (lf 33538124849165) (lf 1044919782924828684) (lf 33538124849165) (lf 33538124849165)) (node (lf 139103322218709) (lf 9445804943405474496604) (lf 139103322218709) (lf 139103322218709)) (lf 9445881521099734106334) (lf 6862963500321660567580)) (node (node (lf 94300641436780481642561560) (lf 11006148622) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 1099008066820260004) (lf 3162395) (lf 9298276011418640646208))))))
set_option maxRecDepth 524288 in
private def p20553 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a542e8462b8d2a1a4a314c6950cd501b634e806c8c271a7430941ff8cca07fa312c6650c55174e33f85d28c4719fc32446218d1a18822e7c68d0b9d0b4e32682d28c43192c16941ff8c5207fa0ebc62503ad17f631181d68bf718840eb406d8bf601b22e8c5fd00d900262e880088ba7174c00445cf8b9e00225cec30300aa2e72608c4f31821309e1378c268d9313dc3644c29863630a25fac20b17e92f8621a8be097bb13dc5ee4bb789e62eda5dfc4f3177d1dbe279876e977313dc5dc40bb80b202ea05bc059016d02f602c80bc817f016405f42c585420b1215fc2a1057d15fe27a857e843706e410d4219837208622c3c4f50b0d160627a85808173016405c431d85460c72286c4f30a19142627985088a0f13cc283458589ea161220ec4f708392e4627b8b90883f13dc20f441989ee10625c6c4f71719106e27b841a85830a8416043d9854a0f625c4c4f917110cde27c8336867313e419c433d89f20cf25e3c43f178d19de18f83888cc719dc331415f882e057a634c1ed015e072c0424c678c7617721afc30b05e10d761af835c98cb0b541708388812700dc0a340678086015414f85dd0be6191c025804d00ca019c158809304da05445d145d5806606041f185d498c7100c2234ba396fa012c0fc8ba298c30c341ad83c507452f3e5e781688bc718b42f1453385a214cc1be4c5f807a2df20a6c17703d905160a680110289317626f856486bb0d74261463780661752313c1d70c6e189a62dc0230115316628085cc98af135c2af4c558bba179e34785e698a70a8c1784b25963e14b45924b9783722e5a628c71b0e4a1654390465b8cb619dc31f45238a46160a10bc1b9042d313e2618c47054a0bc2626c3170985312e06d81128cd300640a346078cd2181a028c03307ba1752027c31f071d00060288001009d31261918c06980b13e4602421583720852611c35b1845300e27c8c02988f115c22a84c2851f0a3c0f685050b99311606d8388988702a4043454d878e1532620c57d074d30fe2b9848a987b147c10a4c3b854a130a61cc3b306f917be31685ee986f15bc24546598d1e196219dc4f9067530ce1ad8573186530d61ad8c3387860e9a618c02b00b930be27c84f5074130b616d82d51857103c24445038a06130a5bec02b009915362b983a68a8315042a684c296e70b6c16a8b6b881e12125b1c3c116910ef61de8b63076a0eec5be4b63877a2dac1d78b72877b0edc1e083bd16c50ea60a98b84874b0ea417083a49853028419c461f89ea09ec30f458389ea160a613c51309da163423e856c984b012c2f8c5f10d1a176a611c3c50719308601d8c1f80ba179c34785dd0095193e32782d2983b0a740198313054e306e31d8652983300cc60bc05d062630562f7862d0cad304e10280848a1713cc2854bbb89e62eea2efc67f0bbd143e279850e8ebf166c3af4ba789e62e9a3afc5ad0ebd2f6e5ed81c2982308345d3469b8d3a1a6a607c4f304161422606c35901c602d2605cbfd00b930262f9863b8d1e18ea603c29d17ff00cc5ff805a977711045dd4c058146300e18b833a98030a7402e8bff854e2ff62f7862d0c851a66324867f0be9197e32f868d0ca118d631a86370d312fee09d825a8d93055c20e46c38d86164c3644bf987d6130a5fbcbe903852f5e279820b17ad2fd6279843f0a112fce2798bd68e8f1d7c2cc874697e312f42b0471f84fa122238cc71f0b5a16ac38c474d8b561d325d1c16903ae2e8c30641c38362070a5f7c4f50a3215fa342c6870d092fb626f85608e9b164c3a64beb8a32157a5f4c61d0d052f9e25d855c97cb138c2b04be389c614642b045d78bae18d25f0c4f309b22f740ee850897bf13cc26e82050a112f761e9841c97b718c430ec6950c39187e29285828bb3176430f81d697b318cc308c6870c2119c634e867097af135c284467b8cfa19ea5eac51909852f4e28c855d0312158238fc71f0b621d1a5ccc1b917312f460dc84f50a4a130a0e9c1b703a52e662928b98979f19c434e860c979b045c0af456781da03ac05e81b9042a12dc0f645638ace12bc2b14bcb8372147c10c4bc989f2027c18b8338978f13cc26c876e842706e41094bc584ce0a240eb8ba30c5d1dc62798770880313dc0ac83d708350fee1fd84b108012f0e2a785cd070e082c26d850c978313941fc429981e607b2147c299051e07b231ec67f0c792efe103850e85870a841614bbd89e62eee105850e8eeb12bc25e83288ee71a8c30bc67d0c2d1dbe105850c8edb1db43b78773067e1dd23b8c20d0a191db63b5877106821db23b5c34506961daa5dcc15b07a6106a5dbc4d90a0d175602e85e90baa18f41544bb58bd62ece33b865a97630a741f182a8975f0a741f1803505512eb601681670099182e332860a86c70d8c2614bab889e11ba304c0310c120176029805c975300f40264ba789ae142a5d2c05500cd1916346864497471a7430f4b9d8086019a13fc27f0a322e725d0c5e5173f1a342f845ff8d1a17fa300c6010d1e17ca304c12d0bd219fc3044b9d89ea0e7c2da858297370c342464b9984f6086a5cbc27b0a4a085a5cac133027a00a25c9c4f509022e460ad841e971f11ec0aa81928f6f108c21787b6971b055c20d4b8b88460f341f24b89813e0ce20b8c17902e207b25c3c1ef043e0a125c2c3cd0811) (ReplayFast.packedGroup 6 0x1f1a6abcd570f8608ac3dd4d57844a08d43dc47f18fe61fc421887a8813b00bc6398d548133027404c80289aab00bc0254cf380660172668c2fd1749309617e803b184a2e92404c0dd0aa60e2a002c5ff173e0c1400243eb87d60d723b4c03319a11d9e05080288ecb102c24440638076018a0b5c26702a205aa1a4c76506921d9c1a2876886930d241a3880c8ecb201c3b2835110112f160a88bc49803132c679481d886610a440a481b8066300240cc4f709ea121240bc03b00991db602282c28c0300dc04240578c02015a27fc76d09fe205c1a383431035205e40c834d103913fe1a784ff0692205a680c0370112021c0db8d009aa7354c21784331025354e3d8842d0f59354607083a29a9f194c2b54d4d86aa0be4169465b8bd2179c31e8653054e0c4c18f83ad07150e4602181c087170e2c16c83908ad70eec18942098ad60e6a0bdc20902f50dee153865b06f5352e0158d4980761a740328b7d009609b404881510d0d351e32883129a8b00f41584d4387760c8c1898c1b054d35060628bd98066016a0b5c1f502d511ce257850a88db11b416d84728837056c20d416b82d62f641444d3f84de0ada69ec00b0032052a69dc5cb0b92135c3b74637853a18da69cc5190b6a157269bc513056d197e32f83989a6b113c2384d2d8a32160a61cc3551871193e02a80e306b2193c0324bb18bd2179c31e8bb11a5a0aa2699c35b061a0bc2698c031030201725cdc573173534be18e8cfa889b113429584709a5b00f42ee8647009601340e081f9179d33b66768c328c1f05a430783e49a570bac237460f8c52183a694c2eb0711349e1e183a09a4b195c1894d2386560e8268ac02b1a2934862fd831287430c341d04c7598ea176a68fc0cd01de30ca650c3f31941347627984449a37174c2f44d198a9e0f241c68d1785d611aa68ac05d1a27179c68986530625344e01e85e50bd219142ef804b068e0ac2688cc750ca1343e17e8d0f0625195e2fc86569a1f19445cf8ba28bf7178c32b45d1801217442fd4d059a0a0702684c2f71a11341e2a78386998b0bdc0158cc51a0d343631186549a17305402d4d07807a17743238d069a1300f402d85e50bd219142ef8d07838210a462f4d05884a2ea2634c02f18d1340e227848a8c9f17e43274c0998120aa267ac4e719e9340603781ec825b0aa432086430c16178c0968007009933fe014807b029533f62f1804c99f7330c2374cf980860c0c0324c43805e0a9c025831f188533de31d82a899eb04fc0e94cd7817a335c05c4cf383e613aa28dc38d0712138428d84c299e3149413d858099df03845d14ced84f202f2675c33f056133a60708c3299cf331c0304ce5864a330a18dc31b0675035606a80710179338e2ee85e71855101609a802886030c042024bcf82a62f3c1d44ce18d2602fa66fc01902910d7e150835e99bb011c0f64cdb84f208525d0c0651742016a66cc2f30aaa0c9c1c74cd784f21932657ccaf098533560b38ba899a700cc1ee8cd1998e016a1afc44f06bd32c626e8cb0999f02142748086999b0f241c64ccb87c2332602e8cc797fa0aa2662c5e700b9330e2298451098533060e0818f0806122265fc32d056132f61ae84c308a60bc2655c44f07e632aa65dc3db055132e65ee8488996f00dc0434cb582c20132659c44f1785325e1828c96996308142854caf80e60c72656c023028d023e0e0869917390226047800f011132ae3b58ca298ab30c462a8b7c8c13001c3044ca982fa0172653c02b02ce31fc6338b7c86d30da42614ca5879a054c20484d10ce618a41f24ca385e611ac629c5550a860d7462984c29943061c0ba8c9f806e051c0118086993b09dc3264c9b98aa016a64cc44f030e11ba64bc0e300c932562a484c299270bcc2a7846a992317940304c8f880607022c3c27b0a4a161a5fcc3f117f1321e64382a8991b16cc2b04c8b85aa0b8c2374c89862e0ce2643c3db08dd321619a80a6823f047c2e74c838bde016a640c6450c7131fe1f082a898fb0fcc2374c7b8c8e179c02d4c7989c2158263bc6450bb50e862b983a098eb2e7c0324c7398ce0aa23b5c1190ed531c6217804c98df03346194c6d88060cac15a4c6b806631a619182a69893045c0144695819a1a52620c3670a9930fe2b985c8987b00dc6344405880a070261bc03b009530ce03880b8985700ac02d4c0d80660a9a603c32d0d192ffe07881ec97870c2c6154ba3807601925c3c0ad015e07b25c2c30b05811dae1f6840b07b11a7601d8ba48d2b01c404346938a4a09ec10a400581c6015c00280648d1f008c042468d80860ac2343c02b1745159e1798bc2853301642b3409b81360a6233fc05317fd19f60298c4880a30a74028466f80a6301a2eac29d0ba919b622b8c368cd70c3461f454d861a15322b6c30d1881015e02b8c0c875313bc1d444ff86a21daa276c4ef170910262778408854f0a7415342ab853a0aaa154c29d055113ae27584fe856f13b42b642b5853e0ada157c29f055d0ace14f82b483830a7c15940b580ae02d2034c05500d106c60d881c0838b06c40e2406380aa018a032c05500c90ac614f82b08ccb09945c3405b80a6016a02fc05300bd018602980608c9b06e461e464b861a30ca2fec6870bf918b6343866c8bf318b42fc42d38d1e0b4a004c68f0011192633e866e8ba3)) (q (ReplayFast.packedGroup 6 0xda61b583689b7b0bac1c64dbb81da312461e4db999ca0e3a6dac013004e050a6c5c1c70289074e27381d29b130974067c0cf043512be25784bb07f9360632a8d9a9aff13e405181ec9a5715446964d1d89ee347268dcd69043534662e785da9a130bcc2ad80dd184533a626f83fc990b0aa460dcc1b1b3519a60508668978b07d45e2464f860a193a116c4cd1b1108a6116822898fb0bcc68c4c6b805634220d8c1f3036100365db800c8aef0f1c2bb4c418b3e3602603c303180d30a601a8c7e980700b463f4bf5808a3212453c18718f901b60da806c912b108c6c5439186060e42404c3c9101103be0778c40875310941d4488f84a235fa43ec5bf1821027e04f8c028ed711543b5486789f230a2414c4d917e9174e1718470809f00cc14e8055036a06cc43e85d300aa219c1ed888f05e6156c23882eb1052013a444c55b05e606242384887839a0512433c5d3111e0aae2ad846c809f00cc14e81b50366173c68d86390182013c155486185e634aa2e9c8670ba6225444782f318d62184443805906c20d7c45184951111219e019829d00aa06d40d9886710fb05f4674486790fa222444782f31b6a219c1f98c9908da228c2a78497114d36d6019829d00aa06d40d9817f19d301746da85e4995332c422245d380660a7402a81b50366010c2e785e5195200cc14e8055036a06cc02185d30bea173c31c830318d6223c1798db905d6218468d8065018233a26dcc033190d31ae63580c310f9307617e83c1183931ae14e80551052346a447cc6b111d36de1b080d1071931ae635829d006601540da81b30c7236d62e78829807620a2334c09f066619a268dc1b5036600cc68d8bd88e3f1c7c2424db387a610dc5c64db1878a0e226d7c2fd1a85330601b8cc09b5b2e1c3004677981a19dc5ec4d55807a35526d5c2f70fcd02de067821101da02da6d4c3e10ed1369e106850a9b4b194c6d1c2fd0ad5368622d86209b3f18e43218b9f0bc6352a6cec34d1489366e17c83b10625366618f881a9b2f32c42254d958c9a0854229847098770a8c61d4d93805e350a68fc2d10625345617b8d1486cf0d9c68f4d9185ee363e2ef86550ad5363601e8cbe9a9f0bf40628cfd9856179c6a74be981c235a2246ccfd0c85093e1278c9c890f12341718486836306c45f48c0098930a840238c48997f0bfc65f4515899a145422e85369b17055423d84ec9b1308e42318536898f131c21881fb09d5361e0e6814a9b0b19ec2514d8384ee06ba6c0c4c5086613aa0d8c4cb036135fe100858589c6074a13ec27d0b0935f613b821a801b007c0068d7b99622ef40a44bd389ae2f4a6bcc69b056d00fe01f86328e9b0f1408947478e9a1d1a671c02b0076338c0264d6787b61da205ac4dd1af101066b380b4807f00fc02085fc9af308142864d77840a13740e94a55860629526b9c2ef05ba061c2384d6785a201926a8c61102d134ae2ad8470979b0a841518d728ccf16cc5d345778aee03cc1d345f98bf2199a209c16f08262f322acc5590985342e1828d668603010c1804c7598ea012a683c0e10152044a334cccf0652021a005c00b0cd1341600c8401058533560168cd498ef0f4c20c4ba9807a2ea463b830099bb01d407580b8998307340a14c9b87ee0fbc2614b4d85f60be45a64c8385b234aa62dc11718792e5e01786530ca2195431d86450bbe3414154468d86061a32291c44f05e634cc29182f094ab010c5cf864519822e92522c02f054d27361e083128d1b19145cf80430d1a01941958d508fef00ec6a5812516f91fd601d8ca68fcf00f40e04677818219da3f2c3f308d919761be8c830cb91f8e2a8846c8f270d6c1e18d068f1b00ac6904787808a33722a5c5590aaa138c2a587e3096613846bb87e501b60224054878715b602b405780f7021600cc1e0879306b6347c1c482d5074635cc3c687e705fa348418989031a151f9e24b8a548f1b0b5425a84ad0ada07b40238417032a0b0c61682ce8f0f15643c38ad48f17030c002478789c2138c06d8089015a03dc08580a90ab215542a58d770fc61f943f3879306b6347c1c482d5074e2a445cb80c30f161e3410f87868fcf252401987f7148a0d6c68f803b1522012c0618c9a8fcb036c04480a9126e2cfc01583c11a4228d23f1c555136615542a587e3078227323f1c55501b61384271808911ca00bc05489cd1a4225c23c9c4e309c2135c25983390f261fd411987e70fc60d043f247f787820edc5b747f58ff21fd41a087f69713008c008808a8f2b00dc62d814a8f27138426b84b30f321e4c5c483410f2935de27184e1070635d608680888be300ec17e8ba30be235526b9c09f0675091e0928127048d35c620784449a4300ec17e8d210095337e0058cde983f00ec0158c1e99b702f466d80b89adf00dc0458b19804605222a5c54b0aaa2c626b6c3030d1935ae17e83129ad30d846374d6781c62e8a6b2c1610001358e0bf80609ac3156c2ac83f89aaf037c044478186fe13842ae477f867213fa116c237047a08b43ec477d8efe08a43be821f0f0108a63bf822304521eea40ec1831aad1ec640e87b1084e1eba6afc1871a69357601d8c750099356e58a818315b11f0e17c87b9876a0c4a3bfc77f0f7208cc3e149039256030c4814c598a9631626acc0dd04bd355e0bf8aa68f8f355c3e687c1043e) (ReplayFast.packedGroup 6 0xdbe415803906de00cc24d85d50d0d0dbe2ea836e872b20ac01c8395105a126c14d884909222562416c03910560e5408d803309361a1e02e85e90bbe17945cf82fd0922228c4ac88d11a910e5624d829b072a212448f439582360dbe1b7803300ba179c32985e90bbe17945cf82fd09360a741898637178a247c01d869d00ca01340a8826d0076019402580e1072a024432588c911961a1a1b7c03300ba179c32985e505fa126c14e8313103618dc5e2836f160d20ae01c849b143501a63228c06807301a401c876b8baa24121c5c18f035d0a3e1b480be80d300e445d806902fa060c1c5829b02ea06bc1e48c590ed606540cb882d1056244c1ae80dd0aa6172412f828f0ade337410d48318bea188c60340698072213c45d806907172464248892280d30f2414d8c5902ea0e2c0d7818f0c6e206c03483db063e20cc6ed8dd487171dac1e4829b18b205d4019819f0c6e017440d83db0bca0c7c68e8e1f0c8a0b24225844708060e4441880db07160d741c48c650b66385a034c03305fa017470a85e5173e01a4070864b123922ee42780390066246c6d7891890b307740cc484f91de00e601c829b109e22ec2ea88590baa00ec0198c31103617a42f385df0ca6012c1598323158122ee4278b69030227fa427c039053605d4505884f117605f40c18849035e222c4468b7315a92f1602982fd1b4122ee01d88ba909f282c0ba829b16d205f40c181af10a2213c5088b73832a065c5c38cc101b207346ff4b6980722906019805d0bd218f470d4a3986462892505c17505363874505817d0306212456a81af031e28e434e8307160128e601985f30bea18ec2ef8d65054d282e70e803b007222ee0198c31103617a42f385df0ca6012c159884a916f0c8c5b4484b86462be2055c3f509c6051201cc03903020a6c055884b10b32a7c424c03b02fa00cc424818f035e0584026845f18e5212e0c1817d053605d40d7818f10922b542a98dd2909300cc17e869d08be3022055c039030606040be8e1d13fe0f2414d8c590ed605d45088851109e06bc06e85531ab20d740ca81970b92149410d8cdd051d026e0cb8575090d00e6019805d0baa18dc40d83db063e202401c809b01561f5e01985e90bbe00ec02681610096179c32985e50c8a0acc054831f0686036c6b68089157e35dc6b840ab806601742f485df0076012c026863707b6206c18f8e1f05360f242f281611a3a0c7c2f386530c8a31642c482c90896111c28284031baa0e4415988b711760d3405587ef178a1f5a34ac0e1031e018a04dc5e90bbe00cc01d804b01520c7c40485d50bce194c2f28b9f07920a6c02082b301362b122ffc0e102250646048826d03221a1a020c0330bd2177c01d804b0152179c32985e500820ace1a68d6a808300ec18f85ff173e2b5415980db006e1a5408980871526038403580c300810ace01d809b860e01940708c4a807318dc1ed85d5006601742f485df07920a6c62c84211c3a11d404d8a071092212c42b8a050616103c15981610346013424484870072311c2ba82c5066605c2159c2b3088d215e0198e0e8567281c40d831f07920b2470a8a0b01b615cc1ad8b730711026e70e881b063e18dc1ed803300ba179432283c905363164210876b02ea347470f82c90896111c282840308220acc6d5885706ba385451e80db0c960c342bb809b1a010ace23a85e50c8a216451c8a4106ba00f469182b2948300cc51c8a4105fe2ec270fc1751a3a0f2414d8c590616103c22285051baa30b4244848705d616cc5fe4dd58792067c0cb8dd50a7e0e2a70eca150922287a33bc5e70c7619da70dcc69142d2546191895097fb00cc1c3838d063e03045fe4ddf839a377a6f7c033055230341ed8dee9c330f141c54e1785b6122a70ac2f9076a3062709c2f7183110160688404849309c4124864c8717036c1c54e1189be0ffa707c2f717613596154831f07b63592100c20103d9383603983289c170f142b6c35b0ad9382624084449c0f0bec6a14e05863e2912701c1cb011132fe6868cbe9c0313941944dff804618026fec32d0e5537ee0c784869bf3149c10c4b9785ee2e5c1894ca5882e0b125cbc03d05ee00bc32986510caa2e5c31d86450bbe291415487e7194a01326fbc6530c76291432a85df0ca2191417b8d45068635526fac02f1be70bdc6a14df1868e35126f7c31f1add37b60468deb8046052a6f4c323129d379e329831f1bcb18ec5224de38ae60f0c2e541b1846a06c26f0cd4313ad26066b4898082df008c0a1414d82de053203ac075017d377e03880d30c0110161b080ba81ab0d8406a414182821012656c00f195937760db81bb0295376e0b981cb028937660bf8a9e976b2ed40304dd786ae03141be4dd5828a06dc06d8037028e045c08c8b8709860c946804dd3839a03646e8c29104c5373e16c82eb08e10c5e18b832897fb01845fe82a695bb2b745544dcd87620efc4aa4dcb85220a6c56f4add82fe2b726e4c189055536f6179855b1b7a22226e3c4f7058932f61798cbc9b8b0bcc23582eb070d174e16a85d2972f0bdc01e8b969acb07343ca8145015235926c5c1731b15370e68f837c9b8306f40dc80bc800300dc0a2814b02c2008c300808d01520c7c0008c6714892136191881a809f013c426436b80e2034c1b54dbf80e20dae01b81cd0119))) (q (q (ReplayFast.packedGroup 6 0x194c2f58bb30bd2177c2f28b9f19c630dc3d38161015203840d78113031e0eb434e8d6b05a20df456040b7816e19f456448798066016c2f386530bd62ecc1ed817d143a11b42958551142e285451083bf1b8521de1ed817d00720aac50e8aa7016f04946718920812b0a4406c83db02fa00e40198a71012a02dc065846d1906154443c8121024a21ec1b38071186602f407080f7049a022418f82a70c72190c31e8b9f0bc619543d3891910ee246a43dcc0900660a74029803b009a17742ef863b00121954153831510f603141ba8d6b14d121ee57c82fd00d921e6019803901960f6c0be846d0aa2320c14880d917620d9c0388c33017a038407b824d01120c7c15386390c8618f45cf85e30caa1e9c484890b10ef37346b547a78076018c0268603831e05840d741c98ca22732065caa7024a2c2457f8921018a00ec537804d06ce177c6c08b10816f05f406c829112b20f6c01c8a1d08da320c2a880cb025204944288a15142e28841df80c513e601c46198cdd016e02f407e81710f4d032e2a88a0d11da281c5048a0f157e113c1df836700e22e5c05b8a051a5a2daa04ac3db02fa00e4019829d00a60aac50e80950242049457f892105fa2b1204ac17d01b20a444ac8039006621e443b890f15862b3401d82fd0baa18ec153831f10122b3c04a81af02c201342ef86551399025617e887b052203640c78195032e1a745c38b9f011219440e4831311a20eb41dc811301e22b2a036c03b009a17740048d5d15160254065806d0c0529c60be80d907b600e40198b6916e20c1c5b9846d190615445e28121024a29c461980e11aba246424b892494e300cc14e805314e2302647e80c5123529c61838a8b14e2125c5344bc5860e03640198bb100e230cc05e80e101ee0934044831f054e18e45cf8065007624125d8caa1018a29625b9c30700662c246a18afe96e300cc50a8e07142d2da61ed817d007200cc14e8053055628741838aa7024204944908ac5951635745f48a6e957f27c40628a0884130c1c1ac80e304112a2e01d8d5d009a02c468c47a7849a1e9a526c4031bf52926658850b09b20522505c2750915254619f8d6c928b0aa415383db063e327a468c19511a1034e0698c32889313dc279844891eb06dc0dd814291a3065c0f648c585520a9c1ed831f116d22ee5ce847b072122de01b8185039a037c6f6488d8646246a42bcba70a16136c1c74201836e0802427c0330322073466083db00460aa430086430152178c61b4849806e07340c88cc1004604645e0808c906716fc6584293852606ba416c34d18311dae06480c31515193e0c28d8a8c6f06140d740418f0e0cd416240398072010424d8499160501060208039162e127457e43dd807631d21a9c4f5090d09de1aa837880a30f8c1ee8aa4808301440208039093a2882028ca15008300e4020805106a61dac13b8291109117562ee85f31a950d4e2ea8a9e80a3014413b82911092127449242778306127456f4051830605f456a829102ea09dc0d740418baa00e40208051118a281a028c421006601040ba8a15092200e4028805d10ae17a431e881b063e18dc1ed8e1518d212744468a49147e29342078e19088a3044416405191ea127447d4041807201042ea88d100a22422020c63707b605d40c88039008200cc02e81750bce194c40d8353184202a432782b31065193e019881b06a630840548175093a22ec41682c9081e123c45b435392a212741918944808305d4019881b063e18dc1ed803900820514658844b088a0b242078353184202a422dc0db193d0d4e505894b0922257a020c03300ba179c329881b0baa108401c819f06a6308402082b3157e213a020c039033e0d4c01d81ab0066017440d8637053a127455f8041078a03f4247845b16e2193c6b48a92957f00cc1a98c21015205d440d831f0c6e0f6c22c8abf0616103c6168a27088a122408382eb08ae315c5fe4abf859222ea513c30b081e30b4222848905d6115c62b838e86a700cc02e85e70ca6179440d831f0c6e0a74505894b1c2a0bf42488313178a036c4aa895f075a0d4c186868d071230b44a14a0b893a24624acc1b70372096a486cd2d091522362488a5690eb0d84439c2991ad11f5e1b38a2684ef03640e68cc11116223412d8023022e09dc6d64051884200cc01d8c311842175431b881b0bca17a4054887310ea0f6c18f86450bbe0c8c1a18051009a2b046b68ac502c21f5c6ab8abf196235c2468c03300ba0bf42f48c190baa206c24e85df12220d3461b48c5893a283c1f18636918732041c8483382361084019894b1066213c6188b5d08ea0c0c5d848bb8066302c1548def07b6365a443c36119ba1a52427c94b118623145bd8051186120b631b881b07b60c7c416483382361084019894b1186231461880510c6e206c5bd83db063e103c416cca91add1a5606d803700b20d8463780711b751a1e1ed8cc886df13cc27a85ca832306144434051860e00ec2f285e9173e177c0328ba50322012a01cc03906de1a1c57e83dd00660aa432185e30c722e7c14d805102fa1a541e38919006620ae01d804d02c206bc0c78ba5060a2bea34ac91907ba00cc15486430bc618e45cf803b0096334c02680a9018205840898695035d1a1e1b78a14872b06146e9436f80720a6c415849b072a0dbc0c088491219) (ReplayFast.packedGroup 6 0x1941d6888f0bfd032e5cf8053158604742e780cb00ca0c145b7818d04aa3862031c0330bd218f415485e70ca6177c2f28039053a014c06083db102e058418f8645173e00ec1a683431ad635b45618b5b023a173c065806500c61e9c183818f05220a6c5138b788197038405883d480db169c3f7404f88ee0644065806d02fe0a64027803300b617942f48b9f0bbe247c57e889906e10a660c8829900da087412180c30192030444d889714da2c1c06a836118660d9c66e8279161e1a5419e82cf0c9a2bd4196880a88ef064450d4299832201b40bf8aa4832305f403680cb0baa0a640ba87e501560fcc6ed8c8b02fe188414e867f006e05f41f98cad009e11dc44680db032111de019805b0bd218f42ef85e5173e1da414e867f0076310c06d832315f2224c23b429982ea1f9405583f31bb6322c10e80c10186032401b83f3028e045c6568c83032229ac14c8c32832300dc1f981470232045c013801f195a320c68e88f505e632ac63e8cbd10ae0c94222844b03220aec20f45d580da05fc0be80cb0c42013c01987d700b6179c6ec890510d60bf42ea47d782fe08740be80c30192296455080d51ad20bcc13c8d948c4327fc01b817507e623d46458c831a3a051c6568ddb003e045c50a88ef0c4230ac2f4863d1c360fcc06d8cab18fa287c24b8a208c43087406080c3019227cc4398a16819701b410e8d5b019621dc01c80330ed2016c2f285e9173e177c57f8921113a228423bc2fd0fed032e036803901822874490817f02fa00e4019881d15fe2274450817505fa367c06543d59ad22a421c5c0c11acd0c7640b8c6718d106466418d2e8243320c66b846c812b0fcc0c8406d812a01b456c40cb87162512036c09500da05d456a817d0066032c09083f30fca322c1ea831d01b611da18ec03702fa0fcc0a38119004e007c0558c83195a051447a8ad5063a11de6d7892887ab05d40be8ad502420bf4019838b07aa030402d85e5173e1a740c78105035d0f560be804f02362b54019894505fa18ec44085d4871702a4085838b18490c7668e8cbd18fa0c9418e8cb10896111415d82c8824300e456d40cb853a032c06080db147219fa065c17502fa00e451483f3191604845128a390195048601b817d07e6051c00f885511ea32ac63e8a2b016f125c56f406d812a2b5450883d5122605f417e803300da0aa431c86430c7a2e7c2f186550d3a205c0c78161035e27346e5406d809e0bf4019806d0182016c67185e7024a21bc2ea406d82fa0f6c641804f05fa00cc0298477016e04840928ce31aba01b406280e11866298a05bc03b05fa00cc4378aaf0baa179c31d805b1a820a9c52d8375016e30ca23bc3db02fa0bcc63e8bab15be125c56e43d585fa05f401c8033156222b449588ab00760f54154809d0c72190c5cf85e30d3a019440b818f02a209b4048816102ca17f40d786151b96125c0c943d585fa00cc14e8053024204946718817151601b42ef8a770caa0d9c6cd8b2a819700cc14e82a70cfe18f4062865513ea366c3eb4095812a032c0e6817d007200cc06c8dd30522096c28f895907aa15442ad862108ee251c5b2884f10a205842ee8ce30c7603141538a8f063e36fa23bc0d9039a00cc41583db0552190c31e85e30caa35ac23b88518066213c0b08816905700046d7894c8c4300dc47c885d148e000464d83db00e61da4300808d018a03dc18c8c3313f50f5608d817d0066255c46688cf16ea293c00082fd07b633dc2ea40cb82fa032a1b8c2fd1a95032e01981cd02ea05141f983f5006e050c1ea8117004623d401c80d91ba60a4412d8601011a147c065884f107625242618daf064a253a065c85f1b062e1a04ac095007200cc06c82911436032c15487690c72190c31e8b9f0bc619543108afd0c7a195406c82911ad60eb46de83708c43255c5ba803b097330dc17e8d6b00ca02a4155c3ad0bfd032e57e80cb07b60a4406c817d00663724155805b0bce194c6b5846d0a561544476812519c611de4a683bf12b50aae06c83db0196372448f82fd07b605f40198aa50242049443d8d5d01c2320c61940cb80722c5204ac09500660aa432185e30c722e7c0be876905220aac42880cb06e22be40628a6912320d9c41543718c7a195432185e30c7205f4019829d00a60bf46b584b9031e06bc0b08817123603146cd83bf06e2188423b892511fa2474077892289730bf431c8b9f00661a7412fcdaf123503f625c832881970a4406c88890ab636f4065845304be03f40f48d1a90a305f401c8aff0522036431e86550c86178c31c8b9f007200cc6b583ad124230dc68387a6862b180c40b42ab8ed200cc154863d0caa05f443b8a150556285c0628d9b13e60d9c50c42ab90a2032e06c829112b20aac444855b05e60fc41758db8816f35ac0708d10812b0f6c0be803900660a7406c809505ea322c43c80cb00b619fc2f3831f0ca60c5418983ad18ca02da18acac31292049467140cb82fa0f6c64582f5007200cc029890b02420494065892106da01b614e803b00da01342ee863b00120c54153490b80722a9a43cc17d07b6322c43bc0391439025614880d907b605f401c8033012a016c2f3865310ee21e405b846d0a561544476812519c6246448d8a09124923b6019805b0bce194c47689111212242c504c3bf1ad523b6019805b0bce)) (q (ReplayFast.packedGroup 6 0x20f401981b9036e0aa43b48229105e013c42947f7884200fa12dc1b9036e0a440c4825a8fe7061c0ba83f30289188606886208fe3113c1798d328f2f1e5c5d247ef8cf22734251465b80661da402e80c10cb50b46168837a8faf323c24347a7980600fa3cbcb9f0ca215aa3c5c02f1b5d1bbe1a383128dc31fd401f469585e60d7a347c8690d0f05fc43f467f83de087c5ed86648c4b00dc0a5462186c237022ffc2f319f6155423645ed99120e3a1f8c4e709850fae1f883ea8bab00ac0e68037007a317c025816101521a3c660409582ea02522b6c3db1b8915662a7846c8aa700b40b38ba88a97030c0188d628a8f2a6c0c0899289ff1b8409386ee89732b440bf8a9a89670a9416b82e908e233a42374477892e268a22dc49f13dd0cf619e8aa4881b12cc5f84307806618ec18343dd8a8e15621eac0d9079f073412d43c1864a01cc0434009839a00221bac2f318890dc62f985f50c76177c63882a8801300dc00440ad8802024a000c00110ee00e405689208697036c443431d84a6022a10bc49f15bd06460b9816d03d9002615482a707b60c7c6f64001807e21dc1b8800100722bfa000c033000236bc01c8b088003036c17e817d084200e4019829d059e00043b4805b0cfe0f6c2f3865b0a96376c329850d1ad60d2c3c8400188420b3c01c892101b60bf40be831d007200cc029803b00020f6c15486390c7a013c5cf8655053601944e680e115be35a40618a968003108406d817d000202d408a804f00120aa208ac1ad1aa5002621080db02fa000405a80371bba00ec17e804f001205840b688171aba108c2ed85df092a10b40708b9f0caa1fcc40a8d6b0f86064411b84f7075a2cac597856d170d0026153831f02fa376c01d80db006e0a7422d8147195a1fc40548115022e310c10b823707ba177453b80b100110c76210803900660364424816106ea0f044a4831d16cd0f0606c80390066231432185e310a225221bac0d9039a0a4401c803306ea0f046d7894e8783013c65d800086eb374c2a982fd0522036401c803306ea0f6c154863d009e19544e6895c86eb073400088b712ba0c7c60e437190ee00fc01c892100721fd4553433d82fe2b6205bc0b716590c1e15483db08d90a666ec8ad483bb0bdc189416b835e04ae0ee816a815f0bcc2368dcf07160e32031c817031e0584176404f807618e4321863d173e178c32a84b8807f013c0198687015e04ac027803f006601742f4863d05320bf40318c190776253214cc94718d22d9201fc0af009e00fc095881b063e036c6e482f3053200cc02e85e5048e31f41838b6d15aa1e2c547416b83b60662057c0af009e05ac425881a85db04440d7416b815e04ac027806302d50ae603882ab819a02f212fc02300222e2407f808c82d700cc12f40af809e00cc343804f007e0aac0198247067a2b5415c85e90c7a0a9c18f816b015d0ae60198c3100c2030c48040af9a3a036c057844508960b2420682bb0572222c1b882ed05d6328a1b8c2f319b20e3c2a18cae867b00fc06d8c7d009e04ac179881b063e0a64183c2fd1832206c0198e15069a0f04610895485570bcc0c480df0ab6373c6cc838e825704ac50d429986b6036c6d84289806603245da85311871091e17980d51ad209e46e482150c9a114c235421781b601c443a412b809e00fc50a803300ba17a431e82a907b6206c191812b0592085c47b8a3b048b0bdc6894217863e02bc0b5844a815f036c63e82f3048a02bc6088d1710ad04ae095881b0646085a122cca1011235dc0bc8cb0842f290447b417983121f8a095c03300ba17a431e82a907b6206c18f812b02d705d40bc80db1b920bcc0d48c8308da0e242c28d74825700cc02e85e90c7a0aa41ed80db18fa385440d831f02d602bc09583c5143104ae68e82f3025505ae06d803300ba17a431e82a907b6372470a881b063e32840448d77088a112c15d840f09fe0eb41e28c19029f0bec525412b9b8a31941c48ba705da0bac1ad844510b61034651406b87b6318a01fc03f009e21dc03580cb80722482035c037023600e4019829d00a63084618803b015217942f4881b0bbe18f418f8817055207e426880cb0b9e01ac043832301b62c22065c14f079e183a056c0331862179c329881b18420d346b58afe807f013c01c803f149e255c5ba8063903600cc61082fd105900fe43b804f0072018c4a4881b1bd200cc02e80db05fa196c295881b063e30641d68c650072032c2f4863d05520f6c2f386530bca19145cf85ed0c4a182c41b8839107620d448783c11c2a0cfc1a5895d12a635b414d88090a7e0d9c1ad8941125615dc10b803f015a001c09581bf031a1df2056c35b0aee0a6c06d82fd00ca064407080af015a30d40b88667053100fe0938247048a05ac13281f5051200fc5d240cb85fa306440d8375129e0c7c1e08e1512ba254c40483671205018e01c8033184230c42f485e71036177c31e8653102e018c06585e90c7a0aa41ed8161063e179c32985e50c8a02a406d8089063e0d3c1a683431ad635b45ad82991aee20246584299888a112c15d879680c700cc61885e90c7a308440d85e70ca600e403180ca83230bf46b582ab00c9032e634834d1ad62d9a031c31f0152030404480330bd218f415485df102e179c32985e5173e00ec01c829d00c6032c17e8d6b0cb6) (q (ReplayFast.packedGroup 6 0x10bc154442b884233140be842b0965230e1508a2115de00fc21082cb05d20a9416f86d50d92068c3998489084622b44af458585422884577803f08420b2c000803305d20b7c5ae894b0fea2b1c0c3842b102e2ea42ed8a5516f510ae2108033004e004c0b08db5028e2f7c1ed8737055210ac461442599c6161421287688487090c5ec447f85d20b5c0c4847e92430a8416347d58e5a0cfc1a687d38e562f3435647cf80b20d8434a468980ee336a0dec38701060e32044c0891c1a0212075c3f3133901de0de8077193501d607580748c93240c5ee84848b8313dc27987b08957170445044638c760ac2218c4310fa6164c3e744318b3216ac3ea431d81160c746bb43e58a32135c2d9855e870b0e1463c43738b4a0dca116c12508c6133421884c70d121a0c324862b07ca12ac11645658a3e159248fc61d03890dce1b982869227169c142491188ce317209bc255026d243e133828492171e1c1624903890a056c24548f7806205fc02e44a987ae1074152802887d3113c2424327864a0c9c62743df968e0f7c55b43e787ce12a41f4478991ee207214ac2950f1123de1f58c7c91eb061c645482389f213dc15f48219a0e01923fec8211046168c3fe431d863a021a23fc47f08e118fe0c588088a9314f42a48c3a89db2eec389447f8a8a155c61d412d805e04b2226c15508fe13b21bcc63f0c7a2ecc32a8d1f06f10df632c82d3089a0df228ac30d0c72145446648ed86c2233e0388cd68b0316ec2c048cd8c7218f43468655075a0772462c331058922de1758cd919c918d61e18634915b00bc63988168587011c20b82c291570f6c649423d82ce08f2454c44f11111e4627e8790914b16cc69648a1840e142244fc0371aed22760498d768ecf136c6d340a5814a1d9a44dc52117de11c244cc2fd05f625ca44bc29b0f11224e1c0832891230dfc194483d911a00e441e488f87761972445c4270e61096e12d883c90072e7c3288d9a89971ffc413880283e707cc265425b84b6222a446c04f1115221e0c78cd08bb309b404885d8856300ec17e85dd0c8e194c61b86ef0561027601d809c902309d42c145478a8e2baa35cc6b90d7600a230bc61703251f0622e87c109451ed640887b491032b7c56b83b915a921fe023830b194921ee08b814690eb21d4590482594fe2c8406189b0902b13cc27a85c490270fcc225479f8f3e2c9456d479f8a6214bc5a3418383062baa3bcc79f0866109c3bc479f8ef610a43cf4811884610b440a47b387b610b43d947b783062b423dac813084e20423d9c6dd085e1d4a3d7c7b30f6e1ed441247ad8f5e1eb421488108f5b1eb43d7c423085e1eba43cc14103a521de0718d0e8a77038c29d4875807e26a2439c02f198e30c2047c0430606023a437c507176e135c235485d85fa18e431e8b9f0c8a1954145ccf91ada0e5c1894137826e0a2a290c5210afd0b4619182d11a8518d6179835b0a9e142c1c6831f0c691f6616d8d2887bf0f8c1ef8b448983130425883288f6b10a43da47b38866109c21687b2887710ec36444a588f212923e6c47d094b0adc25287c18cf61a8a3ddc127154919be0718d5c848719bc2f382430f75195e67c865703b91eee32981dc8c6b03043374585805631ec1c8453b876a343a29cc68d0a2b0bac52a424390ba179211ec8170bba18ec6014237846e1454121823d0fbd145611b87cd04821eea11bc237047608cc3e044a78b4e089414286350a2906c6218812703610a2e1018584850f14e4253853a83ab0a2c0ea8286845f08fc11787d88997132c5fb8c008fb7088411c82310fb520be2cb882e903b0bcc40e411987de0462436c07119d921ae0798e0a90d3136c18b4863830e1f9218dc1fb18810286050831a80cf0c0c033456786de159a407c03719fd146e175851a80db01b440747b98ca21ee242fc02b048a30aa42ec64512a120b60218573061a023e2458485031e100c047482b85fa20aa17fc2ff007a0ed4416485b8bce3692140c57d051a0a0242ac36714e5214e0be865a90a317942f486450c7a0e4421182a8909f00ac12241198232213620a83d89097153c6e7881c9077189404548399962021241bc6991ad920d626f8be707fd209e2d688268fff164c2cd858d0ffd209e2d38826905f162c2ca87fa905b32fc189482b876a0c4c6868c06903b153c66647939b9e0e323c4c3c7187d1e162a88d348f070314615477d85f615aa285c2f30f250f5e0ac83d7083912b610384d90b86142a0d8c5a3036103f625680fc84531df411487890f0608843c247898462089c3c4480b901620743fc859b104120762cc85b11001202e2d685ab0b261ff2404c0371b0d0f6622883d8816f2b7c24f80b68d1f0d6c1d08c050c951a1e179854f1a69016e062805a8c4b136c285438b889e2bb212dc04f0072220a027c04f110506ee17e869c809f227c41e804f04b60e2c42681bb036e05f4312868e871720f43fb889f009e096c41e838b0d0e21a444b889105e6326424a88a48717224441e889705e600cc02e85e90c7a30a424a88691932229212dc0d904b5013e027838b1079013e1ed889f04b6013c0c3880a809f227c12d83db009e0a6c40483f3101720f401982a90ed2190c2f7805d0d0e202c436480987b620f43b488091017030c06488630c422242404c2171151013e44f825b07b6) (ReplayFast.packedGroup 6 0xe3c0cd805f08560e0c38d85990b561c941f2872081af040c1c7819b00be10ac06b81290706137c2af871b0a32166439241298336017c21589530e462bac29782a516420fe426c84fd0e41035e0c2838f0206035c0cd805f08560a9409483df039e254c1fc43df8e4610ac013801304ba050c41487210b162e643924129854a358412b895a82070e3c0cd805f0856009c009810307be1c8c2b1825704b204a40a1814b09be20a4269412983360f7c391805f0ac6096437282570df220d4094871c87bf066c02f842b0a1e11041fd871d07be14b457544418856017c28784e70f3e066c30d845f0e3a11043688127024a16a2220c4410e25186e215852b033625022d4c6e504a61be2287c42b0a56066c4a0842b00be1e7c2958cb10336009c0098147030a1b8c0a541478856009c00989530e2611040a44103828e040a273cabb0a5a2ada218c2a305421d620a3c42b00be2bac2968ae482070e3c0cd805f0856009c00981470862158c12b82590206052c26f84d3928e1572081c05f0ac6096421585470de216bc2cb86ed0dea34e427086eb069e040c3534431828e0e3c0e2842a863b139c1ff41c5929e041c3a54147871e10c40a386a5038a08361298d76838b1a9438181ef0b521c0c02f845f0eaa134c21586df024e2aec18e820d0a1e1ce40e284390c361d6c35bc671091e0ea218ec2a3063a1ad626d8328863b004c012831c88bf0a9422f46a580be0a9435284d912a20fe2352c027002632c40a485a997761ce20a3c027002616a4352814b028e05d45ef46a5804e004c4148cb1028516a621886f300be151a22fc4d907fd10c6215859b086104a60948a9a88630e3c02f856304ae0964013801309ae10c40a5855d0a321bd4382875708be1eca218c2a507f20ffc21f8db4871f066c02f842b0d6e0e3c21886c50d4a16a42ce86c70d96135c28c855c8d4b10c436286a519621ad2352c6c1002600940df808508621b140cd86b7085621f42d386c688630e3c0cd86b700be10ac2d185af0b2e1b1c36086cb1a72138435e834f0d4a0434360438f83361adc215838f08621b142d786c106fe1af41a7810d0d4910c60cd86b7085610c42d886c08863066c35b838f10fa1a941bf86bd05ce0b5c15182a110ae077c19d83430d7d0e3e21582e705ae004c01286c7071e168c36287671071066e088810505d20a4400980250216021466781b70336017c215802705be10c427a8c3b035a14640d581a5124a255c44e8435091110c6658805f0856255c148805f08560b7c174848b033a060c21849a58856004c0128085011a043c3b389249313009c009820714911e063c0808c92bb0694245495b82ea36d24acc273141520ee00980251075255e4ab849d091e2d024abcb3f092e2d5a3d9c12915751bfe270808c873f0e7c30f41839326060c56844b38f6612ca2d0c1110b1f163c2d0874f0b161d2a2d0c5950b421d8a2c7c75d0ec2163c3a444ff816629ca091c4ff0246049437f49538e2610f44a04951887a1ce24a7c5a90b5e1d72461c8c30eba16bc3a5489189c222424a6c7610b221d724a5c20b174d25262d0871a9187168c2d487488eb30e7419b47518eb210b43a845858b0a1d62458c1111249221627a851918751c0626c83fc8dc7009c0098bdf08ff20a40a1405f80be066e574842b093e2b8a02fc05f110a096c23f405f88560ba416f805f1162206424b88b480bf2b8c02f82e905ae10ac461819b08d60ba416f8497136a06ac4a08435033e12220cdc05f0856230c17482d7114e096c152802105be314c23389ad077e125c4da81ab134a26240be82e905be2524380894b0916093c0cd86e30da2049c38e494b8026009428c869318f21b8c045808d02061c6a4a4c42b17ca35dc4a3470188561c0437c48c384b60ba416b8471054611bc5fc851905be125c576848b07d210d40d2894480bf2b4412d82e905ae229c21588c3156a017c238846b035625046bb843d0df61ce411a871280bf0ba416b88a7054a008416f852b18a62adc06484b914060efc17482d7114e0a8455982e705be009402f85e50bd62e7c5d98b9d19f2375c24b818f01c2297455e8ce1091524964a787490b3e1d2a461c2e905ae229c21588c308d625244a5894d124a10f46bb87090e7208ac37d492582fe00c44a789510a6224943a5495185422ce459882f7182d253606d894c929f16942d5875c929b009c009801b004a0a8416486b8929705fc01882e705ae009415080c10192030c05e8a7d14f629e41c682f7075a305a4a4c42b0d260a84164873b0b1a1ce2461c2df05ae096c15282e90042314c295817f006210ac46180610bd62ecc5728ae318720efc6eb8ae706ce2992371c42b043e1b8c2cd85ad0e1e2f4c38647018b3616b43828bd30e01251e28c89448dfb1bf42ce8704928b25142cd85ad0ec1251639285930e41250649587230b3e1c82495c5ad0b4e1d72494c5ad0e912496492859f0b4e1b140848720924b1b1c3ae81090b5a1c8a461c2e7004a03044618cd7163e031453948c385ce009406080c90186335c53e48bb8e6e0d1439543518d5a0d4439b46dd973e191445d46db807e2d5236cc42708521b722c2c4330db5107e0ab841e89671b6421987528857268c1508af70b0a0a845108aef007e1084165800100660ba416f8495118610ac4af8a550c72))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac18d822f0b8e1a0c345861d0bae078c384852517a206dc27286fb0e5208d40d3434b85461394449434582221c4a12ac341069e1f4a129c421054a0a8425a84df04a609520ecc4d7110a076433343438a32135c64641c5814608340e2433b95aa0cec0ea433f843e199456a833b95b618bc2488d78863b0a8c44842db89c2221212ac2a50546095425984f70586137c5ea42c3854a0a84010841884ff19c423c83a884df0a8c2748328849b04fc126426585d20b5c2358cf508e1096632287e684af00cc67342558db21612010c2e90026008400d82df004a0a8448184a90909094e364822a849b0a9418e41b7854a0a8c0db83f0845f13cc27a85c684571d4421184270ea504e621f8138840f0a94150841e838b081c35881c50d5d081e10381c5068e1cfa103c743069a1cf2051c2e705460b7c15083370676028c1d341c586860cfc359413985d20b5c15281c509b204e423883f883e311ec5c141ef8166162439b87090df608ac0f941e383ea0994112891283bf10840598589054a0a845c8843508ea1cbc3e082b6839f09941128284838b0a9438041c384de1f32020c1e30081069e26a81c2833b08e4117419b8b36209a0a3c0330551011e02384128253135c255412786160b0a059c52b0165019e015806682470c0c416404183be0102087c2db0a35040e179884a81f30f0c34740df8c420d2a06bc2a5054210ea059c0b301f210ac06b85a50e35035e07c80b301be02f406b872508621c5c086871506861aa207cc0df01f2042405e80250026043c04340f98856035c091828d01be081c07c84730b0103e606f82e905ae0b7c15080f9033a12245f0846b01be03e40d382911312063207cc10301f1048e2d2874e8207037c658812281f30a4406f82071aee03e4080883a81f30a4406f8d771349037e09488b10855035e059842b0ad2035c2c780df0b16044439040df8ad210ac06b80b30b421c8a06bc42b01ae037c05e81031962049c38184d5177e12b407c8738824f163421540f9977610e407c41038b1a1d0207cc42b0b1a1d5438186df0eb607c409384790752247c33940df8b1a16643a540d7816610ac2c6872281670a0c2158941028e02cc39c843d124102ce0a3842b0eaa02cc05e874109a21ce44908bbb084210e436f8cb10eb607d40a98703079a049c0b4860f0d6e183205ec013004a1d9c3128c1305460e0435a409f8c0e186202fc09f00be035c0608013004a02343b380848167169c2d8874a813f32c402fc19b0856250408180d700be027c38680f9004a030417380bd0856094c13f86cd0166219444280df09c6093204fc09f0389040e0cd842b1282066c04f872081f310ac0cd894481bf035c0608013004a037a02fc0d70182066c02f842b002600940f781cf04aa040c07c42558856066c0f781cf01ae030402f8013004a1c84392858b0e46040e28f81030f01073e0e78c5083df066c21582a505462f440f7825511861c844a4872284ab035c060805f0026009408186fe83df035c0608b9905ce009405e839f017103e64a685a30b2e1d8a04fc09f00be040c06b819b085603e42b18255039a095c2a385970dc903e60db84e3110a0094060801301f21c942ca871b06fe021c086871a81f306dc2718885004a030417380bd0026165c0e7870f06fe021c12b81ef01f21b3a12bc1b709c6221412a81cd0a8e1bd204fc0d70182066c2158013004a0a840468085013e095c1bf85ad0e2e0d1438d425781ae09360608013004a0234106c4e105460ca20f7c22309fd037e1bf808d0856035c0cd872104a60dfc02f81030182004c01280df010d040e271851f049a157a06fc25301820b9c01280bd0e1a088c06f8a73016603e436640df84aa073410640d781ae10ac2d680df01ae040c1c7842b03de0e0c129c5b10e9107be06f81c5833604a64a0842a81bf04a406b8103071e017c21580df07060f942d8859b0e9d037e06f80d7038a10aa094c0d7085604a406f81c58b4e1a92091c027002611fc0a540df82060e3c09181c501be35da0e2c12301ae040c1c7805f085607bc2d181c508560e0c12b825883df048c06b8103071e017c215825303de0e0c12cc4e317d6073a129c253041b151c37841ef8856017c575875d0a5e2b42091c19b0856048c4a0812301ae040c1c7842b070616c449441cf839e1d3c2cb8748839f16bc2ce87608247073c091838f02060e0c06b842b129616c436b412989e6040c15282a307ba07645d34123839e135c1c78103070604a41ed80d700be10ac0f784bf10e2157c12c812283df135c27982a505460f7461d83e50a3e1bf40938aad043e1c2c2ce870e839f04a40e787030e7207bc5dd86de83df035c0f7805f0856049c55d820d154a10e43ad848f179d083624c842a839f035c0a3c5a7085504a606b8103071e017c2158129054a0e0c0a38e110e8a16bc3a9414788be16c43a2412981ae10ac09485a70ea904a6215805f01ae117c49540d78336017c21582a501ae04a41ff83fb09be254a094c19b0e3a035c081838f0336017c21581290e46250422e8abb028e1b4409381250df208343724147833613b2094c2a505460e0c38d85990b561c9439084f507ca220c1ee40d7871e009c00980d70252051c12b8259029504a609481478336035c2158941039e32c40a341cf804e004c6bd41298206) (ReplayFast.packedGroup 6 0x68c2444013804a006c394802100361ca43ea801300be162417482df0b8616e42df87130e761ce41348027178e1b540598733090a11e42148d370d4602046c240b3886a0b0a013c01300be16fc39c85b90e76144c2e1871304d20ba416b82df08d61cbc22e802716a202cc0ef86f7091611f45ab40b38e76004c17482df0e66121423c8b56804f108421182c30e65008612a87368037006c27284db0041006e00d80bd04b6004c02f82e905460a8461d80d70ae20cdc3958027192602cc59b832d1695009e00d82a50546035c5e887090026017c05e825b187614fc39c858905ce0b5c01385bb0b721c4c0de86fb099e19fa06bc0bd04b630ec39d80f90586108406b8435004d035e00d801300be14fc39c8511017a0db42c480210e5e02cc06b84cd0daa14d434b86910c5a1a6c1f38c27024a1bdc0cf86e881f3006c39d80bd0026017c17482df0e66121423c80f9192602cc5ab40f988f2004c02f801b017a096c61d853f0e72162417482d7004e04e436a842901022d5c23884a30cf2067c34d8c270ded0206009845908c2117c37481ab030a04fc3898b23046a1bea013c0bd0036096c61d8027010102f600982e905be13dc27a88190e661cec23c88b481031cdc1b6801300be1624288853f0e72131429a86970d0a0c6c36a81a709d630040fe86fb01021ab2013c01b04b6009c1bf82db017a1cb2013c737054a11645e0842109ca006c009805f0b121ce4013846106961ba435d824d0df609040f940278026017c17382d7054a0a8c39c85c5037a2f440f740218036004c01080f9004e22cc05940f98042006c22184f70167004c02f872f08ba1ce4270853f04b630ea010c01b0026017c1748c9305460a8459b87370e5e10b45a8802101f20cdc6fe8b4a8037004c02f85890546083400d832904de136c39c87370e5e1bec21681f3046a08fc38981ab0dd1028e1d88656804f0a94150822b0d9212ca009c013004b0a8416440218896081c221401b85463802009c0210e5a028c38985b1085602cc2e485cb09ae1cec134836f054a009c00982a30036009441e85490a82130c288851f0a7e1c2419f86fb0676088c35c807f038902ce05180210e5a1c4c2d8842b06de0ba416b82a5004e004c151801b004a02cc39c85cd107a04dc22c846b0272136436a8bd1098607d43848511044a073c318862b0a6e0dcc14384cf0e520ddc37d80830d7104de05180210e5a1c4c2d8842b0166173439c82a5054604dc09c84d907f2117c36a8bd1084210d408d81f50e121ccc0e781531aa218ca09bc0b30146008439687130b6210ac2e68739054a009c00982a305421cbc22e84cd026e1b540fa842f03521ccc5c986f704ce129c3848bd109ba140411641a98e5e1b5421782e905be100c1e68153088e183c09286e9033e1bdc24481f0826f02cc39c845d0146008439687130b6210ac2e680d70e66108c0d186f7112a11ec3388679094502ce41e80a30e26008439685b1085616cc39b836f054a0a8c442854109c6094c37d813718021a2c2eb86648147028c010872d034a06b441e86f70daa0544124870904d602cc39d859908fa145c69f8773032502ce2db88850856135c2d5873681471ce405980a30b760084396810b06a104de34987088147008439680a30e560d1c0d840bd814622ea010c021017a1cdc0d4813703ee07f438981b182161ab209bc3450e6e1cec2c9842b034e0a9415182830b8e06dc340868b0ce2175c0d8821d026e1c240dc851f03861bec27184c303d219320e1c1370e12147c10e873b05d2009c009801b05be009411982310d721ba41c1824f1222122c37b872f040e11343994137843e088437d81370dd106c61348593050906a601080bd0e6e069c0fd85890b6a16f439c8713098a07dc275868b0bae06a40d186e90dee08e448741a7854a0a8421084270d921cca05ec0bd0e7616e405981d90e7102f6010820b017a1ce42df8ba6817b008406b873308f20eb429580b30b1a144c09c85c30e5e1c4c22e84cd084609a469b869f0d4618a4315867b171614dc29a84a1006a08ec1684021875a0a8436a81a70e6e02f439c80b30b12170c2dc87130e7607d4289826903620b0c010873308f210a40a984a51a6e2d7c0ee86a10d46194c308867b0c7605a45d784a28363069c39b80bd0e7202cc2e187130b721cec13485130daa07d42c481b1122618bc34d8c27056e1bdc23c81df0e6506c636a80bd0e72069c39b80b30b861c4c2dc873b0a2609a40d886fb0a0a10842c483ad05d20b7c150821d047235dc13286e9027e1cbc223845d03be122c37b847d038627ac7098b60836307d4267823517b6244a05ec1a70e6e004c012887d0b7e02f4419808a834f1b5427d81a708961cbc0d8873903c607ea116c6fb02921eea0f1c5890b6a131c39d82c30d0209fc39941b18e5e10cc17482d70a5602cc2cf831b08ba11ac34585d7045e16f438981b1045a078c37d86e90e12092c349422f8e760b0c010873308f22e0a0d3c1a703f710ac2d68344834f0d142c486d503f610cc15282a3107a069c39c84df0b6a1cec13481b70d16175c142831d0a92130c29f821d09be08bc37d824d0aca1ba41108708863b0ba416f84f71032112446984790e6508be10e84df043e08c438486e908ce15920dbc4eb09920c7439441a7850607ec27d82a50546)) (q (ReplayFast.packedGroup 6 0xb5417085d3191603844bc837d0a3201dc06080b88247064c01a8971089e061c09182f30d0e229c4ba849f12dd06a61d88276832726840c98491133d064e4d08035023e0fcc0c981870ab211da0c9c8db02460a1c4c98d550dba18e432882b31489048e46d89651bea25aa08fc4951339034e0078b1880d7017c2544035806a01ac4c3403580d600d417b80d30936154c66a85db173e19146a2832b023e33e407081230352064c4f589df18c2275a0c9c123006a034c66a85db173e047c5ce818f05ee19143f3840300d6064c2278489061a266a0d4c03501a6364466a419380d600d406985531341048e01a80d319aa176c08f82f70bbe19540d58312823f034c01a82f719aa176c3228d450656177c32a806b023e36342b5849f12da25ac0ac8974823f00d4069855300d625ca074c9af038a26da069c06b11b502fe1e382a0816f192c0ac80e1065620dc67c409780e22e7c3228a55173a33e41c882e1031e038420180d303a602fa035c0b7012e047c074844f00d60bdc551830d038a29540e48aaa81d301ac0748034823f01ac553849b006903a624a8aa8816f20ac04b40b185ee17cc32386530515025e4ff806b806a0bdc0358cd50bbe19542b5803500d6059c17b8cd50bb619143f38427080e13bc2ef86550626351424f803d00a600c414f8137173e17846358cc502fe0bfc1978347012e35745ce826d171e185430c86130bfa181c31780e903aa02c408f81fe812f01ac01a849b198a127c50e809702aa285a04bc495007a329c576406b806a00c4035809705ee00c40358d431425029656b836713e9025e24a8da31056194c32885e7173e191402d8b9d19f20e446b6809704da101c04fc193013e03a2035c031006a01ac24f80a5016e30a432185ef00ba055450b844f10ba048a05bc0b7126505560be817f009902de2278889124e23dc2f386530f8624ec49a854f112d029624a82f715da30a4321863d0bde195447b8313075a2c2c21082f703de03e405b406b800200c401a849b00d6151c02e406b8bd218f46148936809b113c343888915bd00d6026899d006a01344c34035814a0ab402682f7005a0a1414781b5006a06a40dc815505921454186844f00d6291452a81dd0bb609561a68d5483730134052802d050a0a3c0da81a906b60f14158863b1c0a0dd20d4c2f704aa0bdc15682c9037201ac152403585ee0ab401a82871aaa0b2403581dd0dba18e46ce4035836a00d401682f704a900d6016827f006a0f6c0d4847684ff125c4ba81b9878a09fa0dac02d05ee06e44b181b51bc106e615182f7078a258c0da89eb03720a84153c1c913d90a964e68974854700b417b84911bee0c4c4b882870562355431d8d9c82ab0bdc422884702aa2762150c30d0a710a3e0268992850f1b742ed41b5805a06d20d5cb9f0c8a06ac67c4285814a013417f899a84ff096c06d823a83b3071418681d911d106a61ad850b19260c7c17188cd054d029646d804d807e2a6c50980a505ee2b9448a856b00a606a4026424594620bfc1228a3300b60d9c4fb426b94a6125c52840a5814a245468a817d0972037443081030716060624b8aee814b284c135803105ee24dc0c08d310922305c2f28939173e19140528cf91ada0e5c49a426f82fe2842135c5471a2909a60198df284cf350c4e942659a86276212acd4312d5094e2278c92849f0c340218b9f0c8a2e9467c818f01c212246368c60849b113c33542258c8e198415a839908060892125c02f0479073e0e78d9a8483113c28a8c8680af010c02b423b8a9e20543c442339c0634020cfc30d033d08be16c82d50afa03cc1d5422b861a08aa116c4f500e20a3c3498bd106d60c640694123960a048c586422b86ca115c0f842258ad2121a0a9cd69130500d601a8152844713bc27882ae838315cc09182eb07420e9c19580e11a8a1a6467c406b8caa177c01e802f196a194c328863b0c8a0aa403581c0843b102c1ec420d861a20641b181f0841706242a28d34840f0ed460b40a5861a0bdc02e8c170bca0eb429c40138026029204cc0130131080e009887883fb004c3f84141802605020fdc0130a4507de0098d3283eb004c40741f380262e520f8c01305e100a6009802883df156c05741e3982a016a057c2f7015e05f440d8c190cb60c7c1d6856c815f0c1c32981dd075a02ba0efc6470c76051a0ecca55077e19440ee405780ae325a0e9c693090d073e0028650838b113c09141c381c6028a0dec32307760dea0dcc03d06b6192c1e181b907410136016803d053e194409b8651009a19142778daa8373038419580650d3235120dbc4f706a506d62318bae83670e243ec8c650eca0d720d8c2a9115a18e40b081a714aa120c40881ae83570e5c6a241a98dba19420aac56b009b0154016803d05ee0a7c32986510caa2e7c32285df173a33e46d58d45009a0554136809702ca17f431386050cea10241e882d31a9a0d5c07441a7807a2e7c3228cd1149a36aa0cfc5730c9105661ad8d2682af1bbc6a2415385521b7431c413f8bf6366a09cc63f024a330209bc1b3036a173a092c157086e2f7207cc54f05e602bc0be8bfd0cb60bac45540d781c60c140628ba0817b139462640b3802633c43f8861e8103080c09d81d280bf004c0ac815d0051009e3d88bb91aa500966a98bdd0f61008621483908037) (q (ReplayFast.packedGroup 6 0x14444800902ea061c3f287f304a206bc1f98c8b02f232c4704808e800b028c0018057089e0084029800905e6001464c863907b6051c57140578006008456a805300120bcc64c8d5f07b6015c1b080d1119d015e01080b7028e1da431c80c30c8a301c5464053830e0ab422783f3114e1f940ba8c8b05e60b2404783430895000e029800300422b8c22788890fee0022001c0530006015c00480210087108409c400380ae000c1b3802115aa002421080610532010a030c0c9007e2ce2021c02100c217942f38b9f173a063c02183030fee2cec59c8355075e0cb4112405780a6000c1b080d100ae091c06a886d095e085202bc00300ae1794010829915aa33cc01088f71569015e21080210272010c1b080d1103a016422782f303e20bd45cf864519f22e74070818f080a02cc3eb4003804201a44be8003001200840ab400380422b54034897d14be05fc227800313f2001402b40bf8a3231e2034c0210006265c227830d00422b540618299142a29542f2806199e601840188ab4800b0c0c127400380420014001897d151a27e414c806900af17946798a7a8007008456a800312d2290c06180be8007008402b802115aa030c14c800315f500160108421027200144be81578fee29ea09cc969007e28ba002c42100422b5403b8dd9000901de010805780ee2722002c021018604e4001c057000a000c6484139807e2cea074c0c712f902de0108b3b14f601de0218076801b003439a40978456083203bc831192d00260108af90146008402980cb00422b8c227802100122b540648bd9084a1da42f283db07c2295447a8908801300cc010818901b203a400480c5120208f405b8a5e801303640198043089e008400480970bb618e4614814718e22422004c189001201dc31c40e9806621445ec40cb807e2cf205fc021145e36a450340b987ae04e205bc5d50bc6190c00440af8b6a34b2051c0211429019e3bb842d0ef5014e0108996807b00bc24682a8806b07945ee871e8043028c05780b7004211640298c31030602dc01080bf093600d4148803d0bb62e7c5ce8ae9031e05d431b403d815e028c0298c31017e032c17b802b062605f401e8b7d009605840d7818f173a17d43118df080a7028c42780ae804302dc05780bf00a600845754053814600ac01e8053006a046c17b829f0bca17a42f38645026e177c11187e716fa10a4033402180420bcc05f804f016e028c057803505ee30ac61880c102fa032c18983ad020602e40748157034e229c3ec817505e6229c1f980c11a3a22da0d3cb55092e2d4a0abc0c105e6113c5d58d5f114e0fdc1f78543116620941ae868881d302dc24f8aee8197028c015803d00a600d408d82f7053e194432a8b9f0c8a04dc2ef8b9d19f2088c5be804b02a202441368d4b03f2075c24a8616817f02dc50940b9815e028c618817d1856030401082f705e6156c05c85df0caa0c4c1d68792817302bc0518c3102fa30ac06085d5006902de05782f7016e028c00080af014618ec0a383db0bce33cc0be802105e6320c33b83ad1bee077205bc5dd0c8e194c0ab8d54815f24540518001014602e412180c1004207bc05782f30a9e00fc24a80b7125a030c47688fc816f028c01f8035030e00cc64c824107b6127c05b89548173028c0658021014600fc05c8495124502e605180af0a9e0bcc01a844f114e23ec24f88f8804302fc0d880b915ca028c17b803f0042317c45685db08460962010c0a3004210bc0ef40bf806a02fc0c280a30172069c06082f7035502fe05181b10172069c6fa80be8173246c074891480ef19141c88403173e33e40708b9d031e113c52a848705c2322c2e984f50a3201dc05c41b1836a028c01581b1048906d648a81b181d2285a0d5cd8f0ba902262ab8088834f217c0514193830a212205fc82b017d05660e680d90c01048e24a8ae881d309a405140a5944a031405240bf8192031442a8ad6816f21740a340b183161f8a051c2f70326028c46d8963016202fc189849d075a03a405b82a10bb618e40ac89b681d3258c07488db024618ec158802f135d048e07488db05ee02fc18981230bb626bc0acc2551489048e46d82f7017e0c4c074803d0c8a33ac52289ae8163258c07488db0146064c17b80bf062602c424e83ad0246368c4ed4123861a070205fc96301d2028c0c98651133602fc24e89a281d721ac14d836f02b2192c6f180f10a0a23446bf8411173503a617f88da8163368c4e940a383260bdc09180b1014603ac0d380e913be0c341ad83c5016e1a3415341a7805e00d4227818705e61a1c64c8d5f04820f6c2a181b081d7267c05180b1005e048c0c982f7089e03ac133830d0a2a295452285db0ca235541a681dc81d700d40c38193089e028c058802f0246010c42e82a907b6322c2368a55011e176c328881718e2366c0ee816113aa0ee44ed829b0b6638240d740a391ca00d40c980a305e6326407581870d0e127c47440a391ca048c0c9844f11c2028c0ec88e28147048c0c9844f11c2028c0e18d9b01c223643288a5505c231ba058c0b11366064c01a844f030e0bcc34388a7136e127c4d840e99056048a058c12311ba267c0c9803505ee113c0c389ad016226bc074830d077e29546a340b1907e113c0218055006a0bdc14f80b107620d546cd8651173e069c52a8cf9192e) (ReplayFast.packedGroup 6 0x342c0c7812d157100c645487cf06160bcc227803102fa34d45d5855507b60ff40a3876907a618e42448b9f031e06ec4f880c3140100c64548aa50f9e001c4f88a010186010c02e401f803e000c48b801f11b600143e7801f122a22a4018803f016231fc47588f10c8617bc2a5401f80b6015c02d800500c2103c1858459009e0fa4227871f00ca0054162832b003e15a4659818f0f9e02944cd82f9012200ec0bc409185f225841ac83b5034d01860488061000a016c17c87cf005a26740b389650cde25e2048c06100b600143e7811d12fe14ec4b7406180b6001422c804f133a059c4b182fd007600b440b85db173e2e940c7812d1335016e001805b00c21fdc57040618122016c0168005000622a40348c310bd2177c0308167102e28b2048c05b000a000c4548069186217a431e87a680b7016c0024065889e206417981f103f60fac129405b91520244032805b1966063c25c8c310bca2e7c0dd8a1280b722a404f816701de00ec02d8c5481df0be4016826f040d027e17c802d067a081a032c459009e027c0fe8015003e029407783db08b2013c04f81fd002a007c05288a900ca059c02d860918a904b607781fd002a0d6c185844f10320bcc68184890af2105406b855509ca0b3c1c3839d170903be0fe801f002a0c2c227881905e611ac2aa8543109a035e2618331019f0b3c5c240a58616113c40c8cb3081e065c1f48041058a15e40b888d106622fe4222821d0a0501961ad830b03fa0bcc227833d186217942f38b9f0ca6286c17e803b1ad606ec03283ad031e03841268489074621bc15d87350b562c5a04fc09111522b5c47b85e90bbe00b404f8167102e28ca04fc8f70bce194c2f485df0bca2e7c016845908ea28cc17e803b0376205c61b8065031e05440b28cb3119623242ec87ee812300fc0b383e1025a016e24f8154800b001402d8904811f0f6c6418c6e80b700145508005130e016c0028a9a80bb127c507405b800a00ac6d789fe800f00ec439842f18a90016003891b000e023c01880050616113c02e82f9012210840b3805b0076205c6718d5d18aa127c2ed85df018203840be8b9f0caa06ec6b5818f075a122420b809f05362c32048c00715ca00fc047405d811e001c01880050616113c02d82fd0076017421081670fea2eb46718d5d18aa127c2ed85df018203840be817f173e19540dd8d6b031e0eb424484171686093456f8291013d017602e803f06160244583840f07d215cc5b1409185fa00c46b58c170ca219540be817f173e177c0dd8817031e058465981af05222ca202ec03f1685016e50b800780ba001c0478031014a016c067891480b724741dd80311ad6194c2f3805b0121029600388ee81230d9c47e405d800e023c01f8914800f01740478031000e04fc067803b1425001e02e81670842023c01880050616113c23a800705fa00ec6718d5d102e315424f80c1019203842ed809102fa2e7c1d681bb031e122420b8dcb013f044c0bd81ae800f017400383bb02ce108451982cf01de127c51b400780ba059c047803118060f8465386410ed204b4003860b018203240be812f093e06fc0528dd10aa2288202ec08f000a027c0b183b106aa32cc0c7830b081e0fa42b48031089e1c7c17c8393007e284c01d869d01ae17cc2fb8a650bce198c47b805d07362b440be80e118de34ac6e74163813e023c1d882f900621f0c60b86510caa05f45cf85df143606ec40b818f02c206bc148833c813f0eec0478475007e284c048c03105fa00ec6908d6b0ca6194432a85e7173e177c02d8065174a205c048826d02c6027a0d3c65f062505e66688b9f0f71023e4cc800511b6023c4b1802d1b5d0476016823d12c503be2b983c7053634ec3d5408f889e259417e803b011e26bc07789b11786063c3cb40ef80762eb424f85db136e2e7c443824c811f00ec17e844f027e26c45e1818f10062e92030c003166900160018af300062654002803f00062654077892f145a353c53c400581de0474001806107c21da406480c5093e29d4543800515110186077803100c2000c5168167011e338a030c00311fe0184479411d800605e40018b31000600c46cd86530bce016c53c40ef823a069c001803f093e06a43fa8a3d01de28fa0d4c93f01de250a0d3c00302f305e449e86e1147505e601880cf007d04760018ae081cf038c1d88d0e81cb0a74016803b00aa0ec46cd8d0f0ca6195407280e70c76177c52282a9102e0c840b28163023a174209fc13f1759055e1ab80c5037902c601982fd07c202c4343854f10a504e60bf8c16819f306c63f4069953a01a44ca40b796ca2ddc1448b6c816302c466540b381e22fd2058c17f042d0076185844f103201040788335082a12045fa83ab003a0b646e78557012d028e44b8974811f0314533407797ba121a034c17f15a501860f18da280af000c4ca40538522061c0bc85510276174c0c5844f01621544324826304ba15bc067404384a61a1c1ed817d04ad00363298659035100266c48dd0800b154414a4003804200144b4802100060014421818704b60ab422780430012272c16382f311121a1c64c8d5f13a20fbc1fb854309fa0d7400681f700ee25f406886888087008400180051356061c22783f3114e322c1798a55138e18e463488de800b00842278005111200240218003089e)))) (q (q (ReplayFast.packedGroup 6 0xccc0c887350e221b4c3af8433162d00c6185844f1031007e0028017089e062c430401d97be2ef40a24017803e005c00281190616113c12d8819003a082c64c8c9b07ee0cc404b801501990076002801f04b60c2c2278819002e062c08c801d08da193c2ab854509860cc411782cf00c1007600f8031002e119412d800503160c2c00e8d0305da04ec004401d85220c2c22788190316065c083810d04c600740e388d08063005c00f830b089e206412d8005023200c41058c9919360fdc1988097002a033a018c005002e007c12d82d90616113c40c818b023201bc236864f0aae1514261833110fe0e8c0188bfe80df11941ca401f803e001400b818b00de1e14185844f041620444ae401f800a005c0c5806f0f0a0f2c00281190616113c40c825b00de32641fb801f1abe005c105818b0f0a029c06080b30916065c10d83ce8167062c696861f17f60192053c00500de005c0c5878501b20b3c1de878e81232ce41d98b3a80130a4412e827b0a4a0a44004406f802e03640488017000a07340c5830b08ca01ba048c30b089e206400b800503160734131826104e202ca047c03b0086342a03dc7c90f7a087c3e2400f80f6003c0b7401f80b2007a041c3bd01050236046881f0b5a1fea046c5a70b4a167c3fc408b80fa1dfa041c08b0105008e0118c5a81171ff4417881f0b221fe2043c4f91b8d020e0478ade80ff272c05b8b3c80cf17342b78c9480bb01fc56a404595be006600c812113b5006606480c31529005e1858005030e006400b8065023a0242014c2cf0f61005e00c8005008a0c2c227881904b6061c00b808d03a2072c3c3802901060174093814080bb096c185844f103200140e58787030e326416e81f502620b3c05a8d5300d900a612d830b089e2064002801903961e1c0468187002e00dc0228ad50232017404380e500fe00a40a080f31ae614f428c86c3160500a612d830b089e206400281cb0f0e061c00b803719320b74014813100ce01b203fc76b01d2271a036c0cb139500660228ad5061600140c38019032e0a3468185750d2615ec2be822901fe041c0368bed077a023a036c46d070a1e5200cc005030e0c2c227881900da0fdc059825b002e00dc08280f501fe0064045817303221e1c053406d800a061c185844f103202cc12d801708da34f40a2816d03222e1c3ca84e101ea029a022c30b089e206412d8005030e01141fb806d020201ec041813b00fe072c03287870406049e167850d0e6a1aac1a78726820300140368037008a0fdc185844f1032096c0c381190202076c0cb871f00ca340c07f8107026615d42bd850919362fb40398d73011600a405e82bd06910406002806d006e0114185844f1032096c0c38119002e04bc14b81010f0e049a097c005030e096c185844f103201b400b8037008a0fdc08c801902e605b43c38b87024f022c3ba80f3817a033200cc03704b60c2c0d7814301ea03fc00c825f01ca083c46880a7862e029a072c869019902161988c9a80db001401b804500da04d40c3825b0616113c40c813b00ca005c0e58787005235cc042829b02162f943ba8086810b001401b804500da061c12d830b089e206409d8065039606bc0ca80e480db0014185844f1032061c03680b3032e15f4681406d800a0c2c227881904b6061c01b80b3032e340c14685750d2615ec1148c9b17da2b5c56f807307720214167810d00d902ce01b825b002e0214046c2cf024e2e1a022c0450616113c40c825b000a061c64c846d05ba2f2c04680371bb603cc00b8c49016607b2079c19701e60a02059cb87016502fe0788c3c811b00140c3846d061600dc046812f032e047468180ff02962e242ba80be825f023400281871bb600dc64c82dd08da0c2c227881904b6046400b8787189207d40f68b8701ea029c19982cf025a2e240e88131016a130c6a985190a7a02940828107101504b62708316811b00140c3846d061601bc08e808c8243031c4c2411d832e340c2ba8be2811b001418581871bb6326416e844f1032096c00b80ec80cf023403340ef8f32164c3cd408d886610bc3ce406f806e37ac0464017806e005c011806f0322050c0e581ed11a2057a076c037189203960f687870cd20332046c0370c0234f40468bc9019b0b3c160404586ce0112034c0690f8e06743ef82270fd502c6038803700ba1a243ba808c814b1b6c4f4409f8ffe132c0cd859f1001024609d846c811f023c04887e904621fea048c23f04721f72047c7bf0fa208d43e540458616113c40c825b000a061c08c8071019a0114090819701da0fdc1168d0280cb065c032406985061f6c3e3404580e200dc12d818700ba023404282cf17920b0400c80450322050a032cd0304ea06ba030c78717090176038805903a2072c1b4886d19ae1e1c0a0846c80b71e8c3d482310f49015e2948214801b0c7c0068d9a807b039c072403181e615f41d240078076357401e80e1011d00160038005153d007e1b4835e800f00145718005132e001c0028918800f001401f87f514290016001801f0062262c0028421007e2aca002c003003e00c45598003003e00c44838005154a262c4548069000e2812018c01f0062261a021c02f06e100c6018801f084200fc54d4031803e241400f8005115200c425c8c310bca2e7c0188459009e1f3c5018a5d0376) (ReplayFast.packedGroup 6 0xfbc2e98395000635cc0078161181e0204002801d013e161c03488810796023200ec46d07b6373c56f8069046e09e46378b0300261da447488ad12e9004e51b8b4f1692073c542400f88da0fdc1f78003035e09f420d800f03b6142404f80290149003e001846d07de06bc20d827d1ae60fdc6e783950026027c00783ef016201143bc80a4801f00dc0078c490331004e42c850880130b3c4114005826605cc5c68191027a004c485400380120014227800305e6229a00dc421004d00565db801c80170c2402040038016001400483f308b2000c00a804f030e218c3f981751916320c0558251023a347401b887b040200d42b0801b170e03c428c83ab074e04b40848ca0806b002400283f3030e218c64585b7034a340a00dc009000a002c43187f304a2006a012ccb1174e05dc0a2400b800a00241f9842108b2000c00a804f089e061c45388630fe605d46458c8305e606bc68e8065032a0b244098cb1040a15440f6864d00ea002c078854c8017002c012401b801200140ba818707e6322c03288630c9a000c00a8421089e229c1798025195a320c155800b80360284064800a804b2cc401f89ba80372b8401f80528017031c4bd4009804a0a6c0128005030e006c64c82dd08b2000c00a804f0012154401a824d059601840d1800a806b00942278005030e006c645881908b2000c00a804f0012154464c82dd0596018400580350f6a0f5c0d1848b0aea02bc0c880370132004c1a4403588b2000c00a804f001200942d981a31a05002e0a28cad0016354c44f806b0f59006e0128015089e067c00d40318192197200dc00508b2000c00a804f001200dc1ed8187004a15442a782cb006204cc09d81250136193401a801b05ca02cc02681910452026400980a6803700540188125089e006a01ac025002a00c409284590006013c00485b300f500c60018015000a018416583db030e11640278009004a15442a781af032e065402680490c9a2f7405a805a804b11640018015009e002401a82f3006204a40028025193211640018015009e002400282c700de0182012c03505e6001464c8459000600540278009006a150c0188811089e19241728005006e04a403c8459009e0b2c03085c1004a1ec464d807300bd00d601a8459000600540278009006204a400282cb00c20454037c44f07de0fdc23280970e6a10cc21386d3024a1cc201ac005030e00c422c8003002a013c004844f0596018401a8c8b00ee25640d0890c806b00c422c8003002a013c004806f1a5a00d403cc1250342121a01ac015089e1164001804f001200c40378d2d0c920b94002803707ee01841658187025200943d8829103d6045c0ae819500d615840a182ed00f212f40454031806a00140188015059600140c3803508b2000c027800900c201dc5eb87b50d9212c425d80b90ac101de0a28bdf1aa500d622c8003002a013c0048005089e0fbc1fb8465006a025c03b8bd7024a0b2c39a888b00c1012600a8003035e065416580ce806b001403b816d002a049422c8003009e002422780b703ce07a401a819700920b9424381f30a3201cc64d40b7802a0494696807b8346121a03bc003002a0b2c22c804f0012119c06b405b80f6016c21487ed044e1f82027c04f1171002600a8005089e002418680770ae6192406640a1934e29d40628b2680ef00146af8005019a001400a8009061a01dc07280b70af213d423483ef05b20b3400180d3032a0bb408280fb02160e8c05e80a1196d03962278187034205b465c846c80ef00241868015000a113c03b85730b92171c3248903090a0f0c05a841d096213043b8876f1add035e0d7819501a72edc067c02500c101de00a82cd000a0334004830d089e01dc00a8125003501de0028077019b061c2364077800a061c5db8015000601840d78195004901be0f2827504e601da004c005030e0022029c9bd137226ec4b381cf12f50026002801500de11b469a80b700121a4c001806105360b2c1ed8687010e013405a80668013000c00a844f000a01bc69a806105360b2c2e9846d016e00d402980090c6e065405a80248197034c30040b7889e0b5432440838796020a059c841115e22f445f801f1181029e0838348810f0974034804c80df00140c385d3002a113c2368649006a160c25e8d5f05e60b2c1e58bb70eea0ef419b8805101a0d04403406780d204ec3d881af02b60092030c9bf007e2cd2026cad5134e2c9c56b8b1d003f00cc6424015800a116400a801f111a0c2c20783e90a32113c38f881907e6046402680410ae605342228cb109ae337c46284c2809b0c2c227840f0e3e0fa440c83f31966046469680af114a16dc704806702ee0534199890a803f00544318004802f0414088838c802b0c2c00b801f03fa005404382f3000a046464c8d5f04b60fdc2a180d6803f001400f801700630bcc64c401f800a00c40c380170d0e007c002801705e60c2c227828d052e357c12d87870a8634b41678c9b12062e1419981ec803f00140c3801f000a0fdc00b87cf02320c2c03081e703d207841ae8695002a0b3c5c28339097a086400282f30d0e0fdc0ed850900ca357c09d806f070608a456a804d093e21d2037c2cf0e32013438386e704421c42030c005002e00c41678687176e0bcc08c830b089e357c12d854318a634b464d8015170a)) (q (ReplayFast.packedGroup 6 0x9c0c78047170e08cc08980cb00fa02fa01ac00d005e0bf424d8491007200a401a89e700a20aa424e8639014a2e7c677864a806b0bf401c8459005e096c24e805907c62ebc04e86390c7602a45cf8ba300ba038401a874d01ba063202ec29b134501661e2898f01d62642014c00d00b2000c000800d0052266400e8d928053266402c800d000600bc0148daf12e100a601783bb064636bc634802906f10166006805900ba2c2c3c5802f1b26006c1b3815713f9017602c800d005e22641324059801a016402dc495007d0166006899905f6364a01ac03b0bba17cc40b860319a1009e01d8ba51a4a00ec0178c25174a00961a68de50be5003648a8a13001a009c4c98ae504b6009401a849b15d100d617e805900b61edc14880dd006a2b9a02dcc310bce194c3e182fd186217945cf8ba301c2179c329849d0626307c5a783ad01520a6c6254059878a03ac24e8aee80af00844de83b51ad619445cf8ba31a1603846b4897a808b25bc022897f10ee2772013caed004e048a029c1870a9e0a6c2ac85cd0ace06bc1fb812b0a1901361e2835b05e6036c1ba8c230a860c940c3835b061230bc64d85fe804f096c0068aed15ca009c06d804d000e2bbc027c3c90475013606d835b103a0602024c021138101161da89dc806b0ed40158c17062605f43288655173e177c0dd8063006901061358495093e295a01ec03d092a116a01ec00713d100d601d88210f1900ce1da89de801f0854293800e8063278c6858984805b127c4f640298a5614b4051402580062baa006c993122a00340128915001a009c0c4802b0522284c3be86510caa2e7c2ef83150375009e2488aea801b003401385471426216c618400d801a264c48a8029004b0bec0128ad08053009c0c18c310bce194c0148031019200b2018cda3146900b661885e70ca617ac5d9856b062214ca014cda31445009e0018aec804b032467e400d84b6264c0c28395052214ac1ea800d122a009417d856b0ca6179c3c18a64801b00841b6836706d6009c0068b32804b0e540c2829107aa147c1b68d7d004a05d404a80ab05261572013c03700b20dac0388ddf0422312407e8b86804b0e5429580d9004a000c0c9816115d2284c67180c509362a02012c02b15060d5c062888e803f038c4bb401b85f2006a00ec2fd05f225b200dc2fd029d00661e480f88013115408740078012265c00480071336000c24b83b912e6239c687801181c2038c0a9400980221fdc0048a150012004400c806d0fea246200cc58904b600140048a9e80232b8c004c01f084200fc5738003000e00242c4825b000a0ee424b8b4d12722af4591802d027100262c4855b111203740c482911ba21484658809e800f00244cb80110fee001a009cd0b0bf20822008cae30013001c210858904b6001400180090022125c45180128023125c0084013807e25cc473884713b200f44f04011807e263a004c003092e2bb2003c25b0b12001c002801f15aa004400980091231004e59c89ab01222cec2988355003a00c2008c07f154a05fc4e54009953e092c50a4007800e0024148800317de006a004c2910312001c0018026800f00140018189052211b4257857f176e027a002c187000e0fcc0ba8d1d000a17fc0c383f305e605d464180930022036c1e08325021a0e22002c005000e061c0ba83f31906108401281af001200a464e8adf05720064581801313b625d44f188e901ce2612009c03f002500a604a8006804b05d40558291081a042c0828329193d0076015803312610026003818707e6000c0028bef004a006a003c00700062c0c05284951635001e002818700060074003801f035a04a4004806c800f001400e8129000e15542ad854300062fbc00f81ad00da0b3c56a83ef000617040888105092601041ae8689139e030c549401d800a001c17981870006009c00e846f08a2007c0148b8d00da0b3c3da4029806a01b200ec003030e009c2ad8bef0052007c56a801d035e02041148383101500760018027059e007403640298ab6150c5e5864d01a20d840f48688803f000c00b4009815a1eba003c009030e000c58180a5092a27bc5c08a5716fe2d644af801f00660be4073842f000e2a6200fc9ef17022dfc00f8b588013000c0028bef005201141e58187191604a414682970522000c3a381ad020a05146568be5012612dc076840100110116002802902520a44124800317de2fb428e8017022203ec08280bb00ba010607785ab0b321e8201ac1af08361eba014c00500062fbc0c3801b004f2f5c0b58bf280370f2c4054017893e125c4f3803f16a50016431801b000a0bcc0c38dcf002d006e00282f3072a000c0c3846d113611c41fb801b0596009c56f85070052019c052402988a6085413c8d691bf1009e00a809e80370014179818708e211b4001889b1b9e174c1ca8015013e2b7c1678027035e006c05240279b66020415f876d00d217b40688df8803b068c00d400580060074002818708da0fdc63b88a1001306b416587b1001100760c38005072a11b41658015000631dc1ed80090f6202040418587010e01a40108ad480130184010806c800b061c2e980090ba6001414b828d0f0e0b3c1608867051a0a5c6b985d3020a03b2002c003000a13cc27a809f118e235424a88d6801f015c109805903e100160c3846d07ee) (q (ReplayFast.packedGroup 5 0xec0098037000e0db4000801f18d219f432180c10192178c002804b072a07340548088800f003400a80010026061c004847505e6036c081800f002235a4038800701ee056200ac01d0013002c00f87f7003e002c12d8013002a0c8c60686390c8a0b3c0008475007e061c180801b00420c246828823072a00244048545010a0afa00dc01f0016004c00a8323181a190c2f7800501922f62000c01f0002002a00ac01f059e11d401f8001030e0d9c006802306b60f14684805301b6001400a801b01861e42009c0130016009400787f5003d009601f801e8023006c0088022800b001456a4023800a29a2010c00515e1007e0028ae2803b001457d401b800a2c0a00cc0051429005e0028b008027001454f4011876e004a007c005123100360028af8801700144cb4009901236cc660400781a20d8406a886d001e085418784b701bd0016002800d11b60004001805b12450016014800d04b6002400380010006006c01f84210032010401f800b011e0004001801b0076010c5d180e10496006424a80051ad22982005c03f0002000c24a8b12800f258c0048029001a096c0058007000600f4179803b003a0f242a78db7008a010c5d1801f1335001e003801113c6008c07080e31ad22612008c0db009d002e006802900120044005849b008a2fa4011401180120074014801700ae00a4006825b00160044010840f0616009c011818f01c230b40db8bc3090e0bbc17584570c3e101401283ad1ad619445cf849d0061009606d8327071100861e4829b06de31641858027031e30b45e1866d05de0bac06d8327036500464f080110045005e248800b93be00cc68780e101c62602004c029001a002401f8421000218d40018495002e2c6a004c9630042002c014800d04b6002408f802f023e0094026811f00760bf44f289eb00862e8c070864b00590096012800313ce092c4c7402593ca092c4c640098042002c014800d04b60094004802f9386000c024400986b60f141848c2f05fa009c011818f01c20e8c1d38331005e00d45e180db001100d617e89eb13de0dd46f389cc805f0f1414d864b0ae231644f58bf91986324a012c00b0052096c23b80db009e267a011c2fd1a1e17c40128ba28017003401c8963001a00e424d899d006a046c006802f05fa126c01d8055004200a41e2849100720d6c14e825b093a008c184800b185e0f6c1f683f5055222b404e863903f22e7c09b8ba319a203840a883a3074e05a4198860d098617642bc884680470f144e180eb1389002e0ba8d1d01b600dc02389ef10d6103c222800b1962008c0a4404781b605d468e830905fa0f141ad829b0aee) (ReplayFast.packedGroup 0 0x3200140018000800b005c005800f0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20553 : (runProg 6 (evenMask 217) (s20553,get4 s20553 0) p20553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h74 h80 h85 h88 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5751,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1421 91),(R Z7084 u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2593 u98 98),Z3443⟩,⟨⟨(R u74 Z501 74),(R (R Z6407 u21 21) u85 85),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1603,(R Z7359 u98 98),Z1603,Z1603⟩,Z2850,Z3858⟩,⟨⟨(R u80 Z815 80),(R (R Z6771 u68 68) u104 104),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u37 Z1970 37),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3089,Z4460⟩,⟨⟨Z1114,(R Z6929 u70 70),Z1114,Z1114⟩,⟨Z2368,Z7848,Z2368,Z2368⟩,Z3259,Z5091⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5851,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1502,(R (R (R Z7106 u21 21) u71 71) u85 85),Z1502,Z1502⟩,Z2647,Z3574⟩,⟨⟨(R u91 Z554 91),(R (R Z6439 u21 21) u85 85),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7495 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u56 Z2880 56),Z3883⟩,⟨⟨Z890,(R (R (R Z6815 u21 21) u68 68) u85 85),Z890,Z890⟩,⟨Z2122,(R Z7693 u98 98),Z2122,Z2122⟩,(R u121 Z3142 121),Z4544⟩,⟨⟨(R u88 Z1232 88),(R (R (R Z6969 u21 21) u70 70) u85 85),(R u88 Z1232 88),(R u88 Z1232 88)⟩,Z2429,Z3276,Z5191⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6068 u70 70),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1519,(R (R Z7147 u71 71) u104 104),Z1519,Z1519⟩,Z2693,Z3639⟩,⟨⟨Z671,Z6584,Z671,Z671⟩,⟨Z1813,(R Z7540 u104 104),Z1813,Z1813⟩,(R u121 Z2942 121),Z4164⟩,⟨⟨Z929,(R Z6853 u68 68),Z929,Z929⟩,⟨(R u44 Z2226 44),(R (R Z7746 u98 98) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3188,Z4616⟩,⟨⟨Z1329,(R Z7006 u70 70),Z1329,Z1329⟩,(R u44 Z2452 44),Z3303,Z5441⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z6241 u21 21) u85 85),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1551,Z7318,Z1551,Z1551⟩,(R u56 Z2768 56),Z3752⟩,⟨⟨Z724,(R (R Z6725 u68 68) u70 70),Z724,Z724⟩,⟨(R u101 Z1895 101),(R (R (R Z7588 u21 21) u85 85) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2978 121),Z4320⟩,⟨⟨Z989,(R (R Z6885 u70 70) u71 71),Z989,Z989⟩,⟨(R u101 Z2311 101),Z7794,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3207,Z4728⟩,⟨⟨(R u91 Z1383 91),(R Z7029 u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2557,Z3357,(R Z5612 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5765 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z1428 91),(R Z7089 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2616,Z3491⟩,⟨⟨(R u74 Z508 74),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R (R Z1631 u16 16) u24 24),Z7369,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R Z2855 u120 120),Z3862⟩,⟨⟨(R u80 Z819 80),(R (R Z6798 u68 68) u104 104),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u101 Z1995 101),(R (R Z7620 u21 21) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3100,(R Z4476 u36 36)⟩,⟨⟨(R u88 Z1136 88),(R (R Z6949 u70 70) u98 98),(R u88 Z1136 88),(R u88 Z1136 88)⟩,Z2377,Z3264,Z5127⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5977 u21 21) u68 68) u85 85),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1506,(R Z7125 u71 71),Z1506,Z1506⟩,(R u56 Z2654 56),Z3586⟩,⟨⟨Z565,Z6518,Z565,Z565⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7499 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u57 Z2916 57),Z4080⟩,⟨⟨Z901,(R Z6833 u68 68),Z901,Z901⟩,⟨(R (R Z2164 u98 98) u108 108),Z7719,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z3150 121),(R Z4556 u36 36)⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z6988 u70 70),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,Z2433,Z3280,(R Z5363 u36 36)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z6114 u71 71),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1530,(R Z7162 u71 71),Z1530,Z1530⟩,(R Z2698 u120 120),Z3645⟩,⟨⟨Z691,Z6673,Z691,Z691⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z7554,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,(R u57 Z2949 57),Z4186⟩,⟨⟨Z933,(R (R Z6860 u68 68) u104 104),Z933,Z933⟩,⟨(R u44 Z2233 44),(R Z7758 u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3195,Z4664⟩,⟨⟨(R u74 Z1345 74),(R (R Z7011 u70 70) u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u80 Z2477 80),(R Z3314 u120 120),(R Z5454 u36 36)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z6350 u21 21) u85 85),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1560 27),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2798,Z3763⟩,⟨⟨(R Z747 u16 16),(R (R Z6730 u68 68) u70 70),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 Z1899 101),(R (R (R Z7593 u21 21) u85 85) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2982 121),(R Z4332 u36 36)⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z6893 u70 70) u71 71) u104 104),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z2320 101),(R Z7806 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3211,(R Z5018 u36 36)⟩,⟨⟨(R u91 Z1389 91),(R Z7033 u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2567,Z3375,Z5636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5774 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1476,(R (R (R Z7096 u21 21) u71 71) u85 85),Z1476,Z1476⟩,Z2627,Z3510⟩,⟨⟨(R u27 Z518 27),(R (R Z6426 u21 21) u85 85),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z7374 u104 104),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R u56 Z2862 56),Z3873⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z6805 u68 68),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u56 Z2019 56),(R (R Z7624 u21 21) u85 85),(R u56 Z2019 56),(R u56 Z2019 56)⟩,Z3105,(R Z4514 u36 36)⟩,⟨⟨Z1167,(R Z6958 u70 70),Z1167,Z1167⟩,Z2381,Z3268,(R Z5154 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5994 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1511,(R (R Z7131 u71 71) u98 98),Z1511,Z1511⟩,Z2662,Z3615⟩,⟨⟨Z619,(R (R Z6540 u98 98) u104 104),Z619,Z619⟩,⟨(R Z1787 u36 36),Z7519,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2932 121),Z4092⟩,⟨⟨Z911,(R (R (R Z6840 u68 68) u98 98) u104 104),Z911,Z911⟩,⟨Z2207,(R Z7735 u98 98),Z2207,Z2207⟩,Z3174,(R Z4570 u36 36)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6997 u70 70) u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2437,(R u56 Z3284 56),(R Z5379 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z6120 u21 21) u71 71) u85 85),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1539,(R Z7168 u71 71),Z1539,Z1539⟩,(R u101 Z2732 101),Z3689⟩,⟨⟨(R u80 Z701 80),Z6695,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u37 Z1879 37),(R (R (R Z7578 u21 21) u85 85) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2954 57),Z4272⟩,⟨⟨(R u27 Z941 27),(R Z6873 u68 68),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z2242 44),(R Z7763 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3199,Z4676⟩,⟨⟨(R u74 Z1353 74),(R (R Z7015 u70 70) u104 104),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u57 Z2499 57),Z3319,Z5492⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6362 u98 98),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1580 91),(R (R Z7331 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2803 u120 120),Z3784⟩,⟨⟨(R u80 Z757 80),(R (R Z6737 u68 68) u71 71),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 Z1904 101),(R (R (R Z7597 u21 21) u85 85) u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4360⟩,⟨⟨(R u88 Z1022 88),(R (R Z6898 u70 70) u71 71),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2333,(R Z7810 u104 104),Z2333,Z2333⟩,Z3240,Z5029⟩,⟨⟨(R u27 Z1396 27),(R Z7054 u71 71),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2578,Z3382,(R Z5711 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1498 u85 85),(R (R (R Z7102 u21 21) u71 71) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2641,Z3542⟩,⟨⟨(R u91 Z541 91),(R (R Z6435 u21 21) u85 85),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u88 Z1650 88),Z7397,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u56 Z2870 56),Z3879⟩,⟨⟨(R u65 Z866 65),(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u121 Z2096 121),(R (R Z7631 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3132 121),Z4526⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R (R (R Z6965 u21 21) u70 70) u85 85),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,Z2403,(R u56 Z3272 56),Z5175⟩⟩,⟨⟨⟨Z88,(R Z6019 u68 68),Z88,Z88⟩,⟨Z1515,(R (R Z7137 u71 71) u104 104),Z1515,Z1515⟩,Z2681,Z3632⟩,⟨⟨Z666,(R Z6570 u104 104),Z666,Z666⟩,⟨Z1797,(R Z7526 u98 98),Z1797,Z1797⟩,(R u121 Z2937 121),(R Z4150 u36 36)⟩,⟨⟨Z922,(R (R Z6846 u68 68) u98 98),Z922,Z922⟩,⟨(R Z2219 u108 108),(R (R Z7742 u98 98) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3182,(R Z4584 u36 36)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7001 u70 70) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2443,Z3296,Z5431⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6138 u71 71) u104 104),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1546,(R (R Z7307 u21 21) u85 85),Z1546,Z1546⟩,Z2753,Z3743⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R (R Z6715 u68 68) u70 70),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨(R u101 Z1891 101),(R (R Z7584 u21 21) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2974 121),Z4292⟩,⟨⟨(R u91 Z977 91),(R Z6879 u68 68),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z2291 37),(R Z7768 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3203,Z4700⟩,⟨⟨(R u91 Z1378 91),(R Z7025 u70 70),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2537,Z3341,Z5587⟩⟩,⟨⟨⟨(R u74 Z488 74),Z6391,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1591 91),(R Z7353 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u56 Z2811 56),Z3826⟩,⟨⟨(R u80 Z810 80),(R (R Z6744 u68 68) u71 71),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u37 Z1960 37),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4428⟩,⟨⟨(R u88 Z1033 88),(R (R Z6922 u70 70) u98 98),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z2350 u38 38),(R Z7815 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3251,Z5083⟩,⟨⟨(R u27 Z1402 27),(R (R Z7060 u71 71) u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2588 u98 98),Z3390,Z5735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5752,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1422 91),(R (R Z7085 u71 71) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2594,Z3451⟩,⟨⟨(R u74 Z504 74),(R (R (R Z6410 u21 21) u85 85) u98 98),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1606,(R Z7360 u98 98),Z1606,Z1606⟩,Z2852,Z3859⟩,⟨⟨(R u80 Z816 80),(R Z6776 u68 68),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u37 Z1971 37),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3093,Z4464⟩,⟨⟨Z1115,(R Z6930 u70 70),Z1115,Z1115⟩,⟨Z2371,Z7849,Z2371,Z2371⟩,Z3260,Z5115⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5852,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1503,(R (R Z7118 u71 71) u98 98),Z1503,Z1503⟩,(R u56 Z2648 56),Z3575⟩,⟨⟨(R u91 Z557 91),(R (R Z6441 u21 21) u85 85),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7496 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u56 (R Z2881 u24 24) 56),Z3884⟩,⟨⟨Z894,(R (R (R Z6816 u21 21) u68 68) u85 85),Z894,Z894⟩,⟨(R u44 Z2128 44),(R Z7695 u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z3143 121),Z4548⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R (R Z6970 u21 21) u70 70) u85 85),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,Z2430,Z3277,(R Z5317 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6072 u70 70) u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1520,(R (R Z7148 u71 71) u104 104),Z1520,Z1520⟩,(R Z2694 u120 120),Z3641⟩,⟨⟨Z679,(R Z6625 u104 104),Z679,Z679⟩,⟨Z1814,(R Z7543 u104 104),Z1814,Z1814⟩,(R u121 Z2945 121),Z4178⟩,⟨⟨Z930,(R Z6855 u68 68),Z930,Z930⟩,⟨(R u44 Z2227 44),(R Z7754 u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3192,Z4624⟩,⟨⟨(R Z1330 u10 10),(R Z7007 u70 70),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2464,Z3309,Z5443⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z6242 u21 21) u85 85),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1552,(R (R Z7321 u21 21) u85 85),Z1552,Z1552⟩,Z2771,Z3754⟩,⟨⟨Z739,(R (R Z6726 u68 68) u70 70),Z739,Z739⟩,⟨(R u101 Z1896 101),(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2979 121),Z4324⟩,⟨⟨Z992,(R (R (R (R Z6888 u21 21) u70 70) u71 71) u85 85),Z992,Z992⟩,⟨(R u101 Z2313 101),(R Z7803 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3208,Z4732⟩,⟨⟨(R u91 Z1385 91),(R Z7030 u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2560,Z3359,Z5618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5766 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1429 91),(R Z7090 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2621,Z3495⟩,⟨⟨(R u74 Z509 74),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z7371 u104 104),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R Z2856 u120 120),Z3864⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z6800 u68 68),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1996 101),(R (R Z7621 u21 21) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z3101 u108 108),Z4488⟩,⟨⟨Z1139,(R Z6950 u70 70),Z1139,Z1139⟩,Z2378,Z3265,Z5131⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5978 u21 21) u68 68) u85 85),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1507,(R Z7126 u71 71),Z1507,Z1507⟩,Z2656,Z3603⟩,⟨⟨(R u44 Z574 44),Z6521,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1737 u38 38),(R (R Z7500 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2923 57),(R Z4082 u36 36)⟩,⟨⟨Z904,(R Z6836 u68 68),Z904,Z904⟩,⟨Z2170,Z7724,Z2170,Z2170⟩,Z3158,(R Z4560 u36 36)⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R (R (R Z6993 u70 70) u98 98) u104 104),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,Z2434,(R u56 Z3281 56),(R Z5375 u36 36)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z6116 u71 71),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1531,(R Z7165 u71 71),Z1531,Z1531⟩,(R Z2699 u120 120),Z3661⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z6675,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z7558,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,(R u57 Z2950 57),Z4188⟩,⟨⟨Z934,(R (R Z6862 u68 68) u104 104),Z934,Z934⟩,⟨(R u44 Z2235 44),(R Z7760 u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3196,Z4668⟩,⟨⟨(R u74 Z1347 74),(R (R Z7012 u70 70) u104 104),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R (R Z2482 u104 104) u108 108),(R Z3315 u120 120),Z5457⟩⟩,⟨⟨⟨Z406,(R (R Z6351 u21 21) u85 85),Z406,Z406⟩,⟨(R u27 Z1564 27),(R (R Z7326 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2800 u120 120),Z3776⟩,⟨⟨(R u80 Z751 80),(R (R Z6732 u68 68) u71 71),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u101 Z1901 101),(R (R (R Z7594 u21 21) u85 85) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4336⟩,⟨⟨(R Z1014 u24 24),(R (R Z6895 u70 70) u71 71),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z2322 101),(R Z7807 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3219,Z5021⟩,⟨⟨(R u91 Z1390 91),(R Z7034 u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2568,Z3376,Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5776 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1494 u85 85),(R (R (R (R Z7097 u21 21) u71 71) u85 85) u98 98),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2630,Z3536⟩,⟨⟨(R u27 Z522 27),(R (R Z6427 u21 21) u85 85),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u88 Z1647 88),(R Z7375 u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u56 Z2864 56),Z3874⟩,⟨⟨(R u80 Z826 80),(R (R (R Z6807 u21 21) u68 68) u85 85),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7625 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z3106 57),(R Z4516 u36 36)⟩,⟨⟨(R (R Z1170 u21 21) u24 24),(R (R (R (R Z6961 u21 21) u70 70) u85 85) u98 98),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,Z2382,(R u56 Z3269 56),Z5158⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6000 u68 68) u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1512,(R (R Z7132 u71 71) u98 98),Z1512,Z1512⟩,(R u56 Z2665 56),Z3616⟩,⟨⟨Z621,(R Z6556 u98 98),Z621,Z621⟩,⟨(R Z1788 u36 36),(R Z7522 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2933 121),Z4096⟩,⟨⟨Z913,(R (R Z6842 u68 68) u98 98),Z913,Z913⟩,⟨Z2211,(R Z7736 u98 98),Z2211,Z2211⟩,Z3178,(R Z4572 u36 36)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6998 u70 70) u98 98),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2438,Z3291,Z5403⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6126 u71 71),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1543,(R Z7169 u71 71),Z1543,Z1543⟩,(R u101 Z2734 101),Z3690⟩,⟨⟨(R u74 Z703 74),Z6696,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7579 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2955 57),(R Z4274 u36 36)⟩,⟨⟨(R u27 Z945 27),(R Z6875 u68 68),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2276,(R Z7764 u98 98),Z2276,Z2276⟩,Z3200,Z4684⟩,⟨⟨Z1355,(R Z7022 u70 70),Z1355,Z1355⟩,(R u121 Z2516 121),Z3321,Z5493⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6369 u104 104),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1584 91),(R Z7343 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2805 u120 120),Z3786⟩,⟨⟨(R u80 Z760 80),(R (R Z6739 u68 68) u71 71),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1939 101),(R (R Z7599 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4364⟩,⟨⟨(R u88 Z1026 88),(R (R Z6899 u70 70) u71 71),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2341,(R Z7811 u104 104),Z2341,Z2341⟩,Z3245,Z5033⟩,⟨⟨(R u27 Z1398 27),(R (R (R Z7055 u21 21) u71 71) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2580,Z3384,(R Z5714 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1499 u85 85),(R (R (R Z7103 u21 21) u71 71) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2642,Z3563⟩,⟨⟨(R u91 Z544 91),(R (R Z6436 u21 21) u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R (R Z7491 u21 21) u85 85) u98 98),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,(R u56 Z2871 56),Z3880⟩,⟨⟨Z883,(R (R (R Z6812 u21 21) u68 68) u85 85),Z883,Z883⟩,⟨(R u121 Z2106 121),(R (R Z7632 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3136 121),Z4528⟩,⟨⟨(R u88 Z1228 88),(R (R (R Z6966 u21 21) u70 70) u85 85),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2406,(R u56 Z3273 56),Z5177⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6020 u68 68),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1516,(R Z7139 u71 71),Z1516,Z1516⟩,Z2682,Z3633⟩,⟨⟨Z668,(R Z6571 u104 104),Z668,Z668⟩,⟨Z1799,(R Z7528 u98 98),Z1799,Z1799⟩,(R u121 Z2939 121),(R Z4152 u36 36)⟩,⟨⟨Z924,(R (R Z6847 u68 68) u98 98),Z924,Z924⟩,⟨(R Z2220 u108 108),(R (R Z7743 u98 98) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3184,(R Z4588 u36 36)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7003 u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u44 Z2446 44),Z3297,Z5432⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z6150 u71 71),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1547,Z7309,Z1547,Z1547⟩,(R u56 Z2754 56),Z3746⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R (R (R (R Z6718 u21 21) u68 68) u70 70) u85 85),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨(R u101 Z1892 101),(R (R Z7585 u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2975 121),Z4296⟩,⟨⟨(R u91 Z980 91),(R Z6880 u68 68),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z2304 101),(R Z7773 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3204,Z4704⟩,⟨⟨(R u91 Z1379 91),(R Z7026 u70 70),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2541,Z3351,Z5596⟩⟩,⟨⟨⟨(R u74 Z491 74),Z6392,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1592 91),(R (R Z7354 u98 98) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u56 Z2813 56),Z3829⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z6747 u68 68) u71 71),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u37 Z1961 37),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3052,(R Z4432 u36 36)⟩,⟨⟨(R Z1039 u68 68),(R Z6923 u70 70),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z2351 u38 38),(R Z7817 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3252,Z5085⟩,⟨⟨(R u27 Z1403 27),(R Z7064 u71 71),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2590 u98 98),Z3401,Z5736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5754 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1424 91),(R Z7086 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2600,Z3463⟩,⟨⟨(R u74 Z506 74),(R (R (R Z6412 u21 21) u85 85) u98 98),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1628 u24 24),(R Z7361 u98 98),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2853 u120 120),Z3860⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R (R Z6793 u21 21) u68 68) u85 85),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 Z1973 37),(R (R Z7618 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3096,Z4468⟩,⟨⟨(R u88 Z1132 88),(R Z6931 u70 70),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2374,Z3262,Z5116⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1504,(R Z7122 u71 71),Z1504,Z1504⟩,Z2651,Z3577⟩,⟨⟨(R u91 Z558 91),(R (R Z6442 u21 21) u85 85),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7497 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 (R Z2884 u24 24) 56),Z4052⟩,⟨⟨Z896,(R (R (R Z6817 u21 21) u68 68) u85 85),Z896,Z896⟩,⟨(R u74 Z2150 74),(R Z7696 u98 98),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z3144 121),Z4552⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R (R Z6982 u70 70) u98 98),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,Z2431,(R u56 Z3278 56),(R Z5342 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6093 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1525,(R (R Z7149 u71 71) u104 104),Z1525,Z1525⟩,(R Z2695 u120 120),Z3642⟩,⟨⟨Z680,(R Z6627 u104 104),Z680,Z680⟩,⟨Z1817,(R Z7544 u104 104),Z1817,Z1817⟩,(R u57 Z2947 57),Z4180⟩,⟨⟨Z931,(R (R Z6857 u68 68) u104 104),Z931,Z931⟩,⟨(R u44 Z2229 44),(R Z7755 u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3193,Z4652⟩,⟨⟨(R Z1331 u10 10),(R Z7008 u70 70),(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u80 Z2465 80),(R Z3311 u120 120),(R Z5444 u36 36)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z6254 u98 98),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1554 27),(R (R (R Z7322 u21 21) u85 85) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2796,Z3756⟩,⟨⟨Z742,(R (R Z6728 u68 68) u70 70),Z742,Z742⟩,⟨(R u101 Z1897 101),(R (R (R Z7591 u21 21) u85 85) u98 98),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2980 121),Z4328⟩,⟨⟨Z1003,(R (R (R Z6891 u70 70) u71 71) u98 98),Z1003,Z1003⟩,⟨(R u101 Z2316 101),(R Z7804 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3209,(R Z5013 u36 36)⟩,⟨⟨(R u91 Z1387 91),(R Z7031 u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2563,Z3372,Z5625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5771 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z1430 91),(R Z7093 u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2623,Z3508⟩,⟨⟨(R u74 Z510 74),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z7372 u104 104),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R Z2857 u120 120),Z3866⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z6802 u68 68),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u101 Z1998 101),(R (R Z7622 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z3102 u108 108),Z4504⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z6956 u70 70),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,Z2379,(R u56 Z3266 56),Z5141⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5980 u21 21) u68 68) u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1508,(R (R Z7128 u71 71) u98 98),Z1508,Z1508⟩,(R u56 Z2658 56),Z3613⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z6523,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1765,(R Z7512 u98 98),Z1765,Z1765⟩,(R u121 Z2930 121),(R Z4084 u36 36)⟩,⟨⟨Z906,(R Z6837 u68 68),Z906,Z906⟩,⟨(R u44 Z2175 44),Z7728,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3172,(R Z4564 u36 36)⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R (R Z6995 u70 70) u98 98),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,Z2435,(R u56 Z3282 56),(R Z5376 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z6117 u21 21) u71 71) u85 85),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1533,(R Z7166 u71 71),Z1533,Z1533⟩,Z2700,Z3663⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z6689,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z7564,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,(R u57 Z2951 57),Z4244⟩,⟨⟨Z935,(R Z6870 u68 68),Z935,Z935⟩,⟨(R u44 Z2236 44),(R Z7761 u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3197,Z4670⟩,⟨⟨(R u74 Z1350 74),(R (R Z7013 u70 70) u104 104),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u57 Z2490 57),(R Z3316 u120 120),Z5462⟩⟩,⟨⟨⟨(R Z429 u10 10),Z6358,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1570 27),(R (R Z7328 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2801 u120 120),Z3778⟩,⟨⟨(R u80 Z753 80),(R (R Z6734 u68 68) u71 71),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 Z1902 101),(R (R (R Z7595 u21 21) u85 85) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4344⟩,⟨⟨(R u88 Z1016 88),(R (R Z6896 u70 70) u71 71),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2329,(R Z7808 u104 104),Z2329,Z2329⟩,Z3233,Z5022⟩,⟨⟨(R u91 Z1393 91),(R Z7035 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2571,Z3378,(R Z5667 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5780 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1495 u85 85),(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2632,Z3539⟩,⟨⟨(R u27 Z524 27),(R (R Z6433 u21 21) u85 85),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u80 Z1648 80),Z7387,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u56 Z2865 56),Z3875⟩,⟨⟨Z830,(R (R (R (R Z6808 u21 21) u68 68) u85 85) u98 98),Z830,Z830⟩,⟨(R u57 Z2074 57),(R (R Z7627 u21 21) u85 85),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 Z3112 57),Z4520⟩,⟨⟨(R u88 Z1181 88),(R (R (R Z6962 u21 21) u70 70) u85 85),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2386,Z3270,Z5165⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6017 u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1513,(R (R Z7134 u71 71) u98 98),Z1513,Z1513⟩,Z2675,Z3619⟩,⟨⟨Z640,(R Z6564 u98 98),Z640,Z640⟩,⟨(R Z1789 u36 36),(R (R Z7523 u98 98) u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 Z2934 121),Z4140⟩,⟨⟨Z918,(R (R Z6843 u68 68) u98 98),Z918,Z918⟩,⟨Z2214,(R Z7737 u98 98),Z2214,Z2214⟩,Z3179,(R Z4578 u36 36)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6999 u70 70) u98 98),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u44 Z2440 44),Z3293,Z5405⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6128 u71 71),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1544,(R Z7170 u71 71),Z1544,Z1544⟩,(R u101 Z2738 101),Z3691⟩,⟨⟨(R u74 Z704 74),Z6700,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u101 Z1889 101),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2956 57),(R Z4276 u36 36)⟩,⟨⟨(R u27 Z954 27),(R Z6877 u68 68),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z2278 37),(R Z7765 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3201,Z4688⟩,⟨⟨(R u27 Z1363 27),(R Z7023 u70 70),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u121 Z2523 121),Z3322,Z5507⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z6371 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1586 91),Z7344,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2806,Z3792⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R (R Z6740 u68 68) u71 71) u104 104),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1958,(R (R Z7601 u21 21) u85 85),Z1958,Z1958⟩,(R u121 (R u91 Z3038 91) 121),Z4368⟩,⟨⟨(R u88 Z1028 88),(R (R Z6900 u70 70) u71 71),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2342,(R Z7812 u104 104),Z2342,Z2342⟩,Z3246,Z5039⟩,⟨⟨(R u27 Z1399 27),(R Z7057 u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2582,Z3385,Z5718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1500,(R (R (R Z7104 u21 21) u71 71) u85 85),Z1500,Z1500⟩,Z2644,Z3564⟩,⟨⟨(R u91 Z546 91),(R (R Z6437 u21 21) u85 85),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7492 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u56 Z2873 56),Z3881⟩,⟨⟨Z887,(R (R (R Z6813 u21 21) u68 68) u85 85),Z887,Z887⟩,⟨Z2112,(R Z7688 u98 98),Z2112,Z2112⟩,(R u121 Z3137 121),Z4532⟩,⟨⟨(R u88 Z1229 88),(R (R (R Z6967 u21 21) u70 70) u85 85),(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2414,Z3274,Z5180⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z6050 u21 21) u70 70) u85 85),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1517,(R Z7140 u71 71),Z1517,Z1517⟩,Z2687,Z3635⟩,⟨⟨Z669,(R Z6572 u104 104),Z669,Z669⟩,⟨Z1801,(R Z7529 u98 98),Z1801,Z1801⟩,(R u121 Z2940 121),Z4156⟩,⟨⟨Z925,(R Z6850 u68 68),Z925,Z925⟩,⟨(R Z2221 u108 108),(R (R Z7744 u98 98) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3186,Z4592⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7004 u70 70),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u44 Z2447 44),Z3300,(R Z5433 u36 36)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z6156 u71 71),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1548,(R Z7310 u98 98),Z1548,Z1548⟩,(R u56 Z2764 56),Z3749⟩,⟨⟨(R u80 Z713 80),(R (R (R Z6721 u68 68) u70 70) u98 98),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u101 Z1893 101),(R (R Z7586 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2976 121),Z4304⟩,⟨⟨(R u91 Z982 91),(R Z6882 u68 68),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z2307 101),(R Z7775 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3205,Z4724⟩,⟨⟨(R u91 Z1380 91),(R Z7027 u70 70),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2553,Z3352,Z5601⟩⟩,⟨⟨⟨(R u74 Z495 74),(R (R Z6405 u21 21) u85 85),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1597 91),(R Z7356 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 Z2815 56),Z3830⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z6766 u21 21) u68 68) u85 85),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u37 Z1962 37),(R (R (R Z7608 u21 21) u85 85) u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u44 Z3069 44),Z4444⟩,⟨⟨Z1095,(R (R Z6924 u70 70) u104 104),Z1095,Z1095⟩,⟨(R Z2353 u38 38),Z7836,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3257,Z5089⟩,⟨⟨(R u27 Z1404 27),(R Z7066 u71 71),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2591 u98 98),Z3403,Z5737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5761 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1427 91),(R (R Z7087 u71 71) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2604,Z3465⟩,⟨⟨(R u74 Z507 74),(R (R Z6413 u21 21) u85 85),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R (R Z1630 u16 16) u24 24),Z7365,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R Z2854 u120 120),Z3861⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z6797 u68 68),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u37 Z1974 37),(R (R Z7619 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z3099 u108 108),(R Z4474 u36 36)⟩,⟨⟨(R u88 Z1134 88),(R (R (R Z6946 u21 21) u70 70) u85 85),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2376,Z3263,Z5120⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5872,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1505,(R Z7123 u71 71),Z1505,Z1505⟩,(R u56 Z2652 56),Z3579⟩,⟨⟨Z560,(R (R Z6445 u21 21) u85 85),Z560,Z560⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7498 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u57 Z2915 57),Z4064⟩,⟨⟨Z898,(R (R Z6829 u68 68) u98 98),Z898,Z898⟩,⟨(R u74 Z2162 74),Z7699,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z3149 121),(R Z4554 u36 36)⟩,⟨⟨(R u88 Z1238 88),(R Z6983 u70 70),(R u88 Z1238 88),(R u88 Z1238 88)⟩,Z2432,(R u56 Z3279 56),Z5345⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6095 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1526,(R Z7159 u71 71),Z1526,Z1526⟩,(R Z2696 u120 120),Z3644⟩,⟨⟨Z681,(R Z6628 u104 104),Z681,Z681⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z7545 u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u57 Z2948 57),Z4184⟩,⟨⟨Z932,(R (R Z6859 u68 68) u104 104),Z932,Z932⟩,⟨(R u44 Z2230 44),(R Z7756 u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3194,Z4662⟩,⟨⟨Z1344,(R (R Z7010 u70 70) u104 104),Z1344,Z1344⟩,(R u80 Z2471 80),(R Z3312 u120 120),Z5452⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z6349 u21 21) u85 85),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1558 27),(R (R Z7323 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2797,Z3757⟩,⟨⟨Z744,(R (R Z6729 u68 68) u70 70),Z744,Z744⟩,⟨(R u101 Z1898 101),(R (R (R Z7592 u21 21) u85 85) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2981 121),(R Z4330 u36 36)⟩,⟨⟨Z1005,(R (R Z6892 u70 70) u71 71),Z1005,Z1005⟩,⟨(R u101 Z2317 101),(R Z7805 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3210,(R Z5014 u36 36)⟩,⟨⟨(R u91 Z1388 91),(R Z7032 u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2564,Z3373,Z5635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5772 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1446,(R Z7094 u71 71),Z1446,Z1446⟩,Z2626,Z3509⟩,⟨⟨(R u74 Z511 74),(R (R Z6425 u21 21) u85 85),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u88 Z1641 88),(R Z7373 u104 104),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u56 Z2861 56),Z3868⟩,⟨⟨(R u80 Z822 80),(R Z6803 u68 68),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z7623 u21 21) u85 85),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R Z3103 u108 108),Z4512⟩,⟨⟨Z1148,(R Z6957 u70 70),Z1148,Z1148⟩,Z2380,Z3267,(R Z5150 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5986 u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1509,(R (R (R Z7129 u71 71) u98 98) u104 104),Z1509,Z1509⟩,(R u56 Z2660 56),Z3614⟩,⟨⟨(R u80 (R u74 Z603 74) 80),(R Z6536 u98 98),(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨(R Z1786 u36 36),Z7516,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2931 121),Z4088⟩,⟨⟨Z907,(R (R Z6839 u68 68) u98 98),Z907,Z907⟩,⟨(R u44 Z2179 44),Z7730,(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3173,(R Z4568 u36 36)⟩,⟨⟨(R (R u88 Z1249 88) u120 120),(R (R Z6996 u70 70) u98 98),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,(R u44 Z2436 44),Z3283,(R Z5377 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z6118 u21 21) u71 71) u85 85),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1535,(R Z7167 u71 71),Z1535,Z1535⟩,(R u101 Z2729 101),Z3670⟩,⟨⟨(R u80 Z700 80),Z6691,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z7565,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,(R u57 Z2953 57),Z4252⟩,⟨⟨(R u27 Z938 27),(R Z6871 u68 68),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u44 Z2239 44),(R Z7762 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3198,Z4672⟩,⟨⟨Z1351,(R (R Z7014 u70 70) u104 104),Z1351,Z1351⟩,(R u57 Z2497 57),Z3317,Z5491⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z6359,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1571 27),(R (R Z7329 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2802 u120 120),Z3780⟩,⟨⟨(R u80 Z754 80),(R (R (R (R Z6735 u21 21) u68 68) u71 71) u85 85),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1903 101),(R (R (R Z7596 u21 21) u85 85) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4348⟩,⟨⟨Z1019,(R (R Z6897 u70 70) u71 71),Z1019,Z1019⟩,⟨Z2330,(R Z7809 u104 104),Z2330,Z2330⟩,Z3239,Z5026⟩,⟨⟨(R u27 Z1395 27),(R Z7036 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2574,Z3380,(R Z5710 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1496,(R (R (R Z7101 u21 21) u71 71) u85 85),Z1496,Z1496⟩,Z2639,Z3540⟩,⟨⟨(R u27 Z531 27),(R (R Z6434 u21 21) u85 85),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z7396,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R u56 Z2867 56),Z3876⟩,⟨⟨(R u65 Z859 65),(R (R (R Z6809 u21 21) u68 68) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u121 Z2093 121),(R (R Z7629 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3118 57),Z4524⟩,⟨⟨(R u88 Z1183 88),(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2389,Z3271,Z5169⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z6018 u68 68),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1514,(R (R Z7136 u71 71) u98 98),Z1514,Z1514⟩,Z2677,Z3620⟩,⟨⟨Z665,(R Z6569 u104 104),Z665,Z665⟩,⟨Z1791,(R Z7525 u98 98),Z1791,Z1791⟩,(R u121 Z2935 121),Z4148⟩,⟨⟨Z920,(R (R Z6845 u68 68) u98 98),Z920,Z920⟩,⟨(R Z2217 u108 108),(R Z7738 u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3180,(R Z4580 u36 36)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7000 u70 70) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u44 Z2441 44),Z3294,Z5409⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6134 u71 71),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1545,(R Z7172 u71 71),Z1545,Z1545⟩,(R u101 Z2740 101),Z3696⟩,⟨⟨Z707,Z6712,Z707,Z707⟩,⟨(R u101 Z1890 101),(R (R Z7583 u21 21) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2973 121),Z4288⟩,⟨⟨(R u91 Z971 91),(R Z6878 u68 68),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z2285 37),(R Z7766 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3202,Z4692⟩,⟨⟨(R u27 Z1377 27),(R Z7024 u70 70),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 Z2529 121),Z3339,(R Z5544 u36 36)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z6389,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1590 91),Z7350,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u56 Z2810 56),Z3823⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z6742 u68 68) u71 71),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1959 37),(R (R Z7604 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4384 u36 36)⟩,⟨⟨Z1030,(R (R (R Z6919 u21 21) u70 70) u85 85),Z1030,Z1030⟩,⟨Z2345,(R Z7814 u104 104),Z2345,Z2345⟩,Z3247,Z5082⟩,⟨⟨(R u27 Z1401 27),(R (R Z7058 u71 71) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2585,Z3386,Z5725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5850,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1501,(R (R (R Z7105 u21 21) u71 71) u85 85),Z1501,Z1501⟩,Z2646,Z3572⟩,⟨⟨(R u91 Z548 91),(R (R Z6438 u21 21) u85 85),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u56 Z2876 56),Z3882⟩,⟨⟨Z888,(R (R (R Z6814 u21 21) u68 68) u85 85),Z888,Z888⟩,⟨Z2117,(R Z7691 u98 98),Z2117,Z2117⟩,(R u121 Z3138 121),Z4542⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R (R Z6968 u21 21) u70 70) u85 85),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,Z2418,(R u56 Z3275 56),Z5184⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6064 u70 70) u98 98),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1518,(R Z7144 u71 71),Z1518,Z1518⟩,Z2688,Z3637⟩,⟨⟨Z670,Z6580,Z670,Z670⟩,⟨Z1812,(R Z7531 u104 104),Z1812,Z1812⟩,(R u121 Z2941 121),Z4160⟩,⟨⟨Z927,(R Z6851 u68 68),Z927,Z927⟩,⟨(R u44 Z2224 44),(R (R Z7745 u98 98) u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3187,Z4596⟩,⟨⟨Z1307,(R Z7005 u70 70),Z1307,Z1307⟩,Z2449,Z3302,Z5436⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z6160 u71 71),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1550,(R Z7312 u104 104),Z1550,Z1550⟩,(R u56 Z2766 56),Z3750⟩,⟨⟨(R u74 Z716 74),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u101 Z1894 101),(R (R Z7587 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2977 121),Z4308⟩,⟨⟨Z985,(R Z6883 u68 68),Z985,Z985⟩,⟨(R u101 Z2310 101),Z7792,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3206,Z4726⟩,⟨⟨(R u91 Z1381 91),(R Z7028 u70 70),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2554,Z3353,Z5606⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R Z6406 u21 21) u85 85),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1598 91),(R Z7358 u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2824,Z3854⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z6770 u68 68),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u37 Z1969 37),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3074,Z4448⟩,⟨⟨Z1112,(R Z6928 u70 70),Z1112,Z1112⟩,⟨Z2367,Z7842,Z2367,Z2367⟩,Z3258,Z5090⟩,⟨⟨Z1420,(R (R (R Z7082 u21 21) u71 71) u85 85),Z1420,Z1420⟩,(R Z2592 u98 98),Z3441,Z5750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20553 ok20553)
