import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s24370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304193998700596) (lf 57349) (lf 57349)) (node (lf 103915728511117) (lf 999897533097164814) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134423) (lf 8781496933888400261134) (lf 14430134423) (lf 14430134423)) (lf 2056315)) (node (node (lf 1206988890263601156) (lf 8264898035527627112476) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466519) (lf 140754065293392) (lf 1466519) (lf 1466519)) (node (lf 1135030266232520916) (lf 9445795899922336022554) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658083961)) (node (node (lf 8043618172539944263818) (lf 1035937876733116456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557073053) (lf 990895278289027080) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099008066820260036) (lf 129755660517446) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326241)) (node (node (lf 1297089473536032792) (lf 1117009269243183188) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8486430125394151096454) (lf 8707709956493916209164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 9445795923012080205892) (lf 909421) (lf 909421)) (lf 3195245))) (node (node (node (lf 1597575) (lf 1135014321366990912) (lf 1597575) (lf 1597575)) (node (lf 131404458762415) (lf 1112510064575086618) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101239497) (lf 8191345238716696985614) (lf 15101239497) (lf 15101239497)) (lf 70926889492573)) (node (node (lf 11879440525) (lf 9297969746852769595420) (lf 11879440525) (lf 11879440525)) (node (lf 12416622761) (lf 9529573384) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862863) (lf 8707655926492527198244) (lf 140202833862863) (lf 140202833862863)) (lf 141304359002361)) (node (node (lf 4093878285) (lf 9371756731943835041836) (lf 4093878285) (lf 4093878285)) (node (lf 8523341871) (lf 129749620490248) (lf 8523341871) (lf 8523341871)) (node (lf 9076870067985174806694) (lf 140753327095916) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359035)) (node (node (lf 125905692565667) (lf 9372081032898448162936) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053962173398139018) (lf 1071933684510752780) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1007699) (lf 1062970465587003472) (lf 1007699) (lf 1007699)) (lf 3539325))) (node (node (node (lf 303109) (lf 1117015862219309152) (lf 303109) (lf 303109)) (node (lf 12953460911) (lf 974928) (lf 12953460911) (lf 12953460911)) (node (lf 6376104027) (lf 103364428267546) (lf 6376104027) (lf 6376104027)) (lf 141304224719037)) (node (node (lf 5704687641) (lf 1135017067730141212) (lf 5704687641) (lf 5704687641)) (node (lf 1126004372998078618) (lf 990876586591076360) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329681) (lf 8191345250811324891172) (lf 70925010329681) (lf 70925010329681)) (lf 3227907)) (node (node (lf 120958896808076) (lf 9371954890327439704108) (lf 120958896808076) (lf 120958896808076)) (node (lf 141300197744817) (lf 7305550241306580729868) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846266603) (lf 1071953475720052784) (lf 16846266603) (lf 16846266603)) (lf 3342661)) (node (node (lf 15503532199) (lf 16576544776) (lf 15503532199) (lf 15503532199)) (node (lf 14966972559) (lf 693632413309550606) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 9445804952201567518828) (lf 2007157) (lf 2007157)) (lf 878300893853155356))) (node (node (node (lf 13355901063) (lf 9371648634557661675544) (lf 13355901063) (lf 13355901063)) (node (lf 4094107701) (lf 135802840023108) (lf 4094107701) (lf 4094107701)) (node (lf 1810525) (lf 8117459189826991996954) (lf 1810525) (lf 1810525)) (lf 141304358985967)) (node (node (lf 14429642887) (lf 8265006123018195828766) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 13288128520) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772442787) (lf 108864268189756) (lf 15772442787) (lf 15772442787)) (lf 3211535)) (node (node (lf 999903581552459926) (lf 1144024268595511348) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1459221260487139394) (lf 738667310071709708) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1135037413930598572) (lf 8191246189211708604484) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408215)) (node (node (lf 828759099802173604) (lf 135799081926668) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6241820741) (lf 96766553096206) (lf 6241820741) (lf 6241820741)) (lf 16443547829) (lf 878296496611885096)))) (node (node (node (node (lf 548871) (lf 1135014320561684532) (lf 548871) (lf 548871)) (node (lf 130304812884133) (lf 1112519959374577678) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976631447) (lf 8191237152325639897102) (lf 122609976631447) (lf 122609976631447)) (lf 17114833147)) (node (node (lf 11611119757) (lf 9297915703657241051164) (lf 11611119757) (lf 11611119757)) (node (lf 1368215) (lf 1153057310265835630) (lf 1368215) (lf 1368215)) (node (lf 1135030266232471708) (lf 108862657576996) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658083905)) (node (node (lf 237595) (lf 8265096200508301541416) (lf 237595) (lf 237595)) (node (lf 139100905971869) (lf 990899676335603720) (lf 139100905971869) (lf 139100905971869)) (node (lf 9003074083391570215076) (lf 14898937936) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408175)) (node (node (lf 1017911383462019235) (lf 1035951073020133472) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13490503876) (lf 8191237151226128269324) (lf 13490503876) (lf 13490503876)) (node (lf 8657952849) (lf 1062958370958999622) (lf 8657952849) (lf 8657952849)) (lf 3359091))) (node (node (node (lf 1335443) (lf 117661167542358) (lf 1335443) (lf 1335443)) (node (lf 855780697969049742) (lf 891811143516471332) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16711852185) (lf 8781650056275731136526) (lf 16711852185) (lf 16711852185)) (lf 114852675792889672658419772)) (node (node (lf 1441934) (lf 9150422815860589019164) (lf 1441934) (lf 1441934)) (node (lf 12953526425) (lf 78070694395912) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612319) (lf 8117450188125295378468) (lf 140202699612319) (lf 140202699612319)) (lf 141304358969537)) (node (node (lf 6241361933) (lf 9371783753541599313964) (lf 6241361933) (lf 6241361933)) (node (lf 17114341567) (lf 1062970465587003400) (lf 17114341567) (lf 17114341567)) (node (lf 991335) (lf 882802289357127728) (lf 991335) (lf 991335)) (lf 3195197)) (node (node (lf 125905424130181) (lf 135799215603720) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449747535) (lf 9445723834631716569100) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 1071978764487606352) (lf 2007267) (lf 2007267)) (lf 878287699444989976))) (node (node (node (lf 13221601413) (lf 1144037459983581280) (lf 13221601413) (lf 13221601413)) (node (lf 12953460905) (lf 14898937907) (lf 12953460905) (lf 12953460905)) (node (lf 6376087579) (lf 7231916395095520575514) (lf 6376087579) (lf 6376087579)) (lf 139104664527069)) (node (node (lf 10182981059645553180690) (lf 9150593952646429409308) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 35738222026781) (lf 1153006175592333320) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321745) (lf 8781650068370359042084) (lf 6510321745) (lf 6510321745)) (lf 3178761)) (node (node (lf 2080563215) (lf 9371954891426951331886) (lf 2080563215) (lf 2080563215)) (node (lf 869299194305118384) (lf 8707502790911056789516) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941613) (lf 8707863098672456384560) (lf 1941613) (lf 1941613)) (lf 3342663)) (node (node (lf 8486285992611741450374) (lf 129754385448968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107619411) (lf 9445426598155821203470) (lf 6107619411) (lf 6107619411)) (lf 8389566549) (lf 878307490923020316))) (node (node (node (lf 1188972292462395396) (lf 7084360455804573614104) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 9002857885867424759972) (lf 1062957276212330564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057693) (lf 9445624763136495632410) (lf 68725987057693) (lf 68725987057693)) (lf 140204578824415)) (node (node (lf 466969) (lf 6641602578033813061672) (lf 466969) (lf 466969)) (node (lf 68723570810909) (lf 15838576648) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 130854501072956) (lf 7315693637) (lf 7315693637)) (lf 3178773)) (node (node (lf 4362330141) (lf 1008916280579457088) (lf 4362330141) (lf 4362330141)) (node (lf 125908377215173) (lf 107761535320076) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960495) (lf 999906875724660804) (lf 7449960495) (lf 7449960495)) (lf 3539287)) (node (node (lf 101166882300068) (lf 1062947927746248716) (lf 101166882300068) (lf 101166882300068)) (node (lf 121510330785989) (lf 9530114062) (lf 121510330785989) (lf 121510330785989)) (lf 974951) (lf 1116999921246863400)))) (node (node (node (node (lf 1106053) (lf 1116999922454822970) (lf 1106053) (lf 1106053)) (node (lf 1062952877965025444) (lf 846761396367941658) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16711868629) (lf 8117459183229922230286) (lf 16711868629) (lf 16711868629)) (lf 17114816747)) (node (node (lf 9961593097067773902854) (lf 8264916049926136627228) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515577) (lf 891789696731021320) (lf 1515577) (lf 1515577)) (node (lf 69825498701855) (lf 129753378816036) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590849)) (node (node (lf 1946378253) (lf 8486529186987256873000) (lf 1946378253) (lf 1946378253)) (node (lf 9298023808194401632412) (lf 1153029265336860680) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449927751) (lf 122060555403356) (lf 7449927751) (lf 7449927751)) (lf 3391797)) (node (node (lf 55528894308389) (lf 1035953272043389028) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175328519692063621130) (lf 891789697402585100) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 892977) (lf 8707854103567829532742) (lf 892977) (lf 892977)) (lf 3408249))) (node (node (node (lf 1089541) (lf 126457260105830) (lf 1089541) (lf 1089541)) (node (lf 3288719401) (lf 999897534573559844) (lf 3288719401) (lf 3288719401)) (node (lf 16711753881) (lf 7231862351899992031258) (lf 16711753881) (lf 16711753881)) (lf 141304224768237)) (node (node (lf 1812127763) (lf 8265006121918684200988) (lf 1812127763) (lf 1812127763)) (node (lf 16711622809) (lf 1071934784021839880) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194654) (lf 8191246171619522560036) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141303956119745)) (node (node (lf 121506572230797) (lf 954873083708735532) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 1071978764487606280) (lf 12819226783) (lf 12819226783)) (node (lf 8120999977) (lf 8781532981377116962864) (lf 8120999977) (lf 8120999977)) (lf 3408193)) (node (node (lf 8412526040113757855906) (lf 1466376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302181903) (lf 8781713105571002810380) (lf 5302181903) (lf 5302181903)) (node (lf 2023651) (lf 1153052355081388112) (lf 2023651) (lf 2023651)) (lf 878307490654584856))) (node (node (node (lf 1006706695) (lf 1135043458626453624) (lf 1006706695) (lf 1006706695)) (node (lf 483379) (lf 1112497971423395888) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 7305757414586021543962) (lf 16846135515) (lf 16846135515)) (lf 9445872513900345131196)) (node (node (lf 5838675991) (lf 9298275991627431346204) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 891802890870751240) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490653) (lf 108863462883376) (lf 141302345490653) (lf 141302345490653)) (lf 3326217)) (node (node (lf 52228882882575) (lf 9297996781644673400884) (lf 52228882882575) (lf 52228882882575)) (node (lf 1153027620096901296) (lf 7231817308207136849932) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13429788191944845590572) (lf 8117450201319434911804) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211601)) (node (node (lf 3288670245) (lf 140749501890568) (lf 3288670245) (lf 3288670245)) (node (lf 14295916691) (lf 7231862345302922264590) (lf 14295916691) (lf 14295916691)) (lf 16980582645) (lf 1116978478823964700))) (node (node (node (lf 106507) (lf 9150620972045170425880) (lf 106507) (lf 106507)) (node (lf 93696104730989123072213014) (lf 135802974240838) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 1153006175592775706) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445881521099734106302)) (node (node (lf 85232590831888008332066826) (lf 6862999535715749363752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 95509714830349899516968988) (lf 891809487940616200) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930162274341) (lf 120959433146436) (lf 59930162274341) (lf 59930162274341)) (lf 3326229)) (node (node (lf 6510092319) (lf 9150593972437638709312) (lf 6510092319) (lf 6510092319)) (node (lf 1026937276495052932) (lf 122055186694156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203773452495) (lf 8191345268403510935620) (lf 140203773452495) (lf 140203773452495)) (lf 3277149)) (node (node (lf 33538393350157) (lf 1153019920293822476) (lf 33538393350157) (lf 33538393350157)) (node (lf 134705007206597) (lf 7231916388498450808846) (lf 134705007206597) (lf 134705007206597)) (lf 2023655) (lf 109964250415148)))) (node (node (node (node (lf 1597573) (lf 1008911878976176192) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122137102) (lf 84667764465690) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101255833) (lf 9445624756539425865742) (lf 15101255833) (lf 15101255833)) (lf 16846119099)) (node (node (lf 11745222791) (lf 7084360458003596869660) (lf 11745222791) (lf 11745222791)) (node (lf 8120639541) (lf 1071933684510195720) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664121374) (lf 7305703376888051138596) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8658034785)) (node (node (lf 51129237069837) (lf 7084360466799689891884) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592303) (lf 1062958370958917640) (lf 4362592303) (lf 4362592303)) (node (lf 131407143297191) (lf 129757271130206) (lf 131407143297191) (lf 131407143297191)) (lf 3408183)) (node (node (lf 88255274414891845003001860) (lf 1144040762612105318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695883) (lf 9445624755439914237964) (lf 1695883) (lf 1695883)) (node (lf 1056817) (lf 9445732873716808532038) (lf 1056817) (lf 1056817)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 138551888470140) (lf 4630585349) (lf 4630585349)) (node (lf 4362477609) (lf 13288128563) (lf 4362477609) (lf 4362477609)) (node (lf 1117010369560772760) (lf 8191093043734633545754) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 139105067180221)) (node (node (lf 14161240211) (lf 1008916278163537948) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844221082) (lf 846761396367736840) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 999889283538616356) (lf 1843297) (lf 1843297)) (lf 1157564759124213952)) (node (node (lf 120956816408716) (lf 1117002670294368300) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362575921) (lf 1153052355081388040) (lf 4362575921) (lf 4362575921)) (node (lf 8255299691) (lf 8707755012281399296048) (lf 8255299691) (lf 8255299691)) (lf 3195205)) (node (node (lf 8412526040113757855876) (lf 107764152565768) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14966972615) (lf 84671925010446) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 8781713149551467921500) (lf 2056371) (lf 2056371)) (lf 878288799225069596))) (node (node (node (lf 4764852231) (lf 6641530511643681980440) (lf 4764852231) (lf 4764852231)) (node (lf 1532083) (lf 990895278289027123) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 8191237158922709663770) (lf 14967070875) (lf 14967070875)) (lf 9445872510601273245884)) (node (node (lf 10268893319) (lf 9371720695450234617886) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977645) (lf 1153011673150554120) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 129754184122416) (lf 15504023779) (lf 15504023779)) (lf 3260685)) (node (node (lf 122606218043535) (lf 9371810779537410097204) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630403) (lf 9445426597056309575692) (lf 1630403) (lf 1630403)) (node (lf 139104127590573) (lf 8781641074365243818044) (lf 139104127590573) (lf 139104127590573)) (lf 3342675)) (node (node (lf 3825541129) (lf 16577036300) (lf 3825541129) (lf 3825541129)) (node (lf 8043744303020015894674) (lf 8191093037137563779086) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980549861) (lf 878300893987373086))) (node (node (node (lf 1171595) (lf 6862945485923151052828) (lf 1171595) (lf 1171595)) (node (lf 1515671) (lf 135804584968272) (lf 1515671) (lf 1515671)) (node (lf 139103053766869) (lf 9445723842328297963546) (lf 139103053766869) (lf 139103053766869)) (lf 2105473)) (node (node (lf 102815008792731) (lf 8265006128515753967656) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021037) (lf 1062946276330831880) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081079493) (lf 140750642741316) (lf 134706081079493) (lf 134706081079493)) (lf 3178785)) (node (node (lf 6510092313) (lf 9372062987713613070400) (lf 6510092313) (lf 6510092313)) (node (lf 127008023060679) (lf 792710505600253964) (lf 127008023060679) (lf 127008023060679)) (node (lf 1076488969238724782) (lf 8707863109667572662340) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3318163)) (node (node (lf 59927477723149) (lf 12013649934) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248672278) (lf 8707655914397899292686) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249018101) (lf 878307492130979886))))) (node (node (node (node (node (lf 155653) (lf 878307492533633076) (lf 155653) (lf 155653)) (node (lf 130304812916909) (lf 1112511163281424398) (lf 130304812916909) (lf 130304812916909)) (node (lf 14967038151) (lf 7305793436785970806798) (lf 14967038151) (lf 14967038151)) (lf 8389615723)) (node (node (lf 1206988891270258698) (lf 8412471988117571960860) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1564839) (lf 999920075568562268) (lf 1564839) (lf 1564839)) (node (lf 1008927827197329564) (lf 96768029491236) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023808609)) (node (node (lf 8043618171440365453450) (lf 1117002670025932840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472877) (lf 1062952873400696840) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008066820260004) (lf 130855172161606) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195173)) (node (node (lf 11208532131) (lf 1144030867007455316) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 7305793435686459179020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976913) (lf 9445804930211334963268) (lf 7449976913) (lf 7449976913)) (lf 3309933))) (node (node (node (lf 1204363) (lf 1144019867797536832) (lf 1204363) (lf 1204363)) (node (lf 131403519221903) (lf 1062947928685772826) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711950549) (lf 8707854072781503954958) (lf 16711950549) (lf 16711950549)) (lf 70926889361469)) (node (node (lf 1163404) (lf 9371756723147742019612) (lf 1163404) (lf 1163404)) (node (lf 12416622745) (lf 792711602964119560) (lf 12416622745) (lf 12416622745)) (node (lf 123710025097375) (lf 8781442902787499622436) (lf 123710025097375) (lf 123710025097375)) (lf 141304359002337)) (node (node (lf 6241361933) (lf 7084387488397454164012) (lf 6241361933) (lf 6241361933)) (node (lf 12953575611) (lf 130849266335752) (lf 12953575611) (lf 12953575611)) (node (lf 843877) (lf 140753461313646) (lf 843877) (lf 843877)) (lf 3391803)) (node (node (lf 125906229436579) (lf 135802974158899) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695823) (lf 1152998479011381260) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 1071977664975962192) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3359103))) (node (node (node (lf 565253) (lf 1117015865977405536) (lf 565253) (lf 565253)) (node (lf 106114751766697) (lf 14764703795) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869907) (lf 108861986488346) (lf 6241869907) (lf 6241869907)) (lf 141304224653533)) (node (node (lf 5704687645) (lf 1144024266984898588) (lf 5704687645) (lf 5704687645)) (node (lf 1548349) (lf 999883785980035080) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 8707854084876131860516) (lf 6510338129) (lf 6510338129)) (lf 3252619)) (node (node (lf 1302559) (lf 9298276000423524368428) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 639588118269378572) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040943843) (lf 8191345257408394657840) (lf 16040943843) (lf 16040943843)) (lf 3162439)) (node (node (lf 15503515811) (lf 120958292295688) (lf 15503515811) (lf 15503515811)) (node (lf 16040714383) (lf 8117261024846317568014) (lf 16040714383) (lf 16040714383)) (lf 8389599349) (lf 837755301926486044))) (node (node (node (lf 13356032135) (lf 6346436649659320827928) (lf 13356032135) (lf 13356032135)) (node (lf 4094074917) (lf 999906875724562483) (lf 4094074917) (lf 4094074917)) (node (lf 53332555816989) (lf 8191246166121964421146) (lf 53332555816989) (lf 53332555816989)) (lf 141304358985951)) (node (node (lf 1253401) (lf 1144024267119116318) (lf 1253401) (lf 1253401)) (node (lf 68723839311901) (lf 655368) (lf 68723839311901) (lf 68723839311901)) (node (lf 8634112179769926238370) (lf 12617121852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244303)) (node (node (lf 999903581552459918) (lf 1035937877941076026) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1459212463387459588) (lf 8707601870102859120652) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 138554371768492) (lf 8781541999571487998020) (lf 138554371768492) (lf 138554371768492)) (lf 3424599)) (node (node (lf 96768366002340) (lf 990890333708189708) (lf 96768366002340) (lf 96768366002340)) (node (lf 12544308438262509879364) (lf 103363622961166) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16443416757) (lf 109964250382376)))) (node (node (node (node (lf 286739) (lf 878307492936286266) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 738675004706947098) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798001593970114710) (lf 8707745986390446866446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599019)) (node (node (lf 95118293049477) (lf 6641602571436743295004) (lf 95118293049477) (lf 95118293049477)) (node (lf 2023591) (lf 9395339272) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 11006509092) (lf 1826911) (lf 1826911)) (lf 70927023611969)) (node (node (lf 1946378253) (lf 9298113868637915480104) (lf 1946378253) (lf 1946378253)) (node (lf 139100905906333) (lf 999906875724562440) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099008066820014244) (lf 15838576720) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3440943)) (node (node (lf 1351717) (lf 1117015866312949856) (lf 1351717) (lf 1351717)) (node (lf 745551) (lf 8707745985290935238668) (lf 745551) (lf 745551)) (node (lf 8657952817) (lf 1071965570347958342) (lf 8657952817) (lf 8657952817)) (lf 3391859))) (node (node (node (lf 1597587) (lf 123158724870155) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715618958) (lf 1112497970618089508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711950537) (lf 9445732842930482954254) (lf 16711950537) (lf 16711950537)) (lf 114852675792889672658288700)) (node (node (lf 1441932) (lf 9297996768450533867548) (lf 1441932) (lf 1441932)) (node (lf 16711688377) (lf 990869989521211400) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 8191237164420267802660) (lf 140202699579551) (lf 140202699579551)) (lf 141304224751841)) (node (node (lf 6241624093) (lf 900825490133614636) (lf 6241624093) (lf 6241624093)) (node (lf 12819325103) (lf 1071977664975962120) (lf 12819325103) (lf 12819325103)) (node (lf 843817) (lf 8117450194722365145136) (lf 843817) (lf 843817)) (lf 3309885)) (node (node (lf 125906229502117) (lf 98416625664008) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465167) (lf 8707863078881247084556) (lf 5436465167) (lf 5436465167)) (node (lf 2007251) (lf 1153043558988234832) (lf 2007251) (lf 2007251)) (lf 878296495538143256))) (node (node (node (lf 13221798021) (lf 1035953271707844708) (lf 13221798021) (lf 13221798021)) (node (lf 864788446912544936) (lf 14899634270) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8255135771) (lf 7305703371390492999706) (lf 8255135771) (lf 8255135771)) (lf 139104664527037)) (node (node (lf 10182981059645553131524) (lf 9298167905236374257692) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 68723839311931) (lf 11006148616) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838173) (lf 9445795905419894161444) (lf 8657838173) (lf 8657838173)) (lf 3211529)) (node (node (lf 4228112399) (lf 7084387492795500675124) (lf 4228112399) (lf 4228112399)) (node (lf 1153027620231151800) (lf 9445372553860781031436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389501035) (lf 8781650074967428808752) (lf 8389501035) (lf 8389501035)) (lf 3162443)) (node (node (lf 1384489) (lf 135805524606984) (lf 1384489) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 90169483231246) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8389566517) (lf 109961632899100))) (node (node (node (lf 9740061028098481635332) (lf 7822284261949826400280) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1098981675520925874) (lf 1112519962998456388) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718556701) (lf 990876586591518746) (lf 68725718556701) (lf 68725718556701)) (lf 140204578824383)) (node (node (lf 3825410057) (lf 7084324435803647606824) (lf 3825410057) (lf 3825410057)) (node (lf 68723570745373) (lf 15972810760) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 140750105870396) (lf 7315693605) (lf 7315693605)) (lf 3195157)) (node (node (lf 6509813789) (lf 1035937878343729216) (lf 6509813789) (lf 6509813789)) (node (lf 1026937276696404162) (lf 108861046964236) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8523735143) (lf 1062957271447371844) (lf 8523735143) (lf 8523735143)) (lf 3178845)) (node (node (lf 1417261) (lf 1112518859728715788) (lf 1417261) (lf 1417261)) (node (lf 14832804037) (lf 120955809267726) (lf 14832804037) (lf 14832804037)) (lf 974935) (lf 878300894926897196)))) (node (node (node (node (lf 1138821) (lf 1135014320964337722) (lf 1138821) (lf 1138821)) (node (lf 1062952877763625100) (lf 846775146571595802) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150809) (lf 8191246159524894654478) (lf 14430150809) (lf 14430150809)) (lf 17114816731)) (node (node (lf 9961593105863866925062) (lf 9150359765465805717532) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362543157) (lf 76971182751752) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 130852890460196) (lf 69825364418591) (lf 69825364418591)) (lf 8658067553)) (node (node (lf 4093878299) (lf 9150611973642008690728) (lf 4093878299) (lf 4093878299)) (node (lf 9298010295745849426076) (lf 108857020432392) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6912794663) (lf 129757136912476) (lf 6912794663) (lf 6912794663)) (lf 3424565)) (node (node (lf 55528894341157) (lf 1117018065336205412) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695939) (lf 8117459182130410602508) (lf 1695939) (lf 1695939)) (node (lf 8657936465) (lf 9445723866517553774662) (lf 8657936465) (lf 8657936465)) (lf 3424633))) (node (node (node (lf 872488965) (lf 126457260564582) (lf 872488965) (lf 872488965)) (node (lf 4362477615) (lf 11811577904) (lf 4362477615) (lf 4362477615)) (node (lf 1117015867253227720) (lf 7305649328194964455450) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304224768221)) (node (node (lf 5570256915) (lf 9150449837458353291292) (lf 5570256915) (lf 5570256915)) (node (lf 9150449853405299277976) (lf 1152999578522468360) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161129118) (lf 8781541981979301953572) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1157564759124410592)) (node (node (lf 121508719730843) (lf 1008916279237279788) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325167) (lf 1153043558988234760) (lf 17114325167) (lf 17114325167)) (node (lf 991273) (lf 891809488611885104) (lf 991273) (lf 991273)) (lf 3522881)) (node (node (lf 8412490009117514285188) (lf 2023432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449862223) (lf 9445795892225754628108) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 8707863122861712195676) (lf 2023603) (lf 2023603)) (lf 109964250251288))) (node (node (node (lf 2617319431) (lf 1144050654123114616) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 135801497845808) (lf 417827) (lf 417827)) (node (lf 14832853147) (lf 8117414153830718210074) (lf 14832853147) (lf 14832853147)) (lf 9445872513900345000124)) (node (node (lf 5838725143) (lf 7084324430306089467934) (lf 5838725143) (lf 5838725143)) (node (lf 33539064438813) (lf 90165322481672) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821471) (lf 11811815472) (lf 17248821471) (lf 17248821471)) (lf 3178765)) (node (node (lf 87421577519247) (lf 900825490670485556) (lf 87421577519247) (lf 87421577519247)) (node (lf 565315) (lf 693631313797922828) (lf 565315) (lf 565315)) (node (lf 139104127639781) (lf 8707746011679214305340) (lf 139104127639781) (lf 139104127639781)) (lf 3244369)) (node (node (lf 31338833158153) (lf 140754065293320) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698602707) (lf 7305649321597894688782) (lf 14698602707) (lf 14698602707)) (lf 16712114405) (lf 1135014318951071772))) (node (node (node (lf 122891) (lf 9371657643955939688476) (lf 122891) (lf 122891)) (node (lf 1515699) (lf 1153057307581481030) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 8191345245313766752282) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881521099733975230)) (node (node (lf 85232590957989897477251082) (lf 900818892795314216) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557187741) (lf 96762392346632) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307497681093) (lf 122058944790596) (lf 130307497681093) (lf 130307497681093)) (lf 3162395)) (node (node (lf 4362313753) (lf 9298167925027583557696) (lf 4362313753) (lf 4362313753)) (node (lf 1630279) (lf 129751768203276) (lf 1630279) (lf 1630279)) (node (lf 140203773452463) (lf 8707854102468317904964) (lf 140203773452463) (lf 140203773452463)) (lf 3342685)) (node (node (lf 33538124849165) (lf 1153057303689166860) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098999269653364932) (lf 7305703364793423233038) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023639) (lf 1008913530458210348)))) (node (node (node (node (lf 1138823) (lf 1008913531800387648) (lf 1138823) (lf 1138823)) (node (lf 97318524477583) (lf 135800021450778) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711868617) (lf 990869989521752078) (lf 16711868617) (lf 16711868617)) (lf 9372081034554964132026)) (node (node (lf 11745353871) (lf 900818891990007836) (lf 11745353871) (lf 11745353871)) (node (lf 4362543145) (lf 1152998479010824200) (lf 4362543145) (lf 4362543145)) (node (lf 123710025195735) (lf 792723699739787300) (lf 123710025195735) (lf 123710025195735)) (lf 8658034753)) (node (node (lf 237581) (lf 900818893063749676) (lf 237581) (lf 237581)) (node (lf 8523358271) (lf 1153030364848504840) (lf 8523358271) (lf 8523358271)) (node (lf 1108016365720846534) (lf 130856782774366) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424567)) (node (node (lf 88255274414894044026257412) (lf 1144052857240010876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1794243) (lf 990868890010124300) (lf 1794243) (lf 1794243)) (node (lf 663601) (lf 8781713137456840015942) (lf 663601) (lf 663601)) (lf 3391869))) (node (node (node (lf 106501) (lf 139651400097918) (lf 106501) (lf 106501)) (node (lf 11879702701) (lf 13289021510) (lf 11879702701) (lf 11879702701)) (node (lf 1117015867253129368) (lf 8707601877799440515098) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 139105067049149)) (node (node (lf 945853788618670227) (lf 1026930676673052700) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1126004373065261234) (lf 882790193923571720) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051153) (lf 1062939679261327396) (lf 53332690051153) (lf 53332690051153)) (lf 1157564758855778496)) (node (node (lf 120958896808090) (lf 1144024268058640428) (lf 120958896808090) (lf 120958896808090)) (node (lf 8657575997) (lf 78074720927756) (lf 8657575997) (lf 8657575997)) (node (lf 13355992209000642732130) (lf 990888681219424304) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3227973)) (node (node (lf 3154452519) (lf 108863664209928) (lf 3154452519) (lf 3154452519)) (node (lf 16040714439) (lf 6936669404126758780942) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 9445804943405474496604) (lf 1859795) (lf 1859795)) (lf 774704907143184412))) (node (node (node (lf 10134610055) (lf 7084252369413516525592) (lf 10134610055) (lf 10134610055)) (node (lf 1466531) (lf 1112510066856788028) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 8707745992987516633114) (lf 14698569883) (lf 14698569883)) (lf 2089087)) (node (node (lf 10671546515) (lf 7084360459103108497438) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977629) (lf 11811553288) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 130853695766576) (lf 15772459235) (lf 15772459235)) (lf 3293453)) (node (node (lf 122608365592719) (lf 954873084245606452) (lf 122608365592719) (lf 122608365592719)) (node (lf 1728707) (lf 90169349013516) (lf 1728707) (lf 1728707)) (node (lf 138554371817700) (lf 8707863105269526151228) (lf 138554371817700) (lf 138554371817700)) (lf 3375445)) (node (node (lf 97318121824421) (lf 891811141905858572) (lf 97318121824421) (lf 97318121824421)) (node (lf 1744981) (lf 8707601871202370748430) (lf 1744981) (lf 1744981)) (lf 16980549845) (lf 878304192522305566))) (node (node (node (lf 1269899) (lf 7084306414808068325404) (lf 1269899) (lf 1269899)) (node (lf 2023609) (lf 135805524607056) (lf 2023609) (lf 2023609)) (node (lf 139103053766813) (lf 8707863086577828479002) (lf 139103053766813) (lf 139103053766813)) (lf 70927023841401)) (node (node (lf 120407194820755) (lf 954873083440300072) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557138605) (lf 1071953475719790600) (lf 106115557138605) (lf 106115557138605)) (node (lf 134706081079461) (lf 13288210502) (lf 134706081079461) (lf 134706081079461)) (lf 3211553)) (node (node (lf 1297071879068287000) (lf 9372081002112122585152) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 127007083520135) (lf 8191147079233580695564) (lf 127007083520135) (lf 127007083520135)) (node (lf 1144045712696787118) (lf 8781650085962545086532) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3342687)) (node (node (lf 103915728511141) (lf 882803942785318926) (lf 103915728511141) (lf 103915728511141)) (node (lf 12618104419007622332438) (lf 7305757407988951777294) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16712114361) (lf 109964250431534))))) (node (node (node (node (node (lf 155655) (lf 109964250480692) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 1112518859862933518) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430036119) (lf 882783597659455502) (lf 14430036119) (lf 14430036119)) (lf 8389615675)) (node (node (lf 9887652997285959254020) (lf 8486258964412544385052) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564823) (lf 1112519964609069148) (lf 1564823) (lf 1564823)) (node (lf 1135030266232520860) (lf 103365099356196) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023808577)) (node (node (lf 8043618172539877081226) (lf 1135017068535447592) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472861) (lf 1071960072789655560) (lf 139101174472861) (lf 139101174472861)) (node (lf 1062975421309026468) (lf 140750776959046) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227941)) (node (node (lf 15235063971) (lf 1144031966519083094) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 882782498147827724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1056879) (lf 990900775847329862) (lf 1056879) (lf 1056879)) (lf 3285391))) (node (node (node (lf 1335435) (lf 1144021520621748288) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 1112518860668239898) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101239449) (lf 8781641049076476379150) (lf 15101239449) (lf 15101239449)) (lf 68726792364093)) (node (node (lf 11812323468) (lf 7084387479601361141788) (lf 11812323468) (lf 11812323468)) (node (lf 16711622837) (lf 846754799297871880) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 7305793448880598712356) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002305)) (node (node (lf 6241624093) (lf 900822191598682156) (lf 6241624093) (lf 6241624093)) (node (lf 12953575599) (lf 140746078945288) (lf 12953575599) (lf 12953575599)) (node (lf 8121016421) (lf 8707709976285125509168) (lf 8121016421) (lf 8121016421)) (lf 3473723)) (node (node (lf 125905692598437) (lf 98415686025224) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436465223) (lf 8707854071681992327180) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 1153042459476590672) (lf 2023669) (lf 2023669)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 1135030264486920288) (lf 4630814725) (lf 4630814725)) (node (lf 11879686313) (lf 14765416540) (lf 11879686313) (lf 11879686313)) (node (lf 6241869851) (lf 10335420442) (lf 6241869851) (lf 6241869851)) (lf 141304224653501)) (node (node (lf 10182836931263069306884) (lf 9150539909450900865052) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 35738222026805) (lf 1062934181702746120) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838175) (lf 8781641061171104284708) (lf 8657838175) (lf 8657838175)) (lf 3547567)) (node (node (lf 2080595983) (lf 9372080991117006307372) (lf 2080595983) (lf 2080595983)) (node (lf 141300197728433) (lf 8117206980551277395980) (lf 141300197728433) (lf 141300197728433)) (node (lf 16846282987) (lf 8707854091473201627184) (lf 16846282987) (lf 16846282987)) (lf 3211591)) (node (node (lf 15503581351) (lf 122057803939848) (lf 15503581351) (lf 15503581351)) (node (lf 184724396580942) (lf 8707556835206096961550) (lf 184724396580942) (lf 184724396580942)) (lf 8121131061) (lf 878304192388087836))) (node (node (node (lf 891803995751956615) (lf 7084324427007554584600) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 93091568025198314593337380) (lf 999906881429028932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057749) (lf 8707755000186771390490) (lf 68725987057749) (lf 68725987057749)) (lf 141304358887647)) (node (node (lf 1677910025) (lf 9371954882630858309662) (lf 1677910025) (lf 1677910025)) (node (lf 33538661785629) (lf 14764703752) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 122058407919676) (lf 1876069) (lf 1876069)) (lf 3260687)) (node (node (lf 999903581552427150) (lf 1144024268998164538) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1459221259480481796) (lf 8781388846397831544844) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 9445624786226239815748) (lf 1957999) (lf 1957999)) (lf 3473751)) (node (node (lf 101166412513444) (lf 999897532962947084) (lf 101166412513444) (lf 101166412513444)) (node (lf 14832804051) (lf 107761669537806) (lf 14832804051) (lf 14832804051)) (lf 991351) (lf 1026927928699289640)))) (node (node (node (node (lf 548883) (lf 109964250529850) (lf 548883) (lf 548883)) (node (lf 130304812884109) (lf 10335182874) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101255893) (lf 8781532962685419290638) (lf 15101255893) (lf 15101255893)) (lf 16980599003)) (node (node (lf 774704907278172292) (lf 6862963500321660567580) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 2023575) (lf 792710503452475400) (lf 2023575) (lf 2023575)) (node (lf 69825498701911) (lf 120957285662756) (lf 69825498701911) (lf 69825498701911)) (lf 8658067577)) (node (node (lf 4093878299) (lf 9298167911833444024360) (lf 4093878299) (lf 4093878299)) (node (lf 7084401006900703232156) (lf 1062957271447273480) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1892455) (lf 15972810832) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 29140078370853) (lf 1135030264822464608) (lf 29140078370853) (lf 29140078370853)) (node (lf 647179) (lf 8781532961585907662860) (lf 647179) (lf 647179)) (node (lf 1056877) (lf 1153030364848586822) (lf 1056877) (lf 1056877)) (lf 3195253))) (node (node (node (lf 1597603) (lf 123158725681248) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 90165322604580) (lf 1450033) (lf 1450033)) (node (lf 15101141145) (lf 8781713106670514438158) (lf 15101141145) (lf 15101141145)) (lf 114852675792889672121417788)) (node (node (lf 221203) (lf 900825489059872796) (lf 221203) (lf 221203)) (node (lf 12416524441) (lf 999877188910170120) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194702) (lf 8707745998485074772004) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224751809)) (node (node (lf 51131384569869) (lf 9298023798844391161900) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325087) (lf 1153042459476590600) (lf 12819325087) (lf 12819325087)) (node (lf 991333) (lf 8191237171017337569328) (lf 991333) (lf 991333)) (lf 3350935)) (node (node (lf 125906229436549) (lf 135800021008392) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989319) (lf 8781650055176219508748) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 1071986461069115472) (lf 2007219) (lf 2007219)) (lf 878300893584719896))) (node (node (node (lf 107763146522757) (lf 1117018065000661092) (lf 107763146522757) (lf 107763146522757)) (node (lf 1466419) (lf 15839158380) (lf 1466419) (lf 1466419)) (node (lf 14967087323) (lf 792718202181648410) (lf 14967087323) (lf 14967087323)) (lf 139104664395965)) (node (node (lf 10182981059645553180676) (lf 9150611967044938924060) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 33539064504365) (lf 792723697592205320) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838161) (lf 103365904662576) (lf 8657838161) (lf 8657838161)) (lf 3227913)) (node (node (lf 6375596047) (lf 8264979113515059462196) (lf 6375596047) (lf 6375596047)) (node (lf 1153027620231151792) (lf 6493947545257412608012) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8389501029) (lf 8781713125362212110384) (lf 8389501029) (lf 8389501029)) (lf 3195211)) (node (node (lf 2751782921) (lf 130853897093128) (lf 2751782921) (lf 2751782921)) (node (lf 14430150867) (lf 6493992582353198022670) (lf 14430150867) (lf 14430150867)) (lf 7852433461) (lf 109964250284060))) (node (node (node (lf 1188972293469052934) (lf 1008916277895102488) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1098979476296319140) (lf 1153029268759904324) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441861204) (lf 999883785980477466) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140203773386943)) (node (node (lf 12349284502) (lf 900814494748737576) (lf 12349284502) (lf 12349284502)) (node (lf 95507501207548606221221916) (lf 17180917768) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7852564517) (lf 108864805060676) (lf 7852564517) (lf 7852564517)) (lf 3227925)) (node (node (lf 4362330137) (lf 1135017070146060352) (lf 4362330137) (lf 4362330137)) (node (lf 954873085387358340) (lf 9395896332) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8523735087) (lf 1071964470836330564) (lf 8523735087) (lf 8523735087)) (lf 3195229)) (node (node (lf 33538393350181) (lf 1071955127001006092) (lf 33538393350181) (lf 33538393350181)) (node (lf 16443482325) (lf 122055320911886) (lf 16443482325) (lf 16443482325)) (lf 2040055) (lf 878304193461829676)))) (node (node (node (node (lf 1204357) (lf 109964250579008) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 882803943590625306) (lf 1433647) (lf 1433647)) (node (lf 15101255881) (lf 8707754993589701623822) (lf 15101255881) (lf 15101255881)) (lf 17114816699)) (node (node (lf 9961593105864873598986) (lf 9371720694350722990108) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825639465) (lf 999876089398525960) (lf 3825639465) (lf 3825639465)) (node (lf 105784551419033653416149022) (lf 140748495257636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8658067521)) (node (node (lf 6241361947) (lf 9150620980841263448104) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808193998979228) (lf 990900775847247880) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131407143526599) (lf 130856648556636) (lf 131407143526599) (lf 131407143526599)) (lf 3506485)) (node (node (lf 88253503491431971867082756) (lf 1144039663100477540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1794255) (lf 8191246158425383026700) (lf 1794255) (lf 1794255)) (node (lf 7315529777) (lf 8707863110767084290118) (lf 7315529777) (lf 7315529777)) (lf 3449251))) (node (node (node (lf 73733) (lf 136352864755832) (lf 73733) (lf 73733)) (node (lf 3288703017) (lf 12013928496) (lf 3288703017) (lf 3288703017)) (node (lf 1008923978503880856) (lf 738675006653104154) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304224768189)) (node (node (lf 10403111059) (lf 9298023790048298139676) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751533025091634) (lf 10334978056) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918370892693662) (lf 9445624768634053771300) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1157564759124410560)) (node (node (lf 121508719730829) (lf 1026930677746794540) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325151) (lf 1071986461069115400) (lf 17114325151) (lf 17114325151)) (node (lf 1925227) (lf 8117459201921619902512) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 135801497583624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375989263) (lf 9445804899425009385484) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 8781650099156684619868) (lf 2056419) (lf 2056419)) (lf 1008913529116033048))) (node (node (node (lf 4764803079) (lf 1144050657881211000) (lf 4764803079) (lf 4764803079)) (node (lf 417811) (lf 1112511165563125808) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 8781496940485470027802) (lf 14967070931) (lf 14967070931)) (lf 9445872513899808129212)) (node (node (lf 10268893331) (lf 7895981169550786134046) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860077) (lf 990882084149297160) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821469) (lf 120958090969136) (lf 17248821469) (lf 17248821469)) (lf 3195149)) (node (node (lf 105014032031887) (lf 7896071253637961613364) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 8117261023746805940236) (lf 581699) (lf 581699)) (node (lf 130307900350637) (lf 8117459208518689669180) (lf 130307900350637) (lf 130307900350637)) (lf 3260753)) (node (node (lf 2751766537) (lf 1112467182681440268) (lf 2751766537) (lf 2751766537)) (node (lf 14430134419) (lf 738668409583337486) (lf 14430134419) (lf 14430134419)) (lf 16712114389) (lf 1144021518205829148))) (node (node (node (lf 221195) (lf 6346436651858344083484) (lf 221195) (lf 221195)) (node (lf 1564857) (lf 120958292295760) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 8707854079378573721626) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881518900173848766)) (node (node (lf 85232590957988797898440714) (lf 900822191330246696) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139101174472891) (lf 990888681219162120) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307497681061) (lf 129755526299716) (lf 130307497681061) (lf 130307497681061)) (lf 3195163)) (node (node (lf 6509797401) (lf 9371954901322555981888) (lf 6509797401) (lf 6509797401)) (node (lf 12027664488512300269574) (lf 130851279847436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1144045712696983758) (lf 8781641078763290329156) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3162463)) (node (node (lf 59927477723173) (lf 806234502782550030) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 792711605111881742) (lf 1761367) (lf 1761367)) (lf 2039929) (lf 1116999921515298860)))) (node (node (node (node (lf 1204359) (lf 1116998270033264704) (lf 1204359) (lf 1204359)) (node (lf 131403519221927) (lf 990876586591281178) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430052505) (lf 999877188910710798) (lf 14430052505) (lf 14430052505)) (lf 2072701)) (node (node (lf 13892837519) (lf 8264952078723155656732) (lf 13892837519) (lf 13892837519)) (node (lf 8120639513) (lf 693632409685573640) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862875) (lf 8117360116132747804708) (lf 140202833862875) (lf 140202833862875)) (lf 70926620958785)) (node (node (lf 499741) (lf 8412526040109193527340) (lf 499741) (lf 499741)) (node (lf 4228341807) (lf 120952453726216) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720846502) (lf 140752387571806) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506487)) (node (node (lf 88255274414894044227608580) (lf 9372063005305799114848) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1925315) (lf 999876089399083020) (lf 1925315) (lf 1925315)) (node (lf 8657707057) (lf 9445795924111591833670) (lf 8657707057) (lf 8657707057)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 1008922877850550356) (lf 2483134469) (lf 2483134469)) (node (lf 106114751783081) (lf 655411) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867118911640) (lf 8781388854094412939290) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224719085)) (node (node (lf 3557007385) (lf 1035937875927810076) (lf 3557007385) (lf 3557007385)) (node (lf 9224227824150620029082) (lf 891797393312530440) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329693) (lf 1071946878650286116) (lf 70925010329693) (lf 70925010329693)) (lf 1157563659344150720)) (node (node (lf 990895282651873420) (lf 8265105209906579554348) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575985) (lf 6493893502061884063756) (lf 8657575985) (lf 8657575985)) (node (lf 16040960235) (lf 999895880608383024) (lf 16040960235) (lf 16040960235)) (lf 3260741)) (node (node (lf 6912598055) (lf 135802974158856) (lf 6912598055) (lf 6912598055)) (node (lf 13893165199) (lf 7231817309306648477710) (lf 13893165199) (lf 13893165199)) (node (lf 1859763) (lf 8781713150650979549278) (lf 1859763) (lf 1859763)) (lf 878297595318222876))) (node (node (node (lf 11208351879) (lf 8412417942723020161048) (lf 11208351879) (lf 11208351879)) (node (lf 1466515) (lf 107764152664132) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 8781532969282489057306) (lf 16846119067) (lf 16846119067)) (lf 70927023726687)) (node (node (lf 14429642899) (lf 7084387480700872769566) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 12616957960) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772475619) (lf 140749300564016) (lf 15772475619) (lf 15772475619)) (lf 3326221)) (node (node (lf 855771350710796430) (lf 1008916279774150708) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1859779) (lf 6493992581253686394892) (lf 1859779) (lf 1859779)) (node (lf 130307833233580) (lf 891820483728162884) (lf 130307833233580) (lf 130307833233580)) (lf 3490133)) (node (node (lf 101716705222821) (lf 1112497969007476748) (lf 101716705222821) (lf 101716705222821)) (node (lf 6241820755) (lf 8781388847497343172622) (lf 6241820755) (lf 6241820755)) (lf 16980549813) (lf 878307491057238046))) (node (node (node (lf 1155085) (lf 900812294920142876) (lf 1155085) (lf 1155085)) (node (lf 1564851) (lf 135805658841168) (lf 1564851) (lf 1564851)) (node (lf 139103322218653) (lf 9445732849527552720922) (lf 139103322218653) (lf 139103322218653)) (lf 8658083965)) (node (node (lf 6862900449933387776138) (lf 1008916278968844328) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 882808885621522440) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497435301) (lf 120959567364166) (lf 130307497435301) (lf 130307497435301)) (lf 3244321)) (node (node (lf 1297089471254331416) (lf 1008922878186094676) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8486466157489772093634) (lf 7231970430594467725324) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1144045712428351662) (lf 9445732872617296904260) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3514795)) (node (node (lf 97318390243469) (lf 1112497969141694478) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967038163) (lf 8117414147233648443406) (lf 14967038163) (lf 14967038163)) (lf 17249018041) (lf 1116999921649516590))))) (node (node (node (node (node (lf 286727) (lf 1008913530995081268) (lf 286727) (lf 286727)) (node (lf 103915460010125) (lf 1071955127135223822) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609976631495) (lf 8117450176030667472910) (lf 122609976631495) (lf 122609976631495)) (lf 8523833403)) (node (node (lf 11610988677) (lf 9150341751067296202780) (lf 11610988677) (lf 11610988677)) (node (lf 2023615) (lf 1062971569863491678) (lf 2023615) (lf 2023615)) (node (lf 1135028616763703452) (lf 107763145932836) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658083937)) (node (node (lf 1286173) (lf 1144024267790204968) (lf 1286173) (lf 1286173)) (node (lf 103915996946589) (lf 107757508788232) (lf 103915996946589) (lf 103915996946589)) (node (lf 1099004218327990436) (lf 14764703824) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309861)) (node (node (lf 15235080355) (lf 1026943873765376096) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 8117450174931155845132) (lf 13490512069) (lf 13490512069)) (node (lf 909393) (lf 999907975236288582) (lf 909393) (lf 909393)) (lf 3482023))) (node (node (node (lf 1597579) (lf 116561655914580) (lf 1597579) (lf 1597579)) (node (lf 131404458745999) (lf 11006271524) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711852233) (lf 8707863079980758712334) (lf 16711852233) (lf 16711852233)) (lf 114852675792889672658419804)) (node (node (lf 11812323468) (lf 8264979100320919928860) (lf 11812323468) (lf 11812323468)) (node (lf 12953526441) (lf 882783596853706760) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612375) (lf 882795692287361060) (lf 140202699612375) (lf 140202699612375)) (lf 141304358969569)) (node (node (lf 4093878285) (lf 9297996777246626889772) (lf 4093878285) (lf 4093878285)) (node (lf 12953575583) (lf 999920069864292360) (lf 12953575583) (lf 12953575583)) (node (lf 6913040425) (lf 7305793455477668479024) (lf 6913040425) (lf 6913040425)) (lf 3522875)) (node (node (lf 125906229469349) (lf 98415820259336) (lf 125906229469349) (lf 125906229469349)) (node (lf 6376005711) (lf 8781641047976964751372) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 1062971565098647632) (lf 2056437) (lf 2056437)) (lf 3473791))) (node (node (node (lf 11074117765) (lf 1144037459110920203) (lf 11074117765) (lf 11074117765)) (node (lf 12953460909) (lf 16577691740) (lf 12953460909) (lf 12953460909)) (node (lf 8255168603) (lf 140747824168986) (lf 8255168603) (lf 8255168603)) (lf 141304224522429)) (node (node (lf 10182981046451145162756) (lf 9371900838335818137628) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 35738222026797) (lf 1071941381091704840) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313297) (lf 8707863092075386617892) (lf 70925010313297) (lf 70925010313297)) (lf 3383707)) (node (node (lf 6375596059) (lf 1144024268192858158) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 8190993956846249820172) (lf 141300197695665) (lf 141300197695665)) (node (lf 1126030764565946594) (lf 8781641067768174051376) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3227975)) (node (node (lf 15503515783) (lf 135804584968200) (lf 15503515783) (lf 15503515783)) (node (lf 5839167571) (lf 8781343811501069385742) (lf 5839167571) (lf 5839167571)) (lf 8389566565) (lf 864776899690758172))) (node (node (node (lf 1188963496369373188) (lf 6862999526919656341528) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 846777897163571364) (lf 999906877402497092) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332555767837) (lf 8781541976481743814682) (lf 53332555767837) (lf 53332555767837)) (lf 141304358887615)) (node (node (lf 204809) (lf 9372080983420424912926) (lf 204809) (lf 204809)) (node (lf 68723570810925) (lf 14898937864) (lf 68723570810925) (lf 68723570810925)) (node (lf 6778806309) (lf 129754989428796) (lf 6778806309) (lf 6778806309)) (lf 3326223)) (node (node (lf 2080612377) (lf 954873085050912832) (lf 2080612377) (lf 2080612377)) (node (lf 11953940565910645915652) (lf 103363488743436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8523735147) (lf 990899676335702084) (lf 8523735147) (lf 8523735147)) (lf 3490135)) (node (node (lf 101166882300070) (lf 1112511163147206668) (lf 101166882300070) (lf 101166882300070)) (node (lf 14295916741) (lf 108861181181966) (lf 14295916741) (lf 14295916741)) (lf 1040503) (lf 1035935127954047016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913531397734458) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580074636) (lf 12013748250) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430150857) (lf 9445615749340171108366) (lf 14430150857) (lf 14430150857)) (lf 16980598971)) (node (node (lf 1171471) (lf 7084324429206577840156) (lf 1171471) (lf 1171471)) (node (lf 9076653869361316282518) (lf 882782497342062600) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690001951) (lf 122056797306916) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590881)) (node (node (lf 6241361947) (lf 9371954888128416448552) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808194401697964) (lf 1071964470836232200) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913024071) (lf 17180917840) (lf 6913024071) (lf 6913024071)) (lf 3375413)) (node (node (lf 55528357437477) (lf 1144037464077221984) (lf 55528357437477) (lf 55528357437477)) (node (lf 876635) (lf 9445615748240659480588) (lf 876635) (lf 876635)) (node (lf 893009) (lf 8191345269503022563398) (lf 893009) (lf 893009)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 125357748936804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719405) (lf 90167940087844) (lf 3288719405) (lf 3288719405)) (node (lf 16711950489) (lf 9445795893325266255886) (lf 16711950489) (lf 16711950489)) (lf 114852675792886373586534460)) (node (node (lf 679955) (lf 7822284264148849655836) (lf 679955) (lf 679955)) (node (lf 16711622825) (lf 1062927584632881160) (lf 16711622825) (lf 16711622825)) (node (lf 8265145767599913156766) (lf 891802891542118436) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224555201)) (node (node (lf 103914386186381) (lf 9371810775139363586092) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325179) (lf 1062971565098647560) (lf 17114325179) (lf 17114325179)) (node (lf 827433) (lf 8707746005082144538672) (lf 827433) (lf 827433)) (lf 3375425)) (node (node (lf 6641602578041397330052) (lf 98417296834568) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449731143) (lf 9445732841830971326476) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 1153051255569743952) (lf 2056439) (lf 2056439)) (lf 878304192119652376))) (node (node (node (lf 1105927) (lf 1117019164512288870) (lf 1105927) (lf 1105927)) (node (lf 434227) (lf 15972810803) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 8117360110635189665818) (lf 14832853203) (lf 14832853203)) (lf 139104127525053)) (node (node (lf 2080579607) (lf 9150620974244193681436) (lf 2080579607) (lf 2080579607)) (node (lf 33539064504349) (lf 882795691481792520) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321437) (lf 107763951239216) (lf 15101321437) (lf 15101321437)) (lf 3260681)) (node (node (lf 52228882915343) (lf 9150422829054728552500) (lf 52228882915343) (lf 52228882915343)) (node (lf 1153027620231119024) (lf 6936669403027247153164) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8389500973) (lf 7305793462074738245692) (lf 8389500973) (lf 8389500973)) (lf 3178833)) (node (node (lf 26940786647049) (lf 135805658841096) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698586323) (lf 6936714440123032567822) (lf 14698586323) (lf 14698586323)) (lf 112434676557187076642734132) (lf 954870333855924252))) (node (node (node (lf 1188972293469052932) (lf 1144024266716463128) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1098981675319574692) (lf 108863664291910) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12839366271999406669852) (lf 1071941381092147226) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881521099734106334)) (node (node (lf 85231410240267290920763402) (lf 9150368779262130241576) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 95509714816837451367415836) (lf 882802288551657480) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6778560549) (lf 13153992772) (lf 6778560549) (lf 6778560549)) (lf 3277077)) (node (node (lf 6509813785) (lf 1144024269400817728) (lf 6509813785) (lf 6509813785)) (node (lf 1026930679425286276) (lf 120955675049996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203773485287) (lf 1153029265336959044) (lf 140203773485287) (lf 140203773485287)) (lf 3244381)) (node (node (lf 26941055082509) (lf 1112519959240359948) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443416773) (lf 129751902421006) (lf 16443416773) (lf 16443416773)) (lf 2089207) (lf 878307491996762156)))) (node (node (node (node (lf 1335429) (lf 954870336271843392) (lf 1335429) (lf 1335429)) (node (lf 11142328850567662002214) (lf 891797393312735258) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16711950551) (lf 8781541969884674048014) (lf 16711950551) (lf 16711950551)) (lf 16846250171)) (node (node (lf 10671480967) (lf 6862999529118679597084) (lf 10671480967) (lf 10671480967)) (node (lf 3825639449) (lf 1062926485121237000) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424664186910) (lf 7231916400593078714404) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 70926889394241)) (node (node (lf 33537051025421) (lf 6862999537914772619308) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592315) (lf 999907975236206600) (lf 4362592315) (lf 4362592315)) (node (lf 127008828350631) (lf 140752253354076) (lf 127008828350631) (lf 127008828350631)) (lf 3522869)) (node (node (lf 88255274378863047984037892) (lf 1117019164847833190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925327) (lf 8781541968785162420236) (lf 1925327) (lf 1925327)) (node (lf 1056849) (lf 8781650087062056714310) (lf 1056849) (lf 1056849)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 136352865214584) (lf 2483101701) (lf 2483101701)) (node (lf 4362477613) (lf 12616958003) (lf 4362477613) (lf 4362477613)) (node (lf 1117015867253227672) (lf 8117306067439661121562) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 139105067180253)) (node (node (lf 14161207443) (lf 9371810766343270563868) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393243) (lf 792718200033984520) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371950412022486253726) (lf 990882084149657636) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506747171569856)) (node (node (lf 103364630364300) (lf 1035937877001551916) (lf 103364630364300) (lf 103364630364300)) (node (lf 1581121) (lf 1153051255569743880) (lf 1581121) (lf 1581121)) (node (lf 7449960547) (lf 8191246178216592326704) (lf 7449960547) (lf 7449960547)) (lf 3178821)) (node (node (lf 8412526040113556504708) (lf 103366105989128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731087) (lf 6051225688587089690638) (lf 7449731087) (lf 7449731087)) (node (lf 2056403) (lf 9445732885811436437596) (lf 2056403) (lf 2056403)) (lf 1135014318682636312))) (node (node (node (lf 1543626759) (lf 6198808653873847435288) (lf 1543626759) (lf 1543626759)) (node (lf 1482931) (lf 1112518862144634928) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 882790194729222170) (lf 16846151899) (lf 16846151899)) (lf 9335178535360133824700)) (node (node (lf 10671562903) (lf 8264916051025648255006) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860061) (lf 1071946878649925640) (lf 68723570860061) (lf 68723570860061)) (node (lf 140752589668572) (lf 122057602613296) (lf 140752589668572) (lf 140752589668572)) (lf 3244301)) (node (node (lf 122606218076303) (lf 9150449850652492824628) (lf 122606218076303) (lf 122606218076303)) (node (lf 1614019) (lf 8707556834106585333772) (lf 1614019) (lf 1614019)) (node (lf 139104127639725) (lf 1062952873400860732) (lf 139104127639725) (lf 139104127639725)) (lf 3342673)) (node (node (lf 3288670217) (lf 12013633548) (lf 3288670217) (lf 3288670217)) (node (lf 14698569875) (lf 8117306060842591354894) (lf 14698569875) (lf 14698569875)) (lf 16712114357) (lf 878296495940796446))) (node (node (node (lf 1155211) (lf 6641584557038233780252) (lf 1155211) (lf 1155211)) (node (lf 1515687) (lf 135804450734160) (lf 1515687) (lf 1515687)) (node (lf 139103322218715) (lf 8781641055673546145818) (lf 139103322218715) (lf 139103322218715)) (lf 9408965512754617893054)) (node (node (lf 87421711769747) (lf 900825489865179176) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916399599773) (lf 999895880608120840) (lf 103916399599773) (lf 103916399599773)) (node (lf 125909316706469) (lf 130855037943876) (lf 125909316706469) (lf 125909316706469)) (lf 3277083)) (node (node (lf 6510092317) (lf 9298276011418640646208) (lf 6510092317) (lf 6510092317)) (node (lf 12027736546106338197510) (lf 140746884644876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1144045712696983726) (lf 9445723865418042146884) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3211615)) (node (node (lf 59926403915789) (lf 9529876494) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232641470535) (lf 8117360104038119899150) (lf 52232641470535) (lf 52232641470535)) (lf 13872528070710259515448) (lf 1135014320024813612)))) (node (node (node (node (lf 1335431) (lf 1116999922857476160) (lf 1335431) (lf 1335431)) (node (lf 105015240155279) (lf 990890334647713818) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711868569) (lf 1062927584633421838) (lf 16711868569) (lf 16711868569)) (lf 68727731888189)) (node (node (lf 7600842271574514024582) (lf 9150395794262824747036) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953526453) (lf 738668406630367240) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195679) (lf 8191147092427720228900) (lf 123710025195679) (lf 123710025195679)) (lf 8657838145)) (node (node (lf 761885) (lf 9297969755648862617644) (lf 761885) (lf 761885)) (node (lf 4228243487) (lf 122052099571720) (lf 4228243487) (lf 4228243487)) (node (lf 1108012517094375590) (lf 130857722298476) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3522871)) (node (node (lf 125905424130211) (lf 9150621013826612281444) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925339) (lf 1062926485121794060) (lf 1925339) (lf 1925339)) (node (lf 1007733) (lf 999920069864292432) (lf 1007733) (lf 1007733)) (lf 3441021))) (node (node (node (lf 4630618117) (lf 1135023667417153620) (lf 4630618117) (lf 4630618117)) (node (lf 11879702697) (lf 1466448) (lf 11879702697) (lf 11879702697)) (node (lf 1794139) (lf 96767358402586) (lf 1794139) (lf 1794139)) (lf 141304224719069)) (node (node (lf 5704491033) (lf 1117002669220626460) (lf 5704491033) (lf 5704491033)) (node (lf 1126003273486450842) (lf 84667764260872) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338141) (lf 1153011673150914596) (lf 6510338141) (lf 6510338141)) (lf 3162371)) (node (node (lf 990895282651873420) (lf 9371909854331165917228) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 96718788228421268288241712) (lf 7231763265011608305676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906726115) (lf 1062946276331094064) (lf 15906726115) (lf 15906726115)) (lf 3293509)) (node (node (lf 11745435815) (lf 12013142024) (lf 11745435815) (lf 11745435815)) (node (lf 16040845519) (lf 7305604285601620901902) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 9445804944504986124382) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 810733704162213916))) (node (node (node (lf 13355835527) (lf 9150287705672744402968) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 107760126132292) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 9445615755937240875034) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138711704186634747966)) (node (node (lf 14429708439) (lf 9371783745845017919518) (lf 14429708439) (lf 14429708439)) (node (lf 35738221912093) (lf 13153894408) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504007331) (lf 107764756545596) (lf 15504007331) (lf 15504007331)) (lf 3162383)) (node (node (lf 999886538786652302) (lf 1035937877538422836) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 7305649320498383061004) (lf 1613893) (lf 1613893)) (node (lf 138554371817644) (lf 8117459212916736180292) (lf 138554371817644) (lf 138554371817644)) (lf 3359063)) (node (node (lf 828759099802173604) (lf 98415686582284) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 64327672045637) (lf 9445471634152094990350) (lf 64327672045637) (lf 64327672045637)) (lf 16443547861) (lf 109964250300446))) (node (node (node (lf 1206980094170578948) (lf 7822176177757792567324) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466535) (lf 140749501890640) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 8781713113267584204826) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841377)) (node (node (lf 8043492070650799079562) (lf 1026930677478359080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 891816085010481160) (lf 139101174472885) (lf 139101174472885)) (node (lf 134705543946405) (lf 122059079008326) (lf 134705543946405) (lf 134705543946405)) (lf 3277089)) (node (node (lf 1297089473536049180) (lf 1035944475950366804) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 7896134315035445444742) (lf 8117414146134136815628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9372022478413690945710) (lf 8781713136357328388164) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3391851)) (node (node (lf 130304007577765) (lf 990890333842407438) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134471) (lf 8707709957593427836942) (lf 14430134471) (lf 14430134471)) (lf 1153058410315284664) (lf 1135014320159031342))))))
set_option maxRecDepth 524288 in
private def p24370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e360800e8d7f1afc0074ddf876201cc6ef4e318be238c2707c5ef1c1d196603d86589c0717c4701410180f6040207ec07b01f9040e03d8102820b01ec082438586b20e121bec35906f9372e03c8dca813f01e404f466f8bde19ba160c25905810afe12c82be8cef17bc33b46718bde19c207fc07b01fd0f661ad83d8811b01dc046436d86ae0db233ac5ef0ce902ee12e80ba84d7095c135451f8be2147a290c5f10a41146e2f8851a8a3b17c428e438386b20e0a1bfc35906fd138e1ae84e286d70d5c1b5437186ae0dc21b7c35706dd062612d8188881717cc2054e6786ae3b422d9c5b31ccd1e9e1ab87a69da71ce43654ed180960fc427f83709d9f0eec1d04ebd88a23af2716c3b91c593b3610d81c89d970d5c1f583709d930f0c3cac2230af11c6e138871b0f2a1c2c10b4ec780ce1b4639686d09d8b07dc6424ec38bb21942760c35707d6012c1b641b98c4a11c20d8c0551c79005e0dc801703613afe0a9828e9d7b113c2df4ea1805602e47484e8b9d160eb41d78da89d3f0484750471f84e21cd438f46f58f321bd237fce9f0dfd3aee15383488ee33a7c3b84eb98b22342a5a7ceb9169e043c5bf4eb98216048c6294eb783ae000275ac6cb0dab1e6436a4eb3834a078a758c35b07413abe1ab804b06dd373612c8dcc8f0b1dc43c2873c9d5b184c3394e6580663992755c667044e15ea74ec2a91d3a03b2754c121021a04945aa4ea7899611c215ec25905793a961e685be8f17075c6f445a38f16168a751c10d024a31aa750c10d16a53a7e3c286ce8dd71db43a8406f8d9601b63cc86ea800301bc000806c9d3b0a141a44e9786ae3a5c2404e9b87e20fa47474e99866a19ca74bc3f107d23a42376c78f0dd91d8e3ca87628577096415d4e9582f61bce37987970df139ce3328e729d27135424247018e5a1c02748c3a11d1f15142a185be9d1b0ce40bf4e8b9d12362c1d98d869d130ea41d38d969d0f02b40624e8580560e82741c66d09653a06332857a9cff183c15d4e7d874239ee1ae85be8e531e643944e7985520d2273bc4bd08e11b7639686dc9c830fac241438d871a0e2c7204e758f0a1bfa3b6c7990ed939ce26984b29ce3113433284d1096539be11680aa9cdb00cc0404e6b8be617bc25b4e698be617bc2564e6784fe16f428e4e6580fe1b4c36a87970f321bcc36580f1000a01a2731c4cd1b6d38f601980688def042c3c180ad1c7919063c286f68c6b18d432085be8aff08a42bf4e6184ba096c0174e5f8cca1aca72ec7570ee60f141c5846e9c7300fc71c4e5b80460054046478380e200ec08d807e896b1de43c144b1896a0e542584e59872e0e7c2574e1b8bde0cbc70d46738bde19ca72bc2f90c1e194272ac2af03cd394e12b82a304d5394603386df8dbe1e5c3644e4f8e721d42726c03f1c970204724c3c51c8f1b7439687569c8b01a4366c78f0d991e063cc87808f4b09e413a815c8f471e943d14e1d9c3a0cfa721c449029e03c2720c0ad01e138fe71b80808e731e6439c4e3d81e238ee6ec86d29c7301fc1b18e378dba1cb43a04e358e8e1e3c3714e338eea1e5c3a747338e661cd43d047138f2a1c4a390c7a50e4138c60e0851e9c5f0a140764e198bda3862716c403095d38ae15680ec9c530f942df48238bda0abc70c481d866615e240cc81d0d361a6440c468b850609d40f346838d061a2a2ffc5ed055e17fa34ec5ed0bfd1a0e341869c8e2f0cbc41146c58d8a1c5a713c5ef0c1219ba712c69b0f8d387e12b82ff053e177413548498be2387a411c07b04b21854160469d90461a7442447938f2a1e4a342c5d90ca509be12b826e8d071a0c34288189c47095c14f826a82c70cd40ae415f82be0a140b14e218bda174c70f82770bfd1e262f685d7054a17fa363c6c70f12168a70fc4d90a3d387639887118f3a1c4270dc6150ce538662e885fe9c2f18242df484180f201dc051426d8bc209b240ec81d0d3e210270ac2590bde18542df426984ae09a2136c25704d90ad618e860504a20ad2709c0791c2301dc053475f8f4a1d7a707c6090ce107260c181c89c1b1cf4377c7850ddd196622980fe84cf095c13346558cb2169c32a4e0b84b2183c15f4e098bb2195c2d4c5b50a050ae612c82b88a17176c32b45058be2070c26f851c86a314142d4850a869b0d4413a834c9c0f0ab40f34e05868e0d04147485388060dfa39dc78f0e751e9e024836e84330864138870b0f2a1c6a1c0c35907011a2e42988410d1620723c3c7a70e1b1e1c38641e984ba036c6e741e383c609dc0f44e03838a136428e4e0186a613a401c83648d87020436b86c30e760d926ffc29f069537f62388dfb8db237e63c287709bef0d4c278804506c937d601b81d500d137ce29e83a09be301141a98365033637be39f87078ef21c1a6f6c4550b7d37ae22c83a08e0b00f4382808180e202026f4c05500d1024e03980929bcf01140e884ef032d3796154834e9bc7168c3b0879d0f151d0e3cb87429bc3039c0be4ddf80b2024a6e9c3350c12374a6eec6d31bb71e5c36f4dd98f2e1bca6ebc6f50f321b82382c1970dae1e3c3824dd5878e0fe26e9c5ef094a1a8c3394dd1877e15f26e7c5f103820a3a6e6c32f0c2a0af26e5c3c3013d37260cf81a9005d371e2f78573038a148248ac5230a5e24526e2c0890281370e14982c5067d) (q (ReplayFast.packedGroup 6 0x3f627fbc5350c3a157a7fac3971fe7396425683350ce13fc62268fc89fdf0e7c2ae4fed88a6120a7f5c0351e993fa61f283ed1e6d3f9e7f28e4719d13f960198fe3824601fa7f0cfd307893f7e22981029db70efc76d4fdd9daa1b22007c00f0dad3f6e0a1872c9fb31d441e243f18a8214fc1f883e90b7d3f5e0a28fd5875632141e24fc18dce1d5a642c74f1bb6214a620cce115ba338c1c48fc100aa321401b8f550d92376c3a183af188133a626483c4988301540248357199a33a42c78ce7040a14f4046810701422f8c1c68f63188237ac6724fd38da21d5a642c38919c633346428f9919d23d5c2c78ce69f7f3efc1bb4fc7874a3f1a7e8c0551d7f00cc75f4fc19f822d9a7e2c64309013f0656e8ce31f821b5c67083a51f893f3e3ae81049f973bc42ae4f39874a00cc79c8fca9f9b391c03f4fc580aa1b343a38fc49f97015436587451f893f261e084ae9f8f015403f86d30dae1d0c3668fc586ee14ac0d84fc3888a0e427e0c78316cd3efe2938de89d230d647484def9bde0d927dec45902c93eee29e857a8e7f0d9439f87410e0e1b440cb800700d13ee636880689f6f13642df4fb588ae11547cd4fb380b20ec40484fb18e7238027d7c40506fd3eb624a83f506fd3a461dd8e909eb3040c7ac80fe9f570f8478487851dd53ea626e83849f4f100c28e83849f471cf43a086ef0da2031e7d180c69f4b121424185db0c1616fa7d1c00500cd3e862268403099e0e142b784ac9f3f02b47b8432f8c2a0cbc3384ed380a2010c7a68ed31e13010c78446ff8dfe05f27b6c14d097e3db27cec45d08b63e6e27984f90b7d3e6602a80351e9a3e5e3648743075d3e567758f631f271b9c3b9438d806a01447a686cb0d921bd46ed838c9f2305144294f8f87d60e1c1b64f8d899e12027c5c4e50e0939f622684cf090612141f683e50c6e3cdc73e4f898bb2140a7c3cf3b01093e1637887729f070894113828e9f0305640ad828e9dd712fc7754f7f8742040c30b82ba9efb1b2c36a8dc2881310241ec4f7b8dae1b347aa4f7983fe02aa0d1c1a3005d3dde0a384490ded3dd60738dc30dae1b347b9c1d500013dc60a3844901e13c6e26a84809d7f046c78d8f4c80b7016c02e828e8ed3055475f471f9e6e0e82221c71f0ed20fe42fb844308dd1bce379817c9da311140a28ed101e13dbe7478dea9e930d647a44f6d9ec63dae0be8f699cea1b927b3c063051d3d8e1da8f62871b05141c680909ecb02b40634f63829a02427b0c32d05753d7e1fe83d89ebb01641d88145021637760488ddd00fd3d6e29e8deb80f637aa7acc32d0eb93d5e27e8f189eab07546f44f5380a2019a7a8c03f09d23d3e79d807e9e9b039c0334f4b8416011c0464f498a7a3b3a7a3ce3707953d160f780809e870ed40a780949e8300fc0f78f3f89de3cf60408f3b9c6e0d9279cc6d501013cde2a0853f0b7d3cd62f0826e9e6706bc0d984fb04d53cc61bb82150a1a15e244fc0c1113d3cbe75e85bf0a820e82796c4e506c93cae1ab83a09e530ffc1ec4f13876a3c4a793c02903653abe27e8eae9c6b0ddc71a8dde9e4b39b475a8e3c9e47001c3824f21806607547718ed31c793c7e22d85be9e3b156c758c6490c6e3af475885be9d8f3b1c3a44f1b9d6a01fa78cc53d03fe157278bc12907c21dfa78ac6cd00cd3c4e0a780909d97012c27e8eca9e230dbc1b683a109e613e41e784570b7d3c3e1f080c69e1b18f42df4f0b8c86156a784c3e106c53c1e30e855a9e0b1b4c0424f03809613f41b84f019dde0daa77fc6bd0d76182433b4efd865e185433b4efb89b214726eac6a10ca50ebe1d78dd49df30e5c2ae4ef78c3a11ca77ac53d0ab93bce0eb80691da60d8a778c5410a7e3bbe1f383ef0b7d3bb622280f49dd711042374ee98dba01fa773c6d300fd3b963a187369dc713bc1b2418f831e0d92770c7450daa01fa76fc5db0ca53b761c387a69db719942564ed9815a3b5e08a80f09dab376c0484ed18c821b940484eab815a03c2745c0491d9537ae1df8dea9d130854049419d8bbe140a065c041033a032c2728e8387b60dc273fc40306f939c676983649c8714bc03444f7888a03ca1fbc12901050e3e1c7847087bb13dc27f85be87970f841b340af87ba0fdc05783ca9c73174c26c85029bab14441bb4dc3806601fa429c05101211e761dd837e8f3701440494799877a017c04f47978c2a0cbc15d478f829e1dd43c6c00501211dfe0388e388def01d437b46c3807e1b0a3bec3c31d551de61df8e828eeb01d4721465f8772214a1b1c35306c50d9e1a9836686c30d4c1b0436586a60d921fcc5eb07f117de2f58dd48bcb17942fb43fb8bd60fea2f3c5e70cbd03be03a80ee81eb01d407a40f380ea03ca1bbc35506ed03c603a80f0812b01cc04a4265849e0992048c07301210dd61aa83748ecf0c5c6e1407f80e201fa041c0710105021603880848ebb096473f47359d160e94744472d877e39c2393c7350e4d1bc639686f08dcf1cb437345cf8f32173a1c8c79907211c0e3cc87028eb31df43b3474d8efa1d722d1c79d0b4514ee3ce853a8e971e743cd47238f3a1c8a395c7790e55003e3c7800e8e8f1e3c3a347198f2e1c6235fc7970d7d1c763cb87748b9f1e342e7453b8efe14ea1e5c75907950e463a683908e331d2c1c842718e3a09c2360c71904e1) (ReplayFast.packedGroup 6 0x1ae035806f0189086618c82189f2f01547cb8de89fb31b5480a4dfb9bf6020a7dfc4fb09ea16fa7d6c14d11193dee1e1805f0a2a0e02742c0390ea21d3c3a987390e861b347df8364856f01ec22e82b71d09356e1d88d5a9ecf13ec27a8ebc9e6314f48018ead07413ba602c8ddb0e863cc40494ed7888a3b5a767c125097e11040dc4e7182420212724c03906c5369e220871d1bb612fc7b1814d009e3eb26adc7431bb6016480e809107ea40c26abc0511e41354e02a837688db0d8c3c2846c9a4b048c5ffc4711dd21dca5c0c0b907b1197e1ac83870cbd2c6671d807e9607017c54bc3590cbd255e1a1824a918f19142b148b3889a3fe22fbc0d30bed0a6614c85e4911701847b344af82623fb21bace2b05e30a240f340e3a07619242ed85d90c9a038c2cb82f11ad600d4445889f06d6355c65d8b9f070e07cc0938d891ef60212178cb2116062c341b8889f06d60e1c0188a971632049c03f83a51fb1038e178903b0c92176c32685d106ea2c8458180e307160e9c1d583a9074a2cbc5578b3516320284111805f152e372c0a181570dee2b12071c0431fb239c454b80a1155e133419d811d078a1d3c3ab87430e0206040bf80e3029a10dc59783f50806407458c43759702231c178903b0c920cec08e80e712ae06040bd84c502860dd4257805100aa369c5ff8ff1183d12be1d18ebf1a4a0ec46d38bff089a12ba1bac5d10bb6192417888c717020474073903b0676255c0c085dd0bb218fc3268375086e38bc459495780861bec37e86d50d9a39c47f580511a4922ce2198437023a0cec1af84c50d32255c459826308f6369c65d8d53002e022409b80a302ae3fc26a9c2ad071203b41dc80d7095d0dd6073811d0676010c1ba8d251ce23afc36c80551cea06042628bfe9a4b2e7c0508c1e86eb0fd402180511e9a1b246ed87431ec60dd45ffcd890806369a5c0c5972075231e81d86490c9a165c6ab48c5899a13146d348af889a0ee425648a3822e1e3a44fc04906e121ae02883ab10d33f84033486189de3d3a42fc327055121763aa83c488330c9c0b0827906950bc62ed85dd083240ec32485d90c7e19342e882f08e53392403f453186b23b3a178c47d0c3a0bc44458371002200c402480a3015614c408d811d170114c642e853110be227c462453189721ca4298485d9aae2c8465d80e710b3098c42c47298ea21d5c36a870100fe2e0454b833b0dbf039c0c0453189720f1434d8681074614c436f8dd3013e088c10f8e0e8dbf218406088c68a63226445182411ba6027a178c6df09720bc442e885f0e522c0c2678ce31ab60e9c1e287530d9a14c4000472990ba0cec42d834d049214c442b42f18972039c5818b0d0676133c5908b2f074e0f143a888690e5207ac82c88af05e121a63a887570daa1bd4380900f1f3e05fc54b8ac50286023400a86588dbf354c25c811b023a2e0458180e719c61b7c434834d01422ffc02883ab1fc2413236fc33d02d234940508bff00a20eac42986df209921a643480c310d5354e08e8d52883311f481d86490bb6176431f864d0ba2417420c8d53067610b482f811d1159106621684189e2b042c80744198ba219342ec86492076038c25c84cf08323c5419d8ce31606356c47f83a703960f147e980009e2b038c2cb8d57164200e483290611e2a1bf2831c05f20c54196027805100aa307c6c49063877a0dfa830c11d0301417e1a6824911fd0aa6154834aa0bb10b41b54e859d0a040a82dc38706d538be1548e2f06954166123834c9ec3040c7b080fea0af1b5c39d9055808a3b8a829c3b1203922be06088aea0a30eac1e2504f829e214a81dc6490c7e3482738c12700fd2f6e0f98084925b24b45e884e917b524b627784eb1815249e09a808c911f0f74445c04b06e10b7e16f82e505a6252a16dc2db1246222c162888e92470b6c16482cf1231240e0fc8926920340ec48185291201245e0ff9006911b01447ee806885b7223448b82db1245249e0f98c90923f39c4496891f058a249a738ce7112460b4448c4e7185960b7448b40d9807239c482640d581b20354017504d8072019a825c03f010141261d580929ca30eac0288e5101251e3e6ec8ddb076a1e3a320c6410ea9411e27483649e9f00fc7a7504581ba00ba821c5150709261e4c3852f11f9410644e88a705a2232a81fc39f0ab540f636287a0a07714cc29589969c7f00fc71f8362a0730e7c1ca90378be217bc2ba503580a201a2819c06107013bce01c8ef28d870d4c3614f439e861dd66eb877491ff23fc2978533132523fe481852d11fd3b560288ed50da540c60a184aea05f046422280f0a05b04a480a8dfb08dd40ae67487510e723c22814c441074e0e42813c41106fd409636b86d50e761d441b183c507b612e4244502380b20dda810c44d08063b6a1c6c1090719407e01f8fe2a03b01641ba4ed9888a3b6280dc78508e540661b190178f0a11ba80ac03b1fc5404e02a8374a0230464807c03f00fd0be6008801d08a604c40818659011a121419682f90eb940360e2851c83c306fc0f0500b88b20402305c60b0c1a0e82190c3210bcd402617e834aa00f14f42af50058c1219ca73bc4411ced400e2269001877e0e827ffc03d03ee02026e8c6651ba13ff60fe808c9f9b048c7e68ce89ff70cd433b4ff989aa3f127ecc6d5099a))) (q (ReplayFast.packedGroup 6 0x93c71f83db0daa1d4439588f100f2094407a861d0c6e19242ab82ef049a041c1e284b9090503d600781eb007e020436d8707060e289c85086d50ea203d471f424d849a0e8c1d283a106b2268c73d40f587b6120425c80f4860f07fc51940f589ca0f141d4855b0a7a293a077c8f10c9e003c0f5803f01021b4c6ec825504a2093c51e89f7141a042c07780f507161b543a89025078a0c1c17b830102e2252a4fbd095129b0f6c71f48f191e20bb4478800f0412166c7a28a2c91e32534519800f03d600fc0408a4306a601c412982550da61afc02786d50ea227dc4788a3c93ef0f040ab823b013d253e22e8f1e929b28347768a4291e3423c524400f801e219e03e80aa83370e7c2b0400f8336003c4fb40ef84aa094401f810b163203ba1a1c3970ac107a62d385b50a0d003e007907883cb139408d8f4e801f003c111853d1d9207946e5879900ba212478c41e58a7a0f0c111857b206e003c03c822d049a094419a81e503d2092c1a184e509f613d47a78a5902423af48038f49074231043ae880c8687158c00b86a5143907a629e83c3044615ec19a80971d9201e41268251049e07746e781e902a60ae478c81a7100237220f2c53d0786088c2bd8335206e3b24007906b03ca092c1a1904f2166245a0f2c53d20d60f0c111857b066a025c0a190371d92003c03c824d03ba373c0f4904f02a642cc50b856306b23722007d0791bde0d4c038853d1d92282c0f28dcb003a013c02e805f001e2124083810b02423fbc07f8a1083cb282c29e83c31bde15ec7648251049e0d7c19a81e50aba136428385a70ba6178415d894f0a6623c20f2c2490382079415082ad200e0cd4128824f0eba374c4a5886702f22532505cdef06a601c45058dcb009e046c0074a0b8a7a41ac1e18def0af640dc76483351416092c1a1904f216b42cc803504f828609340ab8159209e285a505c53d078637bc2bd83351d9209240e081e504f20a84505816121660c3e18780f9062942ce3229004941714f40ab8a0a9bdf088c83c4a1d8136092c50cc29f20e5285e12a8251007e42cc03f86d30daa37643a880ef143a28647e38a169417072c2ae84e514152966090812314b1282e6f78a0b02163d3a6f7c03f1bdd42ce091810b143937be129824f1bde0662858c5d90a0d42be1b28e4f9c9e423a855c19b13ed3eb630e85629da3043c7684923876a3eb216fc2df12453f1e1d28ce89f4f00cc7e34fa187723e9a2e3c3b91f4102be1aa80ae8327171c0c94e71806639c2762c1f91d89402614f900883c30abc0f04f1786a63c5a1e5c0430795408e1d89022a0870eec8214f5f88aa3d7a83bc2ff20ed4046024836c9bcf0e5c2af419b833600fc855901103d6082404086db0e0e094c5198de7144d40460cd90110c9e42bc2af50aba02242ac857c53d20f142ae0cd90a78c9e080c2af5079a15e293a7a2c4ef007e3d120cdc19b05db28dc01f82ec8337066c5194a3984d6005a176c1f101021b6c39582ec833700fc51c81eb03fe41e451b87070336289a71dc4530a6128e68088e3b049a42ac8538a39215e293c29e83bb122e3bd481b864909ea3af47a4807b141942be2c38a3ca15b393c1b250a7946e429c51350ab946e0d4c0398059024e003a853c4ef007e07cc85380809c770954128810b028a403c71d80eea023404452150a98c9e42527a2cf4503de429e36d8707214112562208494a14b15b424c4e339c661262176c1f105d9066e01f8253049e13bc0f9819aa14717842805011947a048c80786d521453bb608c90111c763bb2851c7511f713bb612a82511dd9003e12a8253007e003c807481d903a15d27a3c03f1e8e4052850c253049e00f40cd477f86a61dfa37ec6ed0df9427e024808ca13b039c062509b84a6093c01e819485db0944127812105d942662288f9a85db0ce4176504d80aa413284bc3a51aa53e362268f8ca12b114c09984869f57047c7d547738ee61b7480a4f5182363d42320d07d0c823972849c3b90741424623b83a0a11f0e9c25d83c4a0fb0e9c83e508d888211c273dc35b1cf53e7e0288fea9cbb04247cf46f184161582063c4c900720f84073811f1cba1b4437880c6a117039c7b2c1091ec9422602a8feaa10f001c0cb508580be197a841c35508820eb438c5081894a19ca42ec46f074e37e442e4da7876a369a642c3ab190a33a283fc7410da23ada83ec4c307893ee61d58ce89d533ee43a0457d87720efc28d45778afa0e5c2bb462b8c0a18aa2a6c5c70c0a15343144b4f9d522d3a83dc48f0bed064e173819304c941e636d8080a0ef0a7c134c5dd04d117160fb8c8a8533171414c506d88fa195276ac07b20d91e8e1d58ed51b85179e3d185e69efb00cc0288f7d00d141d62728f4ea0e70c9c1a542a5854a09aa774c2a50bae09a2712c3b11dd11f4671287d0a0e319cc2ba506f8c8a157a836c32b057141ae327855e8ef7174c2ff46e78dce1dea834c3010699419e09a8206a0cb04c40465061807a3d1282fc64d0b7d417602f802ea09f14641475031876a413a103c047040d40762df8e8f06ba400a103c20701193fc608f8de09fc30a240ef42678546099a73fc3b91cfd22be20188ae9fbb01641d746eb8dd611c202bc05702920242729c5d71ca5019e7ee80668a0b0ac470c401f803e14141c04f55806e3d5218cc4d90a35) (q (ReplayFast.packedGroup 6 0x3e86226807900be16f413f8f491f4129b602f85bd04fe3e844a5859714d945b67a889e4a2bb028451a49d7946a45740508a0f136209fc13e82730502275c723c10b1c8e370a4e6c9cd229226ea8aec9b1146a457452283a704fe09f413982811fce02844eb49e993b627a48a4909713da14348b5c223078614f42bc515d84b20974229915d020a041c098814309860e9c39489a501ce05f473a875520f91ca601d8728a2d31e0c723ce4720f9459e098915ca2cb050c8b1c459020918ae2e5862aa2c30834046515f815a3b428aec4530499094609a864f041a09422abc10b0aad1bfe37f8000a2b7017c1de8a3303b607748ad45579bb2155c0068f70a2b73e0489b515984761e6271bce370909137626e851ca2af163c5b68f5119dd45561ff9122a2a71da4147821f013d45467028efea29f0e54243514d8a820b028a5c3470d79448e05c9122a293161c7cc8ae2a28f055c04f51458daa046c8074ff3872e133c1fe8ff286cf0d9c36b4fc988b2055c7e4514381723d7a8a0c61d08e927de32189f6a27f135432189f71fd2156a89ec4e513ed44ee1f584d50c863fe44fb9099889e426289cc6430ac544de11f809ea25f051c72e8449225d44d67c68f5f0c7544ce7878b9a9f2f00dc0ea8f969dcb3b94183513181021b5c3668f549be337dc39e86ef09e207d46f84bdb822e151e01e8bda8a07136c2a385a70a05337e020811d04c603124ecccdf03e6321a4ebc9d913ae0a3a858c35d073a157c858855ca25f1bd43bb849886cf1cec1b3512d8b2e2ed2895c55f0ac614fc283510d82464432894c5f3086d11ee23d8560a1ff00fc39c911aa0bf43fc7e34eab8c9e3aaa31dc63b20bd03be26480ee9d8b132c6cf49039d8a240a55cc12702222ae2721c6e10dc61ce43668e4306c9449e297887ca24b3ef408149039206339a891c3e507b1448603e80a2a23f165c675511d889a38b276bc1dd03b60a3a3c6c1450f1a3b5a88dc36509ca158a521ca4319c5226e131889aa2330e941e24add95ba07cc565510f8ac628dc8878484a22f0b7444d4a17942e2c9c2608b2c9cef188c73b5115899a3932463c203118d444e1cf8486a2230ed4033510f820e41d2886c10b18e93eb67d682eca21705ac0ba8066a213193c2b0490f921e1a2447c5107829a3eca86ac50d21a94416194857aa20704846715101843a088414750ff9c8e407a86ec25721b9072e0e58000a1fb191c09b4ecd80be076c28c8ecca1f7134c76d50eb81021b543a886d31bb60eac87590f990a605bc82843af807e046c07387831e9e1b5c27286cd0dda00040e583aea1ef0d1412550f587561d443a787530daa376c3668dc310a6059c7a950f381ae03b2878c45f074143be0fd824a80cf014403350ed8bde15da875ce6d1d6a3d4a79ec4e51e7943a62f685ef0d75439e4458a96a1cb253c082508d82323df2753c2210cce15da74cc3590a6215ec80184511d3138a61f68e288c4318847534a27807e120424283db020e289a755c4530266121272ac4bf2119112e2258eaa947b06fc72a425f88b228f20e5c1cb04be005a823c03f208d0bd619182f50eb9438e0eb8f96a1c31da43cc4b1982162c648704539867a0602223c539088e1c62870c10b1ee1437e0ab8136a1bb0a7c14750db8b0e35322abc3b30aad43667848785209d43361fa81430929413e22283e1209d41fe70f81b49f4743347d14df18072039c131811d20fe37c2743c10d01ce098c7434fa39f46334a7d8cfb10d9541fe00580c49d2b051c74a8e5c9f472b8c83f8d0a9e1f00e40738f0907c2047c7d14e0d9e1238347874675865219d286bc0e71ee5435610a8576a03b18cc31f901ca1a7015407380d8a19b163c86650d18b362b6a15fc617057d433e0a38449093143362cd8cd8a1971204864c4110d65431e28c8384a0ff039c83f8e00a17f42fc36550c587fa3b6a2e3c3590b8d3ade0738eb6a187017c860c403070942fe39c90548c3719a430d45c78b8e400a85ec58f16e5350e2648d42a177196c35a50b981ae0a3a85bc029035d42ae02188f0a143089c3cc46b7a1421e6419383350d6d428619983250d6d28ce1de8a329e1f043c01c80e7015a3c3a755c1091d5541e6222904f821e11ba80bc01d0262025c32c415b844e056c6e54f45867a13140bf41c98ed2026c0e44f27899e113409a84829e3f02d40824eed8262114c2434e85823e0f847754e6388a6040271bc40d090d37be26a8dd28aaf01d42ab464d9ba6120c3268ebc9ba7121424483ed1d792b9e19d817e834706b40d14a59802a3c9a527cae71cba2ad2524c24d020602e479b4a4383e6322a51ec1571b9600740824a37873e157a519c5f10be6017c1c24a2d87c2405c7844a27810a38dc1b14a1d87520e9c6da4a178976131c5994a118406283632785628957129425584369417048c77549f78ab60e7c24049a380aa3a124a5c3c1044614f474048f1a15a41f2395cabf1cba2c7a2abc4490e310ebe0738feb000a0312183c055075d0bbe222844118d90bb6238838b0789094612b82590625093612e8259020503be2618e62801f42ac07782ed001d03d626083c4801f003c0f5803f01021b6c39580ef04a2093c51b8a3d01ea187409082ee81eb003c51b80f5073e07ac01f80810db61c1c1838a27214213942ad40f5801e07ac01f80810db6) (ReplayFast.packedGroup 6 0x3ef249ec4591c59236e094872891af0e9c394486980aa21a2455ce8f094122866ad8897873e3892399c3db1ec9151e82b85468c5f0fb47c64227844e372a316d0bf2069153634a82cb067e1ccc2a6459f8c5a167c31742eb8d42389a169c2d3059a0b9c17288aa85a70b4c44b82eb12a10b4e16a82d31141124e4ac89550926236a46ac8d5127a235c249894091ab24fc46a848d11b124fe2478491127d3ff616382e105b225427ded07d1f823d8a7d6c35709e63cba379c1470de5093603d824c923b012c48e462b85a218aa4f6c1ef13d93e961ab90b09c7701ec71d40af888202ba0c2c4f503093e8622791229eff116c8aa4f7580f63dfa732c0751cc901ae01a806a9edb0e7c7d24f438c220e82788c0e714993b4605681151e853a6e22c81570a7138d602c8665077e15ec2ba82150a1a38d2379ce5d0986042407386f29d2707ac2a54e73a046148c1b2478d8ea21e343a74e6186ca1e142384dfd8a56425a0c2c18513b714544ed4dd78992048c7d6418f80721b3439d818f20693746264886a950f00cc8754869874a21a2541c20b0ab908a640e822894db15d440e8eac94d310348314a65867a33aa1fbc1291bfa0fda4d0c69b134125de34086890cfa25da115c3310455268634a89a086cf00fc1b38084949b047c7b64a4b829e3b646eb8fb2948b04c4102909e9477190c7494a3589ca227a518c33b030128a644f909f0ab2121a511cf9b0f4d287e51b8484942b13647774a1386ae004400d8f10941f05048054a0788b201ec1ac909294030834493478d8dea376c3c649ff87e23caa4fdc4d1089a3b6c33283fd203a432a4fcc65f00223e3a259c157096527d622a8457073e0efc33290070aba15d431e8fb693d33a6c25049e5841a278e3229006933b04646e148a58f4218a226fc0330109081e09782068387070c26f851e8aa305147d944b581061b6c36c84b51bf20e3e1c7855085bf379c2bd42db85b60b7c4528897058e2262452c2d9059a229244ec9e3113925c64f289e912e21a244ce49ed83e633324f4c6870d3e25e24f2c69b0d321a044ba49e3859a0b9445349db8a7e138a4ebc427204d12861ab9002893b128424e83a0939b190c80349c9823201fa4e2c3a51fcd14e61df8e7287ab132c29c40dd87aa037405d49c3808e3ff24ddc04d14b926e602f83bd070103c637a80f084af09fc13981e704ad26de0ea903493630eac3cd425ba15a0f1212bc25b04ae011c10581ae935f01e412d825d06b241724d5c53d2005247613f8273123a26ac0ff81e69357096c12b84fd03690a0613f827304b60a024d3c0510ee3024c37186cd1be91cb60288df48a9700fc7a78081020e40921d7c4c9008640ac1f0838b203109661d2902a849b096412e80fd049a025c1cd8e608503095c0f381ae809b166c026410f8092082c48e404d946a0134140810f13f109f603b835700923982087c54b1bb6043c39683ab04fa270c028877110a509f639680a3021e09f42a580770756096c12e89a7025e26ac027805900a226ec4e489b706b200bc0248047011626e41d789ae9357376c12c825d01223d8c0a1810508b2292a4d3c72d135622d602885bd1f7109f613e8a1f135622d40638a14916b287c51185b90b5a096412b909f0402091c32b8a130c4a049445588a1058a22d22a5c10f0d921d3c7dc8f9f1385043e051872d22ce283a006c3ab028a214c370876d00a201cc264810f088a3b44238800d0a960e42396c38d13610a06396804d014509f613e828104b2097407e8fbd049926960768436923b096c12b84fd036d1cb651a804d0e5a26c44fc838d141e459c0638a448ee33d8c0a189cc8e5b1dc44fd89b90756014448e872d10a5247612c825d028605140a68a1522c629923b8c20500ee0d5c024909f1cc2041c027891d07160eac1d483a7134e281c5008f570a7a27d4801900713fe18746fa84c90ee211c248ec04900ee0d5c730804f040a427c12c825d123a269c4d289ab0262270c7dc874f1bb63d8c0489165138926964d3827f0502012403b83571cc2019402781450122376c3a78fb91f1e270a48ec27f0502012403b83571cc20194027891d134a3e3c4ff49a599d216f62de8752923b012403b83571cc2013c102909f123a214c7c88f630286269436687531f7227340988a0e939b096412e8a1f22c62a0a4d2c04900ee0d5c730804f1fd52476024807706ae3984027872d8dc616f63668fea8b2701247c743af8a9216f42d682570316098c0fa84f10a122472026ca3513ae457402683af00be164c32f89c48b270ebc02f865f06ae01e412d825d075e017c017804b13ca28c408d8f74875f0d5c03c825b04ba0ebc2c989db0f06039c75f86d7009e1b340178001009607545144593875e452402a8fd113ca27b47f582230d921d0c4f490970b2614346e889f0875f27144d289cd1376046c1d287290972133426489d113861cb41f5844d1c82055c87e8f8c809b45744eb8a35009a278c1d789b093c728ec4ed43af80aa3f447f586c90e86163c4f4404d9f420d6403c825b04ba017c017804d150e29a41d789e3018e26921d7ca6906b201e412d825d00be00bc0268f51149a07fc1d78f17138529a6536858f14d13e861ac807904b6097402f802f009a2a1c7d0858f14992a1e4e28a6513ca45b41d781ff150d28ee4d88fd11475)))) (q (q (ReplayFast.packedGroup 6 0x636356916281870aac4cd80c3052a241c12483748187260c06188c30326098c0c58243055a241c118818d060224ea118c2311999090e1248247120e063449d4193885e263c349898308ca173412182650d8a1e84127862b12ca153c19182f3032624ea127c59f207a0992121c2c305ce0b4449d89650646064e1238e78832311942cf40cf8bae2584067886f0baa03044c140cf885e263c0c888e3019e05c44b740cf8baa260c2eb89610322238c2e8899b0bf210bc4c7841f130a033c06188c320f61d8439187110eb2123c25885eb049e174c4ca85cb128e0c7c130819304e224ec0dd8243120d0986130834519c906462fc85fb0ba626542eb89610baa260c2e8899b056206444b78327069e112414a919a8893064c061893b0892230a0c8c5d513060ac406b85d11336175c4b085d3132a0a4c82281911c56241a158c0d7083e26141e385d1133610bc4c784650bf6174c4ca85d712c217042d685ed0e1e1c5436287210e9a1e8406183e311860ac427489472326374c4cc8527120d0ac62fc85d712c217444cd8327065a25bc4b282b10c5513a62fc85d3132a175c4b085d1133618144b782dd056213a42cf460590be0b0c1a2c2f30689033e06780d310de107c4c245cb864a0aac8b185d30b96241c11e834e8b9714bc4ca42b1856210bc70c898f0d2e266a14cc2990c550d1615a896484630aac1a483250462251a0f0c3450cf20b0c356899b0b96229449d854f0e4e46744a388c305e6259430286290f3e1c4c132818b031a078448348a58602467446147278b960b0c2a7919d11860bcc4b282b50c0a1c9c452519d817a030c437842913050bee14f82fb0691466e1248906a3331134242519787d612228cac88b0709016e02d809e8f27169c8b142998f3e1e4c14c51938be2071414751918aea07142bd518f89fa1572852c8fd0a562622814c6651db6106c35d46e7807a07cc04045678386147c1ae802e812b11041d580730992429481485690ace02543738498a31b190c0ff913f0abe28dc27d8f3707ca3fe286ccc3b21b2330a8c5c507068542e62c48c68a13314f41e190371cf63af46f94dd3837e42e2326cdd30c9a0f9431d437d8be617c41be419ba132066a8c4c27904ea0592546c64f1519461e7da8940a30b116c7df4ebb9d76157a8c1c3890fe14606318863d1cf53aee31c864b1cf51cfe01c873e83bf077c75d517f8bba09aa8bec12f0402427a730c55f0aba18742728e609e7b00fc327906b0ab607ac79e517b83fe092a499c93312ba0b644b44fc1875602447e08fb89fef1db41c88ff708e145e6102808c9bfb00e402a8dfd00d1217625d844110b945de6fc8755211d45d61e18e8f0f29225e1df8737112e45ca224c301069503c6818814f089202b407886e0a2e71cdc39d8d5b0ea612e488c477f87a63efa268c4d10efd063e028818f0dc641228b8c0630a320e028b7cdf308a2113c7cd8e8aa2db139478551658a7a429a898c03d22613a061df8e80a2c70aac34e515d86523ab285cc331217141162e582dd04c9286617e8a18854b175c15240e181c24112834c2fd1ca5090e12190688cdf19bc713855e943f083409a864f143d455630e8bfea257110425d8bfe906314a4418497b92ee26844bd50dfa1be027a892c4bf0929448e75a81b0a223013451f50fd842a412238fc4f90e3d2d7602880d8933f042c63c48bf917e14cc43e48d186b60d5c24283f2919323444cf88c891a31a6434988d096ab44ac1a84a8da22641aa4c9c08f015126461928241069d21d62998874921b0db4283490b865219ca454c3290d520d3a16fc53d05bd224e08d811f02122d52440c6131bd921fe6b88129171111ae1dc838888d33e8c697446788ce11ac234846510fd119e485890d08ce2222235c46b11010f4606e80bb07a210ca08aca8d03aa2d72088c11502222ea23e5c7cb0f9a00ba443c8a911a20b544494883910614b444348cd8a5e2332465c8a721fa232a484c993132111ae484846b121943f616a8890a18f018c1dd90c6933f1a344cf50f5830606ca878ce9f19c543762f685ef0d65267e46886991195233e15180ec910b233c29985291109233e443852b119d265e2f7832921b9264e291852d132d244e272852d122526464c985291321245689280fc92271fa4297884c9223244448a8913133d43ae26986b29fc3157c28044b583f2189425a422b837e026c11542ad855a3f8471550cb9ab61b2285fc03321e942c62a283a0a14b053422083ab09921b843bb90a501293e5608f8f94a15b129c2ba41c786fa0dfc26c81c70b7e3bec22e85450a61424e0ab8798a0bb190c675502b829a444279dc0391e7639b2813c53d0262114c1028e5b1eb2157a812c3ab0e6e1cec6ed87430ea63ecc829848f078919be308866e8eff113432188b3090a0f6c083877e94270ee432f83871426018c26e8e7ea03b0f848164df380f20f0c6f941638c861222030c06102c5406623e83050ca9402e8058c9d03ae2b52805c1d103aa2bd23c0cc7b029a2f122d4c5a70b5116ee2dd85b508bd0e3e3b68781071d138601681890b7616d427090f0922714ac48949118a6614a4296891083bf0a0c13a81de9dc3053c446471f86ae3ed438f478d87561e347dc46eb89921bac7dc49559f663f0488c495180663b8481149418a7a0efc795493f80b2) (q (ReplayFast.packedGroup 6 0x22f4295887c8867191435583cc883f041c5a7845b1eb10f360a088bf02eb04740ba41c5838a02fc25c8243008e00c427e861d079a2e145cd8b9d07c2110423643cd838a02fc25c8243006213f430e83cd05d7359c1758d68879b107c0e283cc883f13947a342b1a32221242ba41c5817e090c26b8559035202fc023804d0d5e1aac48081c5049602aa0e2c4f5201a0714158884886eb10cc6be42eb88823492132c3e1088212ec23640bf84ca13f4026841f05d602fc02380310c3a13941ba847706ca1cec3a9908f1e8e2a521bac265009a107c15882eb017e090c0d68047006213f42ac848306ea2e245c1844109760e9c847835510d220ac4ae8751017a3fda1bac375096312ec1d388da86eb21fc1ba43278be20c9a158c0130aa614c481c82b08907013401884e506ca1cdc3a0873b0e861b443a9908f1bfa3d1c175804713ce0ac45ca42eb8462154c23582ea883f099405f80470062004427e861d09ca107c2c3848306ca1cdc3a0873b0e861b443a9908f1e8e2eb454b8dfd172d120e5c689c50252358c8958a971af511de5478b0b086704a4895441f84ca02fc02384fd09ca161c54c8f47161d02fe1328243008e13f427280bf0b2e161c6ba8ba71b763d3c32283a3824e356211bc587165502fe132804d048608c40d681a9008e00c427a84fd0316154c2ac85d909ca02fc28685f108d60ac428f9191078633c41b287370e821d0c36e8433212e2e4c08d8dc2817f187448085750aee17d40c683a3077e0eec1e18215214a08dc20f8b871612357c6038e511f4e1e6c05e80bf0b9e1b8220fc3650e6e1d046ed87430da2107c219caab162a4094593441f9bfa1e6c60842b18026154c15885310c1a3efa132c265079b090c68342eb877e15d2149cee506c9099612180470032004c27e85530bb20bac1f983cf079a0e8413282931ad22e1458383b907820efc0948d5d180a35b428889508527139420f83bf0525107e27283cb0e6e1d0c051906307822c7c6d483071b0d0a4e7a38b9c84cb154c2ec84fd05d608c40d681a9008e00c42ac84e508820f6c30e8265097a0a4c3228ce302560a545c2877308e50a5680d83ca852735bc5d183cb0252406a132c8fd12ba263c299898b085206344368969126602f43448ce31cc219146b74237846e14ac49b895f133225ac11a829504c908de47688f311ee08dc483829304cb1a7c16c831b1c3a0992175c231035a06a42ac82eb07c2444447d897d1306107c295868712fe10cc71086450d5a11dc67144338bda011c27284351f7e18c47a38ba285d7090c0d4804709fa17645c2812908660baa21ac011002a0ffc1ec839506fd10ce219818d028222fa219c645060a458c45f42eb89fa2c1c0238b8514c2297400c80130aa60bac67186450c723efc24184350a0a10ca175c4fd160e298452e8243035a011c00c8013002a154c2ac893305d63efc31884cb1add0bae1618b8509060f6422d813f05d5120e1fa83d307fe0e846ae83a320263f643a244779262256c16c896688d717c400c801309ea154c2be83a10c16112622a8fbe883f23ec2998980882f38a47af424384860d1214bc47708fa3d62121c2970032004c2a9824307424244888847909ea17641388ebd0bda10ca121c2970c6e06a427a83c3077a0c6488882431c520c9e2f6890084870f0c1de831909fa0a5c1e083950c6e190c0d48047002a24042f68e191f7e09dc1ec84170906090c0838327083e2e8c2c38bb4883f107c2cb8b9c883f16142608ba0864f41d41ba8327162235947d38d6e86eb35a45858fa71ac10c9e2c284c11ad90a5e00c8013002a13d427e85530bb2444414b834505be0e848488326868b011c051432784e23af423c828d04f62692175ce0b05b50b7e1de8388852f18dc27a85d90bda109c7df8ebd08360f62118d111052e18242f781ad0352011c00c80310026004427a84fd0aa615642ec84e51f7e0b7c11882eb087e116c1938ead22ba0cd4199822703521564125804701490c9e30e86450c861a9409f8b4f1b9a0b6c67282fd1aa22df425f8bfe85fb2d3c7a78b6685d714c41c442318c1217bc023801505fa389c7fd86771dfa191432190e5046204fc5a7888485bf17bc440846b07410a5e88882970c1217bc0d484f50aa6176416f8fbe852f182427a85530bb20bac336866522220a5a175c553035213d42ec82eb12020bf63508e1904ea383a175c5ef0032004c2d9857d11020e8216fc60905be0bac71386770462240216fc0470032004c15882df0c8a190c35089010ae20e8422d813f169e22fa16fc609052e0a0c13a851f1c322402158c01300220eec1bf83d31e910a5e8028019002617bc3388881200108de476823711ed09c62f9860d0efd09868c3836e849f43bc8bd86568487261c42490a484630a0c333851c83c31e9483941918d2606420c9c5d30a0105d608d811f16fd033e22c83c10965030e06791630d62263c061886f02ea230c0c982fd12c20a5c0f041938d62263c061886f02de238c19386ad1336064c15585ed069209241238241120e24ec2a78ce70ac60b7c671804d0986339487383190a5626620c9c2c30556064c356899b0462258416882e712ca24ec1918247069108c616182a481af0bf471140c3885e263c061896120d2233c46180d702d6238a0c9c0cf22c5030e21480cf0186) (ReplayFast.packedGroup 6 0x1547f586f301ce1b2c5d7806d0e6644d2118c17706ba0d6c006813913e627c431d839b090a121c1188b59084204243e6423182ee0d741ad800d027227cc4f8863b0736121c1ce8393056d04e60bb8139046227444e981eb05be412c36b873b1c7e0f6c1348f09165909a61ae835b0c764252118cfd105f904e609c82fd1fa22b2209cc13905be07ac4a64139821608c416f800d02720d04055826903d60b7c82586d31bb205dc1ae802b150229fc72e91351b550d0617e8fd1165904e6006846102720f843e7416fa09e3d940b78ed8856f0adc714423185fa07ac16f904b0dae1cec0bb82310682082482a8bde868308c40f582df20961b5c39d9047185d08c60f582df20961b4c6ed803f02ee3d747d98143188e0e6c11842e78a5214ac3f442e18a661f9a151d1231ce105de0bb912104cf00345bb417784ce05dc675812104d2166c66e426983d6020c3698743073a0d5c1c9835904d235945889149212e360c286879484d3020c36b873b007e0d947a884e501061b543a886d91bf20e741ac82690992417c1768f071b3909a602682a31fa2274c13442a3873a0d74013839306b229cc6ce8f1d1b2509a61ce835d004e0e4c59b8f1d165905de0068267073a0e4c1ac8b9904d2452454d8bb500aa1e54286909702ee1d22134c00d0155099e0068ba306b236347e88b2483c336947d58daa801b0034687416d8bc609ba086c7e50a662132006c3570032166c66e800d040a02840868b11181e0e340738c5f20ca35dc01a8dd0821b166c66e80a106b205b460c8ab300720154086874102ef1b447f5416d86b20eac0b68b1b0072043439b87410e76376c368875310a63d4c0b783c482db05b4021810c82db01647de839b07261cdc3a0873b22e6376c368875316663ecc88c816f209904362cd8cdd001a08141ce836509ca1572006c59b19ba0d5c1ac80a1021a270c0068d651622303c0b68131071a317a0b6cb11181e35dc7e387530d9a3e7a006c00d0b36337408681fd014205b42c78c2e82db05b42c78b3682db0d641ae8357005a00640b684e5036e06cc1528e31071224220b6c0e716b900362cd8cdd021a270c08380a106ae419c103800c821b166c66e80a106ae00640868201124e0234083812f001b00341d78d16801b36045888c0f1aee003462f410d99d6107c1ac810d06ae460a0b4c415096d0436086859b19ba0e741c9823b01121e5c2bd81690f7a1f542b681e11b8105a62cd8cdd0476091c086879702da0e4c1ce857b01420d640bb816903c236744aa8c2e83c3160c691416d87260e742bd87f9104a15b4691410d99d6166c66e80a1073600ac0f082670112040c170816d0f920434623416d85920b2c16287d30f8209a43d282a30f7205b43d442e180560e6c081835910161f14086817702d231a44aa8bc884cf099c3f6880b05c20b6440983411001099e00c808d08d6099c1ba82e708660d1423682c705961fda236c7ef05aa2082173c2e702da1fbc16a906d104111ae23587ef059a200a235c2c7058a1faa219c7d7058e1f721bac7b1058e1eaa173c16f02da206a0f0cceb00324164124808d03c20dd417390191c5e10cc16687d70fe605bc3d544338fb6203c0b787ae86eb0064046846b06ea1fb4409854f1a410dd66758375086511ae80c9077100e1f64717816f0f5910ce3fb841f9a4207d464a437585aa1f843f58ee90a661fd20f0c019011a28640f090650caa0b9c3f5880905aa2002173c3750fda0b9c4094375859a0b443fb43458caa09a409887a486831774137428b8be20a1c14585ef0afd0bf61ac8d0485d70e741c982ea832b002c0ca42f7873a080c75d42eba06e2a2216fc35719f109c62ec850084cb0f0403c8457216109760ea862c849f0fac82d424380f6114c7a44231805603fc17b810483cb04fc7b041c5875a01640a680911ed23a320d6c039215d06a63358fba827f097405c8fbe817f07943188645017e090c0d4804709ea176409f842b0d5e05d40a080ab0146093c442413f817e011c00c801309fa154c09f83a105be028a09fc13f017e13f41c4911103ca18c40238011072a09c41c285f11f7e0f3c0558341014504fe0e280bf09fa13942ac824305d644440f286310c8a08c40d68047002a1aec874842708363efc1ec8265169e04fc705834505b60bf21a2cb8517122e1c5be84bb113a2242175c2eb008e02aa175c0130aa6006427e80bf068a0b7c1d0843f05d607943188645048606a40238031002213d42ec861d071244440ba8a331f7e09c45ff83cf070a12e41a0824f849e088c80643418d5a0d041208347086e43cc02d42eb848613f467884e51e9e090c88881e50c6219140238015024e296c20f8fbe83cb090c023803109fa18740e281e505d635bc6bb8375171d0bae0e284fd008e090c018861d0b2e35a45c28d67097a0baa132c60d230907960e28243008e00c430e81e504ca165c5ce8b9b088212f41f0846c81eb0e9c07a4265975e2e8c1328ba8864f165c66e41c5817e004427e911108d60e241dc90c0817f090c0d480470032004c00884f50aa602fc0e28433064e09cc13f8e19120215f442483a109360dfa193c4770c7206a405f81c5064e00547df846b1202108c7af4477808e06a412180bf038a10cc19380190026005427a85d90ca616e4305860f08d6128c8728b4f027e))) (q (ReplayFast.packedGroup 6 0x3a8c671402b825e458200cc49b06ae00b400c81af06a100863ef843310510036010881504e620b41ce83930056003411c82330fc61fec04f8575045605c43ef400d84e620b401088150d3e003401586b90d76174441d831b21d20d741ad9111230218d42df86010c1e2034241880502f2394c3d9402b804209cc41688150d3e00341ce835d06b600ac41c86bd011a04342a4855b0682174c3f18e1505362034165833f0e621d2c0c8859f104e118423b410d804209cc41688150d3e003401586bd06ba0d5c0c9882f021a14bc3f1410d813e148c419408d80560084139882d102a1a7c00686bd073a08b411c87e30682156c7d1402ba222008440a8273105a1a7c00686a1021a0d12010c273004200ac04683290d4a379488883450bb6174421e40bd89d21f8a046c021107609cc4168687001a1ab41758687001a1ab4282402b804209cc416822d0482092488887fb0fc606ec17a880d063a00ac41d86870ada181c1908787042d00ae3528345001a174434c8836804320e404682af0d5220dc010824905bd008641c808d055e00843fd86a9106e0d641ae8dc70a5220ca010c02b1072023415786a9065200841a48277054e04e41ae835b06b209e413b840b0cca1482010c839011a0abc35488370b8609cc1948679105a0e7416180bd0f660a7401087910abe1fc43a5854f045e34fc264859e817b20e404682af0d520ca405e402b9072023415786a904e60ca401580bd85c20baa015c839011a1aa421d4021805a0064010802b05f60c0440280bd0f950b86124839d1cf202ac7d1820d0abd0abe15782e10fc50dd62368832855f20e404682730d66027c1a08375106509ce13982af0a0b20dc274c35d06b214a47188832855f09cc15784e910721aac70c44e984e6027c419861d06820dd6291882e84e71f8c16f883704e620e404686a705c311b4295883284e70b7c41b86ab001a09cc41d8689031a20520b9c02d0032008401584250f6605cc17087ca821b0d741ac85ad0bb20dd408644b38bda44a2251c6090ba23752241c2c50ece338c673872f0b06179a1f9c5db06890b861ab835b08fe0fca086c35d06b60b8408685f108da176470b446d86ba0d64013851a85cf00fc7c342e185ce0b8209cc13905ce1f9a013c39d0032009c010839300560d648c885670ae90dd671883750a4614a442644479f4635aa178c27905e110ce1ad835901be102a14ec29d0bc90d061ce835d06ae0d042e981a51fc10c5e18b854c867f0c5c165833e86830d741ab8340827314cc09c42b5889e0ad2218c39f1fe910be1068a0c883f080c83743af8d1226821a7c03f06c90c1e267911c845708fc115418d8ba2063217ec3bb22e1023630e808c83930eec74c4097812e072217bc3b11c690bce0479120856b16dc7f94293823e0eba134c0352139099e1d9844682ef00dc74340c382123a52060c39f1491027e1ae83591c610236006808d04d2003434680c1001a10bc046809f0652030c1a78277054e04e61ae835905ce147c42740c3845a0034046817705fa10bc04f80c1073a091c12484330abe1fa42a780c303760b0c09c8811063a0ad43928d0b0e1a162410b41778182090404680c1001a10bc04f8329069e0d641ae8dc7109e0a9c17341398652185416082f3083d030e3cb8ce705aa204204fc68d10a9023609c80c1055610bc046834b065213a2046c1390856030421780c3027212e406082ab0bda0adc00683291152444417b809f011a04bc09a808920120c1c236858d21b213bc417409f81820aac09c802107262644051809f0f26128a09cc00d04ce10c4213800d02721e2434988068273003434984b31079030609c829309061ec40bb8803102a109c06042938272207c006817710061a3c40d8293085a10843d880c18182205a0bbc78902ed120e218881488ef0d5c1ad85d507e510be006842f0d0219f4428442f885e11dc21884270f6e1e2441f80c1101111de41c842f801a19fc21784310856109c3da8789107a0304403442f801a19fc217882d0846209a217c00d0cfe20b421787890f66030440241398272120c23b44e9885620ea259c0c10f6904e609c800c89470cd484042738ba209cc1a2441f873600ac081841f01fd05de0bb800c89370d741ab90a2860f00b400c8307036d120e34a800c88db0d741ab846c88ef1e244048477108a108c41f842f01821eda23bc69f001911b62e9850885ff0bfc6ff446b864a4412046c019048e0232219c68d0fe9107e2528e1a821b244c0864375909e14b442542e185c2213a1a2c5ef0c1239ea1a0c5d30a0d0c1e3bd81ae85fb1ff434687fe84e709cc2d6869c85d720dc16fc5330fc50ade006859706ae33ba149c815106e1a4441c426984d2210c346884484d31a4c34c885084cf20b4349883882ef04e4410868d103d04e634d869510a100361ab8cf9001a099c54d803902ee2ecc4f989f106b20bf409c839d06b60e4c2ae855f1f4a13947df860905620a4c5da426782ee0bf41338fd1166d099e8888139007e0bf41ce855d09ca0d9439b874304ce0c1c2c38b2484cf04e47d2839d0abe15741ad839306b20bac7df86090562348a118c35706b20e220bbc2671ea20b7a09cc2df027200340bb8ba906b22e6412c8ba282ef0d640068139173227cc4f882df02ee0d74015823102662d640218ba31536) (q (ReplayFast.packedGroup 6 0x2b0c56391871de9170e0ca8aba884b17541d283550bae0284674878d0ea21d4c21286cd0b85175e2ea810d01421e340ca8aa68bab166c0ca8ada8853163c5744425888a1db42148535084911962c790da832b00d426484648197010409581ed04c606540f68263019510967a58f0309fa041c1ed8ef70de1043621285d701b20434139c0a11555043602c85871f7a023c13984250bae010c2c780d903fa043459385d5165510961d28ce91346154a139c259084a175c05085e481b301547f580e70d9203643a182728bcb2f5c55584ef21a5175e12c859e884b09642128c370086097456044258aa21b8437187390d9a415421245d59dea225c796432180b20c822e7cd31073e34b22e5c7371e11170e5e58f55154117062c78c0a8b7b2b0461b8f97158231dc61b8a21006e461c0ea892318e516e61f98cd68b6f161c6dc8cc320aa409444b8db28b5b085c38687648b3f166c66a42f785ee194c2b8c3bf0ae1115e22b83448aff0f048a3406f80aa00d4073806f1fd515f619a8fba8ae7116487d457188ae15141a2406f80de3d922b6c05904b22c3c2de8fc68ad70e9467487530d9a422459a4567807223c22a9c25915c9153e146828702ba39aa2a6c3c300f20fac22684cf1f1a128472085431f120dc400a8011226a437a2a5c53d1e15149e62486f31a59148e08e8f4484e301647de8cc7089a0efc2678d5b0e9e446426682711995148660486f31779120e22684cf1e4e3e3476d8ec2885f120c26184cd0972015403b8fa3073e10bc3658fea885f011403687391c920d941ed84e5095e10bc4fb8ce502ee31f228dc06d19bd1446137811d1135142632190dd227d1416036817688ef11dc66e833b1999140603b844d07820d12274c4d50c86081451b855f21ba3fa424044ad899a130c6df44838906446224fc6490c5d11d6327820d140200c488d438f8c9e04d48cc41f583ea1894092838e85bb1d443ab876d00da1c0423a80c905ba060224ec2591959110e8be80a883a7441c7c98ece82cf023c11680a882933f1c3a78ddb1bbe1d0c84b81bd0bd20e9480987530d9a1d443b68c850292052c02c8fbd00e613241aa8037206a3d4c0e081d302ce110a24dc22305c11246073902a891b0efc1c9846c890701542de447786722992236c3bf206e37b41a2446581ce21a2219c61d1ca910a603a8fc2884b2b54073904c8847080c31c900688230e4c22f4265893e12a435d400d801a0992070c00d01c1035600680d4881700346f943f3801a3d6a1d0c00d09390e7e00689aa834700340d1439d801a3cba1cdc00d1e610e4e006860a86eb0034801435d801a3dd21adc00d1edd0d660068dea86af00346e44345801a0e82017c00d005d0d06327833f874a0cfc0f58e3f1c9a152c1ed84b922790cfe87f8751223212e48874333841e1572190c7751e2508c610584fd04610c761f0846e85ef14f417b431ba30e227a181c3db10b90c06006916e85f7110425d847085d7143476442e18be243b216fc201124d0a663328298856f123c80942af9f96227a155c03704b90a76323919685371e9c210889e853301546ed87432092435484b42738a46425a138c44d13f60efc73440e381c61942119c1eb0465095626a819284a744ec66e423983aa1cfa119c9cd19b908c644f83db213e15840839140845f003477a900700f2088c1e1916b1be6461c30588491f360a2413b828308b60232115cfd3211d06e609681b883bf16ac22f40cd887a033421d41c184a6095435f41bf866615cc70741bb838221220c9c643221e07ac513854b073e45b20a7c14f076a04646ee40cd8bbe3a92064c0cd000603220bcc28305fa19da0b9c24903bd04e64808e0311fd035e0068ead1e8619ca05ec8ff10922402046c16100b5015e1d880571f66377c0a5871a804f075c0ea8c9e80433e5c6bf401986060d22006c231017a02341ae8357001a008406b83410a02141c00c820b1ef100360c9800d056e02340dd9181068a04e40134021905a02340dd81931cf60084413800d056e0e6c1ab88391e3611940bc40d7801a0adc3538027804e20ba046c00d056e17e405e40278a460dd2010c00d056e00842fc85df106e14b441740218042108c05e40218376064c73d800d06ae20b401383f31076035c0468d69091a1244010408d801a023415b40d78376064c73d8027001a0adc8c0882d01ae12ec0b9808d811a104405ec8370a6602f20b9c00d06ae163c6bc4027905a06ec0c98e7b01ae00341ab802702e606fc25d85871af506fe0dd81931cf605cc1ab80d7105a003425f8d6882e7003415b808d0cc6432206bc00d056e19e41ab860101ae108c26a8425106e359c3d981731072170c14e87910e96163c3134173801a0adc35781731029035e006835701ae05e66b3800d06ae009c2c38d7481af20b400682b706ba0d64319802701ae10a4208851b0f6620a40468833037e20ec3548179102906fe0068357091a15ac6bd40d790720e6c468800d056e19e41ae835b106e1af435980d71c2a201414c880c804f003415b8661004d02560a68094837700341ce8357072617c42f79037106620ec2b58a6a832700341ab89ba80330e742af801883230ca415586a9069505c60df857882730d741ab8270821b2b14594878d155d027e1819058801b08c4006408d87360e4c33184ac805b) (ReplayFast.packedGroup 6 0x114c065800b00de04c484f80490b36459c22980770152015c80b83c31cce0d1474581a1005e02e4747858f14ad025e74581ab034a0c64733845307d63b04720848709aa10b4215809f0ca2395c15985af012e398a02bc00b00de114c03b813101520f0c1a28543213e0844745819d00ad032e1f58a288193002c03b827080af3e2484a400b8b1e043402b80c90016032c07480a104e6036460340e980b205242c38fbd01d22caa0a4c0d91f3200d40738d75205603a61f9814881972ca406c8d728017002c064804d00ae032c5728f5709fa07f47cc8a85055d032e2c780571a2503262cf805780ae032c2c78425052603240ca80a1154d03261d284c9078a1d3c3a18ddb220e3f742b681950191032e02b8293032a166c57740918b36333a02bc58f009a002c1d28057014213241e284250ea21db40ca8091155e26a47818ef1046102461d284c9078a1d3c3a181951bb61d443b6804d220e016404890531fba050c1fa80cb1eae3c0c11889cf1de1032e103804d00ee15ac4e58b2f08b215c41ac83bf1cb212dc14d879707ba02e408240578b1e013400583a5084a132467487510eda047c0ca80a900ae13f47818eaf04620a6c1ed840f1de23f2477589c680af0654574400b81d2032c02b800b00de0284555858f1eaa3e5c0ea8c230d963094102806d0e061ce477a84e5033241546034199808245f484f8bfd020e098c24182688297166c57a40e980ae167a065cc8d00af0e9402b80cb19d21d443a987390d9a41547aa8ade8197015c0ca8259159d015e005858f01d2015c1d2806f19d21d4c3668f550ea21db40248ae922f2081408380a10a4e0fcc80384331559015e074858f009a0124005806f074a33a43a8875300da1c0c3668f5501962ba4015859b199a04942f389b507e6102c57b845b08ba015c42e40cb8092110c55180cb154903a60ca8aca80af3e6c741400b8b1e002c02b80e90b0e35d406c8b2a81d3163c005805701d2016403783f31f7a05266b880d9164d03a62db8d7280af161c2b683a519d21d4439c80591f7a01bc02b814920aa032667a83f31615015e1d28ce90ea21ce402c8fbd00de12741f98f091955002e2c7806f0092015c074814b1a260f8c8be9179020e08dc02080591f323e7c07381d51ab21b2c131806d0e0601ac064800b07b628d40cc43e380ae052c2c3859b1a8d0b767cf80e703aa1b2c03587030905052e037858f00ae24fc68983f31a2103a602b858f00de330c0748cc107e633147cc8ad481d3016488386e30d9a3fac56a40578b1e016403783a51f8233a47de85870e9e1d0c81190530bd2144c1f1814901d208b48be814b00ae2c120a5d17d045a0f8c2c3805719ca0fcc67340578e9e376c6ef814b00ae16b42fb40e987c60524074859b0bcd03a61f1814902ce16e457c40578e9e01cc02c83550082070408f8ddb09920b74074805687c7161c6498c9107e6323a065c1d1019501be2c783e308f601bc0508bb887c7112c037810d07fa0f8c23f8ecb1f3231fa23fc0d91f3231721f1c3fd08960134037810d08fe289401a80e701b240ac62d83e318f50ff623d844b00aa01bc08683fd006a3fac07380d91f321b2c62e8c3d00da1c0c0248e8b03aa0b7c2728c550a0b098c66f8483801606621fec44b009a01bc086807708fe30ec512804103aa03644918c5b18f60ff44f4859720763e3223fc47b089601bc0868077040a0e7c4e6803501ce40ac2cb8c7c88f7166c0378c3e889701bc55a43e39cce0ff2037c58f00dd0c067d18cce80eb150c326406f821a0c0408480ad00ea11841d2835515d201547f5806f0de600d406c86cb0d9201b437a8743038209a480990970b9a17ac1e3850f07c61d6c3af86c70bee112a180c301009a043424180491d96028416f847b08fe149c02a8feb1f321b2c5ee8505180111fe086804d060211ec241804905be081484f80a106e63b2c056859b00ee0e7c80389cd08fe404462084e900aa3fac37980e70d96146c5ec44e98b2e2aca23dc109015a081403b8551071a0c8437187471fba165c23d84e91671120e1808205021a01dc2418521014201dc10284830bae03642f2cf991819175e03b82050906149e2c38ab08a430814086807701420e7c77a84e50a4e03642904527954e42ac5564483821202b42a8838d06421b8c3a38fdd0b2e11ec2eb8b0e88f70e7c4e68b328603166c1808527021a01dc1d28e8b15f201547f5806f0de63e6436483db1a9235343a1857120260fd424143018b36149c024810d1402333423d804d0bca2f8418085e700aa3fac7cc86cb0a0a328a2f3c58715f50c0603b839f060226d43798a548bcb166c1c68ada8baf010c2a886e10dc61ce43a38e728bab13bc47845278b361754086859b00ee149c56d45d59a5e036457c452781b23e64293839f1a6116f65778acd0086161c2778afb11e20e7c57b43fd9d1601dc4f4857111560ff4241447b9e963c0c27e820b08fe158a18dc53d08f6102a086c58f0b360134086842500ee0c6c63a8ac1189e08147cc80a118ee2f0c7ab85bd1de9170e747834486371094026810d00ee2b946898a470de601bc7cc8d1107b60c6c68a410d821a33c4212c4250b86163c0ca8ac48b871754050878d032a2a82212c5d5021a0e9421285c319d21d3c3a18195040a02840268077153a26b402c8fbd1fba))))) (q (q (q (ReplayFast.packedGroup 6 0x341c4f2878b01ce0adc68743a38016322a1c8c00b17d101a6005806915c50d860ea835180723aa41b2406980aa002c0348333866634ea034c1d71a0e00d403486cb0e723c24677429d853a07ac0058d0b055f14f48c7429d8536015400582af1836301414e8bf486830a0c424881c855f015400582af088e07ac1e180790016095c29e8345067e341c18cc00b06320cca19fc53d1e96401c31889e5206e15747df845b02750cce7878d2886333d2c083805500160a746b78feb01ce0ade3678e7507a90abe5bc8b8517360a761f08ef28537002c571425980162a4c5838b21008e3c244f2802b0e7a2c9455f8df90996413a069c5971b81002e0058fd104e6163c06990d104b23d5c57442998a7a27341e18a6d081509c62a08e2884b3002c7e88adf00160bcc12c800b1ea22ba212cc25921a209c4139c58715d509c6005833f0c92190c31b804d01a63c6427a909909d1096612c8cf10016271456f82598aa63f44005425387ce0db211bc13f14b1085e09183a2837b046c39440d9882e16fa005c00b01b206ae8a48b7481b3036400590bc81b308dc02c81bd08c20134069800b0b2e06ac7ab81ff1e32245c4e684e50c6e27cc5c78fbf01b23ef41b08217175e0f6c0118f5e835706ac11bc1bd009a034c005823703fe3c6448b89cd09f613d431b90990b2e2d2a11bc00b037a08dc2cd8b3d16f6102c3208453169908de226840b014d08c622c8940842314f42ba41bd837a002c5b741bd832a06f2100c587174d06662a0845681a70664069800b16b5066600580d3040208dc1188f550d921b343a983a5078a12e4108819916e108de1008f550d9208c41d286cd0ea605241e24231842208047aa86cb0e72415436687530b1e0134069800b046208dc12989eb16922e2c5d582230a9a3f1c5d24253846208441008f55074a1b243a18d530a1a034c005916b167508de118821104023d54365873920aa0e9436487431aa6143436687530b1e0134069800b211e03d45b9916b168a275459f913b169508c600580aa842f2ebc1cf8ba88423002c1008f9701a63d54365873920aa2e344f7858f176201341088597174e44ec5da421184023d5436687531f8d080606981bd80162a2a0d5c08f0016029a0d2cf9b06d5058e0f581f30349034e7e880d31595038e26a816281a7161c1d2858f0b36034c79c8fa71eaa07ac0f986cb0d921b3436a87430ea6165c6a983c50a1a06ac0de80e3040214f48b581a50422107c68b899d211e311c1ac8d1c842314f400583a5169e0d6467284bb02922ff2100c58701a606ac071858f074a166c79c81eb03e63e9c0838f550d961b343a98597037a0f1425c86c90e86354c286807106aa339c1008d13211e118c1c885351d9234645f782991a41080614e8d2081c7163c1d28f3903e63e9c0838f550d9a1d4c1e284b91a3e038c4e28d1481c7465c32780e2837b333466e8cdb13c633620d5c3a501a63d543668753078a1b243a18d530a1a165c79c81f300aa3c842cd858f0b0e333c67b8cf522d62f9429e84b9029206640d08d7c834b14f44e690a719d5034e1d2803d01a63f3457241a1883e3392069c58f01a62ba40268597136644ec57641939352043689d8ab281c7165c82e40d381a607cc0f5858f0b0e0e9408690550e761d4c2cb83c50972038c574410d961a2bf40868b0e81c70d040c98cea81a7038c116803d0b1e161c03883a506aa020472586d30dae165c6ed87430e7641540d08ddf1f66414c81181bd091e0c7c069850f042e1c2c384876307f216841e4853b0e31068658684c3154e2c3c588894b1615038e2c780e3009a166c2cb89b504a62be2071c5870b1e06840f7846901c6333a0d0c03d0b1e0e94725859b0986384c23480e30b9d06661df88a08293376c3a182b71f6503a60f98be281c70e9419f864f0c86333466e81f3222903660059025112e2eba065c0ad0641032632d8fba813f14f4199406f8c621ad202bc6d51fc5008629e8e808017002c02b8021008e032a010c057019201bc01080a10a4d008606c802080df0324010837301c601bc005809f0712163c02c85871f7a036459a8b31093e133c7558ad70a222c12064c0210b1e015c00580a1019203a4100810d01b22aba074c0c90016015c03780a10b1e409c5f740c98042002c03784530b1e015c88880591f7a03a410082df021a00c4064825d20aa2cbc1df917281d30dcc071802100de015c005809f0712163c888902719ce0d4406484ef023a22ea010c057014203a40058057013e038c2c7806f0042179455340e98016015c04f80e30b1e01bc01080a10b82409c102810c8043114c07481490dc63ecc0a180ff002a45e464380211619052636687471fba3e7c58740e980b203a410082df002a00c432c81431f661b8c366810d1e9a2c32086c64f200d03a68138cf481c7002c098806e813f015c0058049013e032e0fe906500dd027e005805700920b7c03784530262291474585a90b1e025e1f58e4109aa038c243405780ae166c005806f026201dc04b809f1e9616f406c8f991a61027e04f8097801601bc098845301960dcc00580a900de04c484f805722ce03a4833809681d3015c2cd858f15f235347cb8ca080af166c4c9800b00de04c4229805701d23d2c2058bcd154610bc5f840e980ae027e2cd858f08d1015e005806f0262) (q (ReplayFast.packedGroup 6 0x3d54554403b801600ec369808509be00f4569403b80b2002c6ed83a28007002c671800316a630d40f9803d1d3e021436b86cd1eaa2afa001c0190a7a000c1ba844d077e002c671806b16da045c521813702261eec3df823b048e3eec3e38717058a1f0a001c00b19c63a7c5b6837300d644440058a4300062fa40a480ca8007002c001803b1971052611183c31f76102c03c853d011a152c2ad80d708f20cd41b880111b95032e67788611915000e190878f00063c12035c00b0a7a01ac0a880771e96082c0238107003241944938375139a338c12b80cb143631346368c71029213140e28bc0819701ac0a882570032011c1058927139a0d3400584770a7a01dc1ba90650196338c2f9828d04f60a1c2d285af0bde29e40b0826b057a051c24988d3059a2372065c06b02a23d2c00c80470416249c4e6800b19c614f403b8375020e032c5f4814988163d9c18d40cb801605240658d3c8293002c2a881450dca39d40a48d0882a3219c14d406b803201ac229840b0151044e13785e30c92121a035c00b19a6002c64588670536002c1b9806b026a280402481e306320e2443e8109188901ae0058ce315c601540e78c45015a044c13180e700d505262918d0e8253083483540c989ca152a057c20f1399020e38e804080e715c423640418786050c04d80c9093100ee01e8f5c80330cfc02080190106059c1fc8f57202a1b4c03983bf007501ce29e8e248077405436b86cd00160b7421690150dba02bc3698073210600ec1d88059025237740a884411bb6377c18f86d70d9a0d540e0800b15a628bc6f48951029207640e6850f17fe40b436085c90c06168a16ec00b163e3d5465c40418106444400c83e31eae01641d8800b05ba0e441b0820500823bd21b0d15f16a5010602c83b1001601048af8b53157e286c03b80e7230e40ac63642dd9eae016400583f306c20124102917d22f23bd4671810709ca016400583a504c62b8c02082dc874b2b4c7888cb886c32a4c7888b9c85ef01640058f630aa231b2177c08f014509fe02c800b1bb638947b183bf1739020e1d283e3003209fc02c800b010601dc1028ef5200e176417b8361160e3c446b4427f80b20ec429e800b05de09fc5838ca70082457c0ea8c5712460fcc6b4427f801609fc1df83619da63eac58f42ef840601641d8853d0016020c0238f4b0056401c1b081070c3a0bba041cb851da62a4a00cc3c90a92006400583fd19c610947ab808300162f542138aa881070f242128f570a92006400583fd19c604b48888373045e07ac04186d70d9a10ac216cf5515c510ae7e88ad2811b0f0c111853d206e45ac03c918700d20d04424828904ee0232213c1f3226110961e4816700162fd4205843f0a9200641fe8ce3025a405436b86d90d9a37e45798f55193613f478183db08e6187481f43fd87924444005837307c6080c1178be887f3002c66943e38016059c66943d589de3d1a1e4c54900320e960058f171fa22c1a1d1cf631a110e468af8c3485df002c13f83a5077e0bba1b0c02b22be315a19fc00b1a0d059e0b38549003201f473742e383d20b2216bcd091a0e3eac67742cf88be13841eb802e859316ec22f85ab0a0d0abe351900484ff38942e54229845215e212cc3411d59077e2ad839303be194a00cc019072109366048f0f1559075e5e88f0f153d05be784873d1bf21bbc39b8dd907c2010c7d5816f183a0fcc5e0406980f63e741a2401987460064050829a803301a414d801903ae09641b9827f03c6002c671853d0632093444f87a70ab6176c13784271222143415780551b8a220c1648f550d921d0c1bb83ad059e0fcc01642cf8256367a164c12b196d0abe6718b1d15a6098c0958dc510ed09361b9827f078614f481b800b19c6012420584f90ab20ac41378797011209340168360849b09347ce427f878614f481b840b213e157409d8f9d04fe09f442480990af1096610582ae83af006429e83c300f2002c1b9820d13ca40dc2ae900705620d041c98673147e461a00cc40b0a7a0f0c005837304b2338c19f838903c60f2457182e303ae1df46e2887d005a117415d88f505920b3c16b88f711e6241414f801885c7078c03c8ae303ae0b8c2ac83930ca6174447f433f881614f41e1807904161574803825709f60e4c19f865285c7078c48281e319c60d346e2887d05c623da05dc4e1005e0f5c05d42598a7a002c1b9820d13ca0e241e480471e96096437889350c960c2400b81b70bfe070c49c8525126d0f260f188ed0633075c5714259a2222794005820704b20c6469d8a771b4a31ac00680e7067a030c6cf42598016096458e43a587c2406c7844361911221e41688876856f334c14ec1ed1915075e0eb81d5193504560eb81148537002c5b6400d88160034224406983d6002c1b98069053a0a6c15b8c1f2222002c29e8ef5200e139427c84f3167601dc84f848d020e306c5548bd5183a039c01a8f5503aa12fc36586ff00da1c0c0a38bc122fa141467142b7a22202845cf822fa2d617c4117429b80d20a74005829b183e07ac77a84e5001630145548bd500aa0d8214ec00b056e3d5c60f8f5705390ade14d800b183630147878aa8853b02845cf429b801602845c29133152501a614e806905360adc1d1c00b1a150ade0058cd303d6002c5b6909f020e00d41d181ed19c6) (ReplayFast.packedGroup 6 0x193c04f40278042102c227845100f20e7c0268a3301d214f40b1802703d607bc4f68d2d1f364422013c02101d201e41cf802702c608c4272824f19e5065e7cd824e82c701e41cf8f4119ad03a602680e50486065c8b281d501d201440b18f2481d3075407482310b2e13942a5824f181d058e2cb816284633c8c7924219873e008c1dd853d206e3eec2bc86690a2a127c06c41c9873e009401183bb0a7a40dc2ad86490c6e276c06c4197a2ca0a6c18e40e5877614f481b807922d6088c20585150f32113c1ce8eb11e3a07242e9855f048e135435e402180420394565416b888212ec0b540e58042323401080e516b505ae1dd82230f323eec0a1865b02d50396072802100063222072c0ab01463f94111879902861b6473a84c91fe102361d38fe68083014479d852f1e490086020802115c9015e1dd805680430bbc055802101ca03ac020808d17d60eec29e807904461e647dd81430cb633c4795843f098605ae1d38e33078903ae01e85d481cb008401e80e5075601440ea8df51efa2234366875302d64142072c0210082023405580e503aa0eec29e9037009a03ac0cb8119180d065e1dd853d00f2088c4a587991f7612a479585971aed03ae1dd853d206e01346108d7100f2088c8b58f2b0f32145421f8143023639946398387010503962778f4f0b2e34445f5822312961e640ab899e80af088c205879909523eea020c0410145014e2cb8c0e8083008404680530156110425d83a7007a010402b877680a700840468053015628cc03c83bb0a7a088c7dd879902860cd407584c901c903ae111879907763eec03c803d0a7a252c2548f2b1fc61b5c39d90550b2e2c42072c03d009a3f8c09186d30dae1b646ec873b1cea3b8c0bf8b0b1e56035c21f841f17fe339430e82cb0ab613dc0348ac280a71324010808d0156075403c803d077614f41118fbb0f320cd40298f2b087e12a4756841f19ca04b40f98bff1e4a18740038f8b0ab5014e111879922d6146451981430446075401e856507aa014c4a581571fc61b4c36b8dd90d9a38f42cb8005205e317a029c143045a0754047803d009a299c5318fe302461b6c36b86d90dfe1c1c3668e7501ca03ac71e817f0b2e001c02983371afa08640cb838b1fcd065e0a181d5007a2ffc732861d18b21da42fe8231049623bc0f5852d032d08c612282a10ac60c3c27289d90e0900860108b6e810701a422e8f008083088c0208798804300840468a8b0156075403c83bb0a7a088c04187990af608c40638b890cca165c5c74231866a050c79584a91d5a132420f8ce5024a039c37f4021951608c4010823b806e097459d4021967e0d845c480511bea165c3648b8f1bb643f40104231951602341dd853d206e0134118823b02322d1a11dc1d5006e0eec29e9037009a0eac02890350b2e1b246ed8093042a08ec08c8bae847700845b842319516423c3a986cd006e0754117d0351675046632f83870022006c130408d811a000c67e408d839a046404680aa841f080c4ab408d841e06841118003011a33b4790826b009e33fc0ab8dca811b013426483c300f214f4795822f011a10fc0f5855b0c3a0fda107c0830343000c5704083888212ec1d38223067e013c8478dcb01061d3a08cc59b000614f4173835500060b9c0d0823100060e440ea811917e64234625411983aa000c026820f13fa304c5df8119088a39940a1859704763062107c1d5041e3df21c8c003009a2c5c55e89bd15e2111437b814304760dce2cb8b1a847714e4010823b13e908c6001853d04620d5658a8c1106e634d2118c003007a423c3a887530daa1b344e48ab5136e2efa0d0c1a100060f5458a8d5718210686001853d06aa06841ac8d368343000c118853d07e62c5c60981d51efa165c09681a11b310d56001835515e22fcc1b08d3486ab000c1aa853d162a30441b9c05103aa3c942cb81f31b26107c6aa436180a20cfa1aac003211e1d4c3668ae10e5a2f9a173cb4117262a4402883ab1bea0cfc36482e7172a376c7448020867f08ac6fa43278f3a0bf420280ba863b0c9c5db831d17750c9e0858f4f02ce13bc2cb8bde853700fc1d584ef053627343218e92863f011418d431d8242151a18dce4f1dc50bde26684c31b3108c603d8d8f0462357a173c5971731076664481d916d50b7629e853107760b8c2ad8631059f0b3c22f83d3218d0af61e5878506390a561f0829485373cfc0f9911e84ff166c193426b89de3d3c67e820f8232310a0f2c8490aed07660f98ce0839b000c5b541c5874e0eac60941c1897a110451641678a96273427281eb05cd01ae29e83bf13ea0d1202cc5631fde3f3a00cc4530815000e0358003014201dc005853d0032429c1ba902717d2002c02c82f70dc21b8c37a86cd1fd61caa001c06b00160dcc29e800303fe059c0e08b4300f2088c1e18fbb003227341cd83411e310706005806b0006059c4f081ff222214f400c90a7139a3c6448b8ce3174613d427d863710823af41ba8b9d067609fc0a684c50df205fc08381e521e1059e035853d02ce002c03580031eae3c6427291031e9e33ba001c06b0a7a000c0b3d0a7003105460a88ca7203e32da0a8c03d1fc6341a065d0b30ac5000e00c800b00062db201dc4c515cd000e001807b0a7a114c20583750016290c881803b17aa00f404286d70d9a))) (q (ReplayFast.packedGroup 6 0xeec28a84e3030e08a2049c01900ee3d24022804d0a7a0224049855901bf037c072c63d04fd037e1dd903708ba194c4a7877d0a2a138c3ae85790052026c07e4093803201dc7a481eb0a7a01142ad84e50472024c2cd8d2a812711642728239006e024c84787510e060754843833e8127166c69640458032024c02680d100ee0eec29e9037040a3d2451b83930aba1764329806b008a0b2403b8f49009a0eec29e9037040a28dc1c9855d0bb2194c035845f079e0322022c1070aba10fc026806915be1574272804501be23c459340df89923982049c019009a0344083809281a301dc1dd853d206e08147a48a37072615742ec865300d602848bc909f1cb6004416485d9077640dc4a784d9208620743ae891501be03f2049c01900ee3d2402683bb0a7a40dc1028a37072615742ec865300d6028430e8093015e032e22f83cf05c603261c39010815f14f481b804d00d2253c26c8579042a02bc1d589a6815f301c604917705f5024e0268077077614f481b82051e9228dc1c9855d0bb2194c035835f059214f4102855d09ca00dc1b287371bb6013403b83bb206e3d2451b85d9014210fc4a784d90af2085402089b117d5010630e829480370eec11180570f323eec19a90048033006c00c8c8a80370064001801b19f5009e4a78f488037010400d802722ca029400c801b012628fc205844f08a228cc0cb4027804e029400c801b0486009c1dd8093188a14f481b91110192338c0f9803d022e021436980cb17d1009e00d80270816113c2288a332222065a013c0190036009c52e80e51a5216640578d6e81971e3c684401b803602aa049c019004e33ba00dc01900362db2020c01916d9006e00c801b15c500861c3804080370064013803d077614f481b9111004207ac0f98ce30126032c6778ef50846461c7da8f9b0046006c203879d06d20f62065c53d206e44446778ef500d231146838be91a1201440a740938776088c3cc8fbb00ae0cd485a4021804e00840514041877614f481b807b00d23cac2ad836f06d600442ed83810a2a253a010c0190776088c7dd8799066a050c8b5851500f2015c0ea803d01021b6c36986d70db21c1c38e86cd1cea37e484d8df5000e1c1427284ed09ce008410180ca8043196c29e90372222000c671812100423cac06b8ef50ab618f412286a1129e04f444140219ace297c6b484bf1416008422083c7092d009e00c8b6d01260064013804122ca338c0f980e8804f00640138b6c812700645714041a0aa1d0436e906119a5009e00c835f20aa1d0436e81508043110425f8e55092e05f430e80d107f6158c3b082030b46187c67140198006009c049802100323294515804d0b2e44ec65a40198006009c0498ad1004200642cd8c9880332d7c8b281d900822f4c03c8019073e30cc7238cb08127009c0498b5a813f00e47214093804e2b2c01380210126027c052840b089e1144519804d01d63e6c06c40eb8a7a091a06cc59b192d027e0108027012602940268079073e28cc1dd853d1e7a027c272834f0e821b7482581eb0abe0a6428a8eb081270eec026853d22ca40dc04980eb03d627348038ef50c9218dc4ec80c909e63e6c06c8ebd07d2008c009890d07b20de440e907081d70eec29e9037009a039473686d30daa376c3a880eb019204544d882150af2145406c80131f1d04560268bd901ea44ec5ef40eb81260134072824317a230c44d89031042a08646554093809a03948b28243077614f41af809303d6401c77a864909ca141c1a78f4f09b21cdc2bc8ddb042a26c45db8117179d024e02680e522ca090c73680410dae1b545db8bcf0e761d4408b834f02ce13945ef81c901ea2f62013c0270006024c57040d9877614f47a48f1d09f23af2064d1650a7a0e7c22681c90432008c27c84f31daa0362049c0271516024c0528093007a008412183bb004e01348b280c9022a2b7407583a7077614f481b9165048601340408e4b0da613040a4819b03262ae43c7419ba2762b220a4caa71576228c57e4115877614f481b839f089a072410c80231daa2b7c27c84f301b3036431b861a81d714f481b804d1616165c89d8b328193459401e829b1dc62a7455287410dba2f6a049c021004e013403c8a33081603941cf8451089e024c06483a7009a166c5778f9b0a96337426081bc8193008402680e5004e090c064853d01d613bc7a781171e7a3332075c53d03de1b0c2728f3d013d03262cd8ab68127166c57b4027804e073407580c90126008401383bb0a7a40dc1d38243006e01340ea81152276052407a87530d9a08ba0a4cb4b1dc22d6208acb3f1dc22d42075c021009a039405540c9804e08ec049802700420134072811520aa1cec3a980f509de166c119873e812703240138021009a075459d83ab00a200dc81a86c91bb6024c10a821916e10326013802100f20e7c5b84027804e008400180eb029203240f589cd04fd05261d3803722ca07642618e4a81d7009c01080eb014a000c03c839f0b3634da075c0eb004e00dc010804d000645940ec8e6d0dae1b340a481d5206a2f9a0b1c037136e304a0a4c079073e05246b040eb804e008400180eb02c60292075d16503b203a682b8e6c804f008407480a5004203a4013840b009a28cc075859b019207ac4f6864f0336333a064c1d50462032413f42478ab6) (q (ReplayFast.packedGroup 6 0xb5c01680df01f9014e02780530122008451f853d077600641458077018e3d22048c02100a633bc1558be880a7006403b8f4908b61174010805f1466014c13e83871445014e22c82d6809f0084645801922220284010804f01ca0fcc07a805305560e3462b404f8032444403b83bb040a401c1c98ef51e9201ac0658019222201ac01080a1040a3bd480385d9077614f481b80771e92253c7ce85150af2014c0288215009e0ed43b84053804230140b78c1a809f00dc60e825d1ad10086001804f19120064010805300060064010804f0122166c027800319a1024603b839f0142409c10289cd05ee2b8401b81d50292248c3798bbe809f013c00c8021009a011405d40538a7a04a2027c59b00320084026804515b60064010859300320084026804504fe0064010804d008a152c4e684e503d6075439f8090808b01dc7a483bb073e14f41029007206e2734758851514d9008600c80030042013c02289e50b2e32d2022c019009e2794010804d01b2011456a8ad9098e02a456a80771e9210fc1068ef501ca03a42728acf023e0af2022c0d90042006402780a900ee3d2421f820d009a401c07280e900a618741f9801122c2041c0228bd7071a30da06cc019009e2794050827e81a3192c2b0404f800600840278c888193186415d404f8042013c00c804d00d602ee2cd8c82809f013c0108aca809f0084646804f0176032400c909f020e01dc7a4843f0042401c30e84c908e237e43aa8fb920fa2f62064c019009e02ec84f83bb1dea013429e8a3300d204ea05dc021191a008400c804f040a166c05d40c79f3a3b7205dcccd193e04ac42e83db0191013e00c8021009e02ec2cd8c9c81770064010804f018e0362027c0771e9210fc02680a1040a034477a9007020e139430e80451952159c66040458dd6075a010c003009e2b8400c802113ca09fc0278019009a008410680450a7a01dc1df83f30006028477a900701d20ac4325848d07120e8426c8579017631841c68c108177132411f90a480a714f403b83bf068a0834803864b091a14548569042809f00640108045009a03d402980bb009a083429e8077077e0d1421f89e50142401c30e864b091a14542bc8575042a129c1c28011009e45e408381150b2e2cb208ac4c908e21dac3b78ddb0e76412482a8aa680a70134010804500a603d600c820d01d314f403b83bf068a115477a90370e3d014e00c80450042014c05480190042011429e8077077e0d1422a8571041a013451990c30a2a16fc325855e80a714f403b83bf068a11542b889e5041a01340508ef5200e40dc272864b0b7e14542bc8575042a129c821804f03aa37d41a886c91bb641240294045803200844f28003008a03a41b94045803200844f2800301d201146c78d9301ea1d4c36690d681d7039c0288a4c808b03a400c802100060114024802b01d6166c69b8641189503ae106909f020e0284803861d038a33a43a887530eda1b3417d8162808b03a401b801900422794001838901d6078c02281cf09ae132447e40eb841a028477a84e501d6159c601814d190901061c3805f009200ac03b80411e9103a600c802113ca013413f80e580ee3d241dd89e5041a14f42118ef5200e40dc536864b0a2a141c4a785bf00920f3c08a837b2021008601081a100320394074804d015201ae29e8077077e0d142b88205206e01aa074c0e50042000c0748cfc8293304c7eb8c6281d7031c6b040e997ce0d8467f40e58032008400180a10b363342022cd351a4e0c6c69b4021808a008405dc04d01d102be2cd8ccc8043011401080a88127017c0a440218032017c03b8f49015e008402480ba8043011401080e5015e006402281e3004203ac0494149937210541c24093942e0d3426b809281d701dc7a482e300be03ac16e40af94660eec02680190a7a02bc01080450291039680581d101c905260a5859b01cb2bbc18f8af680d701ac07240d79e9202ee1c3804187760c9a010c04101ae421406b801900ee3d24010805f009204541dd86130a7a464427080bb01c2045e1c39062822b0eec16740fd869a11dc43d40d7808a0064010804d01d201dc7a482e301ae03ae0438fee81d3037c13f40e58aba1a1451b40df803201dc1dd853d0cca084428a80730c7a156c2e990ea81af017c03b8f49077614f417182dd03bd02be0348edc812711dc47c40218042010602280a88043011429e804d01261394010804101ae17642af81eb047202bc2cd81251999035e00c805f008a01dc7a483bb0a7a40dc026809303c613940108041020e11644a784d91ef6410c40e85790aea103c20e8415080a035c20d8f8304de0acc352855f03d608e40ea8467015f04746a8409380320134022802100820eec29e903700ee3d242ad80e50a7a00642ad810700ee3d24022804d01bd01061dd853d206e006403b8f4908ba1164022843f009a024c2ae8a3709ca176430e868503c6253c26c881d0af215d410a84a30d4a03a405780410472063c5fe81ed17ed03a602f8f7b044a410c20e8405051e09bc1594093877614f481b801900ee3d2422c8045009a024c0748eb30ab203ac28a894f0bc202240ea88770b36098c66640eb877601dc40e85750452035c13b90c705fa105420d83490d7903a60498019077614f481b80771e920114026855b01cb03a4072894e81d3) (ReplayFast.packedGroup 6 0xa40208e131d61010600c800d004214f402086f10155010600c8029030a13ec75e80b48043003400c83bb0a7a3c6481b802080530eec29e90368043006427d8185077614f448b91110c6e3ac475e8fbf1c52008c794401b81de13342628ec4801b00640108209030a14f400d8029001a1584888864b0c72010402b840708aa431c29881e70291010629e80190412158431c864b2222061413d85bf08aa02d2006c02900360064020814b0019015e07a85be801b003405240418032095c054800d94660032014c01b0032444401483bb0a7a40dc03b8f490ae2112478c40298036015c051402787760bf41be816a8037006c00c80210412009c7a58305200d009e055801b0032008410489e3077614f4211816e80370064010820913c6135c00d80290032008410489e30a7a009c2b0864b0c7205f402080b4804f006c00c80210412278c014802709fa09fc06b40b58a7a14c42058e10805300640108209030a14f403d82071e9203d422d845d0296253c7df80d0804f006c00c80210412278c29e80270ac2192c31c817d00523d24020c45f07a6431c0958e07002e0c247a580aa8053004c012868303661a2c802402780360064010820913c60eec29e84e509fa009c30e8639017e0a0481b88411f7e3d241eb83d3087e02a402f80f106ae068c85982c10af60c3408382090136032c48780410b3a08d4014404184fe0ccc579402991aa059a013c01900420824803401b8032008410489e309ae00640c283bb0a7a40dc8888f1909f6009c48b861d004208244f1801b1eae00a403b8f4b1e92041c21f804102a2035c05a8c791b6e1bcc59640b588e237e43aa9051211e0932020c01922220eec29e90371e3200842118fbf005201dc7a4843f122e3d2c083818509f6009c10489e300363d5c05a83bb12e2401414280411c5604aa05ac61d09ca38643bd820f042a02d4065c4cd098a059a05ac597030e059c05a8c6b071a306a05ac0b50072398205acc571da23012014c019030a0eec29e903722223c6427d8027004208244f18189016a044429e83bb00323c6481b9111005102d600c8f1909ca008410489e31eae032c0c4801922220eec29e90371e320084014c4231f7e20647a483d7077614f481b91110032039405a80288313006478c80210412278c3bd8028830f2c1c58f81c1163905f63c485ff002d0446088811b16b105c62618d4282df242c120857a82d7222c7d7828e81df03bc6874029805243ba0b3cd9f052a35a20b1c051013e40c2010c01902c613ec0108f4b030a0eec29e9111206e009c09d4163804200641058ef482b324ac48d82c51249054607780d783c235ba037c0b9027e198403740cb81ae032a0a7c015216d03a634582a701d1009e03d80268297247402689bb13be3c5c53a403f807e2ffa0a4c013004a06ca09ec2a501bd04ae1e983cf086d037606e802e81e30eec07890a0822b230488b88ac81fb055411340f5877628cc145406f80de3c3435a40e985e203a40f340f1866a0cc42bd40e99b9e05c2010c0210155032e5d18da51e8e35ba010c14101ca032c01040e587760884051857d0f31032e00c81ff0196158c27d81a71c4600b2065d17f1c3e0774016c24b0053088c051402182ea00b46719111003207fc1dd80a3044600843cc8fbb0f2e0b6c01480cb069500a613c834702c23ab4014810281c73c6400c40df910614cc46640db914e224416388b081b3100c25b40d781ae3d3c6be84b11aed035e5d78b8f175206b454d40c792ee25ec1d7868d12f102d60ee888b06ad00a629e903703fe005401480b5017206bc0db8fbf03ba3b5c88081a88083088402040bb866e3ff448f402d805a028a020cfbb0652092a016c01903fe0eec03c805f04461e647dd83350f2e01045a7813d0042058405d827901b6035c06c802d19c9008600c83bb04463eec3cb8799066a3b340ff911122b619a44a58159094a092c1548191132e12ac76f8021018e33aa05dc041003207fc09e8b4f0776088c7dd87970f320cd402f807902c209e406d80bb01ae036616d80cb0831035e0d1917f0ac5032e16d82490d4a0644063c2d310ea221a05dcce502d62dfc7238c52808300641dd82231f761e5c3cc83351d9a07fc29e90372222055c3b481dd04960d1c0c884d7200a01040ba814101de232a020c2230f320eec7dd833502ae40140108cea805b05ac580402182ea050446440198042000c67d8019005a01dc7a484510a7a38ec020820d026a193c884808b808a0b04027c04504ea0c8c1368314808b0c4c188829f04d901060108ae300420064016853d1c7601dc1cf804119c604746228be901e23422020c019005a008467180410632078c02289cd056e11dc1a688ea808b008451f802119c6047400c802d0a7a38ec044802100820c640f180450042006401680410632078c07e8a3300be190c6f780e3081e410a022c05f00ee0bf47bd906310fa062406e808b005d01068888044805b0084571804f01520064016805f017609f407a80408177008451f802d05ae28cc00c820d00ee3d241dd857108aa430c28a85bf0c9628da016c021191600b402780a8812323b447b82d911e5014e0a68be8805b014c027809100be006413e80210632078c05d80df027600b407e40bb80be0064024807701ad0246010804f147e014c18c81e30276)))) (q (q (ReplayFast.packedGroup 6 0x163c66940e18016334206fc5f10705035e0058d0081ab166c75c40cd8976344a065c00b16d5032683190cd0f3101be03c838700960dbc1b684ff00dd030e07380c280df28cc4d7806e818304b46fd81b880df0ef402f90631372275c206841309b201bc06640bd823a216205bc0331a4902be66b8d190b2a3422053c7a7202226e426c819c814b093c70189b880df0e4c20686b30c2202d41a2406b8cae142c27f8370809f165c2c2806e808b081432790a71422419c09a8045009e453201fc03f0b2e3422029c13108a6396c054865902aa02741ae403f807e000c035403f807e13142cb86790006029c671833b014a343432e80a1000608143378ce300a6114c09889c31cb6044c32c918920e622dc49782e512b1014e6718003023a014c0af80bd016d029601f8597014a000c0538ce30b0a02ba05fc92f112a402423e80f9124225141688928817b19bc46c887308fa157c47382bf05aa237a05bc05302be02dc33a88e0816f014c0af88e4815f0cec2628ba102422c8c80786d91cea1b7a053d1110c9e080c8538a110a82029c049906705be04d41468287008a028400a81650cb20b02053c585214e14fc2a09111000629f45d08e2921523ddc637403f898a165c33c800309ae029c671833b007e0d34057862312e6389c4ba865d1a1902be6d1858b1a7500fe0528597014e19e426b803f1a0e081433c80030cde0d4c671833b098a11040928e770ed601bc32e83b3108e25d438c85690482252201fc0a50b2e029c6718585098a000c6d18ba108820494311803e814f165c0538003015e19e426b80b70b16334a05bc4c50006368c6a08441067a02dc80e8ba0816f11040018a7d041a047c74282bd0ed613946ec85630aba39743258c6f025e030417a88b0815f34a42c58d6c814f165c05280a7015e02841d9865d098a014c683844109321ddc3b68e84815f000c7d58da2814f02942cb8585000613146d18ba108824072052c59719dd02666f183fa8077053408e803a812704a409a820d1fd22a32048c00b15c101ce0058cec80d719e4035406f80063432035c27f0b0a16646a0406581920ae403d834480af134c862404d94664382016c4d50a1100961de8092801b1154006402380f6071a010c119142500662699028801b02dc20440038006003402680190a7a00840118025005a1a9402b804b09fa01ac1e18575038603a483f405780d600340118003009a008401686a50a7a0f0c158818d004a015a016c53d003200b454180250155010689388ba805b0094001800d009a008401186450c8600640168065037601cc02080a91e9601dc29e83c30af201bc04c835680df13d4037813a80e700340328023004a01cc01040658a7a00340118021003202fc2ac84fd0c8a190c03583c305620e24251806480d70094054404194a2166c538402d8a7a003401180030042156400c84fd004a191401681a700d61df43ae8389008101ce0dd86a1147a15da035c025014d00b629e800d0046006401080bf0ab213f40128645071202941e180650d420ac2012c00d0042008c32280191eae07fc0128047071201ac032818d005901ae00c8f57001a00941c48003009a008401186430c8a01ac29e8a83008e01dc0cf81bb047e3a9c17085771dae128c15780ae805b000c006802500323d5c02680210046190c322806b0a7a2a0c1c4804703fe092c0328221043a1aac424875d214a00b41528090805b33942618ce2804b00640ff8021004618f4322802d0d4a0d1c0128ef91f7608f451c4025804600b400680210d4a063400c81ff1eae191405f802500e500b600c802d1e3102be06a80d6805b00640ff80df0145008e00680210032008c0c6802d1e960c141a68f571e3209241c480cb01c20d2a02bc38900ad01ce1c48065817a09dc0c18f32805b0064001800d009a008401180a3005a02aa02bc0e911fd00b61e180790a7a07fc111846b05fe15ec1249005002e14f427a84fb00e500960dd823d0aed008e01280230a7a006454180aa804b038c011c003001a013401080190a7a13d427e84fb005a01cc011882303760e244188834804714f4001800d009a006427a84fb005a01cc03c80e5014e0064001800d009a008405f85590a7a13d427d802d00e600940d78789077e0ac433490371f7e008c1f980e509fa139402b84170ca5015e8b2830911261f4402b4041815e0564020402d801a019401680a880cb14f41e1840b04b20ac2016c00d0042006427e8389005a208c0dd80f122d6019423e8f4b014501960068021003213f41c4802d104606ec078863722d6076c29e80ef050a0a1c1a0806507320d5c09f83d081e3135c00d89890a52262a016c01909fa00341c480030042156429e802d04960284110821d200a2124158839501e21d7405e87891c32053c0489189020a339457f8bfb1a9e058c62840f1a2ca135c00d90a481df00340dd9005047e15da048c159012214ac4b182cd12bd01360268a6e81cb14f403b807281c309dc05e40df801a45ac0dd802c81af038421d40d19b8a05d406f40cb85060ca419281e4815f33840578cd0816b17bc30985bf07a60f3c21c40af83e22daa02bcd9317323d1c6b24041815e338a010c0190042082c8034029931e263433d898a804302ac48b8018801b0064010800d04ae02aa006c021001a00640c283bb0a7a) (q (ReplayFast.packedGroup 6 0x4e1c383eb049e27e476080131372418c20280831df6136471c85a90f3209dc14181791f12058422990951e360d2c0638b390b062cda009c11915610046888800d00122b9400e8a8b070e3e3c1f5824f13f200440098031086a02d4574913b09f213cc7cd839d0c6e453c083807f0db239d4014911f0b0e2cc401d8b38803b00342c08aea801b0074006806e80e701dc1ba8571099e150c71484ae80df000c2c780d6801b0074001800d00120374024858f1f1e000c689401d801a02840068009003a01cc037800b01c6025c2c38c16812f3a2c04b800b0b0e037a04bc04905be0fac52284530262121c04b89c30b6a3e22077c38d18c9038e00580e30b06305a071c00b07d601447de85831b2e133c25780df871a319a00ec00d0012444400e80e30b0e30341d5803501be039c03340e3803a33c2020c13108a63dfc1dc8403099e281c17c8e691f523db2010c0770772100c226854f060e029c1a287a5066a46540ae828909b900760248f8f003a00842c38c24804301247c785871b72008401a80e7205636d200fc0e7006a40aa00ec0491f1e160c68a400d8082038c005800d001203bc676801d003e088c3cc81430209007e2618cf2803b017c03c85c719e1003602080ef01c6002c00180092222007c2c78d91001a45a46ca400d84460f0c267844d1c82003409b815704be1de4032400d80f211341e184cf1cd212842a18e4107d63e34111863b226a0c14185800d002a00741b8815b1f123b5c125401f84460f0c03c800300be28cc1c38799210a0e047bd80f901fa163c00f83eb049e3b042298f891c723cac74b8f1b090e42542b781071a42339c4818213075e02fc094c67d0d02250a00fc01f1b66046c46b40f9870e418c20282230f32050c1e1805f07024214001816104ea163c07c83eb049e3b040768e39087a12e4082c11b1b861b6473a8de081f331d47238db281df038c020800901de01cc001858f1ae6302c02890bf1f7a165c8288d791b0212e481040ef81c6002c020800901de03e45f3800b0066000c1d580510b1e42fc82885971f7a442c6ce8d951fb61e8a07cc0ef07d6000c1dd8387049e27e47c78ec100220e0428a8f8901f2163c8b48c2681f3000c2c78a871206425408d87a3028a1e02077cbeb00a23afa071c04100122da40718b6f0196088c0018799028627e47c78387049e0fac0258f7b1f12163c5d5810516c6130c073845303aa121c08386fe81c7032c5b7800313f23e3c018858f169212445d540418082161c67b40e1877a01e42268199068a14fc26784031c5222cc21840df828605341838d7a814f133c45740418082002c2c38d028083028c03c800922220ef451980410b1e034c7c78387049e0fac041804b137238e43cc8efb04ee43cc21e84d5014d034e7c78387049e0fac21a84f91f5902962c08b7481070e1c0524041a22203348428a330402344c50e83bd00be01e41c389b920c610141ff812d1e56010404181110a2e0dac8a989d7081a09d48a8801b0066392c0f580ee808301e41de83871466418c1ff812d1e5610144dc80f90b76038c02040cd8b02345205ac5f301bd029e2c380d28053429c508839709f200a47c78387086a0df479b402980520fc2046c587225900a61b4837c803f03346d94009811a0384004808d199d00260468461222204a403c8a3300be0ef400f8003070e42148318f7b07fe05c405587a72022029c1ee84ff13ae103420983931d2202d40148008803f05241de805f00f20e1c0558049003d052623280ab00920ef45199111070e032409fc0af0f4d04be1c3801e825b150477881a4825302a4046c08d025104ae2c7800315d104a62c3842900062baa093c41f118e13e479b41198b062aba088c37d015d02362c3808c81f30e1c8318405137242141de8079040603e41c389b90f32086c077410596ae1bcc5d540f982c20a0c28e84dd0b763caa057c4f9015d01061c389b9077a017c3cc9137043605040ba8efb008103be77d84dd0ab9038e0b082830a39019615d861700c903261c3825280430e1c01040af9e6e01a2046c0af01c60324077858f011a03e484280a1175903e61c380a117623abc0738b6504563dca046cfe50dae1b341c39085011a36f475780e71ee63322077c0ef019302bc071858f000603c405080f9020a088c0644105a10a2eaa064c4c9074e41f43a7871d070e032207cc0f100063f9407a90851a3103d636a8751211d03c600580031a01038e07180ae80430ee41be802081df002c68140c183f20302071c0a32222038c2c7838d01de1bcc0ca8003184e305450280e880c70e1c32f87a71cfe018c77d40ef8016305c264803501ce0e1c80883db20f23e147b240e9870e40443d380771cfe15c450a40e3a222163c07188b5178e000c5e240e3806a038c264819501ce21ac60b80031829038e45a811f0092038c6168a0900420e1c614830306d9038e0018a05070e1e9c80883db0bbe0f9c42e835b184d02be2c380af01bb163c67a40d587523f9a057c00319ed02561318127018901be0058cfc803f0dfc00f80dc8013038c06a80af19ba34fc055800901d2035418040099a7e002c69c8d4508d20e1c037901117f20f6c22084c3023e3e5423780090ed602546d383bb1a9903a6024800b1f1e34e2072c00b00923e3c668406f870e01bc05340e381aa) (ReplayFast.packedGroup 6 0x69e00485c4834b00244df41a3801236b20d0c0091381067e0048a7a833b0024671419b80122e820ccc009173d065e0048a92832b00245a9419380122e8a0c8c0091501063e0048a7c831b00245904189801232ea0c3c0091b1106160048d0a82ff00246d7417d801235020bcc00914a505c60048da082df00246d2416b8012367a0b3c0091739058e0048daa82bf002458f415d801236a20adc009164505660048da282a300246d8414f801231120a5c00918dd05260048c6a826f002455f412b80122b8a08cc00919a504360048d06820b002467d40f9801233ba07ac0091a1103ce0048d0e81e300245f440ef80123432072c0091481038e0048d8a81c300246c340df80122c4a06ec009195d035e0048b9081ab00246c240d3801234ca065c00914e1031e0048d8c818b002458e40b580122c92053c0091971028e0048c9a813f002465f40978012322a048c009196d02360048b6080f3002465e407380122782037c00916d9015e229805680cf05ec37e80c480c311342678e690c99015e098848480271db4310400b88aa015a004c00b0b360022005c58f00c2004c005822d1f45018657480138006004c139403b91660102014c5df0a0d004e2cd800a801b04c44e18453040a396c07f8f591fbe0cb415d80650b4e16d48c5400b801a00247d1800b001a02a2005c00b00120034014835f007e3372005c061001a00a401d8009001644440098d370ace139401640138c8601dc0018013222228cc1de805f00ce0f6c724873b0ea60f1425c89d707da0f9435b86b3073a16d433b40678c86019c32180392226122478584b909ca096a033c03900ce13941b2873b0ea60f1425c8481011228da033c0890ac500a600680a90076018428085410a7e00342268003001644440148a51099e01047148fc4805300ec0019111005100ee006803b19a9018600680aa80270ea41d38d4a801b004c050800c8083113428083c100c10086321913909aa157c51b90dd0902136c138400d8026003400491110042000c020800b00ce1cd403782f7078a1d4436a8783019501be0018735001609545ca89dd0ace139489f40678082000c03380730b0e12b403783c5228a1d42039c00304aa0ea4037c3a71a35019e03380030119019e0208a33000644fc27285670b0e2eb2020c00300f211341e0834500821344030c4cf093e0ad47348f368083010400580030b0e2e5a020c003005328cc0704021801242f400cc11b1e9e403c36b86cd01ce14bc0004013801a002488880a30026006401082050052011c83389c320ca041c07380410ace41f426186f309ca1d5c5dd91390e0228c45e440418006280c614918d0b1230aa014c205007200a483e87510ea601b439c86cd06c611d41ed80e70de63fac002804102623fb472d8297223501065db8cdf177500a600185871851008600c8013014600241af802903fa0082014c009001a028c00980190052011c8328bed0de62ee2014c35f00432fb449685668033004c051800d001200840288fbd040a00e4073838d10d62d7425c84cd09ca287c89c801918f900860288013014600340048fbd004207f42c782ab198d00860288fbd0042011c832838d0b1e31ea010c0511f7a00e40738f9f071a21ac36584b90e720d8c1ed84af18f6010461c401988a604c4832801501fe3d640a1848509723f52009c00d0146444400980190006002c2c380608033004c888800d0146113403b8019099e002c0148e6900c201cc0108be680c3004460b4029877e0ee460b40198aca0044005858f1829004e8888009001a028c00580130006081400c84cf00220e340308c6680330814001835f099e004403080190c8600a486e918c80c30e3c22681311cb63d648cc4029893e190c5aa91388033002c1c690b88027002c8888009001a028c22680770032133c00983bf1cd201cc010858f01dd0086267844d1c5a171c03080a68027002c0088d9b00820e34659801318cd006600591110aca163c0088d00801b0064050803b004200245f5800300a200a41d5800b000600e42c78d9101ce0e34435806718ea12e400640298b1e00a2020c3ab09e237dc5ae87370e76376c3a990f880770a4c004402180120a4c5f5802100a23ef468840299f7a36ca010c009004200a45f5403183b643d2014c00b19fa014401c8587013e214c7c8814318ee24f407384b910d500861d583a9184900660048021000600a47a8803b00323f9407a8d188033008400480291ea203c48888009004200a401d800322420f0c1118f51007228cc3cc90c30286055c28c910d1fc63e047a786d30db21b541488dd91cea37e43a884c91fce05fc176838b066e0c5c34a80f319022c0c01880188077000c7a88d12806317f4132402980120a4c01080030b1e2e92010c58f00120084014803101aa00e47f186d70db21b5439d8df90ea20d94272803b0406375a01dc0391fc61b5c39d836509ca1b543a886d91bf2085c26482ed0c3a158c0ff9055192500c668f80d50053161c68a402180120a4c5b7401d89ca45542b1400d828624f2004c009001a333a004c00d00120034055400981ca00240068cd4802704c44e1401180820082006c00d15be0034048800d001200440248f8f15c90046006812b222200240068ae50022004c00e8079077a28cc069401d80262ac44d485890219))) (q (q (ReplayFast.packedGroup 6 0xef4888812b006e033425f8ff102861e6489b821f232617f409c407980a6444403c807700160ef41c3811707fe1034057836a80f32104005805300d2444403b83bd070e045c4dc840507fe04b4057855d1e560dac8ac845d1dde055428b804680ef03ac077406d82b2452406a40698016007c88883c108b2037c2698e69210a018c093803a80c704ac028805780f616047e880e280a7002c06291490936063a024c0c52292063a023c28f1c0a17f477f4045824a07e4151852f0969010e295853310e101062ab8ee6800f07dc0198fff0e0a001c36b403b82ae033c3cb8a0e805728cc2798e03036614742d98799050601a40b040158a86147a008c4bf0025003600f8118801300540058009025600341618f4b0276004407c80a104ae000c021814f02320ce406180f500561b2c036908b07b600ea015c00b0256028475b811880130054001800d0012046410291110022024c086811d00160084020814f000600ac03c809f00c6029a015c0ad025605dc3748dd91ee203d2004c015058600ac08e822d0672002402281731d3a011c04481af01d9011e0d78856808b00540048339045a00ac08e80450112216c15681af10f501161168865055a06bc475402b81ce04aa006c011001a02a200fc0a10015003600a82c3001a005416181311e96114c089801100a607ac00f802b0c8600fc23b834d008e027a015c015058604c47a5845302263bb40158056803f002c80b845302620f040ab857f010e0404195801e8057114c1618a3b084211dc1a6811512a60ba44b64029877a28cc4ff40118092002c03b8003005203241de8a33070e26bc09f80108053000c077812b00560224001800b014200d40458029021e13f47e58f028053002c0508015058606f40f181af0052098c47481ed008900ae00580a1002a0b0c7a581bd03c606bc073811d10ae21dc74e826310f60ce405140299f32037200ac00b00ee0054024819d005600a2045c0cb02f2438c0c74029825600a400180ee8053000c0088f990209005605480150a820674106906703d2442200ac00b00ee02a40ce820d124e419c09a864f002a00a41ca839706860274045402981520674106864f026a419c07f81cd1dda14fc0148a0d033903fe0ce864f0ac60674327808a815302a4086409d868a027407f41098bfa452a078c3ad202503b6431817310c9034e0868a0b01e9031651980ca807b039c6f880c50dce3afc36b80050dda00f2062c0d70332000c0d540bd8b020612054c0a901f1024e049814e81533c3c09540938256383407c408f89fe170a033c11b02120652031c65d07661314897400b801603c2022c00302fa028c7cb80d2806f16040ae401f80560192008c05f077a04ba005c00b003e03d2005c12b018a3e64082804505de002c04791110021007e022812b03b20bbc245801f01f200dc2a4808f00923e3c0f381d0808f047413188990112246201bc2ef008e00dc0c2404580c6043201bc063021a023c05482052222023c0498021008a002c0ad803701ce0544076818b033a098c08e833b00ce052c0a280bd1c5e2262076c00b020e04d4098819d0296098c19d80668127024c1db8137001a03b209bc08f22220112076c12b1f22053a049c6e30d9a3e7c0954061851a09ec07684b2808b0b7c00a81350c9e081404980451bce0a3414385b10cb201840b24047812e06141778063021a082c0239065037103a6200809480c70bbc074806302563b4c07c40638016018c06280eba2920412074c0eb025503661dc80d881bf0f9c8a140c5801603ba05ac19d014b06140fc806e80f7068c8a4818680a302940cc40238336452406b401382ba45240704007800e3912005c2f30372002c0eb8023011e01bc221819d024a116400183bf00a217cc0cf81a11cd639a42b981430972004c0c8405183ae0d642a1819d00f615c422c8461000644440748eef2286227c1ad888f0ba638240c283bf00a202d425c8e5e816b014425c84cb016a076c06340518256025c02881c68017444406f800b02920e34062400b8006008c1df81d7099e11341f58f8d1cd204dc03b81cf1e4e227c2b885431d86176400585be826f065c1c6819481bf0434011845900060efc0eb808f099e27e40f3819703b6035a009c0e71fe206ec37d838b0025008e17981ef0046037c075c0eb01e9037e00f816a804707bc0eb80df07760e1c0cb81a502be031402490110f4e047c1da814d01920f6c1f78eeb0ed6376438e8a4f224a0fd401140df83de000c0eb808f032e06340af80c501be074c0ce8443149604da0f7c1d70006023c03781e70371074606f813703a2057a0f3c3eb00923a2c8328443095e3bb42ec84d5015219440fe85a883cb000c0c241e18e72077e700819883af000c0eb41c183fe07020edd0cb1f3d075e07c818503ae04aa0ecc0390921075e7d88f9e80eb0734099807483a302b40848320839f01dc1ba41cd80f6114c1a241c988220d120e3c4eb1bea07d436541c5834e39b20e0c45b08ba3efc7f741bd9e6a09bc2f1889e83773dac429406b809601aa006ca450019024e1288092812b116c5c0402386fa008a01ec03d012902f6098819d017a051613785dd0bc63bb2033c145015a019a0dcc12b071a053a0dbc32f141d06ce144851d20650026004829c835f002418c41ad8012290a0d4c0092205) (ReplayFast.packedGroup 6 0x3e48428012800b00040a74003801602840374001803e01bc0008003000e0042000c12b0066001c00f8021033a03e40d48001002a01fc7a78fd1007a039c75f86d709ca037400286cd0dda07fc0e582688003001c07c8021035204ac019819d00020034073833b1e1e01fc7a880190db239d40bd818102860c1c4624001800e000400d802f007d006e0058001000e055c01f4001800203ca003c0070027007c012806e800f2104005800708a6007c01080012222004c01480f31e0604ac037800b033a0474073833b000606b473886d91cea05ec0a180830f31004e00080f3001621041de8021000e017c00980fd00ca0004111857f039a151433991111466372c229801f033a15dc7c7824f022e012c7618f351c7238dc10980a51d2e02ec0948107017d004e00384530059001e0058841000e055400091110042007c0188003003a00d426b801b033a047400983bd070e045c03281411d5e0ffc088812d06d60d140b683ef08ba194c8204007801600048888021003e00c4001801d006a135c00d819d023a004c003879922b209040a080da800f002c0108013077a001c3cc4013a2220004010801f0062000c00e803500360674095806d01e6008c0098623088202da01ac84100160f040ab845901be283c1a2832f007605a4096401b801612e400d80cf02ae06da018c00b0042007c0008031097200ec00d40318016007c010819d000204ac0c28581006205bc0a88193018201141118441018e424c0b140318b1a0612010c00b01420084037402f801645643cc83bd0002116486180271c06158a010c021004b04ac7e881048043002c0108223000204ac02f87990afe050c012802f0066041c03f86d91cea006c6f0402f8042000c008800b0042088c02f857f0002009400d84d7070e046c45c4025801600840998f7f08a628cc888802f004a145431d848700161084534402f8016008451983c3222201d2008c01101f100b60058841077a3e3c1278f2b0096140a013c00b0782430c06c81bf0f31008601380210019009e000804f01e500862c6858503450036000800d02a10076024800a803303340b8400d8b0205fa003c21f00c9000600f88410016003400384d508a6444409580010c7e006407c83eb00c2007402880e707863a6c01a8f2b02ce3a3c7bf8fa101ae0fd402a83ad1d8e404a00ec00b003203e400380010c7e18cc888801d070e3dfc1278fb713710076006812b00ae002c420812b0066001c229801901f213547208107000218fc323800d22220f0c74d8f2b016a3a3c7d083f5010a1b4c3a1810501e203d200cc00b000e000431f8633001a4444095801900e6014474d816703be1cdc3a1801d01ae3dfc2df8e8f0a2a3b2200ec00b222204ac1d690131aa60fd42868fa122e900660068010802b3d4403d40018016001c229801d01f2135400691110256042400a805f003201440ef822301fa039c3a08799009a009c36890f30a32431c20d8043000100660038453003a03e400c812a802b001c229801d002a03e200ec3eb1e350056006812b002a3f447a88186802b04ac06b80e7001a04ac82681e10d950036005800709aa114c116911102563aac00680211ff200b451d819d03d607fc1ed83eb09ca155408380f906ce073404683bd007900467a88184800f002c003812b01f200440ab84d31d3624f4787806c8023007c037800701f20044095810d1fca1b5c39d9055012d0046005800701f2014c00a801f222200440b88003038207fc017806c802304ac00380f9007200540c2800303fe00c400980110882048c00e8f4e8063002c00f8007002a06140ff911100a6070407c802f805e1e640a981551dae092c87b8347033a048401885a720ea28e2018c2bb046e0504081402f801607fc88881c10006087c10d802f0a3a380c2da88c7057600c476b8a5901360162018c00b02a63c7a017c00b0436087c02f83bd004a0e142028046802b001c00f9156800f002c00f80371d3600bc0188007001600c400f802f002a00dc74d822300a6444408b82fd0f320fd4202804d1c0a050c2fe806f021a03d40d3812b0066020436c8df90da61c742208123097e395424b861d217500c60058015006e088c029801f222200c402f811705fa03f4202804d1c0a3b5c2fe90ef079900c600f806f006e0054086800b00963a6c095836d1fca1b646fc83db14163f44070402f83ca00da00ac00b006e3a6c001801f02560e1c00a8007031207540184007805e069c003402f8256035c046805503aa00ba003c00b025601c40038e6d0da61d0c0ea80a7012203748418055075a0ddc29a82ea800f04ac0d38e6d0dae1b340d880dd09d6001a018c19902e2061c8918fe4805f01bc71e8eb5038900560058037070e005411183c300a64444031802f00620d1c0ee824a8063002c3b4805a805f002c420804b04460f0c888827700ba00c40c1805b005e13fc07d8ea080c7002c420803700a644440258387002a088c1e1801f03f60914031827700ba060c02d802f01ee03ec05c8175011e04f40da4063801600dc0299111048a07ec0258387002a000c00f80631d9215142a1806b1dde223c0748095051e105408440639092070c0da82a501a1005600582830efa00547534037801601a400f807900c60e1c08b8405003e01443c186d91cea061400589b900be)) (q (ReplayFast.packedGroup 3 0x6142b2801d2222004407c800f001a03d2007c00300023c540a7400d8002053c36c8df9000603e403883530da6099c38e83b3001e159400e91110022452409580330216051c0098b190a6e02c405980e5002a03cc00680d3021a0f7c25f8099092900561d9865d098a433a006d111227e1394006401382160102008c00301f2004c7a88185002a004427780968023000c095803306ca1d0436e801100fd0056005800300fa00048ad801509ca019c7a74015801607fc2b18fef002e387c125809b1c5a134c0134013800e01da008c00b10820f040018001020e047c0858e7d029100367a78002800f002c00181e51ea2) (ReplayFast.packedGroup 2 0x600240004003830a16440014001800202aa001c11900030014000800701ea04ac001810b006601fc3698dd91cb90006077856501d6003405e800b10820e1c4dc8001022e0ffc84283bd003a4444096802b049e07242ad400d8b02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24370 : (runProg 6 (evenMask 217) (s24370,get4 s24370 0) p24370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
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
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h36 h38 h52 h56 h68 h72 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4424,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1135,Z6150,Z1135,Z1135⟩,⟨(R u108 Z2200 108),Z7126,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3105⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5081,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1385 91),(R Z6628 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2376 u102 102),Z7396,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u56 Z3269 56)⟩,⟨⟨Z668,(R Z5377 u36 36),Z668,Z668⟩,⟨Z1540,(R Z6833 u68 68),Z1540,Z1540⟩,⟨(R Z2588 u116 116),(R (R Z7602 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3475⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5758 u36 36),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1814,Z6989,Z1814,Z1814⟩,⟨(R u56 (R u52 Z2860 52) 56),Z7767,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1183,Z6272,Z1183,Z1183⟩,⟨(R u108 Z2260 108),Z7158,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3172⟩,⟨⟨(R u72 Z382 72),Z5125,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1422 91),(R (R (R Z6735 u21 21) u68 68) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2416,Z7509,Z2416,Z2416⟩,Z3291⟩,⟨⟨(R u16 Z685 16),Z5442,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1571 27),(R (R Z6860 u68 68) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2646,(R (R Z7631 u21 21) u85 85),Z2646,Z2646⟩,Z3589⟩,⟨⟨Z916,Z5872,Z916,Z916⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z7014 u104 104),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u57 Z2924 57),(R Z7805 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4662,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u72 Z1235 72),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u37 Z2278 37),(R (R Z7321 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3197⟩,⟨⟨(R u10 Z475 10),(R Z5155 u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1499 u85 85),(R Z6773 u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2443,Z7552,Z2443,Z2443⟩,Z3321⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5493,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1641,Z6892,Z1641,Z1641⟩,⟨(R u101 Z2734 101),(R Z7665 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3641⟩,⟨⟨(R u91 Z971 91),(R (R Z6000 u68 68) u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1999 101),(R Z7060 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2946,Z7852,Z2946,Z2946⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4920,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u10 Z1319 10),(R Z6540 u104 104),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2329,Z7364,Z2329,Z2329⟩,Z3239⟩,⟨⟨(R u91 Z558 91),Z5261,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1515,(R (R (R Z6809 u21 21) u68 68) u85 85),Z1515,Z1515⟩,⟨(R u121 Z2532 121),(R (R Z7579 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3384⟩,⟨⟨(R Z773 u80 80),(R Z5616 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6951 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2804 u102 102),Z7736,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3718⟩,⟨⟨(R Z1037 u116 116),(R Z6072 u104 104),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u10 Z2135 10),(R (R Z7095 u21 21) u85 85),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z2981 121),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4464,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1139,Z6164,Z1139,Z1139⟩,⟨Z2209,Z7132,Z2209,Z2209⟩,(R u121 Z3132 121)⟩,⟨⟨(R u72 Z287 72),Z5086,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1390 91),Z6712,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2381 u102 102),(R (R Z7492 u21 21) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z5383,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1545,(R Z6842 u68 68),Z1545,Z1545⟩,⟨Z2592,(R (R (R Z7607 u21 21) u85 85) u104 104),Z2592,Z2592⟩,Z3538⟩,⟨⟨(R Z878 u85 85),(R Z5769 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6996,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u56 Z2867 56),(R Z7773 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4560 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1195 u85 85),Z6366,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2265 108),Z7165,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3180⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z5135,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1426 91),(R (R Z6740 u68 68) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2424,Z7525,Z2424,Z2424⟩,Z3297⟩,⟨⟨(R u10 Z689 10),Z5453,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1586 91),(R Z6871 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u56 (R u52 Z2652 52) 56),(R Z7644 u104 104),(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3599⟩,⟨⟨Z925,(R Z5960 u68 68),Z925,Z925⟩,⟨(R u37 Z1961 37),Z7026,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2932 121),(R Z7810 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z1244 72),(R (R Z6429 u21 21) u85 85),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u37 Z2291 37),Z7333,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3201⟩,⟨⟨(R u10 Z482 10),Z5175,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1503,(R Z6778 u68 68),Z1503,Z1503⟩,⟨(R u16 Z2450 16),Z7559,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3351⟩,⟨⟨(R u16 Z729 16),Z5571,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1653 u80 80),Z6898,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2753,Z7679,Z2753,Z2753⟩,Z3651⟩,⟨⟨Z985,(R Z6018 u68 68),Z985,Z985⟩,⟨(R u57 Z2076 57),Z7067,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2952 57),Z4148⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4980,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1355,Z6558,Z1355,Z1355⟩,⟨Z2345,Z7369,Z2345,Z2345⟩,Z3251⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z5314,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨Z1519,(R (R (R Z6815 u21 21) u68 68) u85 85),Z1519,Z1519⟩,⟨(R u52 Z2553 52),(R (R Z7586 u21 21) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3412⟩,⟨⟨(R u16 Z780 16),(R Z5710 u36 36),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1752,(R (R Z6961 u21 21) u85 85),Z1752,Z1752⟩,⟨(R u56 Z2810 56),(R Z7743 u104 104),(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3724⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z6090,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨Z2148,(R (R (R Z7099 u21 21) u85 85) u104 104),Z2148,Z2148⟩,(R u57 (R u27 Z3014 27) 57),Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4504,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u85 85),Z6249,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u108 Z2252 108),Z7139,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z322 u8 8),Z5095,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1394,(R Z6722 u68 68),Z1394,Z1394⟩,⟨Z2392,(R (R Z7498 u21 21) u85 85),Z2392,Z2392⟩,Z3277⟩,⟨⟨(R u10 Z676 10),Z5403,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1550,(R Z6847 u68 68),Z1550,Z1550⟩,⟨(R u52 Z2600 52),(R (R Z7618 u21 21) u85 85),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3564⟩,⟨⟨Z898,(R Z5774 u36 36),Z898,Z898⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7001 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 (R u52 Z2872 52) 56),Z7784,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩,Z3859⟩⟩,⟨⟨⟨Z35,(R Z4570 u36 36),Z35,Z35⟩,⟨(R u56 Z1208 56),Z6382,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u108 Z2269 108),Z7310,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3186⟩,⟨⟨(R u1 Z417 1),Z5141,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1430 91),(R Z6746 u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2431,Z7534,Z2431,Z2431⟩,Z3309⟩,⟨⟨Z706,(R Z5464 u36 36),Z706,Z706⟩,⟨(R u91 Z1596 91),(R Z6876 u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2662 52),Z7650,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3615⟩,⟨⟨Z931,(R (R (R Z5978 u21 21) u68 68) u85 85),Z931,Z931⟩,⟨(R u37 Z1971 37),Z7034,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2936 121),(R Z7817 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4724,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6460,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z7344,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3206⟩,⟨⟨(R u27 Z522 27),Z5190,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1507,(R Z6797 u68 68),Z1507,Z1507⟩,⟨Z2464,(R (R Z7569 u21 21) u85 85),Z2464,Z2464⟩,Z3359⟩,⟨⟨Z742,Z5596,Z742,Z742⟩,⟨(R Z1658 u80 80),Z6922,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2778 u38 38),Z7691,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3690⟩,⟨⟨(R u52 Z1002 52),(R Z6026 u68 68),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u121 Z2100 121),Z7085,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2973 121),Z4178⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5048,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1377 27),(R Z6572 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),(R Z7376 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3259⟩,⟨⟨Z640,Z5340,Z640,Z640⟩,⟨Z1526,(R Z6820 u68 68),Z1526,Z1526⟩,⟨Z2560,(R (R Z7591 u21 21) u85 85),Z2560,Z2560⟩,Z3420⟩,⟨⟨(R u16 Z787 16),Z5735,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1763 u102 102),(R (R Z6966 u21 21) u85 85),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2849,Z7754,Z2849,Z2849⟩,Z3746⟩,⟨⟨Z1109,Z6098,Z1109,Z1109⟩,⟨Z2160,Z7108,Z2160,Z2160⟩,(R u121 (R u91 Z3040 91) 121),(R Z4332 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4526,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1173,(R Z6261 u104 104),Z1173,Z1173⟩,⟨(R u108 Z2256 108),Z7144,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u72 Z332 72),Z5116,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1398 27),(R Z6729 u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,Z7503,Z2406,Z2406⟩,(R u56 Z3281 56)⟩,⟨⟨Z680,Z5432,Z680,Z680⟩,⟨(R u27 Z1558 27),(R Z6853 u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2639,(R (R Z7624 u21 21) u85 85),Z2639,Z2639⟩,Z3574⟩,⟨⟨Z907,(R Z5782 u36 36),Z907,Z907⟩,⟨(R u101 Z1897 101),Z7008,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z7790,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4584 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u56 Z1219 56),(R (R Z6413 u21 21) u85 85),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2273 108),Z7315,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3193⟩,⟨⟨(R u65 Z450 65),(R Z5150 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1494 u85 85),(R Z6768 u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2435,(R Z7541 u104 104),Z2435,Z2435⟩,(R Z3314 u120 120)⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z5470 u36 36),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u16 Z1620 16),(R Z6883 u68 68),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u37 Z2714 37),Z7657,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3633⟩,⟨⟨Z935,(R Z5990 u68 68),Z935,Z935⟩,⟨(R u101 Z1995 101),(R (R Z7055 u21 21) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2941 121),Z7840,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4908,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6509,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z7357,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3210⟩,⟨⟨(R u91 Z546 91),Z5221,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1511,(R Z6805 u68 68),Z1511,Z1511⟩,⟨(R u121 Z2516 121),(R (R Z7575 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3376⟩,⟨⟨Z768,Z5607,Z768,Z768⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6931,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2797,Z7721,Z2797,Z2797⟩,Z3706⟩,⟨⟨(R u52 Z1009 52),(R (R Z6052 u21 21) u85 85),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z2112,Z7090,Z2112,Z2112⟩,(R u121 Z2977 121),Z4204⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5076,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1381 91),(R Z6612 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2361,Z7387,Z2361,Z2361⟩,Z3264⟩,⟨⟨Z647,Z5366,Z647,Z647⟩,⟨Z1535,(R Z6826 u68 68),Z1535,Z1535⟩,⟨Z2584,(R (R Z7596 u21 21) u85 85),Z2584,Z2584⟩,Z3469⟩,⟨⟨(R u16 Z796 16),Z5751,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1799,(R Z6974 u104 104),Z1799,Z1799⟩,⟨(R Z2855 u120 120),Z7760,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3756⟩,⟨⟨Z1115,(R (R Z6118 u21 21) u85 85),Z1115,Z1115⟩,⟨(R Z2193 u44 44),Z7115,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u108 Z3090 108),Z4380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4428,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1136,Z6152,Z1136,Z1136⟩,⟨(R u108 Z2201 108),Z7128,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5082,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1387 91),Z6654,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2377 u102 102),(R (R Z7489 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3270⟩,⟨⟨Z669,(R Z5379 u36 36),Z669,Z669⟩,⟨Z1541,(R Z6836 u68 68),Z1541,Z1541⟩,⟨(R Z2589 u116 116),(R (R Z7603 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3489⟩,⟨⟨(R u65 Z859 65),(R Z5760 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1815,Z6992,Z1815,Z1815⟩,⟨(R u56 Z2862 56),Z7768,(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,Z6282,Z1184,Z1184⟩,⟨(R u108 Z2261 108),Z7160,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3174⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z5126,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1423 91),(R Z6736 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2417,Z7510,Z2417,Z2417⟩,Z3293⟩,⟨⟨(R u16 Z686 16),Z5443,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1580 91),(R (R Z6861 u68 68) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u56 (R u52 Z2648 52) 56),(R (R Z7632 u21 21) u85 85),(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3591⟩,⟨⟨Z918,Z5918,Z918,Z918⟩,⟨Z1958,(R Z7015 u104 104),Z1958,Z1958⟩,⟨(R u57 Z2929 57),(R Z7806 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4664,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1238,(R (R Z6425 u21 21) u85 85),Z1238,Z1238⟩,⟨(R u37 Z2281 37),(R (R Z7323 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3198⟩,⟨⟨(R u10 Z478 10),(R Z5156 u36 36),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1500,(R Z6774 u68 68),Z1500,Z1500⟩,⟨(R u16 Z2444 16),Z7554,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3322⟩,⟨⟨Z724,Z5506,Z724,Z724⟩,⟨Z1643,(R Z6893 u104 104),Z1643,Z1643⟩,⟨(R u101 Z2738 101),Z7673,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3642⟩,⟨⟨(R u91 Z977 91),(R Z6006 u68 68),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z2000 101),Z7062,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2947 57),Z4142⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4937,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u10 Z1324 10),Z6549,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2333,Z7365,Z2333,Z2333⟩,Z3240⟩,⟨⟨Z565,(R Z5276 u36 36),Z565,Z565⟩,⟨Z1516,(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),Z1516,Z1516⟩,⟨Z2537,(R (R (R Z7580 u21 21) u85 85) u104 104),Z2537,Z2537⟩,Z3385⟩,⟨⟨(R Z774 u80 80),(R Z5667 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6956,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7739,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3719⟩,⟨⟨(R (R Z1038 u68 68) u116 116),Z6078,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R Z2138 u44 44),(R (R Z7096 u21 21) u85 85),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2982 121),(R Z4276 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1140,Z6237,Z1140,Z1140⟩,⟨Z2222,Z7134,Z2222,Z2222⟩,(R u121 Z3136 121)⟩,⟨⟨Z290,Z5089,Z290,Z290⟩,⟨(R u91 Z1391 91),(R (R (R Z6718 u21 21) u68 68) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,(R (R (R Z7493 u21 21) u85 85) u104 104),Z2382,Z2382⟩,Z3274⟩,⟨⟨(R u16 Z673 16),Z5388,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1546,(R Z6843 u68 68),Z1546,Z1546⟩,⟨(R Z2593 u116 116),(R (R (R Z7609 u21 21) u85 85) u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3539⟩,⟨⟨Z883,(R Z5771 u36 36),Z883,Z883⟩,⟨(R u37 Z1879 37),Z6998,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2868 56),(R Z7774 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4561 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1199,Z6368,Z1199,Z1199⟩,⟨(R u108 Z2266 108),Z7166,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3181⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z5136,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1427 91),(R Z6742 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,Z7526,Z2427,Z2427⟩,Z3302⟩,⟨⟨(R u10 Z690 10),(R Z5454 u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1590 91),(R Z6872 u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7646,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3603⟩,⟨⟨Z927,(R Z5966 u68 68),Z927,Z927⟩,⟨(R u37 Z1962 37),Z7028,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2933 121),(R Z7811 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4676,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1249 u120 120),(R (R Z6430 u21 21) u85 85),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2296 37),Z7334,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3202⟩,⟨⟨(R u10 Z484 10),Z5176,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1504,(R (R (R Z6793 u21 21) u68 68) u85 85),Z1504,Z1504⟩,⟨(R u16 Z2451 16),Z7565,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3352⟩,⟨⟨(R u16 Z732 16),Z5587,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1655 u80 80),Z6900,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u56 Z2755 56),Z7680,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3661⟩,⟨⟨Z989,(R Z6020 u68 68),Z989,Z989⟩,⟨Z2086,(R (R Z7082 u21 21) u85 85),Z2086,Z2086⟩,(R u57 Z2953 57),(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5003,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1356 u74 74),Z6564,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2348,(R Z7371 u104 104),Z2348,Z2348⟩,Z3252⟩,⟨⟨(R u16 Z582 16),Z5316,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1520,(R (R (R Z6816 u21 21) u68 68) u85 85),Z1520,Z1520⟩,⟨(R u52 Z2554 52),(R (R Z7587 u21 21) u85 85),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3413⟩,⟨⟨(R u16 Z781 16),(R Z5712 u36 36),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1759 u102 102),(R (R Z6962 u21 21) u85 85),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u56 Z2811 56),(R Z7745 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3742⟩,⟨⟨Z1095,Z6092,Z1095,Z1095⟩,⟨(R u108 Z2154 108),(R (R Z7101 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 (R u27 Z3015 27) 57),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1146 u85 85),Z6250,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u108 Z2253 108),Z7140,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z323 u8 8),Z5099,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1395 27),(R (R Z6723 u68 68) u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,(R (R Z7499 u21 21) u85 85),Z2401,Z2401⟩,(R u56 Z3278 56)⟩,⟨⟨(R u10 Z677 10),Z5405,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1551,(R (R Z6848 u68 68) u104 104),Z1551,Z1551⟩,⟨(R u52 Z2604 52),(R (R Z7620 u21 21) u85 85),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3566⟩,⟨⟨Z901,(R Z5776 u36 36),Z901,Z901⟩,⟨(R u101 Z1894 101),Z7003,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2873 56),Z7786,(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4572 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 Z1210 56),(R (R Z6401 u21 21) u85 85),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u108 Z2270 108),Z7311,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3187⟩,⟨⟨(R u1 Z424 1),Z5145,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1446,(R Z6747 u68 68),Z1446,Z1446⟩,⟨Z2432,Z7537,Z2432,Z2432⟩,(R Z3311 u120 120)⟩,⟨⟨Z707,(R Z5466 u36 36),Z707,Z707⟩,⟨(R u91 Z1597 91),(R Z6877 u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 (R u52 Z2665 52) 56),(R Z7652 u104 104),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩,Z3619⟩,⟨⟨Z932,(R (R (R Z5980 u21 21) u68 68) u85 85),Z932,Z932⟩,⟨(R u37 Z1972 37),Z7035,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2938 121),Z7834,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4726,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6464 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2311 101),Z7347,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3207⟩,⟨⟨(R u27 Z531 27),Z5211,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1508,(R (R Z6798 u68 68) u104 104),Z1508,Z1508⟩,⟨(R u108 Z2467 108),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3372⟩,⟨⟨Z761,(R Z5598 u36 36),Z761,Z761⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6924 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2784,Z7694,Z2784,Z2784⟩,Z3691⟩,⟨⟨Z1003,(R Z6028 u68 68),Z1003,Z1003⟩,⟨(R u121 Z2102 121),Z7086,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2974 121),Z4184⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5072,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1378 91),Z6600,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z7383,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3260⟩,⟨⟨Z642,(R Z5342 u36 36),Z642,Z642⟩,⟨Z1529,(R (R Z6821 u68 68) u104 104),Z1529,Z1529⟩,⟨Z2573,(R (R Z7592 u21 21) u85 85),Z2573,Z2573⟩,Z3441⟩,⟨⟨(R u16 Z789 16),Z5736,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1765,(R (R Z6968 u21 21) u85 85),Z1765,Z1765⟩,⟨Z2850,Z7756,Z2850,Z2850⟩,Z3749⟩,⟨⟨Z1112,Z6100,Z1112,Z1112⟩,⟨(R Z2168 u74 74),Z7109,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 (R u91 Z3041 91) 121),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1180,(R Z6264 u104 104),Z1180,Z1180⟩,⟨(R u108 Z2257 108),(R Z7146 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3155⟩,⟨⟨(R u72 Z334 72),(R Z5117 u36 36),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1399 27),(R Z6730 u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2409,(R Z7504 u104 104),Z2409,Z2409⟩,(R u56 Z3282 56)⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R Z5433 u36 36),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u27 Z1560 27),(R Z6855 u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2641 u116 116),(R (R Z7625 u21 21) u85 85),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3575⟩,⟨⟨Z908,(R Z5788 u36 36),Z908,Z908⟩,⟨(R u101 Z1898 101),(R Z7010 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z7794,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4588 u36 36),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u72 Z1230 72),(R (R Z6414 u21 21) u85 85),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2274 108),Z7317,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3194⟩,⟨⟨(R Z455 u74 74),(R Z5151 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1495 u85 85),(R Z6769 u68 68),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2437,(R Z7543 u104 104),Z2437,Z2437⟩,(R Z3315 u120 120)⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z5472 u36 36),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u16 Z1622 16),(R (R Z6888 u21 21) u85 85),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2722 u21 21),(R Z7661 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3635⟩,⟨⟨(R u27 Z941 27),(R Z5994 u68 68),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1996 101),Z7057,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2942 121),Z7842,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4910,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6512,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z7359,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3211⟩,⟨⟨(R u91 Z550 91),Z5236,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1512,(R (R (R Z6806 u21 21) u68 68) u85 85),Z1512,Z1512⟩,⟨(R u121 Z2519 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3378⟩,⟨⟨Z770,(R Z5608 u36 36),Z770,Z770⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6946 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7724,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3707⟩,⟨⟨Z1016,Z6066,Z1016,Z1016⟩,⟨Z2117,Z7092,Z2117,Z2117⟩,(R u121 Z2978 121),Z4208⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5077,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1382 91),(R Z6620 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2365,Z7389,Z2365,Z2365⟩,Z3265⟩,⟨⟨Z657,(R Z5373 u36 36),Z657,Z657⟩,⟨Z1537,(R Z6827 u68 68),Z1537,Z1537⟩,⟨Z2585,(R (R (R Z7597 u21 21) u85 85) u104 104),Z2585,Z2585⟩,Z3470⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5752,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1801,Z6977,Z1801,Z1801⟩,⟨(R Z2856 u120 120),Z7761,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3757⟩,⟨⟨Z1132,Z6130,Z1132,Z1132⟩,⟨(R Z2194 u44 44),Z7119,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u108 Z3094 108),(R Z4384 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4432 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1137,Z6160,Z1137,Z1137⟩,⟨(R u108 Z2205 108),(R Z7129 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z272 u38 38),Z5083,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1388 91),Z6668,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2379 u102 102),(R (R Z7490 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3271⟩,⟨⟨Z670,(R Z5380 u36 36),Z670,Z670⟩,⟨Z1542,(R Z6837 u68 68),Z1542,Z1542⟩,⟨(R Z2590 u116 116),(R (R Z7604 u21 21) u85 85),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3491⟩,⟨⟨(R u65 Z866 65),(R Z5767 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1817,(R Z6993 u104 104),Z1817,Z1817⟩,⟨(R u56 (R u52 Z2864 52) 56),(R Z7770 u104 104),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4552,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,Z6284,Z1193,Z1193⟩,⟨(R u108 Z2262 108),Z7161,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3178⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z5127,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨(R u91 Z1424 91),(R Z6737 u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,Z7522,Z2418,Z2418⟩,Z3294⟩,⟨⟨(R u16 Z687 16),(R Z5444 u36 36),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1584 91),(R (R Z6862 u68 68) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2649 52),Z7640,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3594⟩,⟨⟨Z922,(R Z5954 u68 68),Z922,Z922⟩,⟨(R u37 Z1959 37),Z7024,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2930 121),(R Z7807 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4668,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u72 Z1239 72),(R (R Z6426 u21 21) u85 85),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u37 Z2285 37),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3199⟩,⟨⟨(R u10 Z480 10),Z5162,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1501,(R Z6776 u68 68),Z1501,Z1501⟩,⟨(R u16 Z2445 16),Z7555,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3339⟩,⟨⟨(R u16 Z726 16),Z5508,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1647,Z6895,Z1647,Z1647⟩,⟨(R u101 Z2740 101),Z7675,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3644⟩,⟨⟨(R u91 Z980 91),(R Z6010 u68 68),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7065,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z2950 57),Z4144⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4955,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1329,Z6550,Z1329,Z1329⟩,⟨Z2341,Z7367,Z2341,Z2341⟩,Z3245⟩,⟨⟨(R u16 Z570 16),Z5297,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1517,(R (R (R Z6812 u21 21) u68 68) u85 85),Z1517,Z1517⟩,⟨Z2541,(R (R Z7583 u21 21) u85 85),Z2541,Z2541⟩,Z3386⟩,⟨⟨(R Z775 u80 80),(R Z5671 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6957,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2806,Z7740,Z2806,Z2806⟩,Z3721⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z6082,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u108 Z2144 108),(R (R Z7097 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 (R u27 Z3003 27) 57),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4476 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1141,(R (R Z6241 u21 21) u85 85),Z1141,Z1141⟩,⟨(R u108 Z2250 108),Z7135,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z298 u102 102),Z5090,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1392 91),(R Z6719 u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2388,(R (R Z7495 u21 21) u85 85),Z2388,Z2388⟩,(R u56 Z3275 56)⟩,⟨⟨(R u16 Z674 16),Z5401,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1547,(R Z6845 u68 68),Z1547,Z1547⟩,⟨Z2594,(R (R (R Z7610 u21 21) u85 85) u104 104),Z2594,Z2594⟩,Z3540⟩,⟨⟨Z894,(R Z5772 u36 36),Z894,Z894⟩,⟨(R u37 Z1881 37),Z6999,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u56 (R u52 Z2870 52) 56),(R Z7775 u104 104),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4564 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1201,(R Z6369 u104 104),Z1201,Z1201⟩,⟨(R u108 Z2267 108),Z7170,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3182⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z5138 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1428 91),(R Z6743 u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2429,Z7528,Z2429,Z2429⟩,Z3303⟩,⟨⟨Z691,Z5462,Z691,Z691⟩,⟨(R u91 Z1591 91),(R Z6873 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 (R u52 Z2658 52) 56),Z7647,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3613⟩,⟨⟨Z929,(R Z5968 u68 68),Z929,Z929⟩,⟨(R u37 Z1969 37),Z7029,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2934 121),(R Z7815 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4072⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4684,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1254,(R (R Z6438 u21 21) u85 85),Z1254,Z1254⟩,⟨(R u101 Z2304 101),(R Z7335 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3203⟩,⟨⟨(R u10 Z485 10),Z5180,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1505,(R Z6794 u68 68),Z1505,Z1505⟩,⟨(R u16 Z2455 16),(R (R Z7567 u21 21) u85 85),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3353⟩,⟨⟨(R u16 Z733 16),Z5591,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R Z1656 u80 80),Z6920,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 Z2764 56),Z7685,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3663⟩,⟨⟨(R u52 Z999 52),(R Z6022 u68 68),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u121 Z2093 121),Z7083,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2956 57),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5014 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1357 u74 74),Z6566,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2350 u38 38),(R Z7372 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3257⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),(R Z5317 u36 36),(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨Z1521,(R (R (R Z6817 u21 21) u68 68) u85 85),Z1521,Z1521⟩,⟨(R u52 Z2556 52),(R (R Z7588 u21 21) u85 85),(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3415⟩,⟨⟨(R u16 Z783 16),(R Z5715 u36 36),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1760 u102 102),(R (R (R Z6963 u21 21) u85 85) u104 104),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u56 Z2815 56),(R Z7746 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3743⟩,⟨⟨Z1106,Z6094,Z1106,Z1106⟩,⟨(R u108 Z2155 108),(R (R Z7102 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 (R u91 Z3029 91) 121),Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4516 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z6254,Z1148,Z1148⟩,⟨(R u108 Z2254 108),Z7142,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z324 u8 8),Z5101,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1396 27),(R Z6726 u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2404,(R (R Z7500 u21 21) u85 85),Z2404,Z2404⟩,(R u56 Z3279 56)⟩,⟨⟨(R u10 Z678 10),Z5409,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1552,(R Z6850 u68 68),Z1552,Z1552⟩,⟨Z2632,(R (R Z7621 u21 21) u85 85),Z2632,Z2632⟩,Z3569⟩,⟨⟨Z904,(R Z5778 u36 36),Z904,Z904⟩,⟨(R u101 Z1895 101),Z7004,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2875 56),Z7788,(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4578 u36 36),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u56 Z1214 56),(R (R Z6402 u21 21) u85 85),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2271 108),(R Z7312 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3188⟩,⟨⟨(R u65 Z443 65),Z5146,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1469 u21 21),(R (R (R Z6766 u21 21) u68 68) u85 85),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2433,Z7538,Z2433,Z2433⟩,(R Z3312 u120 120)⟩,⟨⟨Z717,(R Z5467 u36 36),Z717,Z717⟩,⟨(R u91 Z1598 91),(R Z6881 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2700,Z7654,Z2700,Z2700⟩,Z3620⟩,⟨⟨Z933,(R Z5984 u68 68),Z933,Z933⟩,⟨(R u37 Z1973 37),Z7036,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),Z7835,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4728,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6476,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),Z7351,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3208⟩,⟨⟨(R u91 Z541 91),Z5214,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1509,(R Z6800 u68 68),Z1509,Z1509⟩,⟨(R u108 Z2473 108),(R (R Z7572 u21 21) u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3373⟩,⟨⟨Z764,Z5600,Z764,Z764⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6926,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2786,Z7699,Z2786,Z2786⟩,Z3692⟩,⟨⟨(R u52 Z1005 52),Z6032,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u121 Z2106 121),(R Z7087 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2975 121),Z4188⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5073,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1379 91),(R Z6606 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),Z7385,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3262⟩,⟨⟨Z643,(R Z5353 u36 36),Z643,Z643⟩,⟨Z1530,(R Z6823 u68 68),Z1530,Z1530⟩,⟨Z2574,(R (R Z7594 u21 21) u85 85),Z2574,Z2574⟩,Z3443⟩,⟨⟨(R u16 Z790 16),Z5737,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1787 u36 36),(R (R Z6969 u21 21) u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2853 u120 120),Z7757,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3750⟩,⟨⟨Z1113,Z6114,Z1113,Z1113⟩,⟨Z2170,(R Z7110 u104 104),Z2170,Z2170⟩,Z3052,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4542,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,Z6269,Z1181,Z1181⟩,⟨(R u108 Z2258 108),(R Z7147 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3158⟩,⟨⟨(R u72 Z335 72),Z5120,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1404 27),(R Z6732 u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2411,Z7506,Z2411,Z2411⟩,Z3283⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z5437,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u27 Z1564 27),(R (R Z6857 u68 68) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2642 u116 116),(R (R Z7626 u21 21) u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3578⟩,⟨⟨Z909,Z5851,Z909,Z909⟩,⟨(R u101 Z1899 101),(R Z7011 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2879 56),Z7795,(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1232,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1232,Z1232⟩,⟨(R u108 Z2275 108),Z7318,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3195⟩,⟨⟨(R u10 Z471 10),(R Z5152 u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1496,(R Z6770 u68 68),Z1496,Z1496⟩,⟨Z2438,(R Z7544 u104 104),Z2438,Z2438⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z721 u80 80),Z5481,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u16 Z1626 16),Z6889,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u101 Z2729 101),(R Z7662 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3637⟩,⟨⟨(R u27 Z954 27),(R Z5996 u68 68),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1997 101),Z7058,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2943 121),Z7846,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4915,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6538 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z7360,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3219⟩,⟨⟨(R u91 Z554 91),Z5247,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1513,(R (R (R Z6807 u21 21) u68 68) u85 85),Z1513,Z1513⟩,⟨(R u121 Z2525 121),(R (R Z7577 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3380⟩,⟨⟨(R Z771 u80 80),(R Z5610 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6947,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7733 u104 104),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3713⟩,⟨⟨Z1026,Z6068,Z1026,Z1026⟩,⟨(R u10 Z2124 10),Z7093,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2979 121),Z4212⟩⟩,⟨⟨⟨Z247,(R Z5078 u36 36),Z247,Z247⟩,⟨(R u91 Z1383 91),(R Z6624 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2371,Z7391,Z2371,Z2371⟩,(R u56 Z3266 56)⟩,⟨⟨Z665,(R Z5375 u36 36),Z665,Z665⟩,⟨Z1538,(R Z6829 u68 68),Z1538,Z1538⟩,⟨Z2586,(R (R Z7599 u21 21) u85 85),Z2586,Z2586⟩,Z3471⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z5754 u36 36),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1812,Z6982,Z1812,Z1812⟩,⟨(R Z2857 u120 120),Z7762,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3763⟩,⟨⟨Z1133,Z6136,Z1133,Z1133⟩,⟨(R u108 Z2197 108),Z7122,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u108 Z3097 108),Z4412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4444,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1138,Z6162,Z1138,Z1138⟩,⟨Z2207,Z7131,Z2207,Z2207⟩,(R u57 Z3118 57)⟩,⟨⟨(R u72 Z285 72),Z5085,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1389 91),Z6678,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2380 u102 102),(R (R Z7491 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u56 Z3272 56)⟩,⟨⟨Z671,(R Z5381 u36 36),Z671,Z671⟩,⟨Z1543,(R (R Z6840 u68 68) u104 104),Z1543,Z1543⟩,⟨(R Z2591 u116 116),(R (R (R Z7606 u21 21) u85 85) u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3495⟩,⟨⟨(R u65 Z872 65),(R Z5768 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u108 Z1846 108),Z6995,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 (R u52 Z2865 52) 56),(R Z7771 u104 104),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4556 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1194,(R (R Z6349 u21 21) u85 85),Z1194,Z1194⟩,⟨(R u108 Z2263 108),Z7164,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3179⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z5131,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u91 Z1425 91),(R Z6738 u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2420,(R Z7523 u104 104),Z2420,Z2420⟩,Z3296⟩,⟨⟨(R u10 Z688 10),Z5452,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1585 91),(R Z6869 u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2651 52),Z7643,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3596⟩,⟨⟨Z924,(R Z5958 u68 68),Z924,Z924⟩,⟨(R u37 Z1960 37),Z7025,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2931 121),(R Z7809 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4669,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u72 Z1241 72),(R (R Z6428 u21 21) u85 85),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z2290 37),(R (R Z7331 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3200⟩,⟨⟨(R u10 Z481 10),Z5164,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1502,(R Z6777 u68 68),Z1502,Z1502⟩,⟨Z2449,Z7558,Z2449,Z2449⟩,Z3341⟩,⟨⟨(R u16 Z728 16),(R Z5550 u36 36),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1650,Z6896,Z1650,Z1650⟩,⟨(R Z2748 u85 85),Z7676,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3645⟩,⟨⟨(R u91 Z982 91),(R Z6012 u68 68),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u57 Z2067 57),Z7066,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2951 57),Z4146⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4979,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1354 u74 74),Z6551,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2342,Z7368,Z2342,Z2342⟩,Z3246⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z5312,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨Z1518,(R (R (R Z6813 u21 21) u68 68) u85 85),Z1518,Z1518⟩,⟨(R u52 Z2545 52),(R (R Z7585 u21 21) u85 85),(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3390⟩,⟨⟨(R u16 Z778 16),(R Z5708 u36 36),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1737 u38 38),(R (R Z6960 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2808 56),(R Z7742 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3722⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z6084,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u108 Z2145 108),(R (R Z7098 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 (R u27 Z3012 27) 57),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1142 u85 85),(R (R Z6242 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z2251 108),Z7136,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z300,Z5091,Z300,Z300⟩,⟨(R u91 Z1393 91),(R Z6721 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2389,(R (R Z7496 u21 21) u85 85),Z2389,Z2389⟩,Z3276⟩,⟨⟨(R u16 Z675 16),Z5402,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1548,(R Z6846 u68 68),Z1548,Z1548⟩,⟨(R u52 Z2597 52),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3563⟩,⟨⟨Z896,(R Z5773 u36 36),Z896,Z896⟩,⟨(R u37 Z1885 37),Z7000,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 (R u52 Z2871 52) 56),Z7782,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4568 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u56 Z1205 56),(R Z6371 u104 104),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u108 Z2268 108),Z7171,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3184⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z5139,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1429 91),(R Z6745 u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2430,(R Z7531 u104 104),Z2430,Z2430⟩,Z3306⟩,⟨⟨Z705,Z5463,Z705,Z705⟩,⟨(R u91 Z1592 91),(R Z6875 u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7649,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,Z3614⟩,⟨⟨Z930,(R Z5974 u68 68),Z930,Z930⟩,⟨(R u37 Z1970 37),Z7030,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2935 121),(R Z7816 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4076⟩⟩,⟨⟨⟨Z88,Z4700,Z88,Z88⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6441 u21 21) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z7337,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3204⟩,⟨⟨(R u27 Z518 27),Z5184,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1506,(R Z6796 u68 68),Z1506,Z1506⟩,⟨(R u108 Z2462 108),(R (R Z7568 u21 21) u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3355⟩,⟨⟨Z739,Z5595,Z739,Z739⟩,⟨(R Z1657 u80 80),Z6921,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u56 Z2768 56),Z7688,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3689⟩,⟨⟨Z1001,(R Z6024 u68 68),Z1001,Z1001⟩,⟨(R u121 Z2096 121),Z7084,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2972,Z4156⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5020 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1358 u74 74),(R Z6570 u104 104),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2351 u38 38),(R Z7375 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3258⟩,⟨⟨Z639,Z5337,Z639,Z639⟩,⟨Z1525,(R Z6819 u68 68),Z1525,Z1525⟩,⟨(R u52 Z2557 52),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3417⟩,⟨⟨(R u16 Z784 16),(R Z5716 u36 36),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1761 u102 102),(R (R Z6965 u21 21) u85 85),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2843,(R Z7747 u104 104),Z2843,Z2843⟩,Z3745⟩,⟨⟨Z1107,Z6096,Z1107,Z1107⟩,⟨(R u108 Z2157 108),(R (R Z7104 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4520,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1170 u21 21),Z6257,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2255 108),Z7143,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u72 Z331 72),Z5115,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1397 27),(R Z6728 u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2405,Z7502,Z2405,Z2405⟩,Z3280⟩,⟨⟨Z679,Z5431,Z679,Z679⟩,⟨(R u27 Z1554 27),(R Z6851 u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2636,(R (R Z7622 u21 21) u85 85),Z2636,Z2636⟩,Z3570⟩,⟨⟨Z906,(R Z5780 u36 36),Z906,Z906⟩,⟨(R u101 Z1896 101),Z7007,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z7789,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4580 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 Z1216 56),(R (R Z6405 u21 21) u85 85),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u108 Z2272 108),Z7314,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3192⟩,⟨⟨(R u65 Z447 65),Z5147,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1483,(R Z6767 u68 68),Z1483,Z1483⟩,⟨Z2434,(R Z7540 u104 104),Z2434,Z2434⟩,Z3313⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z5468 u36 36),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1606,(R Z6882 u68 68),Z1606,Z1606⟩,⟨(R u37 Z2712 37),Z7655,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3632⟩,⟨⟨Z934,(R Z5986 u68 68),Z934,Z934⟩,⟨(R u37 Z1974 37),Z7054,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2940 121),Z7836,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4905,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6484,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),(R Z7354 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3209⟩,⟨⟨(R u91 Z544 91),Z5215,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1510,(R Z6804 u68 68),Z1510,Z1510⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7573 u21 21) u85 85),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3375⟩,⟨⟨Z765,Z5605,Z765,Z765⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6929,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2788,(R Z7709 u104 104),Z2788,Z2788⟩,Z3696⟩,⟨⟨(R u52 Z1008 52),(R (R Z6050 u21 21) u85 85),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u121 Z2109 121),Z7089,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2976 121),Z4196⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5075,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1380 91),(R Z6608 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2358,Z7386,Z2358,Z2358⟩,Z3263⟩,⟨⟨Z645,(R Z5363 u36 36),Z645,Z645⟩,⟨Z1534,(R Z6824 u68 68),Z1534,Z1534⟩,⟨Z2577,(R (R Z7595 u21 21) u85 85),Z2577,Z2577⟩,Z3446⟩,⟨⟨(R u16 Z793 16),Z5750,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1788 u36 36),(R (R Z6970 u21 21) u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2854 u120 120),Z7758,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3752⟩,⟨⟨Z1114,(R (R Z6117 u21 21) u85 85),Z1114,Z1114⟩,⟨Z2181,Z7112,Z2181,Z2181⟩,(R Z3075 u44 44),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4544,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,Z6270,Z1182,Z1182⟩,⟨(R u108 Z2259 108),(R Z7149 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3168⟩,⟨⟨Z352,Z5124,Z352,Z352⟩,⟨(R u91 Z1421 91),(R Z6734 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2412,Z7507,Z2412,Z2412⟩,(R u56 Z3284 56)⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z5441,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u27 Z1570 27),(R (R Z6858 u68 68) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2644 u116 116),(R (R Z7630 u21 21) u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3579⟩,⟨⟨Z913,Z5854,Z913,Z913⟩,⟨(R u101 Z1901 101),(R Z7013 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2915 57),(R Z7803 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u72 Z1233 72),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2276,(R (R Z7320 u21 21) u85 85),Z2276,Z2276⟩,Z3196⟩,⟨⟨(R u10 Z472 10),(R Z5154 u36 36),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1498 u85 85),(R (R Z6771 u68 68) u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u16 Z2439 16),(R Z7545 u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3317⟩,⟨⟨(R Z722 u74 74),Z5487,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1628,Z6891,Z1628,Z1628⟩,⟨(R u101 Z2732 101),(R Z7664 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3639⟩,⟨⟨(R u91 Z967 91),(R (R Z5998 u68 68) u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1998 101),Z7059,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2945 121),Z7848,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4918,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R Z6539 u104 104),Z1307,Z1307⟩,⟨Z2325,Z7361,Z2325,Z2325⟩,Z3233⟩,⟨⟨(R u91 Z557 91),Z5257,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1514,(R (R (R Z6808 u21 21) u68 68) u85 85),Z1514,Z1514⟩,⟨(R u121 Z2529 121),(R (R Z7578 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩,⟨⟨(R Z772 u80 80),(R Z5612 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1712,Z6950,Z1712,Z1712⟩,⟨(R (R Z2803 u102 102) u120 120),Z7735,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3716⟩,⟨⟨(R Z1036 u68 68),(R Z6070 u104 104),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z2134,Z7094,Z2134,Z2134⟩,(R u121 Z2980 121),(R Z4216 u36 36)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5079,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R Z6626 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,Z7395,Z2374,Z2374⟩,Z3267⟩,⟨⟨Z666,(R Z5376 u36 36),Z666,Z666⟩,⟨Z1539,(R Z6830 u68 68),Z1539,Z1539⟩,⟨Z2587,(R (R Z7600 u21 21) u85 85),Z2587,Z2587⟩,Z3472⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5756 u36 36),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1813,Z6986,Z1813,Z1813⟩,⟨Z2858,Z7766,Z2858,Z2858⟩,Z3803⟩,⟨⟨Z1134,Z6146,Z1134,Z1134⟩,⟨(R u108 Z2198 108),Z7125,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R Z3100 u116 116),Z4416⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24370 ok24370)
