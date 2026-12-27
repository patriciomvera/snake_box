import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s22900 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 57349) (lf 57349)) (node (lf 101716705222821) (lf 9150449846254446313516) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026937276495052932) (lf 84667764391962) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 70926084186161)) (node (node (lf 221195) (lf 878307490654584856) (lf 221195) (lf 221195)) (node (lf 855780697969049742) (lf 16576643114) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698569875) (lf 13288128554) (lf 14698569875) (lf 14698569875)) (lf 13872528070710259515448)) (node (node (lf 5838725143) (lf 1135017070347386952) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 108857020432392) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1071965570348056646) (lf 1826911) (lf 1826911)) (lf 8658083961)) (node (node (lf 253977) (lf 900822190525055034) (lf 253977) (lf 253977)) (node (lf 106115557187741) (lf 1062926485121892364) (lf 106115557187741) (lf 106115557187741)) (lf 1108016365720846534) (lf 3178785))) (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 59926672416811) (lf 7084387492795500675124) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120453641) (lf 10335518746) (lf 44535120453641) (lf 44535120453641)) (lf 811091)) (node (node (lf 9961593105864873598986) (lf 116558702665812) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11216124826914795126824) (lf 1153057307581481030) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16443416725) (lf 7231970450385677025328) (lf 16443416725) (lf 16443416725)) (lf 16980599003)) (node (node (lf 3825410069) (lf 1144050654123114616) (lf 3825410069) (lf 3825410069)) (node (lf 3825639449) (lf 15972810760) (lf 3825639449) (lf 3825639449)) (node (lf 6376104017) (lf 1071978764487606352) (lf 6376104017) (lf 6376104017)) (lf 141304359002305)) (node (node (lf 29140078370853) (lf 1117009266290393172) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 792711605917188110) (lf 8523358271) (lf 8523358271)) (lf 1941613) (lf 3457327))) (node (node (node (lf 2483134469) (lf 3211631) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 9371909869724328706120) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925315) (lf 103365099356196) (lf 1925315) (lf 1925315)) (lf 2007157)) (node (node (lf 10134659219) (lf 1116999921515298860) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607913) (lf 16577839214) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711868617) (lf 140749300564016) (lf 16711868617) (lf 16711868617)) (lf 114852675792886373586534460)) (node (node (lf 8043492070650799079562) (lf 774711505353801768) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9150449853405299277976) (lf 738667310071709708) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15504007331) (lf 3293443)) (node (node (lf 125906229436549) (lf 1144052854287220860) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 693635711844433940) (lf 17114325151) (lf 17114325151)) (lf 1080994218402152620) (lf 3359035))) (node (node (node (lf 1543626759) (lf 3473785) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 9529876494) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972615) (lf 1153011673151012900) (lf 14966972615) (lf 14966972615)) (lf 16980549845)) (node (node (lf 99516071190675) (lf 1026927930309902400) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 846766893925957640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087635) (lf 1153029265336959044) (lf 6376087635) (lf 6376087635)) (lf 115457138711701987074490430)) (node (node (lf 2080563215) (lf 954857689472204844) (lf 2080563215) (lf 2080563215)) (node (lf 1126004372998078618) (lf 882782498147827724) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 130307497435301) (lf 3162383)) (node (node (lf 11745419427) (lf 9298023796645367906344) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 891794096254402580) (lf 565315) (lf 565315)) (lf 140203907735727) (lf 3227973)))) (node (node (node (node (lf 155655) (lf 3391829) (lf 155655) (lf 155655)) (node (lf 101166882300070) (lf 9371846803936382615596) (lf 101166882300070) (lf 101166882300070)) (node (lf 98530627489893313900199942) (lf 96767358402586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 141303419363565)) (node (node (lf 1269899) (lf 1144021517937393688) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715618958) (lf 96763197677616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 655402) (lf 46734814781461) (lf 46734814781461)) (lf 16712114361)) (node (node (lf 10268893319) (lf 1144030866671910996) (lf 10268893319) (lf 10268893319)) (node (lf 1564851) (lf 122052099571720) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 129755660517446) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590897)) (node (node (lf 1335331) (lf 1135009371148746810) (lf 1335331) (lf 1335331)) (node (lf 106115557138605) (lf 129751768203276) (lf 106115557138605) (lf 106115557138605)) (lf 9076870067985174806694) (lf 3227941))) (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 33538124898317) (lf 9371810779537410097204) (lf 33538124898317) (lf 33538124898317)) (node (lf 745551) (lf 140747824168986) (lf 745551) (lf 745551)) (lf 2007267)) (node (node (lf 13892837519) (lf 136349911965816) (lf 13892837519) (lf 13892837519)) (node (lf 11879702701) (lf 974928) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672278) (lf 891809489417191472) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846250171)) (node (node (lf 101165338640532) (lf 954848893110747160) (lf 101165338640532) (lf 101165338640532)) (node (lf 3825541145) (lf 78074720927756) (lf 3825541145) (lf 3825541145)) (node (lf 778321) (lf 1071986461069115472) (lf 778321) (lf 778321)) (lf 141304224751857)) (node (node (lf 88253503491431971867082756) (lf 1144031963566293078) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 107761669537806) (lf 4228243487) (lf 4228243487)) (lf 68726792429613) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 9372081006510169096264) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053962173398139018) (lf 891802891542118436) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 8121131061)) (node (node (lf 14161240211) (lf 878307492533633076) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 76971988058120) (lf 434227) (lf 434227)) (node (lf 14295834777) (lf 8707755018878469062716) (lf 14295834777) (lf 14295834777)) (lf 141304224719085)) (node (node (lf 86322065875085) (lf 864783497901375528) (lf 86322065875085) (lf 86322065875085)) (node (lf 67624059232299) (lf 846753699786473484) (lf 67624059232299) (lf 67624059232299)) (lf 59930162520133) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 6641602578033813061672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8657575985) (lf 90169885884436) (lf 8657575985) (lf 8657575985)) (lf 1957999) (lf 3178813))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 16577101844) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972559) (lf 140748495257636) (lf 14966972559) (lf 14966972559)) (lf 16443416757)) (node (node (lf 99516071190661) (lf 1116998270033264704) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 1071946878649925640) (lf 101716973625493) (lf 101716973625493)) (node (lf 8255135771) (lf 122058944790596) (lf 8255135771) (lf 8255135771)) (lf 141304358887615)) (node (node (lf 87421577519247) (lf 1135001674567352364) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311931) (lf 891789698207891468) (lf 68723839311931) (lf 68723839311931)) (lf 1062975421309026468) (lf 3293455)) (node (node (lf 15503515783) (lf 9372080988917983051816) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 9932767252) (lf 1728707) (lf 1728707)) (lf 8855513644349823500462) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 9150611975841031946284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007083520135) (lf 891797393983979546) (lf 127007083520135) (lf 127007083520135)) (lf 132507124990128)) (node (node (lf 147337511018506) (lf 94568470110252) (lf 147337511018506) (lf 147337511018506)) (node (lf 62125695688749) (lf 16577429564) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135043605) (lf 122052099670058) (lf 64327135043605) (lf 64327135043605)) (lf 8523849851)) (node (node (lf 10671546503) (lf 1135032463510175844) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 140746078945288) (lf 2023615) (lf 2023615)) (node (lf 140202699612319) (lf 9445795924111591833670) (lf 140202699612319) (lf 140202699612319)) (lf 70926889525313)) (node (node (lf 11208532131) (lf 954873082634993736) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 81373390077966) (lf 139101174472877) (lf 139101174472877)) (lf 8255299691) (lf 3424553))) (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 9371810782835944980538) (lf 26941055082509) (lf 26941055082509)) (node (lf 876611) (lf 90166127837220) (lf 876611) (lf 876611)) (lf 2023603)) (node (node (lf 11812323468) (lf 900827139132686376) (lf 11812323468) (lf 11812323468)) (node (lf 132504104607919) (lf 753715) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038103) (lf 11811815472) (lf 14967038103) (lf 14967038103)) (lf 70926889492573)) (node (node (lf 10404368998033136959498) (lf 7822203197156533583896) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416622761) (lf 7305604284502109274124) (lf 12416622761) (lf 12416622761)) (node (lf 1056861) (lf 1153043558988234844) (lf 1056861) (lf 1056861)) (lf 1157564759124410608)) (node (node (lf 125905424130211) (lf 1080990364876013670) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575599) (lf 1062927584633421838) (lf 12953575599) (lf 12953575599)) (lf 13429788191944845590572) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3473779) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884109) (lf 76971183071244) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747535) (lf 999889283538616356) (lf 7449747535) (lf 7449747535)) (lf 7852564565)) (node (node (lf 46730922074131) (lf 1080971125033140276) (lf 46730922074131) (lf 46730922074131)) (node (lf 1482931) (lf 738671705165299720) (lf 1482931) (lf 1482931)) (node (lf 136353804877976) (lf 129754989428796) (lf 136353804877976) (lf 136353804877976)) (lf 1153060609606975676)) (node (node (lf 103364630364308) (lf 1116985077034582056) (lf 103364630364308) (lf 103364630364308)) (node (lf 94905178124558541550665754) (lf 9395585036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 64328208785445) (lf 3293449)) (node (node (lf 2751782947) (lf 8412490009113151242280) (lf 2751782947) (lf 2751782947)) (node (lf 141300197728441) (lf 792714903646765076) (lf 141300197728441) (lf 141300197728441)) (lf 69826572574767) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 91277957943849737030778894) (lf 16577151002) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513271052884099144) (lf 891816085010481194) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 974951)) (node (node (lf 7822122132367603810436) (lf 1144019867797536832) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460773) (lf 96762392346632) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698569883) (lf 108857825820742) (lf 14698569883) (lf 14698569883)) (lf 9445881521099734106302)) (node (node (lf 122608365592731) (lf 1116988375569465390) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738221977645) (lf 76971988615180) (lf 35738221977645) (lf 35738221977645)) (lf 1892455) (lf 3195157)) (node (node (lf 26940786663433) (lf 9150395803058917769260) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910847266882) (lf 999880487445692436) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1974385) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 9372080991117006307372) (lf 1417261) (lf 1417261)) (node (lf 8486466157489704943750) (lf 999883785980477466) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1007733)) (node (node (lf 774704907278172292) (lf 102265051504698) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605737) (lf 135802974240838) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916741) (lf 14898937898) (lf 14295916741) (lf 14295916741)) (lf 8523833403)) (node (node (lf 1253401) (lf 1135039060579942512) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 130849266434056) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144036915530088606) (lf 130849266434128) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 8658034753)) (node (node (lf 1351717) (lf 1135017067730141256) (lf 1351717) (lf 1351717)) (node (lf 9298010295745849426076) (lf 78070694625294) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15906726115) (lf 3244331))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 33538124849165) (lf 9298276011418640646208) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794255) (lf 792723700545093668) (lf 1794255) (lf 1794255)) (lf 1859795)) (node (node (lf 1204243) (lf 1135014319756378152) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 130849870561372) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 1071953475720151088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658419772)) (node (node (lf 102815008792731) (lf 963857192145567774) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 738667307521572876) (lf 12953526425) (lf 12953526425)) (node (lf 7181475939) (lf 129757271130206) (lf 7181475939) (lf 7181475939)) (lf 1157563659344281792)) (node (node (lf 125905692598437) (lf 1135039057962696816) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 1071934784022478862) (lf 12819325087) (lf 12819325087)) (lf 132507057823917) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349415) (lf 76971988377612) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302181903) (lf 1153011673150914596) (lf 5302181903) (lf 5302181903)) (lf 16712114405)) (node (node (lf 10182981059645284720658) (lf 878307492936286266) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1482805) (lf 9932275720) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 107758314192964) (lf 6376104027) (lf 6376104027)) (lf 2089087)) (node (node (lf 2080595991) (lf 810742501396086828) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221082) (lf 8707655913298387664908) (lf 855787295844221082) (lf 855787295844221082)) (lf 130307497681061) (lf 3244301)) (node (node (lf 11342766243) (lf 7379535391378320605224) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620231151800) (lf 103364025614356) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 110621361578709332299202606) (lf 3522881))) (node (node (node (lf 9740205152083657170950) (lf 3441023) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131404458762415) (lf 5369126954) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839151123) (lf 107757508788266) (lf 5839151123) (lf 5839151123)) (lf 2023655)) (node (node (lf 7822230220957885309060) (lf 1026930679290298440) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 107757508788232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389369947) (lf 1071965570347958342) (lf 8389369947) (lf 8389369947)) (lf 70927023841401)) (node (node (lf 999886538786652302) (lf 864790094971142196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11658900736126696767532) (lf 1071933684510752780) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 131407143526599) (lf 3195163)) (node (node (lf 10920724719606218145828) (lf 9150422824656682041388) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1026937276696404162) (lf 122055723565076) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 70926084202577) (lf 3293515))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 155653) (lf 155653)) (node (lf 828759099802173604) (lf 9298023798844391161900) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1630279) (lf 10335109146) (lf 1630279) (lf 1630279)) (lf 62129722499121)) (node (node (lf 352267) (lf 900827138058944536) (lf 352267) (lf 352267)) (node (lf 1071961176731410598) (lf 1466410) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8043744303020015894674) (lf 1062958370958917674) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693419988264583224)) (node (node (lf 5838659591) (lf 1144024269602144328) (lf 5838659591) (lf 5838659591)) (node (lf 1515687) (lf 108857825738760) (lf 1515687) (lf 1515687)) (node (lf 8523604055) (lf 1153030364848685126) (lf 8523604055) (lf 8523604055)) (lf 70927023808577)) (node (node (lf 532511) (lf 1026922980091658298) (lf 532511) (lf 532511)) (node (lf 139101174472891) (lf 1152998479011479564) (lf 139101174472891) (lf 139101174472891)) (lf 1108016365720846502) (lf 3211553))) (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 33538124898341) (lf 9297996781644673400884) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 1062934181703286810) (lf 44535120437257) (lf 44535120437257)) (lf 111830139851395718072385586)) (node (node (lf 10671480967) (lf 116561320050772) (lf 10671480967) (lf 10671480967)) (node (lf 11216124835161333678124) (lf 7986708560) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1098995421161226388) (lf 103365904662576) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980598971)) (node (node (lf 3825410057) (lf 1144050657881211000) (lf 3825410057) (lf 3825410057)) (node (lf 8120639541) (lf 17180917768) (lf 8120639541) (lf 8120639541)) (node (lf 8657821789) (lf 15838576720) (lf 8657821789) (lf 8657821789)) (lf 141304358969585)) (node (node (lf 55528357437477) (lf 1144030864054665300) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341807) (lf 846754801445732366) (lf 4228341807) (lf 4228341807)) (lf 68727060930661) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 9371972920119112007752) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925339) (lf 8707709969688055742500) (lf 1925339) (lf 1925339)) (lf 8389599349)) (node (node (lf 10403094675) (lf 900827139535339566) (lf 10403094675) (lf 10403094675)) (node (lf 16174686377) (lf 738667307118723080) (lf 16174686377) (lf 16174686377)) (node (lf 14430052505) (lf 107764756545596) (lf 14430052505) (lf 14430052505)) (lf 141304224768237)) (node (node (lf 8043618172539944263818) (lf 783718704608559144) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 738667310877016076) (lf 1531963) (lf 1531963)) (lf 15772442787) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 7895981169550786134046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 84672327663636) (lf 1581121) (lf 1581121)) (lf 1135039063399415980) (lf 3391803))) (node (node (node (lf 4764852231) (lf 3539321) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810471) (lf 9530433550) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040714439) (lf 122056797306916) (lf 16040714439) (lf 16040714439)) (lf 16980549813)) (node (node (lf 99516339626131) (lf 1035935129564659776) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568007182266614972436) (lf 90165322481672) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8255168603) (lf 13154091076) (lf 8255168603) (lf 8255168603)) (lf 141304358985967)) (node (node (lf 4228112399) (lf 1026915283510263852) (lf 4228112399) (lf 4228112399)) (node (lf 1548349) (lf 882782498953134092) (lf 1548349) (lf 1548349)) (lf 134705543946405) (lf 3211535)) (node (node (lf 15503515811) (lf 9371810772940340330536) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 108861583835156) (lf 581699) (lf 581699)) (lf 140203773452463) (lf 3260741)))) (node (node (node (node (lf 286727) (lf 3473749) (lf 286727) (lf 286727)) (node (lf 101166882300068) (lf 8412670155297269645356) (lf 101166882300068) (lf 101166882300068)) (node (lf 98531217785703672605851654) (lf 846761398515499034) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507192107185)) (node (node (lf 1155085) (lf 92369446854696) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 96765009952816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 129749620490282) (lf 64327672045637) (lf 64327672045637)) (lf 17249018041)) (node (node (lf 14429659287) (lf 1080981571400237142) (lf 14429659287) (lf 14429659287)) (node (lf 1466535) (lf 655368) (lf 1466535) (lf 1466535)) (node (lf 105785658223678075989245982) (lf 130855172161606) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 8658067577)) (node (node (lf 2885984291) (lf 1144016570403504186) (lf 2885984291) (lf 2885984291)) (node (lf 106115557138589) (lf 130851279847436) (lf 106115557138589) (lf 106115557138589)) (lf 7449976939) (lf 3309861))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 59927477723179) (lf 9371846808334429126708) (lf 59927477723179) (lf 59927477723179)) (node (lf 876623) (lf 792723697592254500) (lf 876623) (lf 876623)) (lf 2007251)) (node (node (lf 7600842271574514024582) (lf 136352529350776) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106114751783081) (lf 2023504) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038163) (lf 108863462883376) (lf 14967038163) (lf 14967038163)) (lf 16846119099)) (node (node (lf 1269787) (lf 6346436649659320827928) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 7305577262904345001996) (lf 8120639529) (lf 8120639529)) (node (lf 1056863) (lf 1153051255569743952) (lf 1056863) (lf 1056863)) (lf 141304224751809)) (node (node (lf 88255274378863047984037892) (lf 1080989265364385892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 891790796914212878) (lf 8523341871) (lf 8523341871)) (lf 13429788193594314408036) (lf 3326257))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 7986610184) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 891802892347424804) (lf 1695823) (lf 1695823)) (lf 8389566565)) (node (node (lf 7748434236364146507923) (lf 900827139937992756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483379) (lf 9395339272) (lf 483379) (lf 483379)) (node (lf 16711852185) (lf 12617121852) (lf 16711852185) (lf 16711852185)) (lf 141304224719037)) (node (node (lf 103914386186389) (lf 900812294920405032) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638576050203) (lf 891789696731267084) (lf 34638576050203) (lf 34638576050203)) (lf 55531981545509) (lf 3178761)) (node (node (lf 8412526040113556504708) (lf 6862963506918730334248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241712) (lf 81369229508628) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 62129856929895) (lf 3195197))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 61027123585039) (lf 84670381948954) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040714383) (lf 96762392346666) (lf 16040714383) (lf 16040714383)) (lf 9298276040562678857908)) (node (node (lf 117110136316053) (lf 1116999922857476160) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 5369053192) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070931) (lf 9445732872617296904260) (lf 14967070931) (lf 14967070931)) (lf 140204578824415)) (node (node (lf 122606218076311) (lf 1144008873822109740) (lf 122606218076311) (lf 122606218076311)) (node (lf 33539064504365) (lf 8191246158425383026700) (lf 33539064504365) (lf 33539064504365)) (lf 1099004218327990436) (lf 3326223)) (node (node (lf 8486285992611741450374) (lf 7379481350381815316524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1859779) (lf 1062930883168305172) (lf 1859779) (lf 1859779)) (lf 9372026984762365821102) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3424599) (lf 548899) (lf 548899)) (node (lf 90068884532267570048622602) (lf 9298185928430976794668) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8486466157489772093634) (lf 891797394789285914) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 140753663541424)) (node (node (lf 10537246853) (lf 94568469520428) (lf 10537246853) (lf 10537246853)) (node (lf 35737416622121) (lf 107760126132292) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200348022960848916) (lf 753706) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8389615707)) (node (node (lf 14429708439) (lf 1144039662764933220) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 122052099670024) (lf 1368215) (lf 1368215)) (node (lf 140202699579551) (lf 122052099670096) (lf 140202699579551) (lf 140202699579551)) (lf 8658067521)) (node (node (lf 15235063971) (lf 1026930676673052744) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472861) (lf 693632413309550606) (lf 139101174472861) (lf 139101174472861)) (lf 7449960491) (lf 3457321))) (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (node (lf 59926672416805) (lf 9371846811632964010042) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 11006197796) (lf 876635) (lf 876635)) (lf 2056419)) (node (node (lf 11812323468) (lf 954870334661230632) (lf 11812323468) (lf 11812323468)) (node (lf 16174686383) (lf 1466460) (lf 16174686383) (lf 16174686383)) (node (lf 14430036119) (lf 1062946276331094064) (lf 14430036119) (lf 14430036119)) (lf 70926889492541)) (node (node (lf 10404369013426501148682) (lf 9371846792941266337816) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12416622745) (lf 693631313797922828) (lf 12416622745) (lf 12416622745)) (node (lf 1056849) (lf 15838576732) (lf 1056849) (lf 1056849)) (lf 1157564759124410560)) (node (node (lf 99517413499043) (lf 1117019161895043174) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575583) (lf 1071934784022380558) (lf 12953575583) (lf 12953575583)) (lf 13429788193594314358828) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580074636) (lf 98415686582284) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465167) (lf 11006509092) (lf 5436465167) (lf 5436465167)) (lf 7852564533)) (node (node (lf 46732801155093) (lf 1116999922052169780) (lf 46732801155093) (lf 46732801155093)) (node (lf 1532083) (lf 882786895388639240) (lf 1532083) (lf 1532083)) (node (lf 136353804779672) (lf 130854501072956) (lf 136353804779672) (lf 136353804779672)) (lf 1153060609606910140)) (node (node (lf 103364630364300) (lf 1134999475544096808) (lf 103364630364300) (lf 103364630364300)) (node (lf 94905178115550791936065562) (lf 792710505600253964) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 13134604257418382426180) (lf 3326217)) (node (node (lf 3154452519) (lf 9297933724652820332584) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 792714904452071444) (lf 141300197728433) (lf 141300197728433)) (lf 69826438291503) (lf 3375425))) (node (node (node (lf 9740061028098481635332) (lf 3359103) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524477583) (lf 90165322604580) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 103360267517994) (lf 5839167571) (lf 5839167571)) (lf 974935)) (node (node (lf 7822230220957885309074) (lf 1144021520621748288) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 96763197653000) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846119067) (lf 999907975236288582) (lf 16846119067) (lf 16846119067)) (lf 9445881521099733975230)) (node (node (lf 122606218043535) (lf 1135002774078980142) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311925) (lf 999876089399083020) (lf 68723839311925) (lf 68723839311925)) (lf 61029808365639) (lf 3227925)) (node (node (lf 26940786647049) (lf 9297969755648862617644) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953868501719538221060) (lf 9932865556) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 70926084202605) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 8412580084404233699374) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 10335420442) (lf 1646665) (lf 1646665)) (lf 958563)) (node (node (lf 1171471) (lf 105563586388032) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 108857825738803) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916693) (lf 15838576682) (lf 14295916693) (lf 14295916693)) (lf 8255135803)) (node (node (lf 1677910037) (lf 1144046259834699888) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 140746079043592) (lf 1515577) (lf 1515577)) (node (lf 1144036915530023070) (lf 140746079043664) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 8657969217)) (node (node (lf 29139809902627) (lf 1144024266984898632) (lf 29139809902627) (lf 29139809902627)) (node (lf 1564735) (lf 78071499931662) (lf 1564735) (lf 1564735)) (lf 16846266603) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3260781) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 9372062987713613070400) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925327) (lf 96768029491236) (lf 1925327) (lf 1925327)) (lf 1859763)) (node (node (lf 1812111379) (lf 878300894926897196) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 16577708126) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150857) (lf 122057602613296) (lf 14430150857) (lf 14430150857)) (lf 114852675792889672658288700)) (node (node (lf 102815008776339) (lf 1080950782457413662) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 6493992581253686394892) (lf 16711688377) (lf 16711688377)) (node (lf 6778806307) (lf 130856782774366) (lf 6778806307) (lf 6778806307)) (lf 3162371)) (node (node (lf 125906229469349) (lf 1144046257217454192) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 122055320911886) (lf 17114325179) (lf 17114325179)) (lf 139104396091565) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (node (lf 34637904994347) (lf 76973800652812) (lf 34637904994347) (lf 34637904994347)) (node (lf 7449862223) (lf 11006607396) (lf 7449862223) (lf 7449862223)) (lf 16712114389)) (node (node (lf 10182981059645083369476) (lf 900827140340645946) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538930286613) (lf 84667764260872) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241869907) (lf 999906875724660804) (lf 6241869907) (lf 6241869907)) (lf 115457138711704186634747998)) (node (node (lf 2080595983) (lf 837764099160358956) (lf 2080595983) (lf 2080595983)) (node (lf 1126004373065261234) (lf 7305757406889440149516) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 125909316706469) (lf 3260685)) (node (node (lf 11745435815) (lf 7379562412976084877352) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620231151792) (lf 882786896194338836) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 110621361574202983892762670) (lf 3547567))) (node (node (node (lf 9740205152083657170948) (lf 3473791) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403519221903) (lf 16576544810) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 13153894442) (lf 14698586323) (lf 14698586323)) (lf 2023639)) (node (node (lf 2080579607) (lf 1035937878545055816) (lf 2080579607) (lf 2080579607)) (node (lf 9002857884217955877012) (lf 107758314094600) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718605909) (lf 1153030364848586822) (lf 68725718605909) (lf 68725718605909)) (lf 8658083965)) (node (node (lf 999903581552459926) (lf 1080962877085319220) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11658900736126696718380) (lf 1152998479011381260) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 131407143526567) (lf 3277083)) (node (node (lf 10920724715757726105608) (lf 9297996777246626889772) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 954873085387358340) (lf 130851816718356) (lf 954873085387358340) (lf 954873085387358340)) (lf 70926084202545) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 828759099802173604) (lf 9371810775139363586092) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 56630687899719) (lf 792718202181648410) (lf 56630687899719) (lf 56630687899719)) (lf 70926083956785)) (node (node (lf 1155211) (lf 1080971123154092056) (lf 1155211) (lf 1155211)) (node (lf 1071953480082833550) (lf 2023466) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 6174670890) (lf 1744981) (lf 1744981)) (lf 1693423836756623416)) (node (node (lf 10268893331) (lf 1080980471888609364) (lf 10268893331) (lf 10268893331)) (node (lf 1515671) (lf 13288128520) (lf 1515671) (lf 1515671)) (node (lf 6376054815) (lf 122059079008326) (lf 6376054815) (lf 6376054815)) (lf 8658083953)) (node (node (lf 532505) (lf 1080966175620202554) (lf 532505) (lf 532505)) (node (lf 103916399599773) (lf 122055186694156) (lf 103916399599773) (lf 103916399599773)) (lf 1108012517094375590) (lf 3277089))) (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 9150449850652492824628) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512069) (lf 122056126218266) (lf 13490512069) (lf 13490512069)) (lf 2023669)) (node (node (lf 11745222791) (lf 126456924700774) (lf 11745222791) (lf 11745222791)) (node (lf 11216124835161333661736) (lf 655411) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1761367) (lf 882802289357127728) (lf 1761367) (lf 1761367)) (lf 17114816731)) (node (node (lf 10268893333) (lf 1144052856904466556) (lf 10268893333) (lf 10268893333)) (node (lf 4362543145) (lf 7305550241306580729868) (lf 4362543145) (lf 4362543145)) (node (lf 778333) (lf 15972810832) (lf 778333) (lf 778333)) (lf 141304358969537)) (node (node (lf 55528894308389) (lf 1080981568782991446) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 103363622961166) (lf 4228341791) (lf 4228341791)) (lf 62129722662957) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 9298239987019668127816) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794187) (lf 882795692287361060) (lf 1794187) (lf 1794187)) (lf 8121131109)) (node (node (lf 14161191059) (lf 1026927929101942830) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 882782497342062600) (lf 16174817457) (lf 16174817457)) (node (lf 16711868569) (lf 891816086486958140) (lf 16711868569) (lf 16711868569)) (lf 141304224768189)) (node (node (lf 8043618171440365453450) (lf 810740302372831272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638710399019) (lf 90169349013516) (lf 34638710399019) (lf 34638710399019)) (lf 8634112179769926238370) (lf 3326211)) (node (node (lf 8412526040113757855906) (lf 9371720695450234617886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575921) (lf 738671708118220820) (lf 4362575921) (lf 4362575921)) (lf 1135037413930598572) (lf 3440955))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585067) (lf 135799618797588) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893165199) (lf 129753378816036) (lf 13893165199) (lf 13893165199)) (lf 16443547861)) (node (node (lf 99516339658901) (lf 1080969473014235200) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 90166127788040) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087579) (lf 1062957271447470148) (lf 6376087579) (lf 6376087579)) (lf 141304358985951)) (node (node (lf 6375596047) (lf 1080958479038808108) (lf 6375596047) (lf 6375596047)) (node (lf 35738222026805) (lf 107761535320076) (lf 35738222026805) (lf 35738222026805)) (lf 1099008066820260036) (lf 3244303)) (node (node (lf 11745419399) (lf 9371846801737359360040) (lf 11745419399) (lf 11745419399)) (node (lf 1614019) (lf 81370035126292) (lf 1614019) (lf 1614019)) (lf 9372026984762366017742) (lf 3293509)))) (node (node (node (node (lf 548871) (lf 3490133) (lf 548871) (lf 548871)) (node (lf 32438747504683) (lf 8412679162496524402732) (lf 32438747504683) (lf 32438747504683)) (node (lf 98531217821732469624815622) (lf 882790194729222170) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 141303419363505)) (node (node (lf 147335430619140) (lf 92369446264872) (lf 147335430619140) (lf 147335430619140)) (node (lf 1450033) (lf 103360267518003) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 130849266335786) (lf 51132995510293) (lf 51132995510293)) (lf 1153058410315284664)) (node (node (lf 10671546515) (lf 1135024766928781398) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 129749620490248) (lf 1564839) (lf 1564839)) (node (lf 140202699612375) (lf 140750776959046) (lf 140202699612375) (lf 140202699612375)) (lf 70926889590849)) (node (node (lf 2886000675) (lf 1080969474155085888) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472885) (lf 140746884644876) (lf 139101174472885) (lf 139101174472885)) (lf 7315742763) (lf 3375401))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 9150449853951027707962) (lf 59926403964941) (lf 59926403964941)) (node (lf 647179) (lf 846766893926006820) (lf 647179) (lf 647179)) (lf 2056439)) (node (node (lf 11879440525) (lf 900827138461597726) (lf 11879440525) (lf 11879440525)) (node (lf 11879702697) (lf 130849870561360) (lf 11879702697) (lf 11879702697)) (node (lf 14430134471) (lf 96763197915184) (lf 14430134471) (lf 14430134471)) (lf 9372081034554964132026)) (node (node (lf 50031738707987) (lf 8855193843688383250456) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120639513) (lf 666609716033650700) (lf 8120639513) (lf 8120639513)) (node (lf 8657805393) (lf 1153052355081388112) (lf 8657805393) (lf 8657805393)) (lf 141304224686273)) (node (node (lf 88255274414894044026257412) (lf 1117018062383415396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 78071500242958) (lf 8523341855) (lf 8523341855)) (lf 13429734148749317144620) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 16576544776) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465223) (lf 108862657576996) (lf 5436465223) (lf 5436465223)) (lf 8389566549)) (node (node (lf 1220629) (lf 954870335466537012) (lf 1220629) (lf 1220629)) (node (lf 417827) (lf 78070694395912) (lf 417827) (lf 417827)) (node (lf 16711753881) (lf 12617220156) (lf 16711753881) (lf 16711753881)) (lf 141304224653501)) (node (node (lf 103914386186381) (lf 954855490448949288) (lf 103914386186381) (lf 103914386186381)) (node (lf 67623924883483) (lf 76971182997516) (lf 67623924883483) (lf 67623924883483)) (lf 64328745918533) (lf 3211529)) (node (node (lf 8412526040113757855876) (lf 7084324435803647606824) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421873) (lf 81370034814996) (lf 106115691421873) (lf 106115691421873)) (lf 69826572574823) (lf 3277117))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 135800021450778) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965263) (lf 11811553322) (lf 7583965263) (lf 7583965263)) (lf 991351)) (node (node (lf 117110136348821) (lf 1135012668542779456) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 6174359560) (lf 134702591025301) (lf 134702591025301)) (node (lf 16846151899) (lf 129755526299716) (lf 16846151899) (lf 16846151899)) (lf 140204578824383)) (node (node (lf 105014032031887) (lf 900815593455288366) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 108861046964236) (lf 68723570860085) (lf 68723570860085)) (lf 9003074083391570215076) (lf 3391763)) (node (node (lf 1384489) (lf 6862999537914772619308) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 1071938082557263892) (lf 1613893) (lf 1613893)) (lf 9372026984762097385646) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 9298276000423524368428) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7896134315035445444742) (lf 108861986488346) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140753663525040)) (node (node (lf 11610988677) (lf 95667981738030) (lf 11610988677) (lf 11610988677)) (node (lf 62125695688745) (lf 135802840023108) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308438262509879316) (lf 129749620588586) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8389615675)) (node (node (lf 14429642887) (lf 1117024658312331376) (lf 14429642887) (lf 14429642887)) (node (lf 2023591) (lf 753672) (lf 2023591) (lf 2023591)) (node (lf 1144036915530088654) (lf 753744) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 8658034801)) (node (node (lf 15235080355) (lf 1080973872201597000) (lf 15235080355) (lf 15235080355)) (node (lf 139100905971869) (lf 738668410388643854) (lf 139100905971869) (lf 139100905971869)) (lf 8255266859) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477755949) (lf 9371846814931498893376) (lf 59927477755949) (lf 59927477755949)) (node (lf 12175328519692063621130) (lf 1062939679261016100) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2056403)) (node (node (lf 1441934) (lf 1026927928699289640) (lf 1441934) (lf 1441934)) (node (lf 106114751766697) (lf 974940) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976631495) (lf 999895880608481328) (lf 122609976631495) (lf 122609976631495)) (lf 70926889361469)) (node (node (lf 10404369013426299748362) (lf 837756402578964510) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 16711622837) (lf 693631314603229196) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 15972810844) (lf 1859683) (lf 1859683)) (lf 1157564759124345024)) (node (node (lf 125905692565667) (lf 1135033560404557926) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114341567) (lf 1152999578523009038) (lf 17114341567) (lf 17114341567)) (lf 139104127639781) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877965025444) (lf 76973800554508) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6375989319) (lf 1062939679261327396) (lf 6375989319) (lf 6375989319)) (lf 7852433461)) (node (node (lf 10182836929063844724740) (lf 1135014320561684532) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466531) (lf 891794094777597960) (lf 1466531) (lf 1466531)) (node (lf 136353670561944) (lf 140750105870396) (lf 136353670561944) (lf 136353670561944)) (lf 1139548161054703804)) (node (node (lf 103364630315148) (lf 1144006674798854184) (lf 103364630315148) (lf 103364630315148)) (node (lf 105016045559963) (lf 792710506405560332) (lf 105016045559963) (lf 105016045559963)) (lf 13134604257418382426148) (lf 3178765)) (node (node (lf 6912548903) (lf 7084360464600666636328) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695665) (lf 96766955749396) (lf 141300197695665) (lf 141300197695665)) (lf 110620845065368920025317422) (lf 3408193))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221927) (lf 90167940087844) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 12616957994) (lf 6107603027) (lf 6107603027)) (lf 2040055)) (node (node (lf 7822230218758660702340) (lf 954873085252239432) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 12616957960) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1126021967331868826) (lf 13288210502) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 9408965512754617893054)) (node (node (lf 122608365592719) (lf 1144009973333737518) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311917) (lf 9395896332) (lf 68723839311917) (lf 68723839311917)) (lf 61029808136231) (lf 3277077)) (node (node (lf 31338833158153) (lf 7084387488397454164012) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940559313576148996) (lf 1062930883168403476) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 62129856946257) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 33538393350187) (lf 9150449847353957941294) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535120453701) (lf 1062934181703188506) (lf 44535120453701) (lf 44535120453701)) (lf 958547)) (node (node (lf 9961593097067773902854) (lf 109961632899144) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62126769446953) (lf 108859637858374) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443416773) (lf 15972810794) (lf 16443416773) (lf 16443416773)) (lf 17114833147)) (node (node (lf 1677910025) (lf 1135043454868357240) (lf 1677910025) (lf 1677910025)) (node (lf 4362543157) (lf 14898937864) (lf 4362543157) (lf 4362543157)) (node (lf 1144036915261587614) (lf 14898937936) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 141304359002361)) (node (node (lf 55528088969251) (lf 1026937273742819412) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592315) (lf 9529802766) (lf 4362592315) (lf 4362592315)) (lf 16040943843) (lf 3326251))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723149) (lf 9372081002112122585152) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695883) (lf 8707655926492527198244) (lf 1695883) (lf 1695883)) (lf 1728691)) (node (node (lf 1812127763) (lf 900827139401121836) (lf 1812127763) (lf 1812127763)) (node (lf 16174686381) (lf 16577822828) (lf 16174686381) (lf 16174686381)) (node (lf 16711868629) (lf 129754184122416) (lf 16711868629) (lf 16711868629)) (lf 114852675792889672121417788)) (node (node (lf 120409073901723) (lf 1116979579476443166) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 6936714439023520940044) (lf 12416524441) (lf 12416524441)) (node (lf 15504023779) (lf 130857722298476) (lf 15504023779) (lf 15504023779)) (lf 3227907)) (node (node (lf 125905424130181) (lf 1135043456009207928) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 129751902421006) (lf 12819226783) (lf 12819226783)) (lf 139104127590573) (lf 3506487))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349391) (lf 9396215820) (lf 26941189349391) (lf 26941189349391)) (node (lf 6375989263) (lf 1062939679261425700) (lf 6375989263) (lf 6375989263)) (lf 16712114357)) (node (node (lf 10182981059645284720644) (lf 900827140743299136) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538661720085) (lf 90162772344840) (lf 33538661720085) (lf 33538661720085)) (node (lf 8255152219) (lf 13153992772) (lf 8255152219) (lf 8255152219)) (lf 115457138711704186634747966)) (node (node (lf 4228112411) (lf 864785696924631084) (lf 4228112411) (lf 4228112411)) (node (lf 9224227824150620029082) (lf 846753701934104588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 134706081079493) (lf 3293453)) (node (node (lf 11342766215) (lf 8855301938875533361192) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620231119024) (lf 107762072190996) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 140203907735783) (lf 3178821))) (node (node (node (lf 106507) (lf 3506559) (lf 106507) (lf 106507)) (node (lf 131403384938639) (lf 6174433322) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 108857020432426) (lf 14698602707) (lf 14698602707)) (lf 2039929)) (node (node (lf 5838675991) (lf 1080973874818842696) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 999906875724562440) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8389369941) (lf 13288308806) (lf 8389369941) (lf 8389369941)) (lf 70927023841345)) (node (node (lf 999903581552459918) (lf 1135006072613863476) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557187765) (lf 999876089399181324) (lf 106115557187765) (lf 106115557187765)) (lf 127008828350631) (lf 3293467)) (node (node (lf 10920724719606218145800) (lf 7379562415175108132908) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1026930679425286276) (lf 140747421515796) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129856716849) (lf 3178833))))) (node (node (node (node (node (lf 90119) (lf 3375445) (lf 90119) (lf 90119)) (node (lf 96768366002340) (lf 8412616112101741101100) (lf 96768366002340) (lf 96768366002340)) (node (lf 98531217821735768226848834) (lf 792718202986954778) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 13577380161132323242032)) (node (node (lf 1171595) (lf 1135014318682636312) (lf 1171595) (lf 1171595)) (node (lf 1071961176731410574) (lf 135801497845808) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 51132995625029) (lf 122052099571754) (lf 51132995625029) (lf 51132995625029)) (lf 17249018101)) (node (node (lf 10671562903) (lf 1135023667417153620) (lf 10671562903) (lf 10671562903)) (node (lf 2023609) (lf 6174670856) (lf 2023609) (lf 2023609)) (node (lf 8523603999) (lf 8707863110767084290118) (lf 8523603999) (lf 8523603999)) (lf 8658083905)) (node (node (lf 158333969612824) (lf 1116994972639232058) (lf 158333969612824) (lf 158333969612824)) (node (lf 139100906021021) (lf 9445732841830971326476) (lf 139100906021021) (lf 139100906021021)) (lf 1108016365720617126) (lf 3195173))) (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 9298023803242437673012) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490503876) (lf 130852219371546) (lf 13490503876) (lf 13490503876)) (lf 2056437)) (node (node (lf 11745353871) (lf 131954482839664) (lf 11745353871) (lf 11745353871)) (node (lf 106114751783085) (lf 1466448) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672326) (lf 107763951239216) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17114816699)) (node (node (lf 12416393365) (lf 756690509506084888) (lf 12416393365) (lf 12416393365)) (node (lf 8120705081) (lf 639588118269378572) (lf 8120705081) (lf 8120705081)) (node (lf 8657821777) (lf 17180917840) (lf 8657821777) (lf 8657821777)) (lf 141304358904001)) (node (node (lf 55528894341157) (lf 1117010365802020950) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 882783597659455502) (lf 8523341883) (lf 8523341883)) (lf 68727060930605) (lf 3244337))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 130304812916909) (lf 9372026963314640552008) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925259) (lf 882795693092667428) (lf 1925259) (lf 1925259)) (lf 8121131093)) (node (node (lf 10403111059) (lf 1116999921649516590) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320616) (lf 76971182751752) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711852233) (lf 108864268189756) (lf 16711852233) (lf 16711852233)) (lf 139105067180221)) (node (node (lf 8043618172539877081226) (lf 837761900137103400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064422427) (lf 792710503452721164) (lf 33539064422427) (lf 33539064422427)) (lf 1876069) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 9371846796239801221150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8657575997) (lf 738671708923527188) (lf 8657575997) (lf 8657575997)) (lf 1135039063399366828) (lf 3522875))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 12013699092) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040845519) (lf 130852890460196) (lf 16040845519) (lf 16040845519)) (lf 16443547829)) (node (node (lf 117108525703317) (lf 1080971125838446656) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447573) (lf 11006148616) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586587) (lf 1153029265337057348) (lf 6107586587) (lf 6107586587)) (lf 141304358887647)) (node (node (lf 52228882915343) (lf 1116987276057837612) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026797) (lf 8707745985290935238668) (lf 35738222026797) (lf 35738222026797)) (lf 1099008066820260004) (lf 3260687)) (node (node (lf 15503581351) (lf 9298275998224501112872) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 999880487445594132) (lf 1630403) (lf 1630403)) (lf 9372026984762366017710) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 9371909854331165917228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023060679) (lf 107762474844186) (lf 127008023060679) (lf 127008023060679)) (lf 141303419347121)) (node (node (lf 1206988890263601156) (lf 107213659275304) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26941189365801) (lf 12617932860) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327672045589) (lf 140746078945322) (lf 64327672045589) (lf 64327672045589)) (lf 2056315)) (node (node (lf 14429642899) (lf 1080989267981631588) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 130849266335752) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 8781713137456840015942) (lf 122610245099679) (lf 122610245099679)) (lf 8658067569)) (node (node (lf 6644129827) (lf 1135012669683630144) (lf 6644129827) (lf 6644129827)) (node (lf 106115557073053) (lf 666610815545278478) (lf 106115557073053) (lf 106115557073053)) (lf 7449960547) (lf 3408169))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 9298023806540972556346) (lf 33538393350181) (lf 33538393350181)) (node (lf 745539) (lf 90165322530852) (lf 745539) (lf 745539)) (lf 2023635)) (node (node (lf 1163404) (lf 878307491728326696) (lf 1163404) (lf 1163404)) (node (lf 12953460911) (lf 135805658841168) (lf 12953460911) (lf 12953460911)) (node (lf 14967038151) (lf 999895880608383024) (lf 14967038151) (lf 14967038151)) (lf 2072701)) (node (node (lf 10404224882845061103626) (lf 8855211858086892765208) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953526453) (lf 81373255860236) (lf 12953526453) (lf 12953526453)) (node (lf 761937) (lf 14898937948) (lf 761937) (lf 761937)) (lf 141303956250817)) (node (node (lf 99517145063587) (lf 1135032460892930148) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575611) (lf 9530114062) (lf 12953575611) (lf 12953575611)) (lf 13429788193594314407980) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 2023432) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 90166128148516) (lf 6376005711) (lf 6376005711)) (lf 8389566517)) (node (node (lf 29138736029715) (lf 1026927929504596020) (lf 29138736029715) (lf 29138736029715)) (node (lf 417811) (lf 9529573384) (lf 417811) (lf 417811)) (node (lf 136353804878024) (lf 122058407919676) (lf 136353804878024) (lf 136353804878024)) (lf 139104664527037)) (node (node (lf 103914386137229) (lf 1080956280015552552) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558541550665770) (lf 76971988303884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 59930162274341) (lf 3227913)) (node (node (lf 1368103) (lf 7379472340983537303592) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 9932455956) (lf 141300197744817) (lf 141300197744817)) (lf 62129856897071) (lf 3309885))) (node (node (node (lf 891803995751956615) (lf 3506557) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 91277957943850287122137102) (lf 12013748250) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965257) (lf 1062946276330831914) (lf 7583965257) (lf 7583965257)) (lf 1040503)) (node (node (lf 6641530511650192507012) (lf 1135014321366990912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 344072) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070875) (lf 140750642741316) (lf 14967070875) (lf 14967070875)) (lf 140203773386943)) (node (node (lf 122606218076303) (lf 954858788983832622) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 8781541968785162420236) (lf 68723570860077) (lf 68723570860077)) (lf 1099008066820014244) (lf 3178773)) (node (node (lf 22542605918217) (lf 7084360466799689891884) (lf 22542605918217) (lf 22542605918217)) (node (lf 55531042054213) (lf 1153002877057892372) (lf 55531042054213) (lf 55531042054213)) (lf 9372022478413690945710) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 9372062976718496792620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486430125394151096454) (lf 84668570009626) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974965)) (node (node (lf 11611119757) (lf 107214061928494) (lf 11611119757) (lf 11611119757)) (node (lf 62126769446959) (lf 108863664291910) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262509764628) (lf 140746079043626) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8523833435)) (node (node (lf 7895918115861830975622) (lf 1117024662070427760) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 129749620588552) (lf 2023575) (lf 2023575)) (node (lf 1004422578034032798) (lf 129749620588624) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 70926621089857)) (node (node (lf 1017911383462019235) (lf 1117002669220626504) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808194401697964) (lf 90169483231246) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16040960235) (lf 3195179))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 9298239982621621616704) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695939) (lf 792723699739787300) (lf 1695939) (lf 1695939)) (lf 2056371)) (node (node (lf 1441932) (lf 1116999921246863400) (lf 1441932) (lf 1441932)) (node (lf 11879686313) (lf 2023516) (lf 11879686313) (lf 11879686313)) (node (lf 118211661586583) (lf 11811913776) (lf 118211661586583) (lf 118211661586583)) (lf 68726792364093)) (node (node (lf 85232590957989897410068490) (lf 954849992890810398) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526441) (lf 84671790792716) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 17180917852) (lf 6913040483) (lf 6913040483)) (lf 1157564758855909568)) (node (node (lf 125906229436579) (lf 1117024659453182064) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 9530212366) (lf 12819325103) (lf 12819325103)) (lf 139104396091621) (lf 3359031))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 135799081926668) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1071946878650286116) (lf 7449731143) (lf 7449731143)) (lf 16980582645)) (node (node (lf 10182981044251920580612) (lf 1144021519816441908) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466515) (lf 81369229328392) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 108864805060676) (lf 1794139) (lf 1794139)) (lf 1153060609204256956)) (node (node (lf 1302559) (lf 783720903631814700) (lf 1302559) (lf 1302559)) (node (lf 138001394393243) (lf 96766418878476) (lf 138001394393243) (lf 138001394393243)) (lf 130307497681093) (lf 3195149)) (node (node (lf 6912598055) (lf 7084387486198430908456) (lf 6912598055) (lf 6912598055)) (node (lf 869299194305118384) (lf 846758099980615700) (lf 869299194305118384) (lf 869299194305118384)) (lf 110621361578709332567638062) (lf 3440961))) (node (node (node (lf 9740205152082650513412) (lf 3408255) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015240155279) (lf 90166127910948) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 1062952873400696874) (lf 6107619411) (lf 6107619411)) (lf 2089207)) (node (node (lf 7822230220957683957892) (lf 963880284506996808) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 891820483057057800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869909) (lf 1062958370958999622) (lf 6241869909) (lf 6241869909)) (lf 2105473)) (node (node (lf 855771350710796430) (lf 837768497206870068) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570810925) (lf 1062926485121794060) (lf 68723570810925) (lf 68723570810925)) (lf 13208400242012121219110) (lf 3162395)) (node (node (lf 31339370061833) (lf 8412553061706957799468) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940565910645915652) (lf 1071938082557362196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 62129856946225) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 9371846805035894243374) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 1071941381092147226) (lf 40136939708425) (lf 40136939708425)) (lf 1007699)) (node (node (lf 9961593105863866925062) (lf 109964250284104) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11215908654132681343016) (lf 135802974339142) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295802005) (lf 17180917802) (lf 14295802005) (lf 14295802005)) (lf 16980599019)) (node (node (lf 1677893641) (lf 1135043458626453624) (lf 1677893641) (lf 1677893641)) (node (lf 3825639465) (lf 15838576648) (lf 3825639465) (lf 3825639465)) (node (lf 9371950412022486253726) (lf 1062971565098647632) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304359002353)) (node (node (lf 55528357404707) (lf 1080980469271363668) (lf 55528357404707) (lf 55528357404707)) (node (lf 4362592303) (lf 792711605111881742) (lf 4362592303) (lf 4362592303)) (lf 16846282987) (lf 3440943))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511141) (lf 9371900862525073948744) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794243) (lf 846766896073637924) (lf 1794243) (lf 1794243)) (lf 9224480056518695862450)) (node (node (lf 82814444134824463330082835) (lf 1026927928967725100) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953460905) (lf 15973376110) (lf 12953460905) (lf 12953460905)) (node (lf 14430150809) (lf 130853695766576) (lf 14430150809) (lf 14430150809)) (lf 114852565098911132447113276)) (node (node (lf 6862900449933387776138) (lf 1144001177240715294) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622825) (lf 7231862344203410636812) (lf 16711622825) (lf 16711622825)) (lf 15772475619) (lf 3252619)) (node (node (lf 125906229502117) (lf 1144050655263965304) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 130851414065166) (lf 17114325167) (lf 17114325167)) (lf 1135039063399416036) (lf 3522871))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060971) (lf 16577036300) (lf 61026184060971) (lf 61026184060971)) (node (lf 7449731087) (lf 1071946878650384420) (lf 7449731087) (lf 7449731087)) (lf 16980549861)) (node (node (lf 86321931657363) (lf 954870336271843392) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 792723697592205320) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869851) (lf 1062957271447371844) (lf 6241869851) (lf 6241869851)) (lf 115457138711704186634616894)) (node (node (lf 6375596059) (lf 900814493943660588) (lf 6375596059) (lf 6375596059)) (node (lf 1126003273486450842) (lf 103363488743436) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 134706081079461) (lf 3326221)) (node (node (lf 15503532199) (lf 9150449844055423057960) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620096901296) (lf 891794095449096212) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 132507192058031) (lf 3195205))) (node (node (node (lf 122891) (lf 3539327) (lf 122891) (lf 122891)) (node (lf 131404458745999) (lf 7986708522) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 108857825738794) (lf 14430134419) (lf 14430134419)) (lf 1693423836756623476)) (node (node (lf 5838659603) (lf 1117002671837872200) (lf 5838659603) (lf 5838659603)) (node (lf 1515699) (lf 13153894408) (lf 1515699) (lf 1515699)) (node (lf 1567320846287716436) (lf 1062958370959097926) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 70927023808625)) (node (node (lf 999903581552427150) (lf 864793393506025530) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557187757) (lf 9395994636) (lf 106115557187757) (lf 106115557187757)) (lf 131407143297191) (lf 3326235)) (node (node (lf 97318121824421) (lf 8855301941074556616748) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 738675006653104154) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 70926084186193) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p22900 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38c62d7883b10861f341bc8c89068e306a717cc17068e3212716c025038d38ae01281c297272e4c1a38b989c5308746454e2786f204cc6aa87c890f7074c22b8459085a10a41bc837b05960c7c1d18131068e02f417e887b04e126364ff80971319389622a8d1c9c470d1c6444e1f8dce387a710c83710ce1ffa70fc7350e620cec1eb817504fe146c22185ea8f77095c15147718f76331a03dc74d00f3219c3b8400180f6000403c430f861e0f5a70ec7350e620cec1eb477390ae1dca70dc7771a1321943ee481390be204a1adc2d306b51e0608f8dd3030e1ddc43287808f771eec68486b719f938662cf859d0c7d385e67b86b719e11eee3dd8cc69c2b151c16c81ca9c27047c01c80bb01a9384608c80f09c1f18a431986d49c1b1b9c2f54cf38cae1b52641c6a306b52eae1f5863e8f77320c6798e050f762eac12e8c7c8f770f1421582a30f4a219c41b87ba8f97219c3e54e0b86720f5a701c3471c0638261bc879510ca1f22701c42d0856380a703c2e901e9374e21684291ba533ce7028e0719e614946784e07998e38240ab816f182a3814705842b0f7610b4214883510ca1ddc70381329c13381470583c51c11382e11a8cf69c133814225842b1c121eec04388371076219c42187a50f9a0a8c1bc8257068602ac0118c1109de051a704c42b0f7620ec42187cd06f2381e1a38c7c8f7716bc67b475f8fa21d7a3c2c8430f091ebe3ca88650f45185e3dd87af05fa185c1714e058a5e33f2701c34704253806373851a98e3320c664822118e1320e11a821d190537fe14680b69bfb030c27781409bf7025c5014df9806e023a6fbc67b0cee145231dc30b0c76160a6fac08d0eaa1d5c43288670eee1d34098800900ed37ce01b80768ef7210c3bd4df18c1a17aa6f7c4af0a291b2e36286cb0c7d17be14085ee9bdb0b5c16a80349bd71a1c31f47a9903e1ea26f4c6e70e6137360218dcc805300a400d80989bcf01f401f808c9bcb075469f483d903e20f228ec05507fd146628e84390a311bce33b86f29bc70cfc104491d85a2039419982f886b30b4c1ac48e980ea1d863b088650e9505f6474817d12391fee3fd84349bc31f7c3ff4ddf8ebe1f44402435987720d626eec08f0eb201dc3a7c8570e9d376e43388369bb3022404383b3022605da43ac3b50e4e0f721a8c2cb06a121ce43a887291d305f44744dd789ca059c0984dd5861e0f726e9c0bb026137466e5808e9b9f1d8c3efc8670fbd373604683f31b971d7c3e887e69b931fb442b87648fb31f643ed88709b8f217c3d747c190ea1f02342c66d0d09371619882089b87077c2c24dc191da0b826dfc4af0a2d30f619e8128922b0efc2f448e5987a245438c88e4987b1c5461e47b5861a0c0410447a18f6a1e82346c675067e1a326b0c6750d1923c60fc82fd1ac21e323dac70111e11d1e3a387b485c30b24170480990d620226dec2c507b536ee168838d065e198c17c4da58cf236920fecdb303f91e4e42587929b73182c05848f18e3223c23ebc7d710bb217c42e4db78cbe1b4217dc2d105f50a162f082849b6b0224417c2d3105d36ce3c9884b10c136c6168832f05f123b66d1885a82fb1c2c38c88ec82f305e4187817c9b5f198c3684dad8cc61a743684dab8e8e1f62417c3af06b1205640a884b105d36a633a86591b4a0c0c3464da78cea197419a868c909b0aec1ee47498e9221343114da58a7a16126d1c86b0f591ede3a487b705f91e4642f8790905321d44144d6b88e635ac6a646378c6e0c62637c087010a02ba61ec71b11d12d6616986770d4e18fa17bc2d105ed2d1e5ac8c6f04762d1a5acc225044e2d62615c3a3041a1a541a7c2cb069d2cee61e8b3b045a30aa48ec7131239368604280b29b3f20a443a878c901f08b42c685ae8de321d440742878d3a1bc2142c285061a0a1a6cec19103d5366e3f1877590861dd236bc2d306b618b418c42f585a20bd2369c6d70c4e1b4a6ccc2d30d460d7a6cbc65f0daa18cc2b349e385a60d622b7c6610da915a633c81e30a82160a1efc5690c5215ba1edc3df06020f6a4efc9e30e02277a6cac33d0411364e1ea83cf063136462578414907320e43f0c8570fc1248602783fc84df09bc17e887b8f3e217c3dd441787ce105a3d0c9210e0e23a2370c66f07561b84137858790f6212c3d0420b83be161a103c2070606082a6c7c1e70a7a160a108c0830421363643287948e7f023c3ac873f0fc20fd26c5c32f07b13626421881a9b0f0f842a783f49b0b0f842a7804907e91e6e2cb879b006600740cb85850ac2179420085bf0d4a198423d863e8f37078c0f085e88e871d0c3cd4d838b2e11226c0c7e50f17207c3c54d7f89d618fa3cbc8670f2d35f61308d709af735c46a8cd510f2d35e62778448811f01f40474d77809207cc20f8d7580be01da6b9c59304be08426b8c07f013d35be19c83dc9adb12a46b5c623102235a6435884e8fd321943f44d678f0e219c3a64d658bee16b26b1c58d0b59358643a87b69abf1e5443287549abb018c04f4d5b8106027c21582109ab31d546abc8650ec1355643287769aa71de46a8c8670ec51e2642b87889a9f13f432686ba9a9b11cc2544d4b88d602aa6a4c1b1037a00d22f1c6770bc6351e0f385889a8b12e408584d49a8714dc2aa4d41863a0d941e54d3f8a6e15da33fc66d0cfd) (q (ReplayFast.packedGroup 6 0x1fea6bec0591af938d613382109c6713643fd4e3188ca01a4717c2570155380e0c880349bcb137c099487f8f8e21fa01fc03f011d375e02984009b9b156c2b1863e9b8712341fb4d9f8a7a159a6c8cd5509be04d4008876c9b1f030c0a04d73806e02326a6c0590139351623184149a8301646b84d3f88ca01a40554d1189ae1ef2641c51b07771a9c1dd835a985b09846ae485182ce2144004809c972701643aa8d571ae121ae01b8d9e8f3710e43cd486980fa373239fc0430e7d219e33d8d4490cb11346884857889a30b242ac3e11c05214e2358b9290a302046eb484b8ce23792413c4611b21083e041820e842b020c10a48258ce234fa2bbc6710aed0fce1f083f2842f020c10b42138106084a410c0831ae50fde1f083f687e30f841f843f587c20fd2253c673094d12a633984a88d0319cc6a6466d8cda1a02341c66d0d051b7e33786de8db719bc36d46dd8cde1b721a9c2cb06a504de0408136825f02040974135810204d2099c0810265101e1f18406881b0f8c206440b87c6102a098c0810261028603f80a085bf0b2416f409d80fe0272204c3e308111f6e1ce8d40811b01f4046409180fa02423e8c2d319051f1e3ed87c6802b1f4400a479d8fa21e723bfc7d10efd1dae3e8876a8f7b219c3de478790ce1e1a40bc821102d2036410880c903f212c413461790d6185a05fc86b017d1fe643588688fef21ac41247c390d61f0a3e7c81f0f9d1cf642b873c8fdb215c3f6476d90ca1db239dc8650e75188e42a86228feb214c31147f390a2188a21ac7f708691fc63fa84348f7b1fcc21a47b98ff210d23b6c7f108690bf63de82fc8e8b1ee417e40bf8eda02fa00ac74500291d063a080148e7b1cf400a473b8e7600526aec45900fe35726a5c6791b850a1e33b82868a3b0f9428e4d478cf2363a105c6790415050e0448142827f022409f4145811205120a3c089028d10661f3841888270f9c2094921810e352a055c08701550d86169836086bf0b4c1af46f58cee1bd20a0c0890281120e1f484828133021404c43fb87ca0fea065c2d701950be616882f88b0b19e42c2463b8cf2351a2c4c6790b11160633c85808b0719e42c1441587ce10522a2c3eb0a890fe61f283f888030f9420043ff87ca0ffa1fec3e507f9065e16a8196897319ec25c46318c6218ea421c3e512412076421881c9c5715fc0f54e298fbe1d32712c4630891387e2a381c69b7f11846df4d9d84e63672422c81f1089066e0cd80d49c2f01440e3409f80c601fc1f1874d0ec61fac03a8077013a027c20480fd0752074c6cf4e03808608ec2a7873e9a2301f46884d9f9be601d419488f09ad3367c0fc4839907216b2664c41d008633242384d11806e34423a9c7d10ea534466168cc98ffe1d5c0464c2d884211c2427c23b045a30b2236c05f1be5073623681cd199509c617e86231ad21ee20e6c271089a180c66441c5839a00740e2416982d20c62236c46d04e2213c712884f19e9341e0028cf3801601ca427c44d089e180c68347bf8e861df23bcc2fd0fb61efa3b8c73519e61cda236c271051a11b4688844d078a1dc43bc884f07b61b4c50180b7012e263a427c6b50d6e34aa3bccd170c02346a314c8670ef111b623686e704e217c4146844b1c3e18a40ba80a70bd617b42ce859f0cf21b5432b884f0e6d18a6225827108da0a342f88e1f0dce146c28c844309da19ec2f585e50daa09f431485849a1f00bc07a4c71866e0f5a42fc87910ba19fa236ce2904e217c42258d0f0dce31c42368e17078a380c28d815702de217a701c44b088613bc2f58c1104ae380c63e446d88da09c242fcc1118fa0f1442f4d119c5633dc3028d109c5718043018cfa9c53113422b8d249a1f38a467b84511a1d38a62fb860319f1389e3a6875790ce1d5a6fec1b9040d37ee1f2805507f937d61e48cd49a1302246fe481b9036210c3f14bb58d4a1bca5d9c6b70b5d27a601b8df493cf279c38089e88f2b34243ca4b938dd209fc2f54a6b86720c3c094435d85a60ee41ae4a4b8d1621ee09384d090bf0d1c216484f87ae0c0c2c2483b85a60d723bbc77701ae21943b74837878a0a8a416c6b71a691f3642f882c8f571f443d547bb802e38aa3b8c2351c5109c63b8844d04e2332a30bc84f0c4509c63b88455089a09c468e442d885a10a471342718ee209c430b47ad9bf6263a30bc44d1a4509c66ff877108b211342158429046a0f143dd815704e22eb435b85af106e20ec43388430f061f3440d837b06f213fc16c84850c2e1e7c5c780d3030d1e7e0258149018603da30bc459089a2e4a138c7bb02de055c1e28235089a10ac2148e330b5e20d441b883b10ca219c42187770f061e943e6881b06f238bc13884fe85c72b6c1a38aea84e30f141bd865506f2115c22c844d05460a940c380d304e2292c43d8ada84e30c7c1d181d3059204740f982e30c2e1eb442f886b0f3e1ee413882fd068e29aa3ddc3c5046a115c22c844d089610ac3dd8bad17661adc2d7883b10861f341bc8531176a1b9c28d84ef17251eee1e28235010a115c226842b1c6213bc71b8e350b5e20dc41d886710861e943e683790686051c01187bb1a9538de1e28235089610ac68c86b70b5e20dc41d886710861e943e682a306f2095c1a180ab0046051a718c3c5046a11342158e311c6b1134719c6b71a29) (ReplayFast.packedGroup 6 0x35c27d5c54f16c921466aa8d5708ba21427d4c6091eb93a7e0218e9e9f4f043c01a4fa58af210627d1cb450a9e2e227d0c45308e13e7e6f084709f3b011c1f94f9b888618242df4f038c923c0a7ccc74710e137460218dd107e53e5e22684709f2b110c21c8f938cf219dc2f24f9180b201da7c7c06b082d3e3602880ee8e7f0f8439f4f2580a203cc07882d11e493e2e1fd856c9f1312e420784d49f073e0c6294df18dce37c27c3c1570a2d04c626f81309f0b136422787bc9e1b020c7864f838a5e316a7c0c06308153dfe2578e4c9efb018c2044e4789be391a40dc81b09fd0b9e17380ee9ef7163410a4f7980be10227bbcde107e5374e021808c8edf047c05d80d70ede355c6aa8dd28fe71e4c3f94f759b4e070a7b9c6450cfd08160ed82048d4313bc0a141e1806a37b40f083188d3f1a7c35084489ddf014c7774f71814e05fa7b7c3ab0db93db600b802503953dae12f82129ed30f84211873e9ecf1a4436e4f65872a24721aec13906b93d8e215880108e13d8630188569ebf114c2388f4b1ae13d762cb85c29b0f1a743794d698eb21d5c3f08d871ad20fd279ccf3910ad3d6e1208098906b1db441a85ae9093181c42487cd102615dc31084a89eb306340eb82109ad3017c3a687eb00ea01dc20583291ad138463a78e109e23017c26c8f108f631e4c3d84efd9dfa363a7abc53702463d460fc8f510aa93d5602f8e85007a0f843a687eb00ea102408e8529011a21a43ac8ecd0fc219441fa4f53888617027a8c7f70f1d3ab601c8eac9e9f13bc0a48d8e9c9b119c7264e4b9c961d2a74dc5c70b821a7c74d4e7780fa08940c58e769e9b1cf43ac4f4b8ed620127a4c15b01393d1e3a988049e8b02fc3a24f4380be3a1601b8e849d9f15847674f418fa2051a79fc5610486100479ece630b813cee0c581aa9e731fb44004f3788d2145a6efcddf011d3cd626f87bc9e67355c3d14f3180163c223cac0490f2a361a797c4ef02fd3cb60df80f29e571f7c1f94f298b2e17aa793c03d08b2107c6a68dcf9b9e0fd2684c16f1a1138ee0278e3a9e1f199c7874f2581820c62791c3f50fca1f9c3c5875303563c8600580769db7095c76d483b8d4620ea6c0cd8103553c7e01a80e303953c761d1826e9d2b115c74a4f1b8ea601da78cc53d0c7d3c5e27684eb1ded3c56031845901393c4e25984149c2300f41f98e1100e93c4626e84db007a107c204807501fa3c42708c4851c213c461f983f50812102c24585371ad937a63068de89c77030c3cf8e3b01313c3e0df82f69e1b16343de4f0b8dce1792777c49f1ddd3c262c6822104213c1e2c682109d67051475981409e0b003c1084f03864619b2780c2671ab91f8e257858308311dd63f187e70eea1d4c06b800900e93bfe05d8ed49c5301640238ead1c5239e277ec3b9028939e60238e789df713cc2788ef69df3167c2ce8e609def155c2ae863e9deb376c6b24dd380b2374a779c03900b23ab43a6874b0c52355c6e94ef182b63532777c42507f53bb603982d903da070a775c1e30a82065a6b2c58b1ac93ba622d876c9dcf0ccc17c4ee582e605d418c4ee381860512770c449028a1aa41ad4edf8e9a3b763ab8d729db7055c0554ed98172003c07b82d903593b5e0db80349dab057c27281308337066c39d4e859d0a3ab2703c1271c0d3b4e2c9821089d30194033831882d305b40b444e789ce13a4768c4950feb20343fa4ecf8486071240fce9d0891202e2aa881f101535a60ea8d6910953b3623984a9092a20244084ecb8776147a764c053093e0fea763c4df02b639240984ec59c3235e2761c127024a0c62760c58d045a08546af80909d530f9c7544ebf80da0c6275dc45d1d75374e0ad8dd301393af605d80d69d77059404e4eb98956120a75bc06308b2056c6acc09d1ab2023275ac5971af302246bc4eb387721f42758c5611cc93abe02c80749d3f3a7c0464ead823e01d26adc25d0316356a1a5c34b069a09c2067c18b043606a4067873c9d57093c02680989d53165c7124ea79b96370a752c231011d3a8e22e816701413a86077866901e13a7e6e583f49d3b166c74dc5990c7d3a6633382fa9d2f102c12b85710bd138d62c9818b1c693a562c987bc9d270f942244e9183da01da747c0c509053a3601781c69bf715846fd4e83846207cc741846c9c2f385c17c40f9881637246ae40f381f2006c07945b58b6a1122745c4f10c7d3a2602881c7005e03c2743c3b70fa13a16713808c9ccb165c1218e649d07389c6fc4e81891a21a272dce5b1bf139fe1fe83fb0892155c2ae847b1cfb13b431f4e7b891a035a73cc48d07e539de39d8e729ceb0cc433482f89ce71d540474e7180aa158420046f58e721cdc34e86f49cdf14f42c14e6d8aaa207c3f94e6b8e3a1b42734c49f0801399e2cb8e658c1617026bec45f1af9398e2cd85991cc3126424e863e9cbf1f9c3af808c9cbb1d540464e5b8086107c2368e5983460fd270fc1891c3d395e2ae85c50cc2100272ac7570119394e33086d09ca31fa43a54e4f884a210a726c6e70a29044608681110069392e6ab809c9c931dec3b3809c9c8f02ec0984e458cca128a2d9c6b10c0216ca721c18b042135e62338d788acf19942b34e418d6218042d74e3f895e104a71ece2907e938ee0788667037e0ccc17b4e39883e0fca71bc2110f3a))) (q (ReplayFast.packedGroup 6 0x34742928d14a12f01a420d8b0b1daf14a484b41c183823b5a746c01b1d1942ae16882d5039542a610082e903893a4602b8e911c59429e1148239185d42960aa906b02a5428e6278d191da63212850c4430b85427e33c867b00d2106282ec043068e417270dce791c36391a84ec5f91a6d00fe01f8e78a137010c84ccddf08e112c628984d0824b01940b984b10182049408b4ed383163b4a84bcf1d163942566668d2f068e05bc610509388ae3de2848c60f08d209ec2cb8e0ca11f314c846c22519111396272876ca1170bbc68781c5023207b40005077a0ee306a844c41b1616107c7ed8cf49dd30b0c0e24b0f95d62c2458784d989b2164c7745087823e3ab400480d4a0db0804836415f89ca057c0994c918a5e14a4648508585ae0b4c0a2508388a22fea7c6c10d020e3e32698c5290a6634c2840c41d08e141fe20e8f96a0fb14cc66a507b956214bc552507988d205bc15480aaa0ef030c0a5805105de03da83ac4f31d1541ce22185c4a0e3022c05b506f88363c72836c2e5038941ae0618146a0d3199c17b50678c4e18cc2b54a798cf6044c18c4a7394e629e4112905ea0cb108c74f50578e761d2a816c2ef038936060248d809cef010473b4d5b8436356a084c423021138ee71d8fd09d2b020c74a47e388c21f8a476c03920ad213e19188ec834f192c0d347098e1240b2217c013085d1dbe01c876e867f08f44274205867e08127b8c3bd1ee13a061f08e80817f0b3c05f4dc3808e370a80fc3a1203d3e0622c8f80a0330e9c80c4fa588c63e9275cc4eb1d7120e641c83f4a04b0e348125063809e0fea7b2c6631ec9418632c868c887710ec2e1505f85960b34751c5930429354e1f08f4c826f3a8c6a981369bc337842384e179c2e071282ec593011e357c10a4de19bc20fd282dc2cb059a08a410a42e7824e0b9a7a6c2cf059a010c7a68dd2922b24542f24ff780a23fda753c0431d4e379a402c3e110d1005622983e100fe0b3c1668059084600f42388015100941660278098a0af0b3c1649055823e0352829c05f1f61414622684211fbd00fe6e5803e9e631184224425d8ffa355c3ff879704ba3cc47f9504f81c200d2826c0591d752eae1f48baaa097093c2e25049829234222d6c5ad10ad411e03981ab801606aa822c069104d410e22885f508e139a60298e689b0336041fa504183e6086c02c803b1ab601da813c143028e030c0aa4f1b809602626adc74b1aae1d343cb8d5a90ff3c6c3f346dd89b23ba22f6c3a70d320d3c43f86dc8bcf17b421d85e691db409c4768f02a07f030c09f4e0387ce01b4701503d8d2a1aea81dc64b0d2a168c35c50398ca60b8281bc5051fb140d633480eb1dcd40ce0eb85cf104940c6195866c834f0ddc0d382dea05f0cac3425015874e40523a0c78b0e8140b6321866ca057074c0fc50298c9e0b82813c64905bd409619790238cc60bda810c23b045a30ba80fc6fd203b1a4436f43b7876e17aa80dc8730db937666c68d550426083c219800f026910f63fc885a82f302240438179088a10f46ec87210a29406634c86de9dbf00dc02c8edf00ed27d630589f4a02f151c74f50158d32141c36f4335866a197417b4e9788b23a5a809c4470486170a3dbc60f0d9a170a3c8c79103f11e363c680610f6d40460d48d6700e5403e116808ea01b0e3c1ed500b85420c94151500983162082752c0411d49401e1178e20a00b013412580989ed7164c7b54ff980be10847fc42038626080a7fccff910ad033e04180ce85eb0ccc17a4fdd823e3f7271fc4611c7d400e1a382149b2302041a385931b210586220803480c301840b0809ca003197448e4e4b9c9601d2716c0171c593ffe0128569082d3ff629e85809ff7114c02c84711ff33d1c03b477d89be056c0994431873e09ba217c42f002210c47fc83470efa1d0c10a4ff9868e04d27fbc2ef03853fd60a58d089fe709746b84ff18abe156431f4fef8db217627f6c26711d13d562268f54874b0b2c1d2877882c7058c6a64feb88d601a42bc84169efb11647be4fe988a211c27f3c58b0b2239b274bc0631aae1fa474b8d709fcb071c0e2819305e218fa21ac0810b1a08ac1a384350f721dec3a18135001e3dea710c3c5054916b671085ac9fc700f421183f29fc3010c1f94f7d8fd2355c0318f7d013a12947c34fdf80be102a7eec1f30001209e1f38425104d37160e381cb03be37127edc0691e3b0f9c413461d8d9a171a24bcf1d0429124e24b861d09253f6608086808db71a4436d4ebf80d63afa7ebcc3d1fab0c4c1044fd382de051a7e8c04f08013f3e02f841f00e90076017801d01e9343e0288d0f03953f360fc8fcb9b661a0a7e4c47309293f1e1d98fc09f8b0ecc0bd830507b138961f38e248ec301642298d4d0ec23ec27e1c06908ca10527e0c33907b133b61f78cec8fef1a0c3fb885a9f7f11442fe84709f7b0ae41ed4fbb80a203d401781c89f7311647be4fb78472023a7dac6470cd925766e68055080125664ad895906ca25724f7c23d13dd27d61218f5c93e727cc64d823d18e927ce116822919a127be1148239186927b64f68a0313e60d944fd49ed93da27d41b689ee93db0da41b989ec9f6714147664e3d8972109c2674109807a38f47d841058212041401a4fb1884600f403a4faf8086023a7d6c4531ae123a6229805911d2) (q (ReplayFast.packedGroup 6 0x373a805c4851e553f9e07d83a904d221aa711c0431c4539ce22a8d689bb30d1c6ec8e728bb715c42ed4f9f80d2105254fd09f153d3e1602183f51fc2151c8764f618bea11447cf4f59868e3762273c4df09cd1e06060878087070ebc1c187d09da33b445f44f57883e11b2790c34504e1034606880749c0f01447034ed199ea3d0c5854e7b8b22138c3b64e2f88a2426a6efcddf1f2d388e2268d689b8b0cbc18c4c358986106210fc231043e30d2664c44d00fa3322272c45b09c903ce17480f2906b08d404084df1069366e33d86770a3113ee02f803d00ee3de4205905301fa13ea2c7c58f1fcd0de633a84d283ef425c0fb80b7196242b41bc8d9b2092306a6cdc7e5161536061f087e91e221db23f2cd15086b1dd45f443799616348c1bc8d8118a50de65858d231b8a345421a87e50f9e1f246658235078a1adc71183788f93053c802443589be11a401e83e11b36332c11a83c50d6e39ec0348c89086a0d1c1bc842d0f92055c7178dd89cf700f46cd84df07c243046444dc59b8a2fa2720c58b08ae1db26e2cbf71a29360601e8d850a9e08cc0f987e71b021d4c7904d6d8916121c6b64775807a047c73c848d0ee9366e1fa83f30a8e12148054bf79cf2366c73d48358d6e20d255cc07500ee04640f68fba85cb126c17241f7a12e07dc05b4a9d84ae179a0fbc1f7150314bc65b4a4b8d520d7a41cc5751ead20b62bf841882bf0d1c0af4781818605ea172c0c51d7107de87181f7213e2af41728f610a5e2a7a172d09f0a5e2a7c1728a8083ef07dc874852f1ec6316a27dc681102a212a1d2c3a510310b9601e87ff0fbe0fd42a48fe30ca220043a78803108a1ea4301844d1eb2437a0fbd0e321d20b9486c81f71f7e09662978d3483ef180c01e858d044220e42a4854d0ffe200c40087a9108a1d3c0fb84511eb107de301803d0b1a088441c85470ffe1f7c7f184850a9a152440187a9108a20043a781f704b2402c6ed90f3105a334a12cc7df1fc6180c6ed90f30b1a020c1f090831eb21ef427d8bf683ef1ffc3ef8fe30c06376c87988010e9e1e5c01e858d044220e42a4854d0a5e047c75684890002002c02d81f71e123dec41082cb0d2a2ae430b82588cd7064c2a243d1823e0bae00081ed038a0b6484342e5a1d2438c30182e51ec214a4238852f0a66324c235804d010e088467e83e700d237b46978d37095e05d437384191f4a393428c857f09de13ac276815702e60d84610863f06320bac1e88ccd212a0f143c0842d17e6128452542e585ca436401e87ff0fbe0fd42a38fe3090a376c2e48603009a0f8404380830b1a08848798a9d07ce01a46f68dc50cd638c47c286b7199d38c62948d2e8cd701a4357846b095e05d420c8fa50afe292c72086b719aa2f64726812509d613b418c863f05d21a2c3354a4b999a2fcc35981251a6e292c18c4a9d8c061ffc6ed90f30b1a020c01e87df07ea15247f1865107c2073485e87bd09f61a4c23a90df15362a7476842e5809a092c86c88010e9e00f43ff87df07ea151c7f1848521160f84041858d05ca37145f98f8517f1371630187ff1bb643cc110803d0fbe0fd42a48fe30ca220043a787970a5e047c7568489156a2ac4000800b00b638c2172c6030ffe376c87986af044200f43ef83f50a8e42ac400874f1d223f8c242908b0f2e11ac87a84af02ea10642bf8dc503123c247bd8257068634fc0b9831905ca071419b8396a1eb180c3ff8ddb21e6163404187df1fc617241f090bd21ea13ec3de844d17c543d686f8be0a17b180c3ff8ddb21e6088401e87df07ea15247f1865110021d3c3cb852f023e3ab424490df15360004005805b153a38c60fb8f091ef6096434a86168f030f1485e8e310f01437e226805f21bd43ce2c682210b5d136604184d8a1e30f1487050ef84be42f2876c4851f7543ae2558e4c87a3092c36583d1072d43a62978d32a1cf0d1c4bf50e580d212bc20c47f588e61fd47e450e38a5e2c52805c04d0496402a870c25f043a0a8a805c14f05de3ec607b802f03950346068873a9dc705247714f638c063d8a7acc58b0fbe3f8c3cb8ddb0c060f84041822104be417c7848213216e1ef42d7900b05463d640058695073a19c423a8fb10c2e04743a250df807a215c7fc87ff0ffa20040f887df0fd21d3c1f983f51fbe3de47568651104a3f2440688309a87350c4128829104543762fb8d248f2b1e5486750db85a20b540e450d98a5e324a86bc52f1a5d096e373873684b3096412d8744a1ab38642f550d38686085a868c14b028920de11a8836a19f16341138e429ec73614024854f04661f847b18838a19b17d465f50cb89be10d2864c5fd1a7942f610e90bca16f164c85b45138a261cca718c1571c61431e01781c282eb05d4862c27f1a7d430e1df83b10e65427e232909ea17f08cc41e858d217e358a73dc03d023e02ec73d4bb3846a2eca6b1c2211ac542fe3a1878b1e760a547214ed788363b5a2d9c601079242fc2d948358b1617dc41a50478e9e411a860cccb039a10d23bbc11f1dfe02ec3bb4f6b843a0d1c7b587bf02bd42fe1528ddb0f4942f61e28347054637643d150bb8186052407844e58102139285cc4ef20d542de12f85d4a12f425c85850b587660f5a858d0b1216733d420f8b0aa163108c20e8b04a15f0f241525097a12e108c844d089215b) (ReplayFast.packedGroup 6 0x3d0c5f4403f958e2bac11290b3007d31de0b790b898d30d0c26b8fd298cf030c868478b8316162c41e878b0e8616c40d6836d17f531961a38bfa8b571ac42d54c63883e016a621c32b03f131061128c8c9867164c5a54c2780823eda4bdc9ab129e06944bd48bb9176069445f4bfb83163a8a5ecd0c118a51efe11590f2825f1efc0974bc39ec236125d2c52f16fd2e765a6822319952a0e5418c33045231025cbd0692046171a412d02110492e4e2978d308c6f18b431b49efa0fa332a19fc33f13dd2a3e1778051151d10ce0978133001e10cc10a4b9180b23ab2531cf2f028927be4f78a62957f117c7254a9d840207fc18c4a8f87ea0fcc2a384851f612a0e112823918e929c68538cca83c307840f2831888530c0c21441d1833a0742537c15b210510a6180828a826b10a42158135001e08522e5c18b20b913ee7cb844d20a213ec2e58d8090ab091c30e453b8086023c3ac87e107ea1d543f48d571ba2215484b41d183a214ec7a84a6788ba392a531cc43044a31da478c15b0261215617586ee904b31541128c8a902b31941128c9a8fe7089457547cf989e0894642478f8bf23fa23c2c57115391bbe7c08fb91e2a35740eb8825102a40da218c3b50bd509d613a843089c3052c6c7443184f20c62175cd5d0b9e3e0215bc16f20d509ce07e8ecc82b30b446e240658fe607e202dc273161609cc146804315522a9442a82b70e7e023c2a387590eb61d3c3b9878505d62ebc64484e10b1a34943e7827b00ca3b445f48d3f023e3a1484381570002061c02d805d063e10c2032c2eb175e1384692846b04f6010c42a873f0a8e314c04787590e9e32242c687cf0eaa35543ae87431ba212145528aab15522a9c1468a631996056460d878f1a7e248467a805700ce01947488e7315720af43778d1c8f1f030c692885518a62aac553828d02de34747398e0719ea29840b44159a1e60d1c1d481591ef6002c0c6886a89c3010c42a873f0a8e023c3ac874f0ee632245528aa9051a162c3e7826504c613845f4811f1d0a421c000805b063e23c2270c04310aa1cfc2a38c53011e1d643a7877305d62ebc644858b0f9e095c3f087551ba212142a4854d154a2aa4146807d07c2298c665878f1836138469f8cf51a2a115c6c044e1954a2aa40b784e11a391e3e04787551aaa1d743a18aa5155243cc3c781571a7e33d2531c23f21151f3e04787590e9e1d743a18c53154a2aa414682130422002c0c68e851be601d45f481ed023a40b4435834519950bae021808f0eb21f843a787551aae1d743e78dd1090a1cfc2a3885518a62a945558aa9154e0a3404580591fce437c6b48e851d7637cc692811919ea2fa468e81ed1f76118c25782e51f0a40b416c82f3199638646e78d270c1a1b9c2f285eb1c9a079c13c84ef02a63c9215bd09504e7438c146804321b238bc6e8808f0eba1d543ac875b1c461d0c6aa874f0ee61e145cb827304ee14cc2948a6305d608fc5378157056e299c5348ec1172529a62978ccc94cf2a0c64f8c9914d2183415c868b04b50ade1468e2f0086023c7118529172e0bac53787590fc20adc5334a6f9a7e381215bcb97047e010c04785290eb21f843aa8d550eba1d0c1468e2f1c460adc2978d2f02ae43cc0b78a6f14e208047c242b7847e2a3c66782b71721299e6408a831a7e29a415bc2b71f090bae021808f0a522e5c3ac874f0eaa35543ae8743051a38bc7118dd1090a3da42a38e9105d624840ab8a67157e2f3c5ec8b9397f243cc0b78bc2957f055c02890a9215629a45388ccf1a0a2aec8798a6102d23092538c15702de2e448798a71157e30525c8ccc715222afa534cc81150a2afc64c4a67a0da422c5338a6917c62fe455fca611dc9298e021808f0a522e5c3ac874f0eaa35543ae8743051a38bc7118dd1090a3da42a38c9d1a1634ec69f816f02ae309c8798cd3047e422c1758bfa94c301a40ff857f1b3909de04580ae84e743645cb8043011e1d643f0875d0e863da42a38e2f10aa095c5c98a6104e609ec13b8c9d157e2b042c682110a52002c69d8e851bba2fec0f690f494c3023c3ac874f0eba1d0c1468b9d14c2298c2c682130422002c0c68e851bba01d45c881ed023a40b4435834517492e5e021808f051a38bc711885518ce3134299852908c631a4631860d0dce2e5c2f584431efd43de0c08d4c972f215412b827b17262e5a175c043023e379c74f87590a8e1d3c3b982eaa1b308b486c50f59f0a049418c4e73808639ca3c7c07d00be390474284e689c301f422d86dd0eda39ec27086170e921e3c4038495023e3a14843800100ba0b6c0fc46ef85d20bcc3778318a1ab21cc36f4ec1823e421c76081869f0b0ba40938f848ddf1bbc17290d4a1e70d1c7bd800f025d3b7676e87fe9b9f1acc1e3837a9b7f13bc6df4b938086114c6e78b93011d43b627a84489c5f17d4717506d847e41b27e6c32b1f99377e2ff8dde8be708fc16345ab8b1617cc2d54e4b80b2392a874c6770bcd00fe56b803f160d35a602184591ad1437e6fc8e271d5d3f9e7f38df8a05b08fc81650c1883a313285ec6750cee1cda84bc453213142561168c889fcf117c02c87550eb2355c3a7809d1ae23f9c03a5083868e3792760c0d306ca01d40058ec08b5f162c2fa85ae8bb71b642ed4f779eee11c26e7c0590086114c7af8d410b4a)))) (q (q (ReplayFast.packedGroup 6 0x108c01e805b14a211c45978a5d168a1ffc400811f0fbe1d3c03a8fe307ea001c24884890a8e15243de85f508a211c4400874f0ffe01e46ed805d07a21a4c10c85ae80bb3ab402e811f0002421c476806483372dd466e908900b504b62928d1c803b3b0c00e403f807e438c01f8b0a817f082c7fe8569038d00fe056819b019a115c0968421007e139c29782b71cd2157405f8ccd048e3b742978ab3156e1e3c23885291a6e17c469786cd05ca3a742e140bf884214bc558828d017e324a15bc52f056e34ca273cba50259137606181528957088c721403f825a00fc23cc52f19c50ade2fa8864825b322401f805f0336115c1f1828d0106164c09682b70a3a2dd401b847918a6089468a808f0eba1d5473b87430eda02e45fd84d709be0d0c8688c1a88f303346658a711bf21d743a18a73017e11b620d8ec8856f3374132c5611cd104b601f819b04ca0adc5ba88251a4600dc2c9808300be115c1f1900f0eba1d543a1876d025a136426f8d1d1fea306a096c4d70106313c0c58bfb0e760d0c05c812d21a2305a15bcb751a4600dc2c9808308ae0f8c80787550eda0adc68a849f09be41da15bccd909b2137c66d8ff51819099601f819b199612ac28e8b751a460a3406682291bf21d743a18a73017e106c01b805318a61e2c2a382b6817f08a46fc87590e9e1d543f4875d0e8600dc041805f08ae0f8c05f9093081611b403a818b1da62fec339857503ea047439d8265068e11e47a244ab9996066c146819916ea08a405f8df90eba20f46918593083608a40288d150d6e16c42a384ab056f127c1ff40bf8b26017c22b8037045237e43ae87550eb21d0c3f4874f20b63f7c03a86710aea04744358265068a084a01fc0ad007a107c01f82b7017e2d4215bc52f173900fe01e841f07da017c22b83e3051a0adc01f805b10d2374c74f87550eb219443f4874f1fbe37cc03a85750ae6048c5878f50856f02fc01e841f00be115c1f1828d03320adc2d08b4d10d2374c74f87550eb219443f4874f1fbe37cc41c8074856f02fc20f8b4d00b6322a05fc0ad017e066c15b84dd0a5e2dfc3f88c5a89bb14bc5bf841f00be3d543ef84e6856f02fc2c9808307da066c22b83e30b2200fc26e8d7320f60adc3aa875914ea2cca01fc03f1681164620f805f16ea35cc6e584e785de00f41fa83f30a8e121455c8e271ba502fe05680be89bb137462740bf83361ee405f84e70a5e1fc45b98229187d139e273852f16b9139e297841f019a115c1f18b4314b629642738b350a522df4234816f09de320c85c44e78446164c041803d09cd02fe2c98083083e017c22b83e3017e29c46fc8f4d0eaa1d643f4876d0e9e1f847ef86711e22164462740bf817e2d023dcc7b9174a14bc5b9822919991ee60cc85930106107c02f819b019a115c1f18b7500b63d344348dd31d3e1d543ac86510fd21d3c3f08fdf212619c42b98d811015139e1a38bfb0f321d0c3f087b91fc6139c1fa4b9d9caa3d52405c80b1f912dce01e841f011e1d5c7aa4b0f87da1372551c05f10ae3d1c75644e78aa2152c27345ab890a418a28ec4dd1889066e056819a8957100c8598cdc83372a8c0cd8b7480cb0c7c032419b95462c2c5518403033642cc768419b95462fa401b805f00fa2a8c0cd83e316e6162c08f8e851bce106c66e8aab154e34543ae87550eb220f472086dd0e9e1dcc26b84df1a3a01cc60d81ed02de147423485470b56349c28b851b09561b946e6451d80aa147424280dd05b22c3a5b9caa30336100c66e8d231bf6106c7684b338fd21db43a787e11e212c3e0e281c9004a41e2271c4e309512b9e277816f1e6d2a8e3e78ba494ab032475c47cf8f9e438a528cbc317111fc6297807d083a01241f1805f1e863d543ab87df011e396c7f183f50e9615440cf87e90e76424c29487ed81fe3b320cdc19b18a62b9c5a284211e862f220cdc74503362e943e7c4210a5e3d0c5f9419b83362dd23cec2ad0155066e5f4874500fa00ec02f845707c6047c68a8d730eba1d543ac87430e9e1dcc039819b017202ec60d8c89211e164c26c8bfb0eda31a468e4745a1c62c2a39ec52916391a6e2108f428b97107c7a144dd815a00fa11cc22318c900fe66e803f04720adc5ba40bf99962dc4066845707c62d345ce80830b26172c3a587dd017e137c1a387fb0f3a2fea05fca5514a2107c02483f3090e0fd42a585510316164c041805f08ae0f8c03a8077024604740f780bf0f321fc45fd84dd1e4102fe20f83f3090e164c041805f08ae0f8c3f6873d1e2202fc71b82650e89172e5a6859301062e746658b7108ae0f8c6c684d90eda36445fd8b7309ae2ccc1a1816f214a342215bd07b00fa017c20f804908ae0f8c2e58d730eaa1d6474f88690fd21d3c3f0854b1fbe424c03a8671056d172e83d8591954601f402f841f0092115c1f185c9190a1f3c2c9818b1ba2023c3ae87550eb21d0c3f4876d0e761d3c3f090a317f63f7c849847501fe01d41fa826504c61a6c2b981230aa209c215bcd81023a16442928d6c847301245638b0704722bac03e845707c6164c112808f0eba1d543a1876d17f6135c26f834318ce2b6a11ccac7160e332c613875d0eaa1d0c11c807d08ae0f8c2e48aeb161e164c2e58bfb0eda2b6c1a184d7056d00fe66e8403007e107c6408b2d965a1dd45b84c81883e) (q (ReplayFast.packedGroup 6 0xccc1d7813b1d2e0bda313c1e903b904ee1d7833307ae26a41ad86370276019c31346d789fa34d2354cc430c86320a313ca5d015d07962fa8d34827707946da8333075e0d6c31b83d7135224fc4f1813b0c4e0be40748e0305a218b454e86a90c660eec7e086d703ba07ac6c782bb0c1a3ff470b4d8f886e17ac2c04c839b6619fa0f2c333075e0d6c31b862705f20b441eb862d153a1aa431987d10dae36d415381e50562385c0ee83e5157b170c2b24a918b4e334211ecab714be2af411e8a9093533a5c48e423d847a1adc4b4493f9d460ebc49f8d8f13c524fe21c843f190524e649c85070a0a26a249cc9390a0624fa751c333075e0be474bc62706b53a564b484fd12c13a46261841709711b5e0c886d69877070483441dd81d2413a0ecc1dd03b10cf60ed80a71875080e19e820318793a1634c87c110e60d3c12f8f6e8b57106c2d54e7f9efa1d2a3a0c18b0e823cea739c5e105052d162cf8448882b104c20a853d03d218fc73784f30b3e389204ec07f1aae1db404e84d71f0d1dae3b5904c94cf059453341d983b200d20cdc461104e10945a2806d033638fa72fc3e109b139660ed82889cab19a40e54e41883a016a6c1c08708d6360a71dc03b00e538467c18cb703e62c52607c54f19c518e663d8347181d150e31c863309e9065e01981970c7218cc2a190ec993f05940ad8c24985333546148347193d37060d28f828fb3053c3ec4c8393c60d6c06184f31b95207e1f28f17103d30d627790b909c2320a5a4c59708ce3a4a5a3c7df1c212cf62218e969677089c71a427f84fe24823ecc2511e351c46388836907961f6481d4a2383b630d235ec6bd0c321b02198c2d106620c62510ca2106d60ddc4c44a2192ee0dbc4be4a0f86ee0dbc51049bb92ea0a544dd46498c92370478149c5968e2cea4e1ca0f1386140c4e24a0f8a0a141c507437186ce0dd41b88a22867f334419f8b3d044e2d226bac03b03e635d257acaf51c6f07cc7c14e2f8a9e3e0a16bc08905ad1e7602a879c8b230db42c84e238c064372700c603219137e630190cc8eef00e43bb4df1829238ea6f6c3e31d29377610d900894e31564538497f867625fa6e7c0c31df90d3e1d3834e90ab183c42a470986561c226e6c1071ee1027e22c809e9b970224770434b85960d2a4f4c08113d1371686d8fe49b3b14bc7aa4d9180a23c7a6c0c0031db135f6277816f08fd35b61728dcc8ddf355c3f486ee81f3018c37384670bd6179412b857101f135a61f18e409a63119c6f8453b883a14ea03bc03b03e601da538c1930af229c25b9c52f16e534262388f471d5d335e01e874f0fc239647c84c9b80b202740c08eae9903093c2e04c69922a0a02632c5e5122a2ed262dc55b1cc1087e11b821e98a737247dc4c4d846208dc62e4c3b877a0a2261ac3bd14f10fde0218e5f07ed2fee3aa8d571d752f26036819a86af13cc1ab45398a7239b2068c03901a12f0e04d80ae976714f47304b9d851a41c25bec5470b8d2d161f28017004239fa350d0a50d412cd601f8c4c966713bc04483e71e612cbe1e28c3a961f1d8c3f587ff05d63e82582c58b0bee2eca57ec16f0a352bee27584ed0886119c37386091f5217042f286c91e312bde1288ad38d9a3ea2562c60b016d2ae605681f6956721c435c4aa3829a40122a0c1e30a82161253ac15b1e2925fe3978d6083f70b7c3d881fa92b325644bf897706ce25e24bfc37106d625fa539c05105de072a538c5990a890d3e34c834e88ff119c700410f88fe043c0654a5d809a3d6a52dcf3920a129660348465082d0c2e6a88ed285ab0c2c17f820905a929462298d4085ab0b54168804d049e070a4c7c4231f7e3d2c6be479d86160bfc3ce898f048608224c7c2d505a215840e448ed86160bfc16a88ec84a71b3412947af8f5e0a82059c09b01650b5e16982d7027e4214051843f1bd923b61688209038521ae04b892690d310845514865851a02d241cc4211d59209679988369017013c127879c8fe302141f2804f1bd91ee624f90628f3b0b54168856103951e2e3ab87df0ea6396a3c0c52f15651cf637387348dbb09ec23585970c1617a2349c98f06da25fa2c8c64f207912461288098841702ec763405d807e082c702805d174a082a02ec05d00d2082c413849100d23c7420d805b0a5e2bea248c52f0ae6338a02ec20b00ba12445c2852516fd12462e484910b221cf22d7cc35082d16462b985758a5233a22b9c42300b5082e01f8cf504162c2a248c05300d211941f38087092115263aa8dd28a3b01a4232909f03fe080428e453f9aaa13940088ed486af030c1ab90d08417082c5ba451d9dca1e72273c2a91a7d115e1a38c78841701a422b882704163c7222bc06908ca0f9c02e85c9010e115c0298491893e10941ff84171ffe39bc6a38035061a1e0469f4457806e02343aa807d0b16345468e8cdd07c21b72105c41b00b6337202ec05d007e381410543d18a52341215bc2b31a7d017602e820b00d214bc29488271a5d082e01f8cf500d2017441390ac833714fc2c14065878234fa02ec03f033601740328ac515a62bdc6f380690eae1ffc294904320de2bf2032cb0500d22b2c76b805a80bb01745ee805d007e335c02e819b0bea11445b284651bce1d5c3ff84710a52106c67484af1f3d01760cd85f508a2162c2d0828d07c2) (ReplayFast.packedGroup 6 0x8ec1168879043d21f604582bf043d21e61c483cd1f06270c542815890c308b46494793814641c43c8c3d31b4d04ee26680a30f220f4c20d861b066604a4177813b10c23e0c1b1838d06fa0e2426180cd0f2634cc69b841b181e2c542128fd1007633f45bf8ddf1a2921860518389066604a417783d30c360e2c08c886110251f3611387cd00762bb2430cd33044e324a3e6c23b044e2d3c5768c97015a32143e68b9a90272b9462e8c61186208b45a19059015a311c6278b95007a1f362ff86e08277028c199812905de0afc1c4838b071a3a5409d863903463e0a3c8c0a30f220e241c58099016d1e4e5098a0b13ee284450686950c8e3f2438586bb101a21ba3c8c33301d204a2370c4531a1118e64a984fd129918d66268b8104662d0a1abcc6706ae3a2a223c2211671058622381608c4f111421f8034843f087c4e2461b81460e341c485c706660b14283c0b70fb204a21cdc423213504ee4d784fd1339028e19980a302760c341eb433f8a0e0eb480e4335913a227c01a413b8276028c05b42f7930e26f41b789668277186c1d9839b067e363c051813b206a0ccc17b86631eca408c0cc8eab0da61b5437b872b0e5a1a3c3e683350c4e24dc4b789a31342267c4a6901503a60cac14a879110f1189e17b86631eca0ccc8118eab0daa1a3c31a86d30e5a1cac30d86f703320ecc1cd833f1b1e028c09d83350f9a18e431389bf12e226dc4a885d103a60a54370867d813602d2313c6470c4d18e62808939097234fc05a46278cfe216443088730f2640644ba89551376074c6214335926a262c4c385070dbe21e442e8f73205e260c0dd894685ef186c19990350cfa204c31383b3067e363c051813b05ee146425784c31d2e260448e89a885ef0ccc81a88130c4e18e43138eab05ee0cd431580b51a7e38f231cc639105b07dc05a481381ca054233ec4390cf91f3619982088cfb04ec30d83b3066640fc094463999d2149467146279fa23c3c82c461b8666028c1eb433f81460ccc1d883d685eb08a46ec423d876605ea051c2c50145077603684631059028e19980a30872409437f903520d2375c17a823d0276077410c8b9704322a0c19f86391f4624fa0eec0a3204a10e481a823d02760ae44ad8e951351073e38589b88147073c05181b387ce0f9421340a383663f1c37f83b3047a05ec09d80e1087236d423481cf010e028c26190350666189c61d8a5e83670abc81a828d0872066430d81cf05ea1bfc05182bf0f9a130c33e888b03ba06cc0c888131b1e36cc49c8519170a08a464c40a3857e028c15c8e2c81470abc0e784c308720bd4051830d07660ed449c8519058a02bc69f8da50bce341401f8d3a814740d414684390332186c1998f0f102604ec37f81cf01c20bd411e80a30a8e106c43e89f31d3e39c431c487d96be264c03389968f9b223c45187cd0c8e320c7e681d51149204e4a089611356255a3e6c897111e26ac451461b8dfe10e40e7813b206a0ccc26184cd134e26844c388951b1e26fc28188130c36194432689ad137a3c3c0dd896712a221f47e081590dee1cb433c9019136e26cc43c85cd03aa1f342bb487d934e26fc281898707660ec428c8971041a3262409c439039e133426189a7112a363c4df85030276261c81a89a1019a204c1d9893d020240dc76688170a6221f480c4813827610e40e784cd130e22546c789bf0d32130c4d38503059640d44d084730ce622ac45480e106663f040ac86f70cf240644d9887710f2185c4098537206e26b449e8c3b0147028c6da4895827610e40e784cd130e22ac45490351342130c4d380e1019a0c340c88fc103ba1bdc0338db5127a040481b8505102e21f480c89bf0e4226f432684fd1d99222e45088a9111626ac44a423d847a0bd421cc33314c50bd652e82b905ea03a404c423d8112073c09d903506661bfc07080e5207e05147e38db5087210fc27884f30986189c16884271bae199c8348f0f12ba158436a823c8c4f0b4484f80690c4e106252fcdd7084d270e0c881c68c4f189c6c941cf98de073a4d5c1d318860cac3238fca932f2ca459b899716a1264e6c781590cf6366c5428abb14be08a44e141cf858a073a4c8c5091fb1073e0e78667206a264417a80e907fe0394331813b057e0ae47c185c7132616944d58963127e2a444d745a58b4a25a44b089650b4633b22d2c1a3129e25342d28cec9327252c4c981a312bd26460e782f30dff0ccc09441cf839e1bfa354c1d30d5124764c884fd13311bfe1998d611f820ed409d82f9123a3f1c81f83cf0dfe14c44d4cc21199a0d1c64946ff930a261c37f898a879f34dc2978d26839f0ccc17b903505a20f3c0e789a91539073e81a81cf135319d433d84ce839f0ccc17c80e101d2247417b82d11b26064470181cf00ce07741f28e97113d073e09d83cf06660be4070891d135236d41688d93123a0ae40e78725098a146449c8db3184a32645dd8997868e056c49a41cf86660bdc17c80e901c2380c0c881cf0dee24744cb4639998631ec5b286390452256a4cbc1c703320a340578eab20b2159470789971d2f42c470bcce30a5e33724cbc99713321aa44a54db5876605da6d9c5191272333a6c7c677076a0562641c3b10cf2079c0ac4177935205da531c0e5025126a6531813e927f26bc4c1836f12c5189e0f186268277))) (q (ReplayFast.packedGroup 6 0x1964521831d06e6169481c81a5019a30f44f24535820e13145208657149213f434486410f6620347e480cd02510ee61c0886d14110aae32e8a2b0cb2290c524864d067624cc069832105c21ecc3a3880d10e206044e383b309fa14d423786bf0e1e16a4523884d1411040607d81011266131452042a79b4e0ec419d85ab0cb20a9c4f282ab07b90a9e52183b1145607b40d28f83038a0a9c1ee435986b2271a1c3c13907720e1a1c2c38506b121b66158a328f8f0f6c19d872f07ae291c1d88295143d08161e986f706c61cbc3958a471492193c43e8a090b4e1f1c50f899b070228cc34a86b910da371c16f8199034208144f2487d871e266a3e3c64f06c6169c4cd8381146630ac34a87c715651bfe19c8e0b07ba0d8c37f4879857e279241dc28f2055207e32c897e89d3196c2d541fb89d202aa038c07103f5204e19090288ca70b1439388130ca6094430a4653858a02da0fdc653034a07ea40ac2c5067621d2409c7271f79079e2f281e70bd51be62b085c0874f15042c283eb006908f6083823c843f087c1d38b888cf71be440943798cf60de2381c67b0cf2104a37ec60b1eb905fe182830102fd1be637e8a030df2280237ec7030dfa2852409ca19140a1c3450b48099e2e2d223fdc44104a21ebe3d785c28c9309345394323864619223e6c6c30d922eaa3d7c6c70d9e2eaa12ec60308a609742384795884600f479147938cc60be23c8c04b02921d2405a4783829a091482c477182163a423a4c24901311bfe37b884e8de713bc0a046bb88ce1f7459e86ba8dc31084741430b84ce3eb4342830a89f7108c29087e909f50a16053828486a70e3c1ec435186da0d4c1a886b905be0e8c3ca46bb883a3df43ee46ad8e321c1c4df46858846016466b87651f591a0e4218c5b20c518d6036857f082d187e7df8d4320a1186e3d78ddc8c33119c3048e0c8b570cec6b045a58c9e0dcc16f45358c32187c24a4507872a36ba1acc13906b1045608a8fa6894f03941c5865d1dcd124e15a900c870f0e1c41d446f8c9a0b843d98747101a21c424a861f0d7503c607880f505de054a223c58b08be1fea21ec6e70ee110ee77985ab0edd10164ef871313cd0f3601b808f1c4e3d5a1c4c4231ff50b4616982d113aa0db44eb41599aa23eb2075c781154d03a62ae881e8153108c37040a380b20422048c33301460e2c1c4809102520bbc054813b016d02a61e680e9057e028c1e9833302520bbc07580a907120e2c1be838d06c610146308c97044a0562202c0a3066604a417783cd01d20f4c075838907160e3474a852f191e089462c43cd858a028c054838b071a073a074c0a3071a0e2c1c480a9066604a407483cd080a0b140e7440587a602642978b7a879b028c199812901d20f4c1c4838b079a02645c143cd81460ccc09480e907120e2c1e643ff8a1a2ed21e6c0990b490d5e3858684839f073c4de870f136d073e38a81ce85631ab45d5422d89de319a0fec3b105620f720d6c2c510e9061e384832b03f905664b3896112d2256c4a08647045a40c2070c3b50de502a605180910dfe03ac26280e9099a02a41c582ef0712038409dc7d920b20f7a070c0af016e3f0c333897f0cea0e241c683d3079a0abc15f8da902b2019c05581eb087606547c540a985a2028c1c6837d0716024433384cd0dfe03ac177813b098a038433a8389076636d40ac8fc300ce029c05481871d2a24740d683d3015a0afc6d481eb032a0d5c11e82e50c7e13b428a86eb07fe00fc237822687ff11bc2988cfa844f315c6208b78835b02dc82c8e96830f3454051837d07161bfc0708db5014e0b6408c83c3071202442a382ef071a03ac0ab84cd098a3f0c0c382d10cce04ec1998227035a1e44283422788de26642d3895e835b2c5c64a84211302257c106896c830f2c0c6258c7f0076062c0c387830eae1e1c6b981ad16d2089c3ec90591572339209dc4c5019a25fc33a8363027626544cf89b9130a269432682cb0d2a19cc2398fc9100e2034378874910de40dc29a86bf12760d5c2d0823d1b3e14044d88405094d0d3e1da872507b904ee4cf84fd1371024604880eb0dfd024605186ff07120e2c0748099069e1bfc05182ef0122186c1c4838b071a04ec1ff8b89171a1ac44d743ff87a62d5c5c48f830466258a09dc6ff01d2028c177813b07fe024430d843d167e3eac5b3443d8c36024405186ff05de3e8a1a7c0a30dfe03a4048861b07120e2c1a7809917010d3e223843d01461bfc17780910c360e242498ab9069e2d0c564868316aa18d40f989d08d070f4c5c185a58a662dc2249c43d01461bfc177813b0c360e241c58119016a0f4c2d28a070926204a2d2cd15088e108c58a44938f9a281a223c13b0dfe03a41ff8ce2887b04ec37f80e907fe028c17780910c360e241c5809917022d8c2a78b42874f27141198446845b10f481e4091866604a4116813b0c36028c1c4838b01d20bbc1a7809107fe257c4b18ced12c10d3e15f8206812304ec07483ff01460bbc116861b07120e2c1c68091058a3e0c4af85a512c5024609d80a3019a08b43c9838907160df41c68363066602444b3895f12c625a44b0895b112625043aa864507de168c34a832b12ca1a0c43a885910b625ac3e0887310121be41d3834f0dbe3d9c26c8492845b022c30d80a30dfe03a4177887d102a) (q (ReplayFast.packedGroup 6 0x39cc38588b71182231c10288d2820301c41e780d30c8a194c35f40d380e213a41e7810101a61a4c038833b07be0ebc1a78675076a0f640758495006606842b6823f20c23fdc386865904061c3c45341a18f860f3c387881281a7133426383cf0202034c6d3870f11a1034e038833b079e0f7c08083af076a0f641b1864f0e1e241444284fd05be034c3d9880d09823f24485410180e20f7c1e7843f003e10dc01881a1035a0b6440a8101099a131c44484c1121203d4069851509fa14ac5f841ad80e20cec0e483df1b4e235a0d0c0710676106c0d081ad0ea603ac33a807107be1f0c220843f1022235c32d837d056107260d680708343106c038833b03fa1d4c1ef87c3034212141f78811118a0ed443a82c107b20aec45a8363117e0c7c10241a180e20f7c19082d908361d4c19d87c30066007c1f3865b102221d416082bb039222cc0d08bd8864316ac038c3df0dda1f0c1e783eb07d223cc43688c90fee1c3c47387530f62201c47088e311020c8443783ef11be196c5ac868d11b222bc1b681d500e121be37687f7079e1c3c4738807110221b4464801f0062237426388df01ea13f4069853317c91fde37687f7079d21b637683cf1b4e1fda403c75311c21f0c26588df07de133446e471387ca0fa432d84a2875f1c3c48d437d865e0ebc1be83d887bf0f3c1ef86d90c890f7e1e783df0df61c1448c43df8db20f3c21f801f086e00c438983df099a131c44384c11b4e241c486851511aa03d428180d30a622fc21efc7530e260f7c48047138df60f3a376c713079e0f0c3e183e7036642c43764713879e201c3a98712900f201c1ef8901099a0614443484d839237021efcda712221f0c019801f07de241c32d868d03920f7a408c90312260fbc48447538ea616e4408483b87d60f9c47d8d4b1161204e48783ef12091c4e389871b123120461f583e50ac91c36019801f0e1a072a403c713079d1fde38588ea8f8f0f94671456d87d60f942b645658cb215922b6c6590ad90e361c68d8a88630ec421847b187d60f9c3d843df917224446e088d485e30fac1f28033003e0f7c2b282f103851f0e1f286c1079d191632287010e162492322c91f0df6248a31dc3eb07ce177c31d44579996115c60641a1917606840d188ce8aa7191429b87f70aa50a1e1e082868f7f0f1c1e48ca08ea741843a947b18bba16023d7c6770d3a2eaa3a9c3eb07ca00cc00f8f750e8f19642b5470da0c2070a376c8dd11fe1c3448046c18a6214cc66c46bf8d7e246438a891e8d7f1c3c38589168d27240438788fc8cab05946ac464d8c521e5c3df4641868e10ca2f7c48d17f916a62fe909885d7355c3f482ea8b4b02ec22c80631d8d14d63b18b470ec914663ee87e71aae1d4c64d44c58cf20c4418a86770bdd129e2fe9080892b110412387ae892711a404384ed168911ce11a822b18d511be1828dd487bb1a4c1b2837313110ee63018e371ff10ea65d28b74874b41847ba438b8dda3ca21bfc52519d10dde0f38da50bc90d76028804d0ac2151c1ae8b751a2a2fa47538cdc86bb014402685610a8e0d742978ce320ca2dfa1aecb1515962bfc7538ad886b3206c6e1435389d63fc218ec4ed1fe10bf6232842685c320241fe428997f6379a0bfc3010606029c0bf82890a02172436d42df81a6204a155c70f05550b0619b82c110e90b261d882af1c150a9e277846915f9069e1c0835c8203069c08085aa840b193c0d082df0f6220ea080c1011266266c153838b14560c8410242a7854e0ad65348cca854f04044998363054e0ae450482b50e5629241b7818113360d6451942a786c60404499833b07ae0ecc0c089c684070e2c6d84101820228ac253899a8203080c15389e5063e040439582051492193c37b831f098a132c5208a3f08e613f424a846f100e0db44cd86f1146640dc1ac410182020a9c4f2831f04060cec26583d9098a28fc1b18a410caa0b843d9880d1f92266c27e83931491040615389e5063e0ec41d983af143e271c51981d3099613140808a3f148240dc33983a4854f0a9c15ac1a70b550a9e101833b054e0afc3da83d6854f1cac52482b50c9e1bdc0d382c9148e13142658a41147e11cc27e8495101a21bc36085910b4e0a9c51942038996069c10182db8e5616aa101c0cd06762924101831f13ca0afc7eb42c98e5e1a32101c99b019a0b2416e819905b6080c4f282fd03420e3c50442fd8f8e328a16dc2bf057227940d08a088593069c4bf8a470e1e28fc27e865505b60b7c3a3887105fa164451985a7075e0e041648a0885fb1af47cc82de85b70d8c1bb836d141228cc1d782c98572382a15ac36306ee0db45048a33056a0ebc70542ab89fa1af209cc13906c10a9e1bf8a08834f1974515865b147e195c52486870d12069c1538a3505560d8c1b68a33075e0f62153c65d1456069c49983210cb628fc069865714920dcc27e871308dd069e18e89c7034e060c51a41a78cb628fc32e8a2b063a271c32b8a490d0e13f42628a410c8204047d9899b206e20443e18da3102e141428c86730592196452182a7143e0ea416d81a705fa28240e9849313c90b6e18f82db13ca333c24983b8863b1a1c344865914861974515865b147e195c5248535063a28d41d983dd06a60c7c43c4353834e28241a9899a863b196c51f8535020e195c524865d1456) (ReplayFast.packedGroup 6 0x179411f81831159042e01688dd11fa1c6c1e780710e6a1cdc32b8903074242f41f583e901d61f34365863f0d1e1a8c46d8513119600cc00f80270062061419a9001110501c601688dd11fa1c6c1e790bd08820fac019801f07d2009c018807112021ce4075810b030e16842df81b90cb222c45ac863f064a236c3478369069e1f543fc86b90556193c47a88cb0e2603b419a4187805a237447e871b079e01c439c83eb07ca15940858071005a237447e871b079e1ce448083eb0066007c1f483e711f2168c325818711620c9465e81a511f6178c461839f0e22236c5ac865d0a11069647c88fd1162110421b85710a6e07547a881a3117a0aa446185e906dd061e038890111fa168c085802d11ba1c6c06988fb197a0ab446190330b9e20a44238606821701c4075802d11ba23f438d83cf0e7242f422083eb07d20a3414e82971162230c0dc83bf0b7e07dc72c86e31bd501c6075802d11ba23f438d83cf0e3a23fc85e83eb07d21ebc3e686cb0cc6232c1a88f0310c636ac1b287db19a2332c7b1884e805b00b4038810b076a1c846b780eb0f5e198432b84d4821700b4481810b0e5a0f3c380820511fd042e038802d030e042c17f830907ad061e00f8390821700b448188fd0e0a0f3c03885810f9a20b2038c02d051a0b1415782bf057203ac47e88c3116222f40e9838311b608341d1807112061c142e886991ede161c13640718e421ebc1e786570e2a23fa016c90100e200b4393872511fa23fc08582af057e0aec45887c510ba1c22085c1a7120201c4016843707d60fa401383e70216230c2f181870dce044c3b888ad0302220a0c3c90100e200b439381a70216230c0c388fd076a110414181db07de16fc178839c830f240403883e7076a0fa41eb8305060612e437382828217069c4808071005a1c9c47e83b5088210dc12b810b07ae0cdc0c388b111f617a414a85aa830f0fac1f483e7060a0c0c25c86e70b11042e4808071005a1c9447f86430e4e23f437b844106c6042c441832d0646216c2e188bd0ff2169c1488cb30a5e1af2085c1a7120201c4016872511fe1c9c47e83b507ce046425f810b03d623d404888b109fa232c14a81d3195232b437f81a5030e017c08441a7920201c4016872511fe1c9c47e83b50cee0fac1f381a711f6178c19581eb11621c2442c80eb0f820aec05b80b51c161fec0fb42bb918601c415c83d3117a0aec1a8c3bb11b50cae48080710e4a134a0d3c90100e200b43928727076a069c0f584d2864700cc00f802700620e3a0f5c2bf0882382c05a80b703ee09442e141a7920201c401687250ae223dc1da8033004e22c419185010a0a22b42698339020e069c6e681eb0c6d0c8e4808071005a1c944588437087e05fc28b86e509a6069e4808071005a1c9447f832b0c861bdc33f885b0ff2368c42c87c10066007c0138031020e02441918695034e236a191c157120201c401687250066007c01380310646069e0d383348647232c47f864300e21bdc46d83230b22386c1a8417fa1ae3472016c90100e21bdc21f843712061a4431a88b102fe145447b802d11f60e0447f87310c860b1433f885910e60ebc1d688c3115a029c05a438191f6240c2818441086e1cbc47e85e50b9a34ea016c17f120201c4016890311ee140c480869100e21bdc47f8731065618ec1ab88c310b20eac86a417f9202240c34880710dee05fc47d802d11fe1cc4195863b06ae230c42c83ab10e61b7c1608501022622b2016c72f005905fe481890100e2110421b857102fe1cbc25e88fd0bca23d42e686d682ff2404481869100e21bdc019801f004e00c447f87310c860b1433f885910e60ebc16088c3115a430c089817f07ae140480c88db07020cd231ac90112061a4403886f703da0afc19b863511fa03ac397883b11fe190c322864710b221cc1d782c11186288c45646479e060cb4465888302160242322c8ff0c8601c437b88f70a06217c34880710dee0ebc1d686db118622b42e4823e8c6b24040388441086e17c439880d3037217942df83ee871f0e3c19a45ab8b9e32fa284c84d11950eb61d685092039160647e8441086e19e47c98ac10b9a23ea1c8c0b707260e4404c456d8d3a195c735451386ca1f6c6658cd10fa617d480d44f9899a3c0c336864711991256076849489d3195c3d744cd81ce198424ac3e507d2128a22dc6f10d0100b61f583e7005a16021f7c3ef1962388c69143ef9c0237e465e43a789f21db2178c38f0882170c178402d8882007c0168027086e00c41f381e7074e17921efc1f719bd0f2e1828fd482270fa41f3811309710cb6196866c875f174c7b7439d806200cc00f802706690df619f83e907ce044c28984b8867f1bb403888ee837311041f583e5067e19640dc8abc86df173c69e432380e21bdc47f88db11960db4191434f873a0da41e5433f87d60f943a341ad8f3a06b219ec41f1b390c8601e8fce863f091c3db428585660a1216fc375141d0b6e02183f485831bec19f42bb86de30aa158c04b217508fe156833c840b195c16d420388c618d2038c6af00e1027e01b809e83fb3e543cd40cf8f12033a07cc45901f1072604d8276835b015479f41a180724152080c45b1cf5034e1f583e71a9501c603883cf01a61afc162810100e20f3c06986bf0c8a0b0443a832f07b60d8c18d8303076a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c546998f8300760ee40568cb686e71e0c05a428384f60a0a187c6710ce6101a0ebc1490186373c1874163894a055c7bc8dc91e29018621080630a5200ec03f844d07c61ff44008d570fd206943a78d5d00c2058c8288f791f2219c40eb81f50ef220cc40c84a90c4211dc6b4857685d7047c5334185985a098441240a584be3c22024c52f014a2dfc3c08085049201247338547015a06146718ab7101238c2139c46706460d5a0c2cb15176e056679381810145012602480ad1f06338c69a8b15176e017c0c28ccd02b2324a0d1cb1500be2edc3fe88011aae1d3c53a8ead18421e445f941858fb21e0c5f9843b1841012612483ed083a02b45db8f831a6a2c542138529009209cc83f85f1213a0bac3a587dd1f22414c7f183f5034604640c284850a8e27f426a872b0b8d0dbe0eb884884e700f402f841d089a1ffc3fe88010fbe1fa43a78fe307ea3de48298ead0aa209ca1a7c2eb0e9503361e28df4814b03341a78ba5014a06a657b852f027314cc69b40a588f214bc09c406780ce369405285e882733e0c58a8e11196e3334649803b027208bc0c5874d0f0e3cec0d4854705ba39a45f9435788ce3e4c6bf82cc869f14bc1a743519bba2bba1a7cf83162a34d465b85fd034e324a19fc3f507e619442438538819b03342cb852f1f06012458a8e11196e35dc7fc874b0be2181405a87e91a6e14a423590511a5e15c4785433b812e252a199c2b10f3e0ccc81140cd889a033401e8049008e2b7c5748ad1158617f425387d910062b843d483c521c22b72066c52f019903f60408f34819b03f406641018fda1cea07eccb70bfa34d2066c41d20fe1ffc40087970e9e0cec06687d901f9033683f88010e9e1ffc3cb841d019a03f619f810100be35dc7568bd2819b41fc400874f06761ffc3cb834f0202033483f88010e9e113420e8f77090a0c8407e81190561040658c8af31bba2bb207ec41d089a37842a5907f10021d3c3fe87e91eee19441f1805f1aee3fe47bc832115162a2465c8c07033a03f404081011d990d3e83f88030f52317c61c8c3f078a4384618433f95ca2f1c08f832086772d545a18d7715910cde305833683d307a46984337848e1b1c7ae4335864613d200fc01f09250cb600f85b48223007c08841e1803e078208ac01f0229076600f81d8820b007c082432b803e30ea193c01f1b050c9600f8eb48383007c0e04323803e1a7a187c01f1b950c2600f8d9085ff007c76242f1803e35e2167c01f1a910b3600f8448806b007c01a42c18c06426215dcf531d650aae1118e348553206c1f8429388a60a4a14ec5970c1203e214bce491bc90a4e6168f4b094d0a46355835e850b10bc86542838cf243a2137c7eb0f161fba136cb7d07e905661118158847f3cf47e842058e42361a0fdc05f1aae1fa47d6878520a107c6226842107c6215c52d8de11eee3fe43ff87fd100214dc2a6884b1e1a1fa43a7882b106211d47bc83210c2e205c07e84e283d73b940fd41e9888611fa0f1c44d084237847bb907f14b63fe429b8651100207543a78f5106520c82080c0d102021fd20efc1f10c3d076e226842120fe37847bb8a5b0ffa2004328853703aa1fa43a785551a86424c190882301fa116a0e9c01f1cce1bf4043827b08d61b746c188090d3e369477b831306060c34278811282b3099c0ac8e34837318ac27a415d8c9205747fb41b3803e3aac1278e710ac2021402a85971692124c8258afb1cc2141c0c981ca834f097c0f9821b0c35069616682cf0e7505760ef8da481bb056c0ae826e81b3059c22e8d588007037400180d8830f018c22c8ec700063ada0c1c01f03c607a401a4139884235d2089c17b03f5042e71b8cba81ef38dc65340a981ee1324077401f815214bc00f4107829e02da073c0370ca9034e2928cda803f007c3e340a9803e0f9466e4071807a02a2019c3b506761c941ec4031860a0c3a00fc1b3003d00b60a68490804f08fc0e3401f803e0f9c858401f805a237403880e701a623fc38c83cf020e1c7c48088dd11fe0c9c38c8033003e009c0188183066a22b41e0835710c636ac1a788db0d4e04e2083c8dd01a623fc38c83cf064e00cc00f802700621ccc0c18185066a22b44418f65070e232c27c88db0fae1f6a069c8dd020e034c481410781d6041a073c07101d600b408580e7020f1c8c274833e81cf00b4038810b11ba23fc38c83cf0e3e061c0d28033003e009c0188183066a22b40738107187a22c41498112834b23740c188ad06fa133a0c3c18711b9044e14288c2821723744818707079e034c47f87330216044c0c3c1851105044e4818033003e009c0188187022623d20c3c3270e0e00cc00f802700623ed442c833510e6060c456838711b63a1480c88c30a023732085c90301a623fc193870701d610fc1f4843707ce042c0c388f51f6a2164378839d1eca232c1b288db070e146c4568867132223da0c3c033003e009c0188113899a0cd2085c3eb0066007c1f480270062135433083790c7e1a8c46d83651196125419a40d38e0e0f3c019801f004e00c4394890101a60d8c1ba837306d222f419a88cb11b640044418181070a22b2069c707079e1ca448080d310ee1fe43488d4f11ea0614265888281a7407c16085010a0622b408988f680e300b446e8441086e23f4038810b053a0a5c45888c301a6) (q (ReplayFast.packedGroup 6 0x75601e887f07e902ce05980b50432011c0ea8d2303674164235808700aa202c2b08e710b2e395c37c8e93209611ec30483230da2141c55181c5039613d40c881b3060e08220eac21908d6021c02a8b5314ae2ddc5298b4d0ac239c42cb8e571d2608742e2847b19960c8c6e2863f07961ed40c985450af6040e19881ca816702cc0238103175d06961868da51229040e0238b7507be08642358087008e0b542cb82cd034a040c68a41a58b2e3aac3048fa90d862bdc7c985c11fe213c40a8410388063a5c02384350a62338207dc21d169d02ce0238b0a813f2e7c5cc821d199501265788ccb043a2baa023c04721c6027c0ea852f008e438c01b80fb009214bc4308046813f027c6b940498a5e34cc02487cf008d012605982650091027e023803700be108403e8049033211341f187550eb21d5c6ab87e9034a1d3c3ff8d5d061e37cc2388295013d02ce23c810321c60a3420e804700b6011c02481990166374a081c479008e07c40238dd3009206641188103162908c6023841d00fa0f8c2268dd30eaa201427b876d008608c43f4830f0eb21f84024819920f60cfc2ca8aee820708dc081423b996e181469b4103820602ca11bc0471ba61d643a78cc9083a01240cc805f1be60a6c0594231889a10740238dd30eaa1fa418787570ffe1d643f0874f1d3e201403e805f1aa613ea0c1c1830b1107c62d081f704ed07560f880b683a7165c30485e480eb093403a41818b3606020cfc5990cd5040677b83f880eb182430e4049880601d402440b3883a11343aa87590fd21d3c3f08fdf1eae414c7f082db03aa0ca429b86511ea101d67c18075083a010c03e844d07c614bc059805f16e609bc19e869b08121d5c3ef85291fc20b6c72d8551033e04043a540b3816601d413b803f0a5e3904294853316262c5c58c9091163501d67c180b3089a010423c8231043208ec11281d300c6324c0468d5902ca01d20e9c52f01d6100c55b8bb71a6600fc0e98d348463072405980410a5e03ee04787570ffe1d543f4844d162a2edc21084711fbe00fc29485f10ae234d42998d2f04f6179c3738d3680eb018c059828d089a1d543ac87571aae1fa43a787ff1aba3c54577842100ea3f7c7bc8471161e03ec296836e83bf11ac30585971f26074a059ca81080602cc02441039f5e1d5c3ff87590e9e1d543f4841d1ba21cfc328844d008608dc0ef8f56816702cc14e8f83089a107402182371d4a08c43ae87551ba2426429d873f0e861fa42f886050a961544149907b0a5e14a469a8bb7156a34dc697859708d61b9c1608d7d0bca095c6108c930ae2062c107840b080e0d340818d6a853b1134059841d008616a41188f8281672a0414e8f831d4a1d743a186e106a20a747c186e101662c82129ce51212502ce14e80b31f06329c3708afe81670a740598a81070e1e047c186e103e22b3c58a8b1f010e165c2358e93149e14842968b1d1646202457d82531f350e1e7c1844d0c063a943ae883d0eaa1b841f18b1515de01f42c683a7101d0b062cb8618816707c40594237846e0b021c2c18508790e0e03b8f82870338dc604429d8806012212ec09b10c908fe63d8f8320822ea20fdc245029e416209dc14f027507c604580478806011a079c0f31e49068e14e86d1030b119c0c2418189da0b320accff518ee13bc0b78eca81f30f0479440478a5e012402380f916fd042627083ba81f314bc1c081810346042403187810a52056452e8ab71a5e2c540f885f10bfe34dc07c86e70b3e07ec3a5883917e635b473441f1889a11c443487fd17e6355c0a48a751841056665b825d192504265588ab519c614a46978c93162a10742e4803d03e217c435d81591fc61534377810883e300f40f841098e9604220d1c181034608fc1c0c421162908fe042844d07c61e045db8ab708d602b46498cb70c0611c43ff8ddb1e1a358c26b8547059a3be47e841a3830216845db8ab919c506060c0852f0345076e2778e4c8347026c69981a319c63ac405a41a3883a14a4697829d02710616276859f059906063c0852f03022eda03dc07b1d7906066998327049e2adc29985291a6e2bec6974047809206040238ba50a5e068c69a85f5030a308453a8d570ffa215c58a41858bea2a8c6668185196e29740a48b1510d22fca0d1c52f176d011e0248181174a14bc0238d331a6a093c2b08dfb08362adc3c080b5034608fc3c7860f1a6d011e2978e310a5e2c54297850104b206643c08bb71a662adc6718047049e076c5f981590be242742a382e506fb171c3648e9a830306042978e30830301245d2818121c602b46fc886906fa14bc6fc8d35196e2fcc2c587c91cd233342a382350b590df62d08ab908f10de610e8cd0830306043c08469010e11e4297804d1a662adc1278e710ac202fc24c8e63093a19ac73e82cc830314040cc852f162a34d40ed803f0bfa32da084c529083a04247578181023a3c547668c52869f18a43cb8432852707dc5de41db807a076c7fc410980c61074756811f0e9a1d2c08487df0dde3e720f1c28d1059011e0238293083a018c756834f03c50dd621d8c02819b17f40f9900680c3033466083c719450126297804900c22dfa0b1c5251a7101862978f83089a34cc58a842106ea2edc030852910ae410c2998d2f0be234d469b80f9088639340b1847e86eb) (ReplayFast.packedGroup 6 0x2dc09c8b7504de04e406c8af90fe62c1c14a8acd0082118c2cb860b1f2603ac047829b00422c2214dc7550536214456d429b8c1603ac149c42505250a5610f85251611036609c826f01b10a4e23185971f2602240248e930b7e0ff41fc80170cc2105c2bc9074825b034c66c40d999ba423468a8041025a2ebc02c84630b2e182c7c980eb0526306c06c80211a390a4e04787551aae0c948268d1c825b087c096426f82722dd409c8b0b016e04e4057860b08c609ec794806912421b742bc857f0b2e3e4c68a826f08363c74096426f81d610d440284850a4a3474375826f1dc9087e3058463052504e6294821f174a14bc09c80b6852709ec1938d3f0a223ca209cc4630c1609dc13d8f291a5e1b9c09c428989be27a2137c2e5024e12c4344863e84bb3bdc6eb4021904e109400b802105c1087e10f804319f9087e10f80b70a4209ec021852d1a0a0b04686421f808607f613b8b6c83a3010c67a41a5846e1714191815c8347351410184b303b1061e30485971c4a118c11b85bf0d8605760fe84f508fa07720acc48d06b1044e2cb846715f60b32084c3231b5d03fe2e38f531e81039e23e84f481a3344c1758be4819f182c13d816f08ce13bc79483bb204d01f622c806300f901160f98ff31ab601143b240bb830a0d5a022c0cf00e5010e0238d1504ba011c201804500c6010c07580bb01fe099407381130c1603440ac8041021105665718bff18a200dc06c411384ca2bc406f846d1dbd039e192826500c6116402380e70082195468e40e795c6039c62840d19cd2165c2338f9306ee1bac1728ef68177010c022806304ba011c1f180ff01a23ac40898be91f06306c05d8e771911044e021825d008a03fc0688eb1064a018c22c804702260a2468e4113978a2f9c020865481ff097402180eb008e32c45558b75010a092473388090259010e0ac811301fe0114023804319b9042660d80d91a39010e021860b00c6116402381871ba6306c6ac875502ae05946ab8d1d1aba119c27790b904ae04247944159822603fc022809b008e100c66e8b75010a1f641248e670dfa3a5c3c885470cbe068c02381590ec61f7c29283f5007a2c220acc063008e3aec53a8c188227011c2018e97043d03fe12e80d1808e32c203ec15b052d011612e85970b42011c1f18403008a01f407f80eb19622ebc3058eb1064e044c7c18b0b09ae39a42df80411912017c5f486af011a062c3aa87590eb61d3c6c484ff090a034420d83f88227182c235827b0b2e3e4c36e8087101201240d28da506260c0c08940ff8b42011412e804708060a4c6588baf19ba11ac36e8b0b084e3a5c2b8805f191203fc66582291ba6201474f83cd0eba1d543ac848b0e861fa43a78fdf081a0c842158455094a0ca468e815903a2400c60d40ff808e2ebc65884030dba15046448b0b00be15c413d8aa9154a17241f1824702ba3e0c137818b044a374c7ef840d079a27ac73b875d085607bc0fa80ff0e86125a149c5a1008a011c2018cdd17d23a5c740425d84ba16845ce804482070f2c3da8102846f419c0f842318cf60a6451c86fb147507f627a8197090200d20f8c54309ea18ac2b541b9818a030c27a41b38112030c01a40b398d217a2033c5bf064606e43684045808a07c2024c0891df60b32022c045008e348a022c049008a02cc033415f95ea328a033c2370fb20c9c02581b30b2e11ac0238403040e037c0af8e69046218247c983770dce019c0a4829480cf100c235859706ee0c9c3528557009613d431e80c503fa019c31342319996165c23583db00c227342dc85bd034a2784168823082bf011c0d9823701be081c20184271d2e0cec0af4231864e165c23580871f260a4c1bb8809176906ce2cb846b010e100c02882370fb2093c193826511da109c74b81b31f2617047ae855f0ab20ddc191863f0ada11ec23e84ce836718246de806113f903ce02880f509ba03ca022c0b3009208dc11880450366011c6658f8319622c2c6448be903e600ec02f818b05ba047c808429585ae3bea149cfd10b7e198419186d08367093c0d940458462013c128802d0366011c1f18f8319622c2c6448be9183607cc022805f0106062c08f80bb20ae38ea118c04708063a5c68a821f99ba10d458541d9832e075601a84810195057e10389cf01bf057c5854049809207c4059c047015a2dd2024c0b30092086402380df03aa087c82c814f19a232cc1178c5483ab037c02381d50f9232cc1bc8c8a83ab037c0238b7681bf011c13282310fb2332c04f8c6b044630da04fc21d045e30ba024c0b3008e01245d880b30092011c59387d9013d012602383df0432011c2018597046e012c3ec80990292012466584271d2e017c14980df040e057c0ea85470b8a17046cc86091b7a27641b389da82bf38dc65840df8432012c3ec8ccb013205242cb846b010e23b40af904b0b820c8c3048e531b5e343c0e280df03b23652149cc79043a32920afc547007a0fd43ee8d5502be0874644415f980a2a1c635821b02be32ba118c047168208c45a94237808e2dd210dc327003e0d4a0efc2e51fe102ce10c8047080602cc10d81f101d602b40ef8b76843702cc10d804708062eb45d38b8f159a3a5c3ba421b808e100c74b80ad16c22cb456340b38166011c65880471f06086c644423184362d320f8c047175d))) (q (ReplayFast.packedGroup 6 0x288417b896912821aa44ab40938a52333a033c27b1a7e182c2318f29078200d45308243010e165c7c980eb00ce1bac0f581df2151019e02883c1048605ec0888f8d036e06bc2e38205058d011601a860b08c609ec69f8a610486165c7c980eb02de05a410082c707aa2e4a020c155039d00d601a804503a100d60228b0b012a02d402080a700d200d43f880e900cd00d60208045154e029c06c8af704a21f640428ea908c600d411b80d320e6106c19180e71f8500d684f8069008209443ec80851d52118c2cb818502ea13ac87283610af23bac31f86cf0b8a428433380b307320c1404980cb0069036604a80b5014e01040a68045005a013c55380851d522bdc12887d90b2e427c069841b1fd6296483a86cf0b8a428433385df073204f469f40d38fca1b0467040d1812e251a053c0a7012a02d2053c0d1012a034c777806900821fc402280df040e029c09381510329029e0348041009e021405340d380d2044c069906f01b1044e0228095154e034406f820702a242b4093819481b301040228095154e427c06f8207010a3aa423180d3030a05d409384eb21ca01841ed857f0af2276c31f840f0249034e02280d10082012c04a8aa7010a3aa4148806901b2061c0af40d180820214754804509de42b204acf83008203ac05682491cce1bf432f860b010a3aa423180450b2e03443ec8095064a03a405d81970af21794286841308361f946068ef317b5034602080eb010a118c12486fd0646399c754811304de01040758113008a02b41248e670dfa197c23185970c163e4c0428ea909ae13c483a8efb0af217a42f286d9032e016412b8249021603ac0428d1d08ba35c43b3881d01a2106c20a84a502ca142a068c03b01a210d40694197808a2eba0aec6cf0b8901160228f8281b301a402080851d52118c2cb804b01b20692074c04104a203a482280b481d3165c0428467059a13ac3058e671f2603a2022c04103520112033c42500cd04fe08f8bf280cf01a4027802d010a3aa43ec8066827312345e74095810a3aa42318af704a2165c30583371cce1bf47c98c650d9e15e42b590750c7e013c23d80950822418a089c597010a119c16681850c1609247c98112808b010c702804521c5049e304813e824b128409283190d1221ea08ac5970c12214c70e40d982920362089c11303a5029e754842500cf118c0d14045814e019c8228044816705d484f84630afe177c0f540458082019c02280b3022a393c2dc815120b1045602080851d520114034804f012a118c352859703ce065c0ec811501ef10947e140b39dde019a04ac46302b9019e09c8041010a3aa40228069040e427c23187810b92019c3048127016605d400f84eb21ca05441ed89e30afe15e42ef85dd1dd607ac31f8d3f060a055c28780cb1f86189c20d80950d1207c471b8e11070203dc70d8bd483e3250c4a4894712aa250410683670d5a17b2093c0670c1204e402080851d52081c84f84630f020f6c0598175003e13ac872857f0af2177c0f5863f05da049c344834082bf0f6c1038097032a38dc1c0815f198231b41e390e6832b0f6c0308948816702cc033c1390082021475480450f02165c0ca80851d5208dc03380951ea506560ba801f13c604fc0ca81d38b8236dc850419587b6081c0ca8e370702057c6608c6d078e025c873419584320f6c0ca85470f2a025c1ed894712921efc61441958b7e1b4432b8097129e251c4a489510e2e30a209fc041010a118c2cb86e703a615e405d86c90b7e1964398406780d2021475484630b2e08dc0c380668217012c0a4809881b3427c034846301b241d47f58fa5098612ec15840d989e613bc0dc804b1d42189c77585ae808b01040428ea909de0114059c6091725029e09c80b4808b1e0414984630b2e3e4c02080851d5213cc277813909ae1e0402285c12142151c32f8db7040e41d429e89150bd2179412b856d0e42029c0f880d902161a145d1822f1741029e0348feb04fa3e9425d84c309660ccc18c82fb0681011623185971f2601040428ea909de04e43c08219014e04fc2a38dfd016615e483a86670cca1e7c085809701ee33a4227888d00762ea463d8ca717ba016402240b388c602cc101841b021608fc653413f814e010423185971f26021475484ef02721e042df813f20ea1b2433086630666081c04b897b047606546778605194d06560ca81f30c0a17bc4a641958a4232ea09fc4630af215140ca80b2814f01040428ea902721e042cb8097052a16f405386c90cc6081c4bd852f0475029e2318f9309e61b4483a88530af215143e885e9005e029c09f42958082021475480970432118c2cb8f9309de04e43c085bf0a8e37f40858ce309de151c085829520ea199c3328cc3194e1e7c0f98bdd05ba251214ac0691fd63e9425d80f70c71042e3ca8529021504e68718041010a3aa43c084630b2e182c7c9824921420c8c2e0865f0da2044c09c81f104df13d423d8237084a418a0f8c5971f261e04024857482731e0404284630b2e182c7c982491d52428419185c10cbe1b4408983ed03e2165c30582490b82151c01d842307ea1f746ab8781010a118c7c98ea921420c8c32f86d1022602b426b90750a7a17a412b80d914a22eda06cc4230d5e0aa42908485091a0ccc5fc40419f0604e4021804119e9023e83a8ea88083) (q (ReplayFast.packedGroup 6 0x6401280410b8a03ac36786c70056019425a84eb03ba389410480f88057165c01a824d0b8a1b1c36780eb14e20c1c31f84eb005501060128019006a0114075804080cb033c31f4041808202c2022c03505aa02d4020d09f043500ce275831c804b006401a80eb004a118c2cb860b1f260214754818506a63992012c019043e02ba00cc033004a006401a801d049a2b4c2cb8041010a3aac3ec80b51d520e4c237904b1eba15842af881f008a106c06386c117261f94060404594b23f0c2ef847d1a7e128c11e8f88808302dc019c019006a00741268ad308c6165c305833701c20abc2f54019806600d400e824d15a6009400c80c68057165c71283271b41009601a801d049a29c42cb80891d52033c27884f301d641d47f8815c803300cc01a801d049a2b4c2cb80250b8a1b3c363809500323aa427a847d03ba03cc6ca81c5072a3aac05b4019803200ac3d081c70f6a361a012c033006a00741268ad308c6165c2a3856100821abc363835d0b6e23b47c98c6f1fe23aa424084d71c0602d40348045038200947618112808300cc00e8067006a00741268ad31eba0104754855f006602d40328093011e06f40d883cb01a5024e6d38d61072e0c04355836080cf1f6405b4041803200ac1d2817c806700d400e824d15a6031c01a8e65003a00cc0428ea909ae27d43ec86af0a8e09345698eb1004b2e4c2958024806700d423185970c163e4c0758e650a8e007419b8ff1049a2b4c75880e50126010406284630b2e182c7c980eb006a029c01980cb153a111425b806681cb039401a80eb08c6165c3058f931cca007419b8ff111ca3aa424080cb88c6165c3058f9301d600d405380cb0065039601a860b1cca00741268ad320c200ca060cb090a462c1a04acda70d1a0712049c0ed1a4d023e33d8405011e08c414c87010e1628f2047c08f0a4614b4657408f996a149c656406b9d7e3c4c18c40678936120a019c0670be500965f38d1302b2336a00ec0350182157c01980851d52093c7558a71004a0b5405a8069213e023c0a88291003a18242db8dbd022e02544f740658bc201945da401d806a427c10d8069010a3aa4026824f08c6165c2e18045064606e40868e030c4e070400e4025806a03042af80331d56021453884630b2e182c4fa80eb1f260c8c047863f1b6e0544062802505d207040748ebe804b00d4042804d0abe118c4fa832301d629c42cb860b1f2618fc0628e031d5211ec12780f5004a0b3c0498ec2804b118c2cb860b1f260134127802500d6070c54e82ad0dd23ca2060c033010a3aa401a804d049e3aac2318597209639942e083230c1203fc7298daf0f6a04247b681cb0fa203940c88d951a1e165c2e086091b7a00d4732815105e227bc06080c70e321c045028a2906d628c2060c11100c20302088ca0113f20d944f840d3810e01a40ea83268083034c02040e381c6044208bc0e30381044e01a805108c6165c7c9855f14e20cb413983230372043407a41118036431a047c089011d04266f181dd0982080a07fc5bb0212071207cc0190056071a079c47d08f61342022c463008a4312077c3bb076e278a076ccef08462c8a073c3dd12ee25f41b4897881cb118c2ee83ff0831033e231909f0989031e5c98d26818328941b58a2c8167079c14085ea808b0f041de85ea806700cc05b404196f6346c5f78ea719c100ce23185970c163e4c0758035048629c4053803302a6055404480c300a2380c02080ed01ca0bcc17490751d7e0cac2e380ff14f23a3c31f86c31b4e1342020c03302aa054c0228041015e022401a80eb08c6165c3058f9300a2090c06180a70196380c758827b019e34fc1638169067203cc242812d0a8e0fdc1d44045806a00cc0a9808902aa01440618e03014e118c2cb860b1f2603ac12190a901fe05a40574033814e011401940a78c16118c13c80af01f234fa022c045006a090c30580b30b8e157c0dd8db1014d02ce3c98dbb0402029e163806784f602ba019c0450082332c07580350486182c2318199015e09ec0198d3f1e520eec4ac8067014e0f62033c30507aa05ec5da80c70289011623185970c163e4c0758045061a0c0413c80af1a7e05a40334045806a010466584630b2e182c7c980eb048629c406080b301de011417489e31d7e0704809889911220d9c44d838d0e4205e40f380e681df00d4028824301d6118c2cb860b1f26030407780a904063b0a059c035048603ac23185970c163e4c06080b300ce02ba086c49b1fe103a630582791e521ba46d640c180a2008c01780c1153a070c174831904ea38aa073c3191d7e12cc761811681b312bc28f4095812a27b416f8a2706d628ba069c0d31d3e33ac2908ce681a72e1c2908b828197080475f82ce818f165c3058f930486006c01780c70192070c0e58ff104022a7413a838a81670aec2e340938c1609e4049409587860dc44f64041808202ba049cf29076a0b1a022c0c301120bcc17490751b9e3acc75f81c10b8d0106022815300ce024c019c0350c16118c13d8f29077634fc1e08a6104860a3407581990a3a1bac8488173058e3f040198d8f0962394c020809519a9024e02280350486054c033860b08c609ec79483bb1a7e0f040348087033205ec182810d012602cc4ac80a71f8902ce0e087930b8d029e37b828d12b20afc3908033012b) (ReplayFast.packedGroup 6 0x3ee07d80cd002a0064084821d19a5042600c8c9c81f7033400a803d084616841f084510bfa3efc03a8f770ffe200c4008651108a1d3c2978109033203ec0038083043a097c5468bd7025b122403640078ca20f8453e8bcd1d5a047c244800700020a3c03640fb81f600542fe845100ea151c0848eab019a14bc2118fbf100621143fe806908ca021c10c83e102160c240c98191025a302c6398593216e13942b890e5199d04b60348019043a1f8c6484109802a033429785fd021208bc10e8c30821330fc0d38c7281f714bc00a80cd01d203ec5ae40cd819a03d64328014819b033429780191a69033600a803d084616841f084510bfa3efc03a8f770ffe200c42281091926005422885fd08463efc3ff880307c2168403a803d1eee211408480cd01ea1f6401e8451084617f409c8f7681eb03a45a840cd87c2168400a84510bfa01d4211803d1eee3efc3ff8803108a042406680f5192104263cb8ddd021103d62118fbf1006211422885fd00d2119425784190ae242dc63a40cd884600547df8803108a11442fe80750ffe00f47bb85a107c203d4066812d1926042632880830b26042423a87bc825b19442fe84510b420f842438c9102131e5c041825f20be01b2066c423019903d621180151f7e200c42287a908a217f403a854700d21194043828d003212bc20c85710ad204b405b80f51d56093c184815081eb38dc71040cd9f7e200c3d480cc81d3022c072cdff002901b6036858f0f7a175c2ea86970a6e39b2036c66f0ce21762035cf1d00da005c01184610e0608b40a5835505ce01aa051c34702b60d3c3b18f49001600240978214813b149458e407182de03a41dd82a6802b00545404051868e08ac09a401580a202b4297801500a202bc5db80711c62114c0238019007a108c04e8cff17ea047c7798e4b0212308a04ec46700b2114c01e842307c2028c5f98c9317221634257809d0e95028e229804717c2047c4748e4b0a66095c0ab815c80e338c400c8d330146114c01e842300e20904072814f0a322a3a072c45300b2324c66681651841028e229803d08463d3c0ab87611a9a04643b1900b056101c67c184530846153c6c280a30fba355c87b40158a5e38c4057805101ca03ac00a8d3300e22eda065c1ff138501c60238cfd1a6a0214230818100e2092401e8423019617c484e8ab719263fb409f82e51fe20df2065c04d00ea032c2a381ed038e270c71681930fc501c67c18d3500e2324a00ac0e503ca2edc69a8075002a38ba038c0590615005602c8199084617d48218f5f019601c400a87fd04d609a413383291aae29fc3c681f881cb114c2288bb880a302bc0288ba50a5e15cc0b4405182b203d405780eb174a14bc6998d35008e33f4718846521ca15a40b980e5048614740e28e8d038e0b64028815f1ba61d643b98bf31c2630820afc16f056e1bcc2e3839502bd05ce211901681cb03940b78dbe81cb324c22880e510aa42741cd82250a663182072cc211f060394666406580ca2daa0afc06902de41e40748d3f1d0e171a0acc277174904260ab8dbe81eb02bc07a805d0ae62e2a07ac0af0ae62e2c05785730846410c3fe8d5701e903960ac8c26815f14bc072852f015e04240af8ce282d30064699415f81d6057a0b2c15b1e9219343b1415f956e03fc71841098a5e04240724115822a2f8a084c0af0a5e338c2128843021238c2057c4790a5e02bc07290451c6105760f48d0282b3357c11c415580ba2e2a0a9c6e50e6903d65a88b8b01ea2ca209ec84309923f42096c46502de13bc69f851f04ae3fba080c59b1cc60402093c42903c1049618f88550aba3a72089c55d022504262128109104d00862128020822f12ac7c1411588763052089ce9d009104466cb8fd0804311843818020821b10944138843021338fc0368e6e81ff10948318843010a38fc0c28bb281f313bc0eb40f580b2099c7d640f384560a12078ce1501b503be2e286cd01c103b62fb8b0504c220fc3d5883681d313bc35040e5808e33f2070c6150032184a069c0471a15033e22190eb1c31032e01e8388818f0b640d040c58ec60282060d0591e5a3f4205dc17f0a5242b2059c32f20d102c6421906314b214f42b340a79c8a395425140958daa15bc2b18400812708a4320408f88be3bc203ac03d08463782033ce5f0a91019672f8b4a808b011465885fb1a49011630285f9197d010e52580ee808311846f740358ab2067a019c05101e10086010819a804b020c3a0401d80fe111a00cc597006600643048035003a0092019c035003a399200cc043003201046864025990202da00ec0430032011400e80350b2e15642af85b7004a02ec019808703f901163c08a96803b006401a8597004a119c022801d0c121b9c218837700ea019408a80b280cb182c12185c6808b009400e86090e7900ce2cb80850175007600c80350b2e00cc2138eb10ac20072019c0350b2e00cc8258ac5006a00cc00c802b0086171c121824d1a1a331c6558cfd008a1ad45224033806a009401980190086086c54c8a9f0a5a2a82019c0350b2e00cc8258db900ca171a019c0670c1600d401284670b2e36e404282cd098a00ca033c0351eba093c032c243016101163028cf4808314cc67a402b883637ec74b4025808600641e88cf4803b412c05b4019806a00741268a710b2e)))) (q (q (ReplayFast.packedGroup 6 0xc06b80ff0172003c10b834306d609cc0a2407d88be01640ef402b883603ac15a82ab01a600ac2308f1d0302076a031c24901360c5c1838311062a189431781d104360a2c1f0805904d6085408581b90252128c08f848d1261008633e81691786013c1f6804301d609243a4802100fa09942b08e711bf602fc0d68063093a12ec73184c70cd617c430782c3058a0acc15a815104c217140448ecf1d1a13bc0c480470d460be422581470636055c05185310351028e133859301421d8c3b48797108a084410b85d506ce28742a98a1a80fb2f0c0758021009e1d2412480850086045c172810b029e077415a8181089601f42c980e502ea028c087407d826a01f40ca41178086018c15a8229021203962c982671e021d8c3cb811680c7026c1b980e500c6116410481df841606920eec49f04b9036623080d883b73fc471641c9893229520d5c0430451068e00c8228820f041c15a419b845a00fc0fc415582aa08320c2c5f7034d045636180e08223017c71d40ff80f21e5c78280d681f307cc01d874f0f1206ac03b40e9884a0422072c1150259010e04d8043016902267308a5512b9010e0e4804301d602ec233801903c202241d48085030a039415a80e9093e0b9477782b501fe257407c81dc81ff08540d1807d01e903e615a82950502057a074c08502a2416452e82b903fe0a1408880e681cb010c00c80eb0176026c0ed823f01ca06e40cd80ff01f1039602180e50836109407440e588ce010c072870301fd039602180e50876069207cc269025e0f8c22c826b0b1a0932074c0e51de60692072c1790b4a04b2044c1e1008602ec04d83a906e613bc2338df700860bc42ce80f901120614277801901d603fc730906314aa3f4420d82ff12ba19646cb8467041237a429880e5050e03a20eec1f90532065a0edc1fb0169059e03f845d0ed60a42021c1c9008504de0ec817902ce04da021ce170032010c416409580c2077a021c0bb07521d14021820280a30144079404383ba07840ed80430c1a0a3a021c1a508ce010c0ad82b50d6e021404a814b068e08ac13e842d0da60f0c1c241db83b6012c14ec14f048a02620eec1db1e9e05ac0b881570186052402580eb0536042425781dd01f2030c173816906310a6e02c841f0a6a3c5214cc07d03e10a5622c809485270644079808285230f8471942879cfe2e420edce17041202ec3a281e1050e12bc246876f034a076c147c531079d0a1e3a281e11d2e38a20efc2b50da60f6c0ef87ac82a71b140a9428594960a441664281856a08ac1af81a504fa04462b7811084fb1adc1a389fb012e26220efc6b30d6e077a13cc335059909de0a6824b12c10156191805480fb0d1c03e40f988ce03e213ac7d901f107fe74c82fb0cd23f42037c1ff00dd09ce0a682b484df099c4b9426b81fa1d8c7a4425784ae3e0a04ac14b01e6069202ac055012909a6031805915a909860e38e75039508f622f823c84b30f14117829e84af37740a5424d839e0dd40b2423f8402079c21d8196847b099c6bd8b3a84470c4c2c18f8e8147088c051409f9af60aaa023c0470a2d001e003809e81bf001c06f423b800e0b8a11cc00708e508de0038456844f001c1134231800e2ab2116c0071a5108a60038d24843f001c554421b800e293210ac00714d908360038b768413001c5f44205800e2aba101c0071a4508060038b0c83fb001c62a41f9800e33da0f8c007191507ae0038d1e83d3001c69541e7800e2faa0f2c0071959078e0038d1683c3001c68a41df800e346a0ecc0071611075e0038af883ab001c54941d3800e2f6a0e8c0071529073e0038bca838b001c5f341c1800e2fb20dec00717c906ee0038ad68373001c53241b7800e2f420d8c0071a4106be0038d188353001c69641a5800e306a0d1c00714f5067e0038c0c8337001c5e04199800e30020cbc007183906560038c1e8323001c5ff4187800e30620bec007182d05e60038ada82eb001c6084173800e32c20b4c007155505960038aea82c3001c642415f800e31f20aec00718f105660038c868297001c644413f800e323a09cc007191904d60038cf8825f001c5ef412d800e2c02087c007189104260038cf481f7001c67840f5800e2a62074c00719f503960038b1081a7001c62240cd800e3142057c007186d021e0038ae28107001c6174081800e313a03ac007178901b60038c5680cb001c5d74047850e145200ac4eb21d5001e05790e3000e078c00a4007a1c6001c00a8065008e0064036852f1a0101b603687d9008e00f421185a107c211442fe8fbf00ea3ddc3ff88030ca221140418199154614bc6098c7f17c22a6c040825f0259020e2118fbf10021d3c3ec80470a5e312c7ee8be080db01b400c80d280db011c21185fd1f7e200c3d4852f198a43c463f4065800e03a400a8047007a108c00c83e116de2da422885fd1f7e263c7bb87ff10061ff4592848d0f522cac0368b5b00ca3fd45988c3301f901b600c804716de17f48788b4a800f03d400c825901f601a42328087019a005401e84230b420f8422885fd1f7e01d47bb87ff100620043288797108a1d3c29780e50fb204240cc804d1546001c041825f0b2642dc3de857109ae11d420c82cd021e05840c48217059601b2084c65107c204242448fdd14ee30c4041825f00d904265e381a71799) (q (ReplayFast.packedGroup 6 0x12747318e611d3604542e24065804e02b4015836303fe081c06f8f8305ba27241178172805b009c056802b06c63aac0ff820701be082408f8927128a29ac16e8b2f129100ae013808500ca02b402782b504a21f64016802b1fa201bc2cd859902d203ac730402b8e8a068c0b981a501d6158406f802b010e01fc0448209090a047c1fd841b00021d343148eff02fd00ae24c820907f6047c20d800100561d32044c07f04121ddc0bf408782d23bda03fc469030101f603a81cf034e0702032c0650569000e00181ae80df03bc2e040658fb2018e01a81e080b31ed46384057883e094c190404d846616ca021c3c9079d010684f80f4806b14941048e170e8a012c3ba40038412385c001874521621dd2001ce17008600d43a280030eea149402040358256385c00c802703ee09ec69f85250069010620d8040808706943a28e17008608243bb8bf70097106c85880271fb605fa021c0431c2d00166ee825f1b1a1e8c002400380062efa022c2f51db6024a021c48d041101067ed81b0806b05fc0b781a48053011400c82030c0205ca013c00300c900860ca803f02e900760f3812f003200fc0e04013843208d4083905880230f4c3068d3104b61a1c067400d8442052a001c00303c1002601a81930ab202fc2be8103038d00160f9825880072f0c00281ab00060034010400380060692002c009000a000c64f81ab0a4a061c723877b0ece023c58e400380220ad40018013010e06ac22f8267004e0dfc29281d900b235c43b187651bb61e5c3a782ab1722033420d8dfb00fa058a009c0090006001629281c480070024104800309de06ac0a58005083606ac00987df1cf2385a001c009041213bc0d58043004204342c587450296042401c811f04ce004c00184f71bd900460048011003a021c0d58593004e06ec0b381c4804f06ac2c9826707c2117c246809d00fe01646b887631a22018a00ec67d0f060dfa008c14d0cfa0914277801100520502008c0090356055c020801d090a123400881cf03760464002803d08362afa00ec009003a13bc0d58027083638a473c81650fbe004a020c67d0f0606ac22f81d303ae057401c811f000a106c725401182d605c4004867d004213bc12280eb0356004424681b9039e06ec0028059007a004c20d823d0fbe01d41fa804d0a8e41b40658318802300240a6801d002224a200ec4ef0356073c0dd8005007a004c20d8f2a802313bc0d5811f02ca001420d8e790fbe015a004c67d0096002414e82b480130044025867d0356117c004858b0d6e003400e805900820664133822b047a35c414987630482376c3cb89570b623c1c1568e1e80830044004801d0096030c02c81ab0a4a1adc33e804102b208f452e80cc80830d8c07580850356010c04d86f309de05c40b581771d660d6c1dd862d0c66270409389730ba626d40208182803b06ac29286b706c6012c07580850086026c00e80c30436076437984ef02e205ac0b28eb3024e09ba00ec1ab001a0692004c0090042058a008c0090356117c0a48011003a065c100815b068e016414b401d8356117c0798149034900460a48199001206ac0f8800d803a003422f80110039002633e85a10fb2092415a810b001201bc01080878a4a0562037c0590356117c133809f00b216840d5845f04ce164c6b887630c5229bc0c8802100dd00260d5845f02f2059411d815b0042137c133813700120a5a037c265030e059c0cf401d89be162c22f826b003a00243bf88f080d708740f8402f8b2607c2008c0111d8d009e002814a803738241094005800a13bc009c76304ce117c6a08056800b099c010858b1786376c3cb90cf00fa001486784ef0136012c7a78ee3018605240ab816b05a60d0c10b82130312086411581b3056a01ac0098ff700de02d2009c0d3021e0a6c043400584122f0c0108ddb04ce1e5c867807d00f2162c22f801b056a1adc076822b0b623c1c109905f0a8e00140078013031206340c78349068a3c3426d8f83005e0b64013402f81b60354246848f023604840ea8270804f01340e5824102e5006e5e180211bb6099c3cb90cf00fa1f7c03c858b08be13bc021801b0432009c069848d00c6021a013c14d009a028c10b8343028a050c01780b90192055c05380a10eca1d3c01381d700b200e40444027891a370c4b78547004d028e02680050016003c0c48d710eca1d3c04481d7091a03c46e14089823e3bb40d0401b978605340108ddb04ce1e5c867807d0fbe162c22f84ef1e0e084c009818906863c340a2801b0192022412580a709ee09da044c0d31c5e370a03ec58b1086151c03e8d650b621adc15a8783154602ba03ec219045609cc82c40638072047c00140218406052c010867c80571e5c12b402183562f0c12480210086117c13385930056075c1f0806302f213bc08581bb00ae1f7c73c841b1d2e3c7471f8bc91665015e2c9826708be1d8c4208d711e02028402b812d02ae118425784190bb60362031c15b01fa0312015c26708be2f0c124802100b235c43b186290056042c3ec8063033e08dc3be406388be164c02c8bc30492042c1f0826b034900ae010820904ce117c02c8d710eca1d3c3b1879700862f0c2c9806304920214756811f007201cc0f6807d09de000c242848d14aa00ac0168aa3029a006c06981450316434a001c79700f2) (ReplayFast.packedGroup 6 0x1dc01f80071cd2151c0028013029e1f2409d806f0432127c3dc841b002e00740b0813f009a020a009c00500ee00fc00380610056008c009807e80471b4c01981e303d201240148a36800b01dc01f8e69093e1ee420d8023007e01dc0038005017601141f18403056a01040f08203034a20d4114400580ee00fc734849f0f72106c0028023829e1f2409d8219029600763a2805f003a1d341c1401d8e8a01bc03b8e690a8e014c02f83e30f0e3e0c01d8d810049005e0fe802303e1001603b803f000e0ad4002806900d5001603b803f006e127c6f8807d056a0f147348007000a006c0378d97003a272c4e989cd06da02cc4e4400580ee00fc01b82b5078a001c02a800500ae1eb2002c03d00ee00fc3a284031cd200dc15a849f002e0f1400380410f72106c02f8031000a038c703802d00ce0c3400880510e5e1eec16c843909a2129420487eb0f960dec02bc1e10d6e080a01ec077007e00dc73482b5012e005e24f8df100fa1ee40038053013200740df81b500aa03040738057002e019416483b3007901de70b804700b3000c01f402380763cec6b38076802f0ce40488023002e02a40944019846600641524005800a0162004c0050011004e002801280ff001404a407d98de0a1202acc6f00a9009e0588026805300140144071a18a009a037c00501bd01860028060806300140184069800a08e2033c005216901960028e0a803f007c0134063800a11ba02ec0051add016e822802680af31bc082405184fe009a025cd7d004d011e013800503ed0116824802680830734013403f800a02da01ec0ab004d00de235802680670014070402f800a1842016c00507ad00ae00283da804300140b9401d800a095200dc005040d006601d87a50f4e1e1c823401187620ed40158430800b004400c800504510046016801101750016013806f011600742e4805d01020084002802f032d00160138c6f084a296400e80f7095a4114232800501d60404749801b04f216fc15e9072805f009c037808100424114045805d0e8a00dc0f5802f00790086010817f1c2e0074019819900de0074033817c806701bc3a28037007a164c0a54021804e01bc0208e1700423f6c20d805b0406009c0088fdb083612bc034806f08d21d1401b801d0066151c046875d0eaa1d0c6aa81a50296011415a824710aa171c7a98046806701bc3a2803700fa0fd2010c02700de385c0088745006e022c00e802100c6015c3ac874f0fc2042401f841f0b963d5c1908e3903823a7c0f681190246047424285470ca201fc26f84870096090c019404b827208c401080630eaa35543ae874300de022c83d8745051a019411381ef033a152c1a5820f01ba04ca020c051004e01bc70b80110a021d1401b801d20f6012c0208e9f011a20143ae87550ca21d0c6aa81a5043e08a47c1803f0a96042415b81570296164c1128e4308660e8c131834d03c2121c14481310c4607d405e8778808301bc2808e17009601f416d804100e2090c2a38ee905de0b643a280630eb21dcc709820880fb1f9c3af80639ba601ba020c02708d2151c037801d056a1d1401b808d0eba1d543a18d5502960694161804080a30044016c02d00dd0106013874500de00dc02282bd1c590046008860d00c5004602080190e8a01bc01b82030296403c3ae87550e8635540f08027003a069400c820301d609ec0288531056a00441e74071803a0692015c59d005501be01380ad075101960138b3500d900860138021003b0074031c3cf0a620782016c08b00590016002802680af009c031805d00ae04d2016c02d004d015e6318744805b01bc101401d804e015c3a280651c2e00b4234816f1afa36fc74b807f0eea30d400e402d805a0ea402b8e1700ca080c1f08745003207846b9875502fe08a426c814a80cb009c2d08057005a385c05d816f1afa36fc0aa8e9700b5015e01380571afa02ea02bc07100ca31bc013807d008201c4075808508ca109407b8a59096612b408081130b823a4c1fc84e709e639840b6857d00ad02161148081804e00fc084407f804e06bc01f80fa80e3009c01680eb08d213bc0e48df7208a01fc092807080ff01fc013407d804e00b4306860f00fa411403fc06f00c501f6307860d00cb00b4032802700df0174114406582c6078a020c027008200fc141820480c7066c01340578632364c34586f480931ad43588cd080673a240718032807b14fc72e40358c0242ba015c5850bcd006e84f85571a8e088c2c186311a7e0c34024817a800b010401f820480070014001814a800b009c05681728007000c0d2802b078a08741468347000a001c0138e17000600ac1b18085040e037c00d80d1050a20bc23282fd2162276a00dc9cb105e2732002c02b068e001c70b8745007a0f1410e8019049e08a42c9825f21de3dac7ac801b0be21f74357804b04d9000e0028019000e009c70b846915ce09d43a284a5095e000c01a81bd01f6047c02b4005805a0064015806302923aac3a28065035e02040f2800502c101960168173003208a403181491d56019429280cc80cb00ac3a280050295018e0038062805b02b4013400980fa06da003c745004e02b40b980091cd2151c1328ec90836006401580071f0603e43cc8257045100263a2802d012e082400c8027009e02b40b480651016158473880090932))) (q (ReplayFast.packedGroup 4 0x5a40d2805b002a1a0c084895d0836017c242807b1d5900063a280250296000400187450042003400380050451001e114874503da011c70b8013009e00842fb800708360024756874d0ea201e43cb87a9014a43c40078189056a092c06381c280131d1402f80e8800f00842fb80471c2e013c1fe90630a8e156c05d802f02d203ac00387a5003a43c41e182b502a63982003cef50041001612f85f705421e943d387970e9e341c05240018e8a00340238e1700de001401d8009001601cc000805f0836001c0af400b801204e43a68797002d00263a2800d00de00140108185045100163a28021010601b400285f704be00e415087a50f4e1e5c3a78cf30149000e0238e17009e1d14010800d00460f3c0018027002238dc3a280210c02002401c80350f4a1e9c3cb874f00e60004005841b07fa151c00c8083104201b2008c037000600841e7860100461d140198e37003624b44ee805d00220ecc0384003879e003401180270066000a013c745004b047c0094003804218040018025049627fc4978063067204a2012c0210c0200ac4c6402380860082006c203001a008200ec5f704be0884151401983e60062004c003001100461868010802f095c0104007800e009a009c0030411001603a8003807e000c0238e171dde0424010874500be) (q (ReplayFast.packedGroup 1 0x11c70b8007027a016c2a38745004238dc7c190bf02121d440884001800600040098027000a02ea003c86b125500160238e17003e012c3a2803901d6) (ReplayFast.packedGroup 0 0x59007e080c0a5800d004e004c00080bb0e8a006c0108e370072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22900 : (runProg 6 (evenMask 217) (s22900,get4 s22900 0) p22900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h38 h48 h52 h68 h72 h80 h85 h102 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22900 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1026,Z5461,Z1026,Z1026⟩,⟨(R Z1763 u102 102),(R (R Z7324 u85 85) u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2874⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4080,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1195 u85 85),(R (R Z6428 u85 85) u110 110),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2109 121),(R (R (R Z7601 u52 52) u85 85) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u27 Z531 27),Z4584,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),(R (R Z6848 u68 68) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R Z7785 u110 110),Z2382,Z2382⟩,(R u48 Z3270 48)⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z5128 u14 14),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1529,(R Z7024 u110 110),Z1529,Z1529⟩,(R Z2641 u116 116),Z3469⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1099,Z5587,Z1099,Z1099⟩,⟨Z1825,(R (R (R Z7384 u52 52) u110 110) u116 116),Z1825,Z1825⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z324 u8 8),(R Z4154 u14 14),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1224 u8 8),Z6600,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2159 108),Z7633,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u16 Z577 16),Z4726,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1397 27),(R (R (R Z6879 u52 52) u68 68) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u48 Z2437 48),(R Z7810 u104 104),(R u48 Z2437 48),(R u48 Z2437 48)⟩,Z3294⟩,⟨⟨Z894,(R Z5162 u14 14),Z894,Z894⟩,⟨(R u27 Z1560 27),(R Z7112 u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2753,Z3540⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,Z5767,Z1133,Z1133⟩,⟨(R u101 Z1899 101),(R (R Z7518 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2946⟩,⟨⟨(R u65 Z434 65),Z4360,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1245,(R (R Z6696 u52 52) u116 116),Z1245,Z1245⟩,⟨(R u108 Z2257 108),(R (R Z7684 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3184⟩,⟨⟨Z666,(R Z5073 u14 14),Z666,Z666⟩,⟨Z1446,(R Z6951 u104 104),Z1446,Z1446⟩,(R u121 Z2529 121),Z3325⟩,⟨⟨Z929,(R Z5192 u14 14),Z929,Z929⟩,⟨(R u91 Z1598 91),(R Z7180 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2802 u102 102),Z3589⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3862,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,(R (R Z6153 u52 52) u116 116),Z1158,Z1158⟩,⟨(R u101 Z1995 101),(R Z7556 u110 110),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z488,Z4532,Z488,Z488⟩,⟨Z1330,(R Z6795 u68 68),Z1330,Z1330⟩,⟨(R u37 Z2287 37),(R Z7747 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3236⟩,⟨⟨(R u16 Z729 16),(R Z5093 u14 14),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1499 u85 85),(R Z6993 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2586,Z3382⟩,⟨⟨(R u91 Z973 91),Z5371,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7259 u110 110),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2841,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1040 u68 68) u116 116),Z5472,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z1787,(R (R Z7339 u52 52) u116 116),Z1787,Z1787⟩,Z2887⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4120,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1199,(R Z6469 u110 110),Z1199,Z1199⟩,⟨Z2126,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),Z2126,Z2126⟩,(R u108 Z3094 108)⟩,⟨⟨(R u91 Z546 91),Z4620,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1383 91),(R (R Z6858 u68 68) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,(R (R Z7791 u52 52) u116 116),Z2401,Z2401⟩,Z3275⟩,⟨⟨Z830,(R Z5136 u14 14),Z830,Z830⟩,⟨Z1537,(R (R Z7031 u52 52) u116 116),Z1537,Z1537⟩,Z2646,Z3491⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,Z5607,Z1103,Z1103⟩,⟨(R u37 Z1879 37),(R (R Z7394 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u72 Z335 72),(R Z4178 u14 14),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u72 Z1230 72),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2193 u44 44),(R Z7654 u110 110),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4912 u14 14),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u27 Z1402 27),(R (R Z6897 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u48 (R u16 Z2444 16) 48),(R Z7815 u104 104),(R u48 (R u16 Z2444 16) 48),(R u48 (R u16 Z2444 16) 48)⟩,Z3301⟩,⟨⟨Z904,(R Z5171 u14 14),Z904,Z904⟩,⟨(R u27 Z1570 27),(R (R Z7133 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2771,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,Z5788,Z1137,Z1137⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z7531 u104 104),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z450 65),Z4428,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6725 u68 68) u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2264 108),Z7702,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3195⟩,⟨⟨Z702,(R Z5077 u14 14),Z702,Z702⟩,⟨Z1456,(R Z6960 u85 85),Z1456,Z1456⟩,Z2547,Z3341⟩,⟨⟨Z933,Z5314,Z933,Z933⟩,⟨(R u16 Z1626 16),(R (R Z7211 u52 52) u116 116),(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2806,Z3598⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R Z6220 u52 52) u116 116),Z1167,Z1167⟩,⟨(R u101 Z1999 101),(R (R Z7563 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z499,Z4542,Z499,Z499⟩,⟨Z1347,(R Z6804 u68 68),Z1347,Z1347⟩,⟨(R u37 Z2296 37),(R (R Z7759 u52 52) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3246⟩,⟨⟨Z761,(R Z5100 u14 14),Z761,Z761⟩,⟨Z1504,(R Z7003 u110 110),Z1504,Z1504⟩,(R Z2590 u116 116),Z3388⟩,⟨⟨(R u91 Z982 91),Z5417,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2855,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1065,Z5496,Z1065,Z1065⟩,⟨Z1801,(R Z7362 u104 104),Z1801,Z1801⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R Z4130 u14 14),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1205,(R (R Z6520 u52 52) u116 116),Z1205,Z1205⟩,⟨Z2137,(R (R Z7618 u85 85) u110 110),Z2137,Z2137⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z555 91),Z4688,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),(R (R Z6862 u68 68) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2424,Z7795,Z2424,Z2424⟩,Z3279⟩,⟨⟨(R u65 Z859 65),(R Z5148 u14 14),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1541,(R (R Z7049 u52 52) u116 116),Z1541,Z1541⟩,(R u37 Z2714 37),Z3510⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,Z5662,Z1107,Z1107⟩,⟨(R u37 Z1883 37),(R (R Z7495 u85 85) u110 110),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z4276,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨Z1236,(R (R (R Z6657 u52 52) u110 110) u116 116),Z1236,Z1236⟩,⟨(R u108 Z2203 108),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3172⟩,⟨⟨(R Z640 u14 14),Z4970,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1422 91),Z6923,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u48 (R u16 Z2451 16) 48),(R Z7836 u110 110),(R u48 (R u16 Z2451 16) 48),(R u48 (R u16 Z2451 16) 48)⟩,(R Z3311 u112 112)⟩,⟨⟨Z913,(R Z5183 u14 14),Z913,Z913⟩,⟨(R u91 Z1584 91),(R Z7149 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2778 u38 38),Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1141,(R Z6069 u104 104),Z1141,Z1141⟩,⟨(R u37 Z1961 37),(R Z7541 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z463,Z4456,Z463,Z463⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6750 u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z7727 u52 52) u116 116),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R Z3207 u110 110)⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z5085 u14 14),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1470,(R (R (R Z6967 u52 52) u85 85) u116 116),Z1470,Z1470⟩,Z2561,Z3357⟩,⟨⟨(R u27 Z938 27),Z5321,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1645,(R Z7230 u104 104),Z1645,Z1645⟩,Z2815,Z3613⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨Z1174,(R (R Z6280 u52 52) u116 116),Z1174,Z1174⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z7579 u85 85),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z507,Z4550,Z507,Z507⟩,⟨Z1351,(R (R Z6821 u68 68) u104 104),Z1351,Z1351⟩,⟨(R u101 Z2320 101),(R (R Z7770 u104 104) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3259⟩,⟨⟨Z766,(R Z5112 u14 14),Z766,Z766⟩,⟨Z1511,(R (R Z7010 u104 104) u110 110),Z1511,Z1511⟩,Z2594,Z3413⟩,⟨⟨Z995,Z5440,Z995,Z995⟩,⟨(R Z1733 u38 38),(R Z7278 u110 110),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2859,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z5508,Z1095,Z1095⟩,⟨Z1817,(R Z7372 u104 104),Z1817,Z1817⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z298 u102 102),(R Z4142 u14 14),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1212,(R Z6572 u104 104),Z1212,Z1212⟩,⟨(R u108 Z2145 108),(R (R (R Z7623 u52 52) u85 85) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z565,Z4716,Z565,Z565⟩,⟨(R u91 Z1393 91),(R (R Z6872 u68 68) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2431 u112 112),(R (R Z7806 u104 104) u110 110),(R Z2431 u112 112),(R Z2431 u112 112)⟩,(R u48 Z3283 48)⟩,⟨⟨Z883,(R Z5155 u14 14),Z883,Z883⟩,⟨Z1551,(R (R Z7099 u85 85) u104 104),Z1551,Z1551⟩,(R u101 Z2732 101),Z3521⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1112,Z5750,Z1112,Z1112⟩,⟨(R u101 Z1895 101),(R Z7506 u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z406,Z4308,Z406,Z406⟩,⟨(R u72 Z1241 72),(R Z6667 u110 110),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2222,(R Z7676 u110 110),Z2222,Z2222⟩,Z3180⟩,⟨⟨Z647,(R Z5065 u14 14),Z647,Z647⟩,⟨(R u91 Z1426 91),(R Z6946 u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2493 57),(R (R Z7843 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R Z3316 u112 112)⟩,⟨⟨Z922,(R Z5188 u14 14),Z922,Z922⟩,⟨(R u91 Z1591 91),(R Z7161 u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2792,Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1149,(R Z6077 u110 110),Z1149,Z1149⟩,⟨(R u37 Z1971 37),(R Z7545 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z482 u14 14),Z4472,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1307,(R (R (R Z6760 u52 52) u68 68) u116 116),Z1307,Z1307⟩,⟨(R u37 Z2278 37),(R (R Z7742 u104 104) u110 110),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3211⟩,⟨⟨(R u16 Z725 16),(R Z5089 u14 14),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R Z1494 u85 85),Z6979,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2574,Z3375⟩,⟨⟨(R u91 Z964 91),Z5353,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1655 u80 80),(R (R Z7244 u52 52) u116 116),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2831,Z3619⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3883,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1183,(R (R Z6417 u85 85) u104 104),Z1183,Z1183⟩,⟨(R u57 Z2080 57),(R (R Z7589 u85 85) u104 104),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z511,Z4568,Z511,Z511⟩,⟨Z1356,(R (R Z6840 u68 68) u104 104),Z1356,Z1356⟩,⟨(R u48 Z2332 48),(R Z7774 u104 104),(R u48 Z2332 48),(R u48 Z2332 48)⟩,Z3265⟩,⟨⟨(R Z772 u80 80),(R Z5116 u14 14),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1524 u14 14),(R Z7014 u104 104),(R Z1524 u14 14),(R Z1524 u14 14)⟩,Z2632,Z3443⟩,⟨⟨(R Z1011 u52 52),Z5451,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1759 u102 102),(R (R Z7283 u52 52) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2867,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1036 u68 68),Z5462,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1765,(R (R (R Z7328 u52 52) u85 85) u116 116),Z1765,Z1765⟩,Z2875⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4084,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1196 u85 85),(R (R (R Z6434 u52 52) u85 85) u116 116),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2112,(R Z7602 u85 85),Z2112,Z2112⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u27 Z532 27),Z4588,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1380 91),(R (R Z6850 u68 68) u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u48 Z2388 48),(R Z7786 u110 110),(R u48 Z2388 48),(R u48 Z2388 48)⟩,Z3271⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z5132 u14 14),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1530,(R Z7026 u110 110),Z1530,Z1530⟩,(R Z2642 u116 116),Z3470⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,Z5596,Z1100,Z1100⟩,⟨Z1831,(R Z7385 u110 110),Z1831,Z1831⟩,(R u57 Z2929 57)⟩,⟨⟨(R u72 Z331 72),(R Z4156 u14 14),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1225 u8 8),(R (R Z6607 u104 104) u110 110),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2168 u110 110),(R (R Z7639 u52 52) u116 116),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u16 Z582 16),Z4728,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1398 27),(R (R (R Z6880 u52 52) u68 68) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u48 Z2438 48),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u48 Z2438 48),(R u48 Z2438 48)⟩,Z3295⟩,⟨⟨Z896,(R Z5164 u14 14),Z896,Z896⟩,⟨(R u27 Z1564 27),(R Z7122 u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2764,Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,Z5778,Z1134,Z1134⟩,⟨(R u101 Z1901 101),Z7519,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z437 65),Z4384,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u72 Z1246 72),(R Z6717 u68 68),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2258 108),(R (R Z7693 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3186⟩,⟨⟨Z668,(R Z5074 u14 14),Z668,Z668⟩,⟨Z1447,(R Z6953 u110 110),Z1447,Z1447⟩,(R u121 Z2532 121),Z3326⟩,⟨⟨Z930,Z5214,Z930,Z930⟩,⟨Z1606,(R (R Z7184 u52 52) u116 116),Z1606,Z1606⟩,(R Z2803 u102 102),Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1161,(R (R Z6155 u52 52) u116 116),Z1161,Z1161⟩,⟨(R u101 Z1996 101),(R (R Z7557 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z491,Z4536,Z491,Z491⟩,⟨Z1331,(R (R Z6798 u68 68) u104 104),Z1331,Z1331⟩,⟨(R u37 Z2290 37),(R (R (R Z7755 u52 52) u110 110) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3239⟩,⟨⟨(R u16 Z732 16),(R Z5096 u14 14),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1500,(R Z6995 u110 110),Z1500,Z1500⟩,Z2587,Z3384⟩,⟨⟨(R u91 Z977 91),Z5372,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7261 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2850,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3712,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1041 u68 68) u116 116),Z5475,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨Z1788,(R Z7347 u110 110),Z1788,Z1788⟩,Z2889⟩,⟨⟨Z247,(R Z4126 u14 14),Z247,Z247⟩,⟨(R Z1200 u85 85),(R Z6471 u110 110),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2134,(R (R Z7609 u85 85) u104 104),Z2134,Z2134⟩,(R u108 Z3097 108)⟩,⟨⟨(R u91 Z548 91),Z4636,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1384 91),(R (R (R (R Z6859 u52 52) u68 68) u104 104) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2408,(R (R Z7792 u52 52) u116 116),Z2408,Z2408⟩,(R u48 Z3276 48)⟩,⟨⟨(R u1 Z836 1),(R Z5137 u14 14),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1538,(R (R Z7032 u52 52) u116 116),Z1538,Z1538⟩,(R u37 Z2703 37),Z3495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,Z5616,Z1104,Z1104⟩,⟨(R u37 Z1880 37),(R Z7489 u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z352,(R Z4180 u14 14),Z352,Z352⟩,⟨Z1232,(R (R (R Z6616 u52 52) u104 104) u116 116),Z1232,Z1232⟩,⟨(R u108 Z2197 108),(R (R Z7656 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z618,Z4937,Z618,Z618⟩,⟨(R u27 Z1403 27),Z6908,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u48 (R u16 Z2445 16) 48),(R Z7816 u104 104),(R u48 (R u16 Z2445 16) 48),(R u48 (R u16 Z2445 16) 48)⟩,Z3303⟩,⟨⟨Z906,(R Z5179 u14 14),Z906,Z906⟩,⟨(R u27 Z1571 27),(R Z7137 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2774 u38 38),Z3551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,(R (R Z5999 u68 68) u104 104),Z1138,Z1138⟩,⟨Z1958,(R Z7533 u110 110),Z1958,Z1958⟩,(R u57 Z2951 57)⟩,⟨⟨Z455,Z4432,Z455,Z455⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6727 u52 52) u68 68) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2265 108),(R (R (R Z7708 u52 52) u104 104) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3197⟩,⟨⟨Z703,(R Z5078 u14 14),Z703,Z703⟩,⟨Z1461,(R Z6962 u85 85),Z1461,Z1461⟩,Z2551,Z3351⟩,⟨⟨Z934,Z5315,Z934,Z934⟩,⟨Z1628,(R (R Z7219 u85 85) u104 104),Z1628,Z1628⟩,Z2807,Z3599⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,(R Z6263 u104 104),Z1168,Z1168⟩,⟨(R u101 Z2000 101),(R (R Z7570 u85 85) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2998⟩,⟨⟨Z501,Z4544,Z501,Z501⟩,⟨Z1348,(R (R (R Z6810 u68 68) u85 85) u104 104),Z1348,Z1348⟩,⟨(R u101 Z2313 101),Z7762,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3251⟩,⟨⟨Z763,(R Z5101 u14 14),Z763,Z763⟩,⟨Z1505,Z7004,Z1505,Z1505⟩,(R Z2591 u116 116),Z3390⟩,⟨⟨Z985,Z5421,Z985,Z985⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7269 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2856,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1066,Z5497,Z1066,Z1066⟩,⟨Z1812,(R Z7364 u110 110),Z1812,Z1812⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R u72 Z284 72),(R Z4131 u14 14),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1206,(R Z6539 u104 104),Z1206,Z1206⟩,⟨(R Z2139 u44 44),(R (R (R (R Z7619 u52 52) u85 85) u110 110) u116 116),(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z557 91),Z4692,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),(R (R Z6869 u68 68) u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2427,(R (R Z7803 u104 104) u110 110),Z2427,Z2427⟩,(R u48 Z3280 48)⟩,⟨⟨(R u65 Z866 65),(R Z5151 u14 14),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1542,(R Z7060 u104 104),Z1542,Z1542⟩,(R u37 Z2716 37),Z3512⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z5671,Z1108,Z1108⟩,⟨(R u37 Z1885 37),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4280,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u72 Z1237 72),(R (R (R Z6658 u52 52) u110 110) u116 116),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2205 108),(R Z7664 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3173⟩,⟨⟨(R Z642 u14 14),Z5020,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1423 91),(R Z6924 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u48 (R u16 Z2455 16) 48),(R (R (R Z7837 u52 52) u110 110) u116 116),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,(R Z3313 u112 112)⟩,⟨⟨Z914,(R Z5184 u14 14),Z914,Z914⟩,⟨(R u91 Z1585 91),(R Z7150 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2779 u38 38),Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u85 85),(R Z6070 u104 104),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1962 37),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2955 57)⟩,⟨⟨Z475,Z4460,Z475,Z475⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6754 u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z7728 u52 52) u116 116),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,(R Z3208 u110 110)⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z5086 u14 14),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1472,(R Z6974 u104 104),Z1472,Z1472⟩,(R Z2562 u52 52),Z3359⟩,⟨⟨(R u27 Z941 27),Z5325,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,(R Z7232 u110 110),Z1647,Z1647⟩,Z2824,Z3614⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3880,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1180,(R Z6369 u104 104),Z1180,Z1180⟩,⟨(R u57 Z2067 57),(R (R Z7582 u85 85) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z508,Z4552,Z508,Z508⟩,⟨Z1353,(R (R Z6823 u68 68) u110 110),Z1353,Z1353⟩,⟨(R u101 Z2322 101),(R Z7771 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3260⟩,⟨⟨Z768,(R Z5113 u14 14),Z768,Z768⟩,⟨Z1513,(R Z7011 u104 104),Z1513,Z1513⟩,Z2606,Z3415⟩,⟨⟨Z1001,Z5441,Z1001,Z1001⟩,⟨(R Z1734 u38 38),(R (R (R Z7279 u52 52) u110 110) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2861,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1096,Z5536,Z1096,Z1096⟩,⟨Z1818,(R (R (R Z7373 u52 52) u104 104) u116 116),Z1818,Z1818⟩,(R u57 Z2916 57)⟩,⟨⟨Z300,(R Z4146 u14 14),Z300,Z300⟩,⟨Z1214,(R Z6577 u110 110),Z1214,Z1214⟩,⟨(R u108 Z2147 108),(R (R (R Z7627 u52 52) u85 85) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u16 Z566 16),Z4720,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1394,(R (R Z6873 u68 68) u110 110),Z1394,Z1394⟩,⟨(R Z2432 u112 112),(R (R Z7807 u104 104) u110 110),(R Z2432 u112 112),(R Z2432 u112 112)⟩,(R u48 Z3284 48)⟩,⟨⟨Z885,(R Z5156 u14 14),Z885,Z885⟩,⟨Z1553,(R (R Z7101 u85 85) u110 110),Z1553,Z1553⟩,(R u101 Z2734 101),Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3814,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5751,Z1114,Z1114⟩,⟨(R u101 Z1896 101),(R (R Z7508 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z411 1),Z4320,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1242,(R (R Z6676 u52 52) u116 116),Z1242,Z1242⟩,⟨(R u108 Z2251 108),(R (R Z7678 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3181⟩,⟨⟨Z656,(R Z5069 u14 14),Z656,Z656⟩,⟨(R u91 Z1427 91),Z6947,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2497 57),(R (R Z7844 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3317⟩,⟨⟨Z924,(R Z5189 u14 14),Z924,Z924⟩,⟨(R u91 Z1592 91),(R (R Z7163 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2794,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1150,(R Z6079 u110 110),Z1150,Z1150⟩,⟨(R u37 Z1972 37),(R (R (R Z7553 u52 52) u110 110) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z484 u14 14),Z4476,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1319,(R (R Z6771 u68 68) u104 104),Z1319,Z1319⟩,⟨(R u37 Z2281 37),(R Z7743 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3232⟩,⟨⟨(R u16 Z726 16),(R Z5090 u14 14),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1495 u85 85),Z6983,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2577,Z3376⟩,⟨⟨(R u91 Z967 91),Z5363,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1656 u80 80),(R Z7249 u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2832,Z3620⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3884,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1184,(R (R Z6420 u85 85) u104 104),Z1184,Z1184⟩,⟨(R u121 Z2096 121),(R (R (R Z7593 u52 52) u85 85) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z518 27),Z4572,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1358,(R (R Z6842 u68 68) u110 110),Z1358,Z1358⟩,⟨Z2335,(R Z7775 u104 104),Z2335,Z2335⟩,(R u48 Z3267 48)⟩,⟨⟨(R Z773 u80 80),(R Z5123 u14 14),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1526 u14 14),(R Z7015 u104 104),(R Z1526 u14 14),(R Z1526 u14 14)⟩,Z2633,Z3446⟩,⟨⟨(R Z1013 u52 52),Z5452,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1760 u102 102),(R (R Z7288 u52 52) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2868,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1037 u116 116),Z5463,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1773,(R Z7335 u104 104),Z1773,Z1773⟩,Z2879⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4108,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1197 u85 85),(R (R (R Z6436 u52 52) u85 85) u116 116),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2117,(R (R (R Z7606 u85 85) u104 104) u110 110),Z2117,Z2117⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u91 Z541 91),Z4608,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1381 91),(R (R (R Z6852 u52 52) u68 68) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 Z2389 48),(R (R Z7787 u52 52) u116 116),(R u48 Z2389 48),(R u48 Z2389 48)⟩,(R u48 Z3272 48)⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z5134 u14 14),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1534,(R (R Z7027 u52 52) u116 116),Z1534,Z1534⟩,(R Z2644 u116 116),Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z5605,Z1101,Z1101⟩,⟨(R u108 Z1846 108),(R (R Z7388 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u72 Z332 72),(R Z4172 u14 14),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1227 u8 8),(R (R (R Z6613 u52 52) u104 104) u116 116),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2170,(R Z7644 u104 104),Z2170,Z2170⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 Z595 108),Z4732,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1399 27),Z6892,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u48 (R u16 Z2439 16) 48),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u48 (R u16 Z2439 16) 48),(R u48 (R u16 Z2439 16) 48)⟩,Z3297⟩,⟨⟨Z898,(R Z5168 u14 14),Z898,Z898⟩,⟨(R u27 Z1565 27),(R (R Z7124 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2766,Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1135,Z5784,Z1135,Z1135⟩,⟨(R u101 Z1902 101),(R Z7523 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z441 65),Z4400,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u72 Z1247 72),(R Z6721 u68 68),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2259 108),(R Z7699 u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3188⟩,⟨⟨Z669,(R Z5075 u14 14),Z669,Z669⟩,⟨Z1449,(R (R Z6955 u52 52) u116 116),Z1449,Z1449⟩,Z2537,Z3327⟩,⟨⟨Z931,Z5221,Z931,Z931⟩,⟨(R u16 Z1620 16),(R Z7207 u104 104),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R Z2804 u102 102),Z3593⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1163,(R Z6204 u104 104),Z1163,Z1163⟩,⟨(R u101 Z1997 101),(R (R Z7561 u52 52) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z497,Z4538,Z497,Z497⟩,⟨Z1344,(R (R Z6800 u68 68) u110 110),Z1344,Z1344⟩,⟨(R u37 Z2291 37),(R Z7756 u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3240⟩,⟨⟨(R u16 Z733 16),(R Z5098 u14 14),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1501,(R (R Z6997 u52 52) u116 116),Z1501,Z1501⟩,(R Z2588 u116 116),Z3385⟩,⟨⟨(R u91 Z979 91),Z5381,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7266 u104 104) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2853,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3713,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1044,Z5482,Z1044,Z1044⟩,⟨Z1789,(R Z7354 u104 104),Z1789,Z1789⟩,Z2894⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4127 u14 14),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1201,(R Z6509 u110 110),Z1201,Z1201⟩,⟨Z2135,(R (R Z7610 u85 85) u104 104),Z2135,Z2135⟩,(R Z3100 u116 116)⟩,⟨⟨(R u91 Z550 91),Z4644,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),(R (R Z6860 u68 68) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2420,(R (R Z7793 u52 52) u116 116),Z2420,Z2420⟩,Z3277⟩,⟨⟨(R u1 Z842 1),(R Z5144 u14 14),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1539,(R (R Z7033 u52 52) u116 116),Z1539,Z1539⟩,(R u37 Z2710 37),Z3508⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5660,Z1105,Z1105⟩,⟨(R u37 Z1881 37),(R Z7490 u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u72 Z382 72),Z4216,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u72 Z1233 72),(R Z6623 u104 104),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2198 108),(R (R Z7661 u104 104) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3155⟩,⟨⟨Z637,Z4948,Z637,Z637⟩,⟨(R u27 Z1404 27),(R Z6909 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u48 Z2449 48),(R Z7817 u104 104),(R u48 Z2449 48),(R u48 Z2449 48)⟩,Z3305⟩,⟨⟨Z908,(R Z5180 u14 14),Z908,Z908⟩,⟨(R u27 Z1572 27),(R (R Z7146 u104 104) u110 110),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2776 u38 38),Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,(R (R Z6000 u68 68) u104 104),Z1139,Z1139⟩,⟨(R u37 Z1959 37),(R (R Z7535 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2952 57)⟩,⟨⟨Z459,Z4436,Z459,Z459⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6740 u68 68) u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2269 108),(R (R (R Z7719 u52 52) u110 110) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3199⟩,⟨⟨Z705,(R Z5079 u14 14),Z705,Z705⟩,⟨Z1467,(R (R Z6963 u85 85) u104 104),Z1467,Z1467⟩,Z2558,Z3352⟩,⟨⟨Z935,Z5316,Z935,Z935⟩,⟨Z1634,(R (R Z7221 u85 85) u110 110),Z1634,Z1634⟩,Z2811,Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1170,(R Z6264 u104 104),Z1170,Z1170⟩,⟨(R u48 Z2019 48),(R (R (R Z7574 u52 52) u85 85) u116 116),(R u48 Z2019 48),(R u48 Z2019 48)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z504,Z4546,Z504,Z504⟩,⟨Z1349,(R (R (R Z6812 u68 68) u85 85) u110 110),Z1349,Z1349⟩,⟨(R u101 Z2316 101),(R (R Z7763 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3252⟩,⟨⟨Z764,(R Z5105 u14 14),Z764,Z764⟩,⟨Z1507,(R (R Z7005 u52 52) u116 116),Z1507,Z1507⟩,Z2592,Z3403⟩,⟨⟨Z989,Z5431,Z989,Z989⟩,⟨Z1712,(R Z7270 u104 104),Z1712,Z1712⟩,Z2857,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1067,Z5506,Z1067,Z1067⟩,⟨Z1813,(R (R Z7366 u52 52) u116 116),Z1813,Z1813⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R u72 Z285 72),(R Z4134 u14 14),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1208,(R Z6540 u104 104),Z1208,Z1208⟩,⟨(R Z2140 u44 44),(R (R Z7620 u85 85) u110 110),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z558 91),Z4710,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),(R (R (R (R Z6870 u52 52) u68 68) u110 110) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2429 u112 112),(R (R (R (R Z7804 u52 52) u104 104) u110 110) u116 116),(R Z2429 u112 112),(R Z2429 u112 112)⟩,(R u48 Z3281 48)⟩,⟨⟨(R u65 Z872 65),(R Z5153 u14 14),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1545,(R Z7089 u110 110),Z1545,Z1545⟩,(R u37 Z2720 37),Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,Z5716,Z1110,Z1110⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7498 u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z4292,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨Z1238,(R (R (R Z6659 u52 52) u110 110) u116 116),Z1238,Z1238⟩,⟨Z2207,(R Z7673 u110 110),Z2207,Z2207⟩,Z3174⟩,⟨⟨(R Z643 u14 14),(R Z5061 u14 14),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1424 91),(R Z6926 u110 110),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2488,(R (R (R Z7838 u52 52) u110 110) u116 116),Z2488,Z2488⟩,(R Z3314 u112 112)⟩,⟨⟨Z916,(R Z5185 u14 14),Z916,Z916⟩,⟨(R u91 Z1586 91),(R Z7151 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2784,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u85 85),(R Z6071 u104 104),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1969 37),(R Z7543 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z480 u14 14),Z4464,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6755 u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z7729 u52 52) u116 116),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z5087 u14 14),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1476,(R Z6976 u110 110),Z1476,Z1476⟩,(R Z2563 u52 52),Z3372⟩,⟨⟨(R u27 Z945 27),Z5341,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1650,(R (R Z7234 u52 52) u116 116),Z1650,Z1650⟩,Z2829,Z3615⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3881,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1181,(R Z6371 u104 104),Z1181,Z1181⟩,⟨(R u57 Z2070 57),(R (R (R Z7584 u52 52) u85 85) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z509,Z4556,Z509,Z509⟩,⟨Z1354,(R (R (R Z6835 u52 52) u68 68) u116 116),Z1354,Z1354⟩,⟨(R Z2325 u110 110),(R (R (R Z7772 u52 52) u104 104) u116 116),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3263⟩,⟨⟨Z770,(R Z5114 u14 14),Z770,Z770⟩,⟨Z1515,(R (R (R Z7012 u52 52) u104 104) u116 116),Z1515,Z1515⟩,Z2613,Z3417⟩,⟨⟨Z1003,Z5443,Z1003,Z1003⟩,⟨(R Z1735 u38 38),(R Z7280 u110 110),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2862,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1097,Z5539,Z1097,Z1097⟩,⟨Z1819,(R Z7374 u104 104),Z1819,Z1819⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z322 u8 8),(R Z4150 u14 14),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1219,(R Z6579 u110 110),Z1219,Z1219⟩,⟨(R u108 Z2157 108),(R (R (R Z7628 u52 52) u85 85) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u16 Z570 16),Z4722,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1395 27),(R (R (R Z6874 u52 52) u68 68) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2433 u112 112),(R (R (R Z7808 u52 52) u104 104) u116 116),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3291⟩,⟨⟨Z887,(R Z5159 u14 14),Z887,Z887⟩,⟨(R u27 Z1554 27),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2738 101),Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,Z5752,Z1115,Z1115⟩,⟨(R u101 Z1897 101),Z7509,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z417 1),Z4332,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u72 Z1243 72),(R (R Z6692 u52 52) u116 116),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2252 108),(R (R Z7682 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3182⟩,⟨⟨Z660,(R Z5070 u14 14),Z660,Z660⟩,⟨(R u91 Z1428 91),Z6948,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2516 121),(R (R Z7849 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3321⟩,⟨⟨Z925,(R Z5190 u14 14),Z925,Z925⟩,⟨(R u91 Z1596 91),(R (R Z7167 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2797,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1151,(R (R Z6087 u52 52) u116 116),Z1151,Z1151⟩,⟨(R u37 Z1973 37),(R Z7554 u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z485 u14 14),Z4516,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1324,(R (R Z6793 u68 68) u85 85),Z1324,Z1324⟩,⟨(R u37 Z2284 37),(R (R (R Z7744 u52 52) u104 104) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3233⟩,⟨⟨(R u16 Z727 16),(R Z5091 u14 14),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1496,(R Z6986 u110 110),Z1496,Z1496⟩,Z2584,Z3378⟩,⟨⟨(R u91 Z970 91),Z5369,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1657 u80 80),(R (R Z7253 u52 52) u116 116),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2837,Z3632⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3885,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1193,(R (R Z6425 u85 85) u110 110),Z1193,Z1193⟩,⟨(R u121 Z2102 121),(R (R Z7597 u85 85) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3052⟩,⟨⟨(R u27 Z522 27),Z4576,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),(R Z6843 u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u48 Z2341 48),(R (R (R Z7783 u52 52) u110 110) u116 116),(R u48 Z2341 48),(R u48 Z2341 48)⟩,Z3268⟩,⟨⟨(R Z774 u80 80),(R Z5125 u14 14),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1527,(R Z7022 u110 110),Z1527,Z1527⟩,Z2636,Z3447⟩,⟨⟨(R Z1014 u52 52),Z5454,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1761 u102 102),(R (R Z7289 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2869,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1038 u68 68) u116 116),Z5467,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨Z1786,(R Z7337 u110 110),Z1786,Z1786⟩,(R Z2881 u52 52)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4116,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1198 u85 85),(R Z6464 u104 104),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2122,(R (R Z7607 u85 85) u104 104),Z2122,Z2122⟩,(R u108 Z3090 108)⟩,⟨⟨(R u91 Z544 91),Z4616,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1382 91),(R (R (R Z6857 u68 68) u104 104) u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u48 Z2392 48),Z7788,(R u48 Z2392 48),(R u48 Z2392 48)⟩,(R u48 Z3274 48)⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z5135 u14 14),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1536,Z7030,Z1536,Z1536⟩,(R Z2645 u116 116),Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,Z5606,Z1102,Z1102⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z7393 u52 52) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u72 Z334 72),(R Z4176 u14 14),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1229,(R (R (R Z6614 u52 52) u104 104) u116 116),Z1229,Z1229⟩,⟨(R Z2191 u44 44),(R (R Z7648 u52 52) u116 116),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z607 108),(R Z4905 u14 14),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1401 27),(R Z6893 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u48 Z2443 48),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u48 Z2443 48),(R u48 Z2443 48)⟩,Z3299⟩,⟨⟨Z901,(R Z5169 u14 14),Z901,Z901⟩,⟨(R u27 Z1566 27),(R Z7129 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2768,Z3547⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1136,Z5785,Z1136,Z1136⟩,⟨(R u101 Z1903 101),(R Z7525 u110 110),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z443 65),Z4412,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1249,(R (R Z6723 u68 68) u104 104),Z1249,Z1249⟩,⟨(R u108 Z2263 108),(R (R Z7701 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3193⟩,⟨⟨Z670,(R Z5076 u14 14),Z670,Z670⟩,⟨Z1455,(R Z6959 u85 85),Z1455,Z1455⟩,Z2541,Z3339⟩,⟨⟨Z932,Z5276,Z932,Z932⟩,⟨(R u16 Z1622 16),(R Z7209 u110 110),(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R Z2805 u102 102),Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,(R (R Z6218 u52 52) u116 116),Z1164,Z1164⟩,⟨(R u101 Z1998 101),(R (R Z7562 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z498,Z4540,Z498,Z498⟩,⟨Z1345,(R (R (R Z6802 u52 52) u68 68) u116 116),Z1345,Z1345⟩,⟨(R u37 Z2294 37),(R Z7758 u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3245⟩,⟨⟨Z739,(R Z5099 u14 14),Z739,Z739⟩,⟨Z1502,Z6998,Z1502,Z1502⟩,(R Z2589 u116 116),Z3386⟩,⟨⟨(R u91 Z980 91),Z5415,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7267 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2854,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1063,Z5487,Z1063,Z1063⟩,⟨Z1799,(R (R Z7358 u52 52) u116 116),Z1799,Z1799⟩,Z2900⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4128 u14 14),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1202,(R (R Z6518 u52 52) u116 116),Z1202,Z1202⟩,⟨Z2136,(R (R Z7611 u85 85) u104 104),Z2136,Z2136⟩,Z3105⟩,⟨⟨(R u91 Z554 91),Z4680,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),(R (R Z6861 u68 68) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,Z7794,Z2421,Z2421⟩,(R u48 Z3278 48)⟩,⟨⟨(R u1 Z849 1),(R Z5146 u14 14),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1540,(R Z7045 u104 104),Z1540,Z1540⟩,(R u37 Z2712 37),Z3509⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,Z5661,Z1106,Z1106⟩,⟨(R u37 Z1882 37),(R (R Z7493 u85 85) u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z4272,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u72 Z1235 72),(R Z6624 u104 104),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2201 108),(R Z7662 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3158⟩,⟨⟨(R Z639 u14 14),Z4962,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u91 Z1421 91),(R (R Z6913 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u48 (R u16 Z2450 16) 48),(R (R (R Z7833 u52 52) u110 110) u116 116),(R u48 (R u16 Z2450 16) 48),(R u48 (R u16 Z2450 16) 48)⟩,Z3308⟩,⟨⟨Z911,(R Z5181 u14 14),Z911,Z911⟩,⟨(R u91 Z1580 91),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2777 u38 38),Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,(R (R (R Z6016 u52 52) u68 68) u116 116),Z1140,Z1140⟩,⟨(R u37 Z1960 37),(R (R Z7540 u104 104) u110 110),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z462,Z4448,Z462,Z462⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z6744 u52 52) u68 68) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z7723 u52 52) u116 116),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3202⟩,⟨⟨Z714,(R Z5084 u14 14),Z714,Z714⟩,⟨Z1469,(R (R Z6965 u85 85) u110 110),Z1469,Z1469⟩,Z2560,Z3353⟩,⟨⟨Z936,Z5317,Z936,Z936⟩,⟨Z1641,(R (R (R Z7223 u52 52) u85 85) u116 116),Z1641,Z1641⟩,Z2813,Z3603⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3878,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1173,(R (R Z6278 u52 52) u116 116),Z1173,Z1173⟩,⟨(R u48 Z2028 48),(R Z7575 u85 85),(R u48 Z2028 48),(R u48 Z2028 48)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z506,Z4548,Z506,Z506⟩,⟨Z1350,(R (R (R (R Z6814 u52 52) u68 68) u85 85) u116 116),Z1350,Z1350⟩,⟨(R u101 Z2317 101),(R (R Z7765 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3257⟩,⟨⟨Z765,(R Z5106 u14 14),Z765,Z765⟩,⟨Z1509,Z7007,Z1509,Z1509⟩,(R Z2593 u116 116),Z3412⟩,⟨⟨Z992,Z5432,Z992,Z992⟩,⟨Z1726,(R Z7271 u104 104),Z1726,Z1726⟩,Z2858,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1068,Z5507,Z1068,Z1068⟩,⟨Z1814,(R (R Z7371 u104 104) u110 110),Z1814,Z1814⟩,(R u57 Z2914 57)⟩,⟨⟨(R u72 Z287 72),(R Z4136 u14 14),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1210,(R Z6570 u104 104),Z1210,Z1210⟩,⟨(R Z2143 u44 44),(R (R Z7622 u85 85) u110 110),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u57 Z3117 57)⟩,⟨⟨Z560,Z4712,Z560,Z560⟩,⟨(R u91 Z1392 91),(R (R Z6871 u68 68) u110 110),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2430 u112 112),(R (R Z7805 u104 104) u110 110),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3282⟩,⟨⟨(R Z878 u85 85),(R Z5154 u14 14),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1548,(R (R Z7091 u52 52) u116 116),Z1548,Z1548⟩,(R u101 Z2729 101),Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,Z5748,Z1111,Z1111⟩,⟨(R u101 Z1894 101),(R Z7504 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z4304,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R u72 Z1239 72),(R (R (R Z6660 u52 52) u110 110) u116 116),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2211,(R (R (R Z7674 u52 52) u110 110) u116 116),Z2211,Z2211⟩,Z3178⟩,⟨⟨Z644,(R Z5064 u14 14),Z644,Z644⟩,⟨(R u91 Z1425 91),(R (R Z6928 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),(R (R (R Z7839 u52 52) u110 110) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3315 u112 112)⟩,⟨⟨Z918,(R Z5187 u14 14),Z918,Z918⟩,⟨(R u91 Z1590 91),(R (R (R Z7159 u52 52) u110 110) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2790,Z3572⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1148,(R Z6072 u104 104),Z1148,Z1148⟩,⟨(R u37 Z1970 37),(R Z7544 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z481 u14 14),Z4468,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6756 u68 68) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,(R (R Z7737 u52 52) u116 116),Z2276,Z2276⟩,(R Z3210 u110 110)⟩,⟨⟨Z724,(R Z5088 u14 14),Z724,Z724⟩,⟨Z1483,(R (R Z6978 u52 52) u116 116),Z1483,Z1483⟩,Z2573,Z3373⟩,⟨⟨(R u27 Z954 27),Z5352,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1653 u80 80),(R Z7242 u110 110),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2830,Z3616⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3882,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1182,(R Z6377 u110 110),Z1182,Z1182⟩,⟨(R u57 Z2076 57),(R Z7585 u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z510,Z4560,Z510,Z510⟩,⟨Z1355,(R Z6839 u68 68),Z1355,Z1355⟩,⟨(R u48 Z2330 48),(R Z7773 u104 104),(R u48 Z2330 48),(R u48 Z2330 48)⟩,Z3264⟩,⟨⟨(R Z771 u80 80),(R Z5115 u14 14),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1518,(R Z7013 u104 104),Z1518,Z1518⟩,(R Z2616 u52 52),Z3441⟩,⟨⟨Z1006,Z5448,Z1006,Z1006⟩,⟨(R Z1737 u38 38),(R Z7281 u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2863,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,Z5550,Z1098,Z1098⟩,⟨Z1822,(R Z7375 u104 104),Z1822,Z1822⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z323 u8 8),(R Z4152 u14 14),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1222 u8 8),(R Z6580 u110 110),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2158 108),(R (R (R Z7629 u52 52) u85 85) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u16 Z576 16),Z4724,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1396 27),(R (R (R Z6878 u52 52) u68 68) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2434,(R Z7809 u104 104),Z2434,Z2434⟩,Z3292⟩,⟨⟨Z890,(R Z5161 u14 14),Z890,Z890⟩,⟨(R u27 Z1558 27),(R Z7110 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2740 101),Z3539⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1132,Z5760,Z1132,Z1132⟩,⟨(R u101 Z1898 101),(R Z7516 u110 110),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z429,Z4348,Z429,Z429⟩,⟨(R u72 Z1244 72),(R (R Z6694 u52 52) u116 116),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2253 108),(R (R Z7683 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3183⟩,⟨⟨Z665,(R Z5072 u14 14),Z665,Z665⟩,⟨(R u91 Z1429 91),Z6949,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2525 121),Z3322⟩,⟨⟨Z927,(R Z5191 u14 14),Z927,Z927⟩,⟨(R u91 Z1597 91),(R (R Z7168 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2800 u102 102),Z3579⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1152,(R (R Z6088 u52 52) u116 116),Z1152,Z1152⟩,⟨(R u37 Z1974 37),(R Z7555 u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z486,Z4520,Z486,Z486⟩,⟨Z1329,(R Z6794 u68 68),Z1329,Z1329⟩,⟨(R u37 Z2285 37),(R Z7745 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3234⟩,⟨⟨(R u16 Z728 16),(R Z5092 u14 14),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1498 u85 85),(R (R Z6988 u52 52) u116 116),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2585,Z3380⟩,⟨⟨(R u91 Z971 91),Z5370,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1658 u80 80),(R Z7257 u104 104),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2839,Z3633⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3886,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1194,(R (R Z6427 u85 85) u110 110),Z1194,Z1194⟩,⟨(R u121 Z2106 121),(R (R Z7599 u85 85) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u27 Z528 27),Z4580,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1378 91),(R (R (R Z6844 u52 52) u68 68) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z7784 u110 110),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3269⟩,⟨⟨(R Z775 u80 80),(R Z5127 u14 14),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1528,(R (R (R Z7023 u52 52) u110 110) u116 116),Z1528,Z1528⟩,Z2639,Z3449⟩,⟨⟨Z1016,Z5460,Z1016,Z1016⟩,⟨Z1762,(R Z7312 u104 104),Z1762,Z1762⟩,Z2873,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22900 ok22900)
